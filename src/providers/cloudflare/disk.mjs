// Files in the storage of a Durable Object. They are still there when the object has slept. On the free plan of Cloudflare, all objects of an account together may write 100,000 rows
// a day, and have 5 GB. After that, no object of the account starts until the next day. So each of these has limits of its own, and then it just keeps nothing new.

// A row of SQLite has at most 2 MB there, and the name and the headers need some of it.
const MOST_IN_A_ROW = 1_900_000, DAY = 86_400_000;
/** Nobody has asked for these for so many days, or for a picture with an older version of Kotsubu. */
const OLD = 30;

export class Disk {
    #sql;
    constructor(sql) {
        this.#sql = sql;
        // A number as the key is the place of the row itself. With a text, there would be an index, and each file would be two rows. The data come last, so that nobody
        // has to read them to find the oldest files.
        sql.exec("CREATE TABLE IF NOT EXISTS kotsubu_files (id INTEGER PRIMARY KEY, time INTEGER NOT NULL, size INTEGER NOT NULL, name TEXT NOT NULL, headers TEXT NOT NULL, data BLOB NOT NULL)");
        sql.exec("CREATE TABLE IF NOT EXISTS kotsubu_sums (id INTEGER PRIMARY KEY, day INTEGER NOT NULL, rows INTEGER NOT NULL, bytes INTEGER NOT NULL)");
    }
    #get(query, ...values) { return this.#sql.exec(query, ...values).toArray(); }
    /** How many rows that was, as Cloudflare counts them */
    #set(query, ...values) { const all = this.#sql.exec(query, ...values); all.toArray(); return all.rowsWritten; }
    /** What this object has written today, and the bytes of all its files */
    sums() {
        const day = Math.floor(Date.now() / DAY), [now] = this.#get("SELECT day, rows, bytes FROM kotsubu_sums WHERE id = 1");
        return { day, rows: now?.day === day ? now.rows : 0, bytes: now?.bytes ?? 0, fresh: now?.day !== day };
    }
    #keep({ day, rows, bytes }) { this.#set("INSERT OR REPLACE INTO kotsubu_sums VALUES (1, ?, ?, ?)", day, rows + 1, bytes); }
    read(id, name) {
        const [one] = this.#get("SELECT headers, data FROM kotsubu_files WHERE id = ? AND name = ?", id, name);
        return one && { data: one.data, headers: JSON.parse(one.headers) };
    }
    /** If there was room for it */
    write(id, name, data, headers, { bytes, rows }) {
        const text = JSON.stringify(headers), size = data.length + name.length + text.length, now = this.sums(), time = Date.now();
        // One row for the file, and one for the sums
        if (size > Math.min(MOST_IN_A_ROW, bytes) || now.rows + 2 > rows) return false;
        const drop = (id, size) => { now.rows += this.#set("DELETE FROM kotsubu_files WHERE id = ?", id); now.bytes -= size; }, room = () => now.rows + 3 <= rows;
        const [before] = this.#get("SELECT size FROM kotsubu_files WHERE id = ?", id), more = size - (before?.size ?? 0);
        if (now.fresh) for (const old of this.#get("SELECT id, size FROM kotsubu_files WHERE time < ? AND id != ? ORDER BY time LIMIT 100", time - OLD * DAY, id)) if (room()) drop(old.id, old.size);
        // The oldest ones go. Some more than needed, because finding them means to read all rows.
        if (now.bytes + more > bytes) for (const old of this.#get("SELECT id, size FROM kotsubu_files WHERE id != ? ORDER BY time LIMIT 100", id)) { if (now.bytes + more <= bytes * .95 || !room()) break; drop(old.id, old.size); }
        const fits = now.bytes + more <= bytes;
        if (fits) { now.rows += this.#set("INSERT OR REPLACE INTO kotsubu_files VALUES (?, ?, ?, ?, ?, ?)", id, time, size, name, text, data); now.bytes += more; }
        this.#keep(now);
        return fits;
    }
    /** Also if there may be no more rows today: whoever takes a picture away wants it to be gone. */
    erase(id) {
        const [one] = this.#get("SELECT size FROM kotsubu_files WHERE id = ?", id);
        if (!one) return;
        const now = this.sums();
        now.rows += this.#set("DELETE FROM kotsubu_files WHERE id = ?", id);
        now.bytes -= one.size;
        this.#keep(now);
    }
}
