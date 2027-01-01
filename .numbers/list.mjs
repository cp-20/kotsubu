// What release-numbers.sh measures: everything of the list in bench/pictures.mjs, and nothing is left out without a reason. show.mjs uses the same lists to check that.
import { pictures } from "../bench/pictures.mjs";
export const files = pictures.filter(p => !p.from), moving = files.filter(p => p.group === "recordings"), stills = files.filter(p => p.group !== "recordings" && p.group !== "small");
export const mine = (list, part, parts) => list.filter((_, i) => i % parts === part - 1);
// Files that their website doesn't give any more, looked at by hand on 2027-01-01. Any other file that is missing is a fault of the measurement.
const page = "the website sends a check for bots instead of the picture", other = "the website has another file there now";
export const gone = { "phone/004": page, "phone/016": page, "scans/008": other, "scans/010": other };
