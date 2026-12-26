# shellcheck shell=bash
# fetch FILE URL SHA256: get a pinned file, unless it is there already. For the other scripts.
fetch() {
    if [[ ! -f $1 ]]; then
        mkdir -p "$(dirname "$1")"
        curl --retry 8 --retry-all-errors -fLsS "$2" -o "$1.part"
        mv "$1.part" "$1"
    fi
    echo "$3  $1" | sha256sum --check --status || {
        echo "Checksum mismatch for $1" >&2
        exit 1
    }
}
