#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
rev=df1480dcbc971deebbb4a30042a34efba6b6e9e0
build="$root/.build"
src="$build/$rev"
mirror="$build/frontier.git"
mkdir -p "$build"
if [[ ! -e "$src" ]]; then
    git init --bare --quiet "$mirror"
    git --git-dir="$mirror" fetch --depth 1 https://github.com/cslib-community/cslib-frontier.git "$rev"
    test "$(git --git-dir="$mirror" rev-parse FETCH_HEAD)" = "$rev"
    tmp=$(mktemp -d "$build/src.XXXXXXXX")
    git --git-dir="$mirror" archive "$rev" | tar -xf - -C "$tmp"
    cp "$tmp/lakefile.toml" "$tmp/lakefile.base"
    mv "$tmp" "$src"
fi

cd "$src"
test -f lakefile.base
cat lakefile.base "$root/extra.toml" > lakefile.toml
for dir in Blocks Front Shared SumsOfProducts; do
    if [[ -e "$dir" && ! -L "$dir" ]]; then
        printf 'Unexpected existing source directory %s\n' "$dir" >&2
        exit 1
    fi
    if [[ ! -L "$dir" ]]; then
        ln -s "$root/$dir" "$dir"
    fi
    test "$(readlink "$dir")" = "$root/$dir"
done
cp "$root/Audit.lean" Audit.lean
if [[ ! -f .mathlib-cache-ready ]]; then
    lake exe cache get
    touch .mathlib-cache-ready
fi
bash "$root/scripts/verify.sh"
