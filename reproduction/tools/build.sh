#!/usr/bin/env bash
# Rebuild the reading copies in a new local directory. Delivered files stay intact.
set -euo pipefail
umask 077
root="$(cd "$(dirname "$0")/.." && pwd -P)"
cd "$root"
mkdir -p .work/tmp
export TMPDIR="$root/.work/tmp" TZ=UTC LC_ALL=C
export SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1
build="$(mktemp -d "$root/.work/build.XXXXXXXX")"
export TEXMFVAR="$build/tex-cache" TEXMFCONFIG="$build/tex-config"
export TEXMFOUTPUT="$build"
mkdir -p "$TEXMFVAR" "$TEXMFCONFIG"

build_document() {
    local dir="$1" input="$2" job="$3" pass
    local output="$build/$dir"
    mkdir -p "$output"
    cd "$root/$dir"
    for pass in 1 2 3 4; do
        if ! pdflatex -no-shell-escape -file-line-error -halt-on-error \
                -interaction=nonstopmode -jobname="$job" -output-directory="$output" \
                "$input" >"$output/pass-$pass.txt" 2>&1; then
            tail -n 60 "$output/pass-$pass.txt" >&2
            exit 1
        fi
        if [[ "$pass" = 3 ]]; then
            cp "$output/$job.pdf" "$output/third-pass.pdf"
        fi
    done
    cmp "$output/third-pass.pdf" "$output/$job.pdf"
    if grep -E 'Overfull|Underfull|[Ww]arning[: (]|^!|undefined (references|citations)|Missing character:|multiply defined' "$output/$job.log" >&2; then
        printf 'Check %s/%s.log\n' "${output#"$root/"}" "$job" >&2
        exit 1
    fi
    if [[ -e "$job.pdf" ]]; then
        cmp "$job.pdf" "$output/$job.pdf"
        printf '%s.pdf matches the reading copy byte for byte.\n' "$job"
    fi
    printf 'Built %s/%s.pdf\n' "${output#"$root/"}" "$job"
}

build_document paper main.tex warehouse-targets
build_document supplement lead-time.tex lead-time
