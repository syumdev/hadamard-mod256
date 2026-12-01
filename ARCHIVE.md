# Campaign archive

The run logs, raw search outputs, per-run checker reports, compiled search binaries and internal
working notes of the verification campaign are not in this repository. They are in a separate
archive, released with it:

| File | Files | Size | sha256 |
|---|---:|---:|---|
| `hadamard-mod256-campaign-archive.tar.xz` | 2519 | 0.5 MB | `31791e642038c00a502f96a4184086679b1ca64c248e7bdefccfbf9edd3d6fee` |

Paths inside the archive are the paths these files had in the working repository, under
`campaign-archive/`. Nothing in `reproduce.sh`, the Lean build or the axiom audit reads the archive.
Local absolute paths in the archived text files are replaced by `$HOME`, `$REPO` and `$TMP`.
