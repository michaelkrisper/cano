# cano

Small console editor in C: one file (`cano.c`), libc only, Linux. Twin of rano (Rust), same
behaviour. Users download static release binaries or run `make install`.

## Commands

```sh
make             # ./cano
make lint        # -Werror; CI runs CC=gcc and CC=clang
make test        # test_model, then tests/e2e.py against ./cano and ./cano-asan (~3 min, mostly fuzz)
make static      # musl, static; what the Release workflow attaches
python3 tests/e2e.py ./cano typing     # single test; SEED=N repeats a fuzz run
```

## Architecture

- Header comment of `cano.c`: gap buffer, shared line index, screen rows, clipboard, highlighter.
- `langs[]` is the highlighter table: names, comment and string marks, flags, keywords. The state
  scan and the colour scan must agree on every line; `tests/model.c` checks that and the text
  buffer against a naive model.
- `tests/e2e.py` runs the binary in a pty behind a minimal terminal. It rejects escape sequences
  that terminal does not know, so new ones have to be added there.

## Rules

- Keep it small: no replace, multiple files, line wrapping or configuration.
- No new dependency, no second source file.
- UI strings are German, code, comments and docs English. 4 spaces, `//` comments.
- A selection must be dropped (`sel = 0`) by every edit that moves text; a stale empty one led to
  deleting past the end.
- A change in behaviour also goes to rano, together with the same `tests/e2e.py`.

## Workflow

- Every change starts with a GitHub issue. Branch `<issue>-<slug>` from `main`,
  open a PR with `Closes #<issue>`. Never push to `main` directly.
- PRs auto-merge (squash) once CI and the "Linked ticket" check pass; drafts are not merged.
- Versions exist only as git tags `vX.Y.Z`. Every merge to `main` tags the next patch;
  never edit version numbers in files. Minor/major releases: Actions -> Release,
  which also attaches the static binaries.
- Details: CONTRIBUTING.md.
