# cano

Small console editor in C: one file (`cano.c`), libc only, Linux. The Rust twin rano is no longer
developed, changes are made only here. Users download static release binaries or run `make install`.

## Commands

```sh
make             # ./cano
make lint        # -Werror; CI runs CC=gcc and CC=clang
make test        # test_model, then tests/e2e.py against ./cano and ./cano-asan (~30 s, tests run at once; JOBS=1: one by one)
make static      # musl, static; what the Release workflow attaches
python3 tests/e2e.py ./cano typing     # single test; SEED=N repeats a fuzz run
```

## Architecture

- Header comment of `cano.c`: gap buffer, shared line index, screen rows, clipboard, highlighter.
- `langs[]` is the highlighter table: names, comment and string marks, flags, keywords. The state
  scan and the colour scan must agree on every line; `tests/model.c` checks that and the text
  buffer against a naive model.
- Keys arrive in two encodings: the classic one and CSI u (`kitty_key()`), where releases and Shift
  alone are reported too. `kitty_keys` in `tests/e2e.py` repeats the key tests with the second one.
- `^P` or a double Shift (`go_to()`): `go_work()` reads and searches the files in 12 ms slices from `key()`, everything
  is freed afterwards. `draw_hits()` draws the view from top to bottom: the search, the hits, the place of the
  selected one; a frame only from 30x6 on. `draw_preview()` borrows the highlighter (`set_lang()`) for the file of the
  selected hit and gives it back. `line_syms()` guesses definitions per line; check changes against real code
  in several languages.
- Wrapping (`wrap`, ^W): a place on the screen is a line and a row of it (`top`, `topk`). `rowend()`
  decides where a row ends; `row_at()`, `move_rows()` and `offat()` build on it and also work without wrapping.
- ^O, F12 or Ctrl+click (`definition()`): `scope_def()` goes up through the blocks around the place, `file_def()`
  takes the best one in the file, `go_to()` with `exact` searches the other files. `defines()` judges a line,
  `type_of()` guesses for `x.name`. `back` holds where jumps inside the file came from, Esc goes there.
  ^U, or ^O on the definition (`usages()`): `go_to(USES)`, this file is `srcs[0]` then. There `same_name()` resolves
  every place, in the other files `use_hits()` goes by the look.
  Completion (`complete()`, ^Space or a `.`) builds on that: `gather()` collects the names when no key is waiting,
  `members()` lists a type, `find_names()` goes on with the other files, `filter()` runs per key. `draw()` puts `pop` over the text.
  Check changes against real code; clang's `-ast-dump=json` tells the truth for C.
- The menu: `menus[]`, `choose()` runs it and returns the key of the entry. `bar` is 1 while its row is on the
  screen (from 10x40 on, not in `go_to()`); rows of the text begin below it, `flush_row()` counts from the top.
  `put_keys()` writes the keys at its right end, or into the status line if they do not fit there (`keysup`).
- Colours: set `ground` (a grey behind the text, 0: none), then `style()` or `set_attr()`; `ink()` for the accents,
  `grey()` for all greys, so that bright themes work. `shade()` and `hue()` give the run from pink to cyan, `pill()`
  text on a coloured ground. Frames: `box_edge()`, `box_begin()`, `box_end()`.
- The map: `draw_map()` keeps the cells of 4 lines each in `cells` and sends its rows apart from
  the text (`mapd`). `mapw` is 0 while it is not on the screen.
- A colour byte of the highlighter is a colour plus `LINK`, `BOLD`, `ITALIC`; `draw()` adds `PAIR` for the
  brackets that `find_pair()` found. Links and
  `^P` start a second cano on top (`nested()`), so a process still holds one file.
- `tests/e2e.py` runs the binary in a pty behind a minimal terminal. It rejects escape sequences
  that terminal does not know, so new ones have to be added there. The row of the menu is only in `all`; `scr`, `y` and
  mouse rows in `keys()` begin with the text.

## Rules

- Keep it small: no replace, files side by side or configuration.
- No new dependency, no second source file.
- Everything is in English, UI included. 4 spaces, `//` comments.
- A selection must be dropped (`sel = 0`) by every edit that moves text; a stale empty one led to
  deleting past the end.

## Workflow

- Every change starts with a GitHub issue. Branch `<issue>-<slug>` from `main`,
  open a PR with `Closes #<issue>`. Never push to `main` directly.
- PRs auto-merge (squash) once CI and the "Linked ticket" check pass; drafts are not merged.
- Versions exist only as git tags `vX.Y.Z`. Every merge to `main` tags the next patch and
  releases it; never edit version numbers in files. Minor/major releases: Actions -> Release.
  All releases carry the static binaries.
- Details: CONTRIBUTING.md.
