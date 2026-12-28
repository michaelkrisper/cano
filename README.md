# cano

[![CI](https://github.com/michaelkrisper/cano/actions/workflows/ci.yml/badge.svg)](https://github.com/michaelkrisper/cano/actions/workflows/ci.yml)
[![Version](https://img.shields.io/github/v/tag/michaelkrisper/cano?sort=semver&label=version)](https://github.com/michaelkrisper/cano/releases)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

A small, fast console editor with the keys everybody knows: ^S, ^Q, ^C, ^X, ^V, ^Z, ^F,
Shift+arrows and the mouse. With syntax highlighting, completion, go to definition and a map of
the file. One C file, nothing but libc.

![cano editing a C file](docs/screenshot.png)

Shift twice goes to every file, definition and line of text in the project:

![the list of hits for "draw"](docs/goto.png)

## Install

Static binaries for Linux (x86_64 and aarch64) are attached to every
[release](https://github.com/michaelkrisper/cano/releases/latest):

```sh
curl -fL --create-dirs -o ~/.local/bin/cano \
  https://github.com/michaelkrisper/cano/releases/latest/download/cano-$(uname -m)-linux
chmod +x ~/.local/bin/cano
```

Or from source: `make && make install` (to `~/.local/bin`, change it with `PREFIX=`).

## Use

```sh
cano file
cano +120 file      # or file:120
```

| Key | |
| --- | --- |
| ^S | save |
| ^Q, Esc | quit; Esc drops a selection first |
| ^C ^X ^V | clipboard of the desktop; without a selection the whole line |
| ^Z ^Y | undo, redo |
| ^F | search, again for the next hit, arrow up for the previous one; a capital letter makes it case-sensitive |
| ^A | select all |
| Tab, Shift+Tab | indent, unindent (selected lines) |
| Shift+arrows, mouse | select |
| Shift Shift, ^P | go to everything: files, definitions and text below the folder cano was started in |
| ^O, F12, Ctrl+click | go to the definition of the name, in Markdown follow the link |
| ^Space | complete the name in front of the cursor; behind `.` `->` `::` the list opens by itself |
| ^W | wrap long lines on the screen, or not |

- Highlights C/C++, Rust, Python, JavaScript/TypeScript, Java, Kotlin, C#, Swift, Go, shell,
  Lua, SQL, HTML/XML, CSS, JSON, YAML, TOML/INI, Markdown, Makefiles, diffs and commit messages.
- Pressing Shift twice needs a terminal with the kitty keyboard protocol (foot, kitty, Ghostty,
  Alacritty, WezTerm...), others do not report Shift. ^P works everywhere; the status line shows
  the right one.
- The search filters while you type: `drwln` finds `draw_line`, `screen width` finds lines with "width" in
  `screen.c`. The lower half shows the place of the selected hit. Enter or a second click opens it
  on top, Esc there leads back. Files that `.gitignore` excludes
  are left out (needs git). Definitions are recognized by the look of the line, not by a parser.
- Go to definition looks around the place first (variables, parameters), then in the file, then in the
  other files of the same language below the folder cano was started in. Of `x.name` it takes the one that
  belongs to the type of `x`, if that is easy to see. If several are equally good there is a list. Esc leads
  back. It goes by the look of the lines and the indentation, not by a parser, so it can be wrong.
- Completion is there in code only. Behind `x.` it lists the members of the type of `x`, otherwise the names of
  the file, the keywords and what the other files of the language define. Typing filters: `hwd` finds `how_wide`.
  Tab or Enter takes the selected name, Esc closes the list. Libraries outside of the folder are not known.
- Markdown shows bold, italic and underlined links. A link to a heading jumps there, one to
  another text file opens it on top (^Q leads back), everything else goes to `xdg-open`.
- Lines that are too long are wrapped between words and go on with the same indentation. That is only
  on the screen, the file stays as it is. Arrow up and down move by one row, Home and End go to the ends of the whole line.
- The map at the right edge shows the shape of the file in its colours, four lines per row. The marked
  part is what the screen shows; click or drag to go somewhere else, the cursor stays where it is. It
  needs a font with Braille. Only windows narrower than 30 columns and the Linux console go without it.
- Wrapping is on whenever cano starts.
- Clipboard: OSC 52 in both directions, so the terminal must support it (tested with foot).
  It should also work under sudo and over ssh, which is not tested yet. If the terminal does
  not answer, ^V pastes what was copied in cano.
- Saving goes through a temporary file and a rename; hard links, ACLs and foreign owners
  are written in place. A file changed by someone else meanwhile is not overwritten
  without asking.
- If the terminal disappears, unsaved text ends up in `<file>.cano-save`.
- Left out on purpose: replace, several files side by side, configuration.

## Speed

Measured on an i5-4258U, 50x160 terminal, static binary (177 KB), against nano 9.4 with syntax
files; medians:

| | cano | nano |
| --- | --- | --- |
| start to first screen, 64 KB C file | 0.5 ms | 11 ms |
| memory of its own (PSS) | 0.3 MB | 5.0 MB |
| CPU per typed character | 0.12 ms | 0.53 ms |
| CPU to scroll by one line | 0.16 ms | 0.75 ms |
| CPU to open 100 MB | 51 ms | 700 ms |

## Relatives

[rano](https://github.com/michaelkrisper/rano) is the same editor in Rust (no longer developed),
[bano](https://github.com/michaelkrisper/bano) a minimal one in a single line of bash.

## Contributing

Every change starts with an issue; CI tests each pull request, merges it and tags a new
version. See [CONTRIBUTING.md](CONTRIBUTING.md).

## License

[MIT](LICENSE)
