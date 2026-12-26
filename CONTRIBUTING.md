# Contributing

## Workflow

1. Every change starts with an issue: a bug report or a feature request.
2. Work on a branch named after the issue. `gh issue develop <issue> --checkout`
   creates `<issue>-<title>`.
3. Open a pull request against `main`. The _Tickets_ check links the issue
   (`Closes #<issue>`); a pull request without a ticket fails.
4. CI runs on every pull request. When all checks are green, _Auto-merge_
   squash-merges it. Open the pull request as a draft while it is not ready.
5. The merge closes the issue. `main` always holds the latest valid state
   (trunk-based development).

## Versions and releases

- Versions follow [Semantic Versioning](https://semver.org) and exist only as
  git tags (`vMAJOR.MINOR.PATCH`).
- CI tags every merge to `main` with the next patch version.
- A release bundles the changes since the previous one: run
  _Actions → Release → Run workflow_ and pick `minor` or `major`. It tags
  `main` and publishes a GitHub release listing the merged pull requests and
  closed tickets. The static binaries are built from the new tag and attached
  to the release.

## Development

Requires a C compiler, `make` and Python 3 (tests only); `musl-tools` (Debian/Ubuntu) for the
static build.

```sh
make             # build
make lint        # warnings as errors; CC=clang also works
make test        # model test and pty tests, both also under ASan/UBSan (about 3 minutes)
make static      # static binary with musl, as attached to the releases
python3 tests/e2e.py ./cano typing      # a single pty test
```

- cano stays small: one file, libc only, no configuration.
- [rano](https://github.com/michaelkrisper/rano) carries a copy of `tests/e2e.py` and behaves the
  same; a change in behaviour belongs in both.

