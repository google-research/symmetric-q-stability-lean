# How to Contribute

We would love to accept your patches and contributions to this project.

## Before you begin

### Sign our Contributor License Agreement

Contributions to this project must be accompanied by a
[Contributor License Agreement](https://cla.developers.google.com/about) (CLA).
You (or your employer) retain the copyright to your contribution; this simply
gives us permission to use and redistribute your contributions as part of the
project.

If you or your current employer have already signed the Google CLA (even if it
was for a different project), you probably don't need to do it again.

Visit <https://cla.developers.google.com/> to see your current agreements or to
sign a new one.

All submissions to Google Open Source projects need to follow Google's
Contributor License Agreement (CLA), which covers any original work of
authorship included in the submission. This doesn't prohibit the use of coding
assistance tools, including tool-, AI-, or machine-generated code, as long as
these submissions abide by the CLA's requirements.

### Review our Community Guidelines

This project follows
[Google's Open Source Community Guidelines](https://opensource.google/conduct/).

## Contribution process

### Code Reviews

All submissions, including submissions by project members, require review. We
use [GitHub pull requests](https://docs.github.com/articles/about-pull-requests)
for this purpose.

### Notes for this repository

- The Lean sources of a release are tied to its verification record (the gate runs in `final/receipts/` and the
  digests in `LOCKS/`). A change to a `.lean` file, even to a comment, changes the compiled files, so it needs a new
  build and new gate runs before it can be part of a release.
- Corrections of out-of-date or imprecise comments are collected in `SOURCE_COMMENT_NOTES.md`.
- Reports of problems with the verification kit (`BUILD/`, `HOW_TO_VERIFY.md`) are welcome as GitHub issues; please
  include the command, the platform and the relevant log lines.
