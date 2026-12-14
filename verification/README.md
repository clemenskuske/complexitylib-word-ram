# Backport fidelity check

`BackportFidelity.lean` checks the backport in `concepts/Lax321932/WordRAM.lean` against
upstream cslib-frontier at commit `e01b8d07951c9cf4a0f2d28d41488ca00c77fe44` (Lean
`v4.37.0-rc2`). It is not part of the Lax build. It proves that the translation of programs
is a bijection onto upstream standard-basis programs, and that the translation preserves:

- every single step, faults included;
- runs together with their exact lengths;
- halting and list output (`ExecutesList`);
- the initial state and the input-fit condition.

All results use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

To run it, build `CslibFrontier.Computability.WordRAM.ListOutput` in an upstream checkout,
then run the following commands from that checkout:

```sh
B=/path/to/complexitylib-word-ram
D=$(mktemp -d); mkdir -p "$D/Lax321932"
export LEAN_PATH="$D:$(lake env printenv LEAN_PATH)"
lean --root="$B/concepts" -o "$D/Lax321932/WordRAM.olean" "$B/concepts/Lax321932/WordRAM.lean"
lean --root="$B/verification" "$B/verification/BackportFidelity.lean"
```
