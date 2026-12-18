# Imported formalization

The 13 Lean modules in this directory come from Anson Ye (叶权威),
[*Five CNOT layers are necessary and sufficient for the quantum Golay logical zero*, v1.0.0](https://github.com/ansonye42/golay-depth-five/tree/f4828a33fb342f7388dc00fabd3dbfb62d2e60ae/Golay-Opt5/Proof).
They are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The original [license notice](LICENSE.md) is preserved.

Only the files needed for the semantics, general lemmas and lower bound are included.
The single change in these files is in `Lemmas/Eigen.lean`, line 87. The proof
uses `if_neg bad` in place of `ite_eq_right bad` for Lean 4.33.0.
No imported definition or theorem statement has been changed.
The upstream 45-CNOT witness, serialization, controls and solution are omitted.
