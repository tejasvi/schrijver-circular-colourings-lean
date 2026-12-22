# Response to Audit 1 (Lean check of Section 5 of "Circular chromatic numbers of some small iterated Mycielskians and Schrijver graphs", version 2)

The audit found SOUND WITH FIXES, with no MUST findings. All findings are addressed below. No statement or proof
changed. The only changes are one renaming and some wording.

The fixed tree was rebuilt from scratch in dependency order: 12 modules, all with exit code 0, no warnings and no
errors. The seven `#print axioms` lines all report `[propext, Classical.choice, Quot.sound]`. The checksums are at
the end.

## SHOULD findings

**1. "Theorem 5.4" overstated the coverage.** Fixed. The statement is now `stmt_thm54_upper` and its proof
`thm54_upper`. Both docstrings say "Theorem 5.4, upper bounds", matching `stmt_thm53_upper`.

**2. The header of `SGCirc/Spec.lean`.** Fixed:
- It now cites the exact title and version.
- It lists what is not formalized:
  - the equality `χ_c(SG(9,3)) = 9/2`, together with the refutation of `(22,5)`-colourings certified by a DRAT proof;
  - the clauses for `k ≤ 2` in Theorems 5.3 and 5.4;
  - the "only if" direction of Lemma 5.2;
  - Conjecture 5.6.
- It now says that the proofs are in `SGCirc.Delta`, `SGCirc.PQ` and `SGCirc.Main`.

**3. The vendored `SGCrit` files point outside the package.** The vendored bytes are unchanged. The header of
`SGCirc/Spec.lean` now says that the two files are reproduced unchanged from the Lean formalization of "Edges at
regular vertices of Schrijver graphs are critical". It also says that this package uses only `SG`, `SGVert`,
`CycIndep`, `cycSucc`, `premise_LS` and two `cycSucc` lemmas. Finally, it says that `stmt_colouring`,
`stmt_critical` and `SGCrit.Main` belong to that formalization. The release README will say the same.

## NOTE findings

**4. When `circChromaticNumber` is the usual `χ_c`.** Added to its docstring, with the degenerate values: `sInf ∅ = 0`
when no colouring exists, and `2` for edgeless graphs.

**5. Thresholds exist.** The docstring of `IsThreshold` now says that thresholds exist by the theorem of Hajiabolhassan
and Zhu, which is not formalized.

**6. The `validMask` docstring.** It now says that only the direction used for soundness (`validMask_maskOf`) is
proved.

**7. Where `rank135` comes from.** The header of `SGCirc/Data.lean` (from the generating script) now says that
`rank135` is not in the ancillary files: it is a topological order of `D_c`, computed from `table135`.

**8. Coverage wording.** The README will state the following:
- the direction "`χ_c(SG(2k+3,k)) = 5 ⇒ k ≤ 2`" follows from `thm53_upper`;
- the bounds `n(3) ≥ 10` and `n(4) ≥ 14` are instances of `cor55`;
- only the clauses for `k ≤ 2` are not formalized.

**9. Universe of `stmt_pq_if`.** Left as is: `V : Type` covers every graph used, and the restriction is harmless. The
README will note it.

**10. Release packaging.** The README, LICENSE, CITATION.cff, VERIFICATION.md and SHA256SUMS will be shipped in the
layout of the companion record.

## Final checksums (sha256)

```
8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a  SGCrit/Spec.lean
c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645  SGCrit/Basic.lean
37e04965125698cb9fd0f3e2444aa68f7c0ed8d4d5a9dd3733ddc80fbdc79c7d  SGCirc/Spec.lean
115541edbf3b3b62058d3c0fd61fa6993a6df03ce2b2b768d54e7484478ca8c7  SGCirc/Data.lean
b83c93c65a14041cf70dc40c41c58d5765247bf0915a7519a4c2ed454169e4f5  SGCirc/Circ.lean
ce4864c2578c1708125abe4dbfe8e9575ef12fd90f259e8aad77fac18494e024  SGCirc/Delta.lean
7773107de8a7fd9df4d93431b0501bc87e811dec589ae3542508a8f469bb54d6  SGCirc/PQ.lean
9d4d43495b77049f0fbf6fc1a485b1c57e19bae4f6cb7254e6c58172c6ccbba3  SGCirc/Check.lean
500507ba39de48f53d1b5f6fefd1f2a1eab27d6dfac7fe918067baf661ba33fc  SGCirc/Colourings.lean
a1ec73cb7ac2c71d36efa5e5b6e544b07ee05391c92c295c8ba9dc5d15a7bed6  SGCirc/Main.lean
1133dd4916a61601253491ce19b1b6ed17a95a8b2502ad5ba0577dd3258bdfd3  SGCirc.lean
7cc353bce01b86141fb562fd79c434bc373a3ce93b463cca4cc022f5503ccc8c  AxiomsCheck/SGCircAxioms.lean
c95699b2a8c86fc50f4e25aa4e7063ffad473be0726aa8799de390963232d98b  lakefile.toml
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
```
