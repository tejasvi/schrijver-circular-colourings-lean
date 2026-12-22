# Verification summary

| Check | Result |
|---|---|
| Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide` as a tactic) in the 12 Lean files | 0 |
| Final build `build_final`: modules with exit code 0 | 12/12 |
| Compiler output (errors or warnings) of the 11 library modules | none |
| `#print axioms` lines of `AxiomsCheck/SGCircAxioms.lean` within `[propext, Classical.choice, Quot.sound]` | 7/7 |
| Lean files whose SHA-256 equals the hash recorded by the build | 12/12 |
| `SGCrit/Spec.lean`, `SGCrit/Basic.lean` byte-identical to the Lean record of the note "Edges at regular vertices of Schrijver graphs are critical" | 2/2 |

## Lean sources (1310 lines)

| File | Lines | SHA-256 |
|---|---:|---|
| `lean/SGCrit/Spec.lean` | 72 | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` |
| `lean/SGCrit/Basic.lean` | 143 | `c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645` |
| `lean/SGCirc/Spec.lean` | 115 | `37e04965125698cb9fd0f3e2444aa68f7c0ed8d4d5a9dd3733ddc80fbdc79c7d` |
| `lean/SGCirc/Data.lean` | 90 | `115541edbf3b3b62058d3c0fd61fa6993a6df03ce2b2b768d54e7484478ca8c7` |
| `lean/SGCirc/Circ.lean` | 160 | `b83c93c65a14041cf70dc40c41c58d5765247bf0915a7519a4c2ed454169e4f5` |
| `lean/SGCirc/Delta.lean` | 148 | `ce4864c2578c1708125abe4dbfe8e9575ef12fd90f259e8aad77fac18494e024` |
| `lean/SGCirc/PQ.lean` | 171 | `7773107de8a7fd9df4d93431b0501bc87e811dec589ae3542508a8f469bb54d6` |
| `lean/SGCirc/Check.lean` | 232 | `9d4d43495b77049f0fbf6fc1a485b1c57e19bae4f6cb7254e6c58172c6ccbba3` |
| `lean/SGCirc/Colourings.lean` | 43 | `500507ba39de48f53d1b5f6fefd1f2a1eab27d6dfac7fe918067baf661ba33fc` |
| `lean/SGCirc/Main.lean` | 118 | `a1ec73cb7ac2c71d36efa5e5b6e544b07ee05391c92c295c8ba9dc5d15a7bed6` |
| `lean/SGCirc.lean` | 7 | `1133dd4916a61601253491ce19b1b6ed17a95a8b2502ad5ba0577dd3258bdfd3` |
| `lean/AxiomsCheck/SGCircAxioms.lean` | 11 | `7cc353bce01b86141fb562fd79c434bc373a3ce93b463cca4cc022f5503ccc8c` |

## Build configuration

| File | SHA-256 |
|---|---|
| `lean/lakefile.toml` | `c95699b2a8c86fc50f4e25aa4e7063ffad473be0726aa8799de390963232d98b` |
| `lean/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
