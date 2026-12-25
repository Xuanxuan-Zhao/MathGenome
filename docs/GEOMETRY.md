# Three geometry volumes

The three books contain 784 entries associated with 3,949 declaration bindings. Of these, 1,270 bindings include a comparison with an expected definition value. The original 182 numbered results keep their identifiers. The additional 602 entries include definitions, constructions and intermediate arguments.

| Volume | Original entries | Formal targets | Declaration bindings |
| --- | ---: | ---: | ---: |
| GEO-02 | 70 | 249 | 1,357 |
| GEO-03 | 56 | 154 | 797 |
| GEO-13 | 56 | 381 | 1,795 |

Use `import MathGenome.ComputationalClassicalAndRealGeometry`. Each volume directory includes a reviewed source map with PDF pages, proof locations, Lean source locations and specification names. All three books share an implementation of the real algebraic algorithms. In particular, the existence and realization results use a common verified backend. The mathematical description of an exact procedure does not by itself assert an executable compiler implementation.

## Verification scope

The full import build covered 30,629 library modules. Incremental kernel verification reused verified, unchanged evidence. The combined check preserved the axiom sets of 85,929 previously registered declarations. A separate comparison across both volumes of *No Invariant Line Fields* and the three geometry volumes checked 7,944 type bindings and 2,690 definition values, with 7,946 axiom closures. Eleven interoperability lemmas were compiled again. The permitted axioms were Classical.choice, Quot.sound and propext.

The original joint project's five final automated review reports were unavailable. The project owner authorized a waiver of that step. No successful votes are attributed to those reviewers. The later editorial review addresses the mathematical statements, proofs, prerequisite boundaries and formal correspondence independently of that waiver. A Lean check establishes the formal declarations. Interpreting them against the mathematical text remains a separate review.

Each volume gives its mathematical sources and identifies the prerequisite results used in the arguments.
