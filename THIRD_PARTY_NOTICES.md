# Third-party sources and licenses

MathGenome uses the Lean toolchain and fixed Mathlib packages as separately
versioned dependencies. Their source histories, copyright notices and licenses
remain with those projects. Mathlib's fixed source commit is
`56a005855ea17e0b0958f73ec801ae140b0a1679` and uses the Apache License 2.0.
The Lean toolchain carries its own Apache 2.0 license and third-party notices.

The exact dependency repositories and revisions are recorded in
[`lake-manifest.json`](lake-manifest.json). Lake obtains dependency source
from the listed repositories, where their license files are available.

The D05 and D07 manuscripts are the separately audited unified notes
identified in the provenance records. Textbook titles and source locations
in the notes are bibliographic citations. The cited textbooks and their
contents remain subject to their respective rights. The lecture-note license
covers the original portions of the manuscripts. Any separately credited
material retains its own license and attribution.
Each adapted source file retains its upstream copyright and license information.

## Fundamental groupoid van Kampen theorem

[`VanKampen.lean`](MathGenome/Internal/TopologyRiemannianGeometry/P202/Topology/VanKampen.lean)
includes a local adaptation of Thomas Zhu's fundamental groupoid van Kampen
development proposed in [Mathlib PR #41603](https://github.com/leanprover-community/mathlib4/pull/41603).
The original source is available at
[Paul-Lez/mathlib4, commit `97d303eb50436be7c4bac4388bdb49459ae9140b`](https://github.com/Paul-Lez/mathlib4/tree/97d303eb50436be7c4bac4388bdb49459ae9140b/Mathlib/AlgebraicTopology/FundamentalGroupoid/VanKampen).
The compatibility port consulted was
[`vendor/VanKampen` in deancureton/sphere-six-complex](https://github.com/deancureton/sphere-six-complex/tree/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/vendor/VanKampen),
which documents its changes and includes its own copy of the Apache 2.0 license.

The adapted source is distributed under the [Apache License 2.0](LICENSE).
MathGenome combined the helper modules in one file, relocated private helpers,
retained compatibility repairs, and added the wrappers for the P2-02 specification.

## Vizing's edge-coloring theorem

[`Vizing.lean`](MathGenome/Internal/FiniteCombinatorics/FiniteCombinatorics/Graph/EdgeColoring/Vizing.lean) retains the copyright notice of Juan Pablo Traverso Gianini for the partial-coloring, endpoint, Kempe, fan, and extension arguments adapted from the [`jtraverso/vizing` at `33b2de836095cf92bc1dec33b6f8787e4036bbc6`](https://github.com/jtraverso/vizing/tree/33b2de836095cf92bc1dec33b6f8787e4036bbc6/LeanPool/Vizing) (`LeanPool/Vizing/{Basic,Endpoints,Kempe,Fan,Step,Main}.lean`, retrieved 2026-11-16). The [original Lean Pool contribution](https://github.com/LeanPool/lean-pool/tree/26ce45d3871e5560a8baffa4d49a8942b1d20a24/LeanPool/Vizing) was submitted as [PR #578](https://github.com/LeanPool/lean-pool/pull/578). The accepted project adapts the proof to its edge-set and degree conventions. The library relocates its module imports. The adapted source is distributed under the [Apache License 2.0](LICENSES/Apache-2.0.txt).

## Functional analysis

### Double commutant theorem

[`DoubleCommutant.lean`](MathGenome/Internal/FunctionalAnalysis/ExpandedFA/OperatorTopology/DoubleCommutant.lean) adapts
the finite diagonal amplification and simultaneous-orbit projection proof
from [OpenAI's `Bicommutant.lean`](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Analysis/FactorGeneration/Bicommutant.lean).
The source snapshot verified here is commit `4eaee87548250b2682affda7d05d947c05554bae`.
The MathGenome file records that the source was retrieved on 2026-11-06.
MathGenome generalizes the finite-amplification argument from complex
Hilbert spaces to `RCLike` scalars and connects it to its real and
complex double-commutant statements.
The upstream code is licensed under [Apache License 2.0](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/LICENSE).

### Poisson summation

[`PoissonSummation.lean`](MathGenome/Internal/FunctionalAnalysis/ExpandedFA/PartIV/PoissonSummation.lean) adapts
torus periodization and Fourier helpers from math-inc/Sphere-Packing-Lean
at commit `1e98fb493088948ca7bbf47d7faed49cc5b39fc4`.
The upstream files are
- [UnitAddTorus.lean](https://github.com/math-inc/Sphere-Packing-Lean/blob/1e98fb493088948ca7bbf47d7faed49cc5b39fc4/SpherePacking/CohnElkies/PoissonSummationLattices/UnitAddTorus.lean)
- [Lattice PoissonSummation.lean](https://github.com/math-inc/Sphere-Packing-Lean/blob/1e98fb493088948ca7bbf47d7faed49cc5b39fc4/SpherePacking/CohnElkies/PoissonSummationLattices/PoissonSummation.lean)
- [Schwartz Basic.lean](https://github.com/math-inc/Sphere-Packing-Lean/blob/1e98fb493088948ca7bbf47d7faed49cc5b39fc4/SpherePacking/CohnElkies/PoissonSummationSchwartz/Basic.lean)
- [Schwartz PoissonSummation.lean](https://github.com/math-inc/Sphere-Packing-Lean/blob/1e98fb493088948ca7bbf47d7faed49cc5b39fc4/SpherePacking/CohnElkies/PoissonSummationSchwartz/PoissonSummation.lean)
- [FourierLinearEquiv.lean](https://github.com/math-inc/Sphere-Packing-Lean/blob/1e98fb493088948ca7bbf47d7faed49cc5b39fc4/SpherePacking/ForMathlib/FourierLinearEquiv.lean)

MathGenome adapts the proof to its Euclidean and Fourier definitions and
adds matrix and absolute-convergence bridges for its statements.
The upstream code is licensed under [Apache License 2.0](https://github.com/math-inc/Sphere-Packing-Lean/blob/1e98fb493088948ca7bbf47d7faed49cc5b39fc4/LICENSE).

A copy of the license is included in [`LICENSES/Apache-2.0.txt`](LICENSES/Apache-2.0.txt).

## Mathlib proof adaptations

The proof portions listed below retain or adapt Lean code from Mathlib. The
credits describe the matching upstream source and the local changes. Where a
proof appears in several MathGenome files, the list records every affected
file without implying that each was ported independently.

The upstream files use the [Apache License 2.0](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE).
All entries refer to Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`,
except the Schwartz approximation, which is credited to a later Mathlib commit.

### D10 · DyadicChains

[Topology/Metrizable/Uniformity.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Metrizable/Uniformity.lean#L200) · Yury Kudryashov. Copyright (c) 2022 Yury Kudryashov. All rights reserved.

- [`DyadicChains.lean`](MathGenome/Internal/PointSetTopology/D10Topology/Ch12/DyadicChains.lean#L14). The Nat.find dyadic distance and the estimates constructing its pseudometric, adapted to the given relation sequence.

### D11 · FiniteDirectedLscIntegral

[MeasureTheory/Integral/Lebesgue/Add.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Lebesgue/Add.lean#L34) · Mario Carneiro, Johannes Hölzl. Copyright (c) 2018 Mario Carneiro. All rights reserved.

- [`FiniteDirectedLscIntegral.lean`](MathGenome/Internal/RealAnalysis/D11/Ch18/FiniteDirectedLscIntegral.lean#L48). The simple-function minorant and scaling steps in the integral argument, adapted to finite Radon measure and directed lower semicontinuous families.

### D13 / D16 / P2-01 · Picard–Lindelöf iteration

[Analysis/ODE/PicardLindelof.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/ODE/PicardLindelof.lean#L329) · Yury Kudryashov, Winston Yin. Copyright (c) 2021 Yury Kudryashov. All rights reserved.

- [`LinearVolterra.lean`](MathGenome/Internal/ODEDynamics/D13Unified/Ch06/LinearVolterra.lean#L344). The factorial estimate for the iterated approximation, adapted to the linear Volterra construction.
- [`ParabolicGalerkinExistence.lean`](MathGenome/Internal/FunctionalAnalysis/ExpandedFA/Evolution/ParabolicGalerkinExistence.lean#L434). The factorial estimate for the iterated approximation in the parabolic Galerkin construction.
- [`HyperbolicWeakEnergyExistence.lean`](MathGenome/Internal/FunctionalAnalysis/ExpandedFA/Evolution/HyperbolicWeakEnergyExistence.lean#L1279). The induction and factorial estimate for the iterated approximation in the hyperbolic energy construction.
- [`SymmetricApproximation.lean`](MathGenome/Internal/LinearPDE/P201/Hyperbolic/SymmetricApproximation.lean#L599). The factorial estimate for the iterated approximation in the symmetric hyperbolic construction.

### D16 · SpectralRadius

[Analysis/Normed/Algebra/GelfandFormula.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean#L101) · Jireh Loreaux. Copyright (c) 2021 Jireh Loreaux. All rights reserved.

- [`SpectralRadius.lean`](MathGenome/Internal/FunctionalAnalysis/ExpandedFA/BanachAlgebra/SpectralRadius.lean#L62). The Cauchy estimate and power-series radius argument in the Gelfand spectral-radius formula.

### D16 · GroupAlgebraCharacters

[MeasureTheory/Function/ContinuousMapDense.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean#L84) · Heather Macbeth. Copyright (c) 2021 Heather Macbeth. All rights reserved.

- [`GroupAlgebraCharacters.lean`](MathGenome/Internal/FunctionalAnalysis/ExpandedFA/BanachAlgebra/GroupAlgebraCharacters.lean#L149). The continuous compactly supported approximation and density arguments used for group algebra characters.

### D16 · Banach open mapping argument

[Analysis/Normed/Operator/Banach.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/Banach.lean#L92) · Sébastien Gouëzel. Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.

- [`NonmeagreImage.lean`](MathGenome/Internal/FunctionalAnalysis/ExpandedFA/Supplements/NonmeagreImage.lean#L50). The successive approximation and series construction in the nonmeagre-image argument.
- [`AbsoluteSynthesis.lean`](MathGenome/Internal/FunctionalAnalysis/ExpandedFA/PartV/AbsoluteSynthesis.lean#L126). The successive lifts and summation construction for absolute synthesis.

### D16 · PreHilbertBesselParseval

[Analysis/InnerProductSpace/Orthonormal.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Orthonormal.lean#L437) · Zhouhang Zhou, Sébastien Gouëzel, Frédéric Dupuis. Copyright (c) 2019 Zhouhang Zhou. All rights reserved.

- [`PreHilbertBesselParseval.lean`](MathGenome/Internal/FunctionalAnalysis/ExpandedFA/Hilbert/PreHilbertBesselParseval.lean#L12). The finite orthonormal expansion and squared-norm calculation for Bessel's inequality.

### D16 · IntervalL2Constants

[Analysis/Fourier/AddCircle.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Fourier/AddCircle.lean#L558) · Heather Macbeth, David Loeffler. Copyright (c) 2021 Heather Macbeth. All rights reserved.

- [`IntervalL2Constants.lean`](MathGenome/Internal/FunctionalAnalysis/ExpandedFA/PartIV/IntervalL2Constants.lean#L529). The Fourier-coefficient integration-by-parts argument, adapted to the local absolute continuity and a.e. derivative formulation.

### D16 · Haar

[MeasureTheory/Group/Measure.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Group/Measure.lean#L385) · Floris van Doorn. Copyright (c) 2020 Floris van Doorn. All rights reserved.

- [`Haar.lean`](MathGenome/Internal/FunctionalAnalysis/ExpandedFA/PartV/Haar.lean#L125). The proof of left invariance after inversion, adapted to separate measurability of translations.

### D16 · Definitions

[Analysis/Normed/Group/Quotient.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Group/Quotient.lean#L498) · Patrick Massot, Riccardo Brasca. Copyright (c) 2021 Patrick Massot. All rights reserved.

- [`Definitions.lean`](MathGenome/Internal/FunctionalAnalysis/ExpandedFA/Fredholm/Definitions.lean#L158). The approximate-representative proof of quotient norm submultiplicativity, adapted from an ideal quotient to the operator quotient.

### P1-02 · Schwartz approximation

[Analysis/Distribution/SchwartzSpace/CompactSupport.lean](https://github.com/leanprover-community/mathlib4/blob/b2115b96757894e56b53fd0f94bd63acd64d8025/Mathlib/Analysis/Distribution/SchwartzSpace/CompactSupport.lean#L39) · Terence Tao. Copyright (c) 2026 Terence Tao. All rights reserved.

The later source is from [Mathlib PR #43046](https://github.com/leanprover-community/mathlib4/pull/43046).

- [`SchwartzRestriction.lean`](MathGenome/Internal/FourierSobolev/P102/U4/SchwartzRestriction.lean#L30). The compactly supported approximation in Schwartz space, adapted to real and complex cutoffs.

### P1-02 · GraphFractionalTransport

[Probability/Kernel/WithDensity.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Kernel/WithDensity.lean#L196) · Rémy Degenne. Copyright (c) 2023 Rémy Degenne. All rights reserved.

- [`GraphFractionalTransport.lean`](MathGenome/Internal/FourierSobolev/P102/Trace/GraphFractionalTransport.lean#L143). The layer-sum argument for change of density, adapted to the graph gauge.

### P1-03 · Projective and injective resolutions

[CategoryTheory/Abelian/Projective/Resolution.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Abelian/Projective/Resolution.lean#L81) · Markus Himmel, Kim Morrison, Jakob von Raumer, Joël Riou. Copyright (c) 2022 Jujian Zhang. All rights reserved.

[CategoryTheory/Abelian/Injective/Resolution.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Abelian/Injective/Resolution.lean#L84) · Jujian Zhang, Kim Morrison. Copyright (c) 2022 Jujian Zhang. All rights reserved.

- [`Comparison.lean`](MathGenome/Internal/AlgebraCore/P103/Ch10/Comparison.lean#L98). The recursive comparison maps and null-homotopy constructions for projective and injective resolutions, adapted to the local hypotheses on the resolutions.

### P2-02 · OrientedSimplicialAlgebra

[AlgebraicTopology/AlternatingFaceMapComplex.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean#L75) · Joël Riou, Adam Topaz, Johan Commelin. Copyright (c) 2021 Joël Riou. All rights reserved.

- [`OrientedSimplicialAlgebra.lean`](MathGenome/Internal/TopologyRiemannianGeometry/P202Specs/Homology/OrientedSimplicialAlgebra.lean#L150). The face-index pairing and Finset.sum_bij argument for the squared differential in oriented simplicial chains.
- [`SimplicialRelativeParametrizations.lean`](MathGenome/Internal/TopologyRiemannianGeometry/P202Specs/Homology/SimplicialRelativeParametrizations.lean#L81). The face-index pairing and Finset.sum_bij argument for the squared differential in the relative parametrization construction.

### ALG-05 · PointwiseFlatSeparableCriterion

[RingTheory/Smooth/Fiber.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Smooth/Fiber.lean#L193) · Andrew Yang. Copyright (c) 2026 Andrew Yang. All rights reserved.

- [`PointwiseFlatSeparableCriterion.lean`](MathGenome/Internal/AdvancedCommutativeAlgebra/AdvCommAlg/Etale/PointwiseFlatSeparableCriterion.lean#L42). The localization and finite-presentation construction, adapted to prove the pointwise etale criterion.

### ALG-10 · Sheaf extension by zero

[Algebra/Category/ModuleCat/Sheaf/PullbackContinuous.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Category/ModuleCat/Sheaf/PullbackContinuous.lean#L79-L96) · Joël Riou. Copyright (c) 2024 Joël Riou. All rights reserved. [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE).

- [`SheafInjectivesAndRestriction.lean`](MathGenome/Internal/AdvancedHomologicalAlgebra/AdvancedHomologicalAlgebra/SheafInjectivesAndRestriction.lean#L502-L518). Adapts the composite Hom equivalence and its naturality proof to extension by zero.

### ALG-10 · Truncation in complex replacements

[Algebra/Homology/Factorizations/CM5a.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/Factorizations/CM5a.lean#L669-L693) · Joël Riou. Copyright (c) 2026 Joël Riou. All rights reserved. [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE).

- [`InjectiveComplexReplacement.lean`](MathGenome/Internal/AdvancedHomologicalAlgebra/AdvancedHomologicalAlgebra/InjectiveComplexReplacement.lean#L56-L91). Adapts the lower-bound truncation and adds degreewise monomorphisms at the bound.
- [`ProjectiveComplexReplacement.lean`](MathGenome/Internal/AdvancedHomologicalAlgebra/AdvancedHomologicalAlgebra/ProjectiveComplexReplacement.lean#L41-L75). Adapts the same truncation with a degreewise monomorphism before dualizing to projective replacement.

### ALG-09 · Quasi-coherent sheaves on a finite principal-open cover

[AlgebraicGeometry/Modules/Tilde.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/Modules/Tilde.lean#L660-L776) · Kevin Buzzard, Johan Commelin, Amelia Livingston, Sophie Morel, Jujian Zhang, Weihong Xu, Andrew Yang, Brian Nugent. Copyright (c) 2024 Weihong Xu. All rights reserved. [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE).

- [`EquivariantCoherentSubobjectExtension.lean`](MathGenome/Internal/LinearAlgebraicGroups/LinearAlgebraicGroups/Representation/EquivariantCoherentSubobjectExtension.lean#L448-L572). Adapts the common-denominator, gluing, and uniqueness proof to the inverse-image cover of a quasi-compact open immersion.

### ALG-09 · The square of the regular torus differential

[AlgebraicTopology/AlternatingFaceMapComplex.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean#L75-L113) · Joël Riou, Adam Topaz, Johan Commelin. Copyright (c) 2021 Joël Riou. All rights reserved. [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE).

- [`RegularTorusCohomology.lean`](MathGenome/Internal/LinearAlgebraicGroups/LinearAlgebraicGroups/Solvable/RegularTorusCohomology.lean#L259-L293). Retains the index pairing and Finset.sum_bij proof, with the regular-cochain degree convention and omission maps.

### ALG-09 · Root-datum equivalence from a map preserving roots

[LinearAlgebra/RootSystem/Hom.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/RootSystem/Hom.lean#L498-L518) · Scott Carnahan. Copyright (c) 2024 Scott Carnahan. All rights reserved. [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE).

- [`OctonionForms.lean`](MathGenome/Internal/LinearAlgebraicGroups/LinearAlgebraicGroups/Arithmetic/OctonionForms.lean#L2646-L2682). Retains the root-pairing equivalence construction and transpose fields. Specializes to the integral lattice and supplies the coroot comparison via the spanning finite root set.

### ALG-09 · Cancellation of iterated tensor base change

[RingTheory/TensorProduct/Maps.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/TensorProduct/Maps.lean#L469-L479) · Kim Morrison, Johan Commelin. Copyright (c) 2020 Kim Morrison. All rights reserved. [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE).

- [`QuaternionSpinIsotropy.lean`](MathGenome/Internal/LinearAlgebraicGroups/LinearAlgebraicGroups/Arithmetic/QuaternionSpinIsotropy.lean#L516-L528). Retains the construction of the algebra equivalence from the linear base-change cancellation map. Adjusts the scalar tower and allows a noncommutative algebra factor.

### ALG-09 · Faithful flatness of stalks in reducedness descent

[AlgebraicGeometry/Morphisms/Flat.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/Morphisms/Flat.lean#L155-L165) · Christian Merten, Andrew Yang. Copyright (c) 2024 Christian Merten. All rights reserved. [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE).

- [`ProjectiveFlags.lean`](MathGenome/Internal/LinearAlgebraicGroups/LinearAlgebraicGroups/Flag/ProjectiveFlags.lean#L70-L79). Retains the faithfully flat stalk-map construction from the epimorphism proof and applies its injectivity to descent of reducedness.

### ALG-09 · Rank-one valuation setup for a local field

[NumberTheory/LocalField/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LocalField/Basic.lean#L142-L150) · Andrew Yang. Copyright (c) 2025 Andrew Yang. All rights reserved. [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE).

- [`TrialitarianAlbertApplication.lean`](MathGenome/Internal/LinearAlgebraicGroups/LinearAlgebraicGroups/Arithmetic/TrialitarianAlbertApplication.lean#L207-L217). Retains the explicit rank-one valuation and uniform-space setup from the finite-residue-field instance. Uses it to obtain a proper normed topology and establish smallness.

### ALG-10-D · Mapping triangles with an explicit shift isomorphism

[CategoryTheory/Triangulated/Functor.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Triangulated/Functor.lean#L39-L53) · Joël Riou. Copyright (c) 2023 Joël Riou. All rights reserved. [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE).

- [`CotangentTransitivity.lean`](MathGenome/Internal/HomologicalAlgebraDeepening/Specs/DerivedFormalization/Affine/CotangentTransitivity.lean#L492-L510) adapts `mapTriangle` to take an explicit shift-by-one isomorphism and retains the componentwise action and commutativity proofs.

## Finite-regularity Sard estimates

[FiniteRegularitySard.lean](MathGenome/Internal/SmoothManifoldCalculus/Geo06/FiniteRegularitySard.lean)
contains adapted Lean code from [SardMoreira at commit 14bc8a1](https://github.com/urkud/SardMoreira/tree/14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5/SardMoreira),
by Yury G. Kudryashov. Copyright (c) 2025 Yury G. Kudryashov.
The compatibility port used is [Project-Navi/takens-formalization at commit d05c1c0](https://github.com/Project-Navi/takens-formalization/tree/d05c1c0b20d916385059c8fbb9fd643bbaff0abf/TakensFormal/ForMathlib/SardMoreira).
The source retains the upstream copyright and per-section source paths.
MathGenome consolidated the imported sections and applies the estimates to its
real coordinate models. The adapted portions are distributed under the
[Apache License 2.0](LICENSES/Apache-2.0.txt).

The closed-ball covering interface in the same file uses the statement and
calls the implementation of
[Mathlib's Besicovitch covering theorem at the pinned commit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Covering/Besicovitch.lean#L854-L861),
by Sébastien Gouëzel. Copyright (c) 2021 Sébastien Gouëzel.
The Mathlib file is distributed under the Apache License 2.0.

## GEO-01-01 · Open immersion for an affine localization

[FiniteProjectiveLineModel.lean](MathGenome/Internal/AlgebraicGeometry01/SchemeFoundations/FiniteProjectiveLineModel.lean#L260-L269) uses the proof pattern from Andrew Yang’s [`IsOpenImmersion.of_isLocalization`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/OpenImmersion.lean#L340-L351). The local proof transports the canonical principal localization via an explicit scheme isomorphism and applies it to projective-chart overlaps. Copyright (c) 2021 Andrew Yang. All rights reserved. The upstream file is distributed under the [Apache License 2.0](LICENSES/Apache-2.0.txt).

## GEO-01-02 · Algebraic geometry, Volume II

The following implementations adapt proofs or share proof patterns with [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Local files use the conventions of the second volume. The upstream sources carry the [Apache License 2.0](LICENSES/Apache-2.0.txt).

- Comparison of normalization with base change, specialized to affine preimages and localization of integral closure. [EtaNoetherianCyclic.lean](MathGenome/Internal/AlgebraicGeometry02/GeoVolumeTwo/EtaNoetherianCyclic.lean#L554-L655) follows [AlgebraicGeometry/Normalization.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/Normalization.lean#L599-L680) by Andrew Yang. Copyright (c) 2025 Andrew Yang. All rights reserved.
- Descent of a section from an affine inverse limit. [MotChowDescent.lean](MathGenome/Internal/AlgebraicGeometry02/GeoVolumeTwo/MotChowDescent.lean#L2091-L2102) follows [AlgebraicGeometry/AffineTransitionLimit.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/AffineTransitionLimit.lean#L316-L329) by Andrew Yang, Christian Merten. Copyright (c) 2025 Andrew Yang. All rights reserved.
- Affine descent in the moduli construction. [MODA02.lean](MathGenome/Internal/AlgebraicGeometry02/GeoVolumeTwo/MODA02.lean#L224-L228) follows [AlgebraicGeometry/AffineTransitionLimit.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/AffineTransitionLimit.lean#L316-L322) by Andrew Yang, Christian Merten. Copyright (c) 2025 Andrew Yang. All rights reserved.
- Selection of a common stage for a finite affine cover. [Limits.lean](MathGenome/Internal/AlgebraicGeometry02/GeoVolumeTwo/Limits.lean#L29-L33) follows [AlgebraicGeometry/AffineTransitionLimit.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/AffineTransitionLimit.lean#L1078-L1082) by Andrew Yang, Christian Merten. Copyright (c) 2025 Andrew Yang. All rights reserved.
- Construction of a limit using the affine spectrum diagram. [EtaStrict.lean](MathGenome/Internal/AlgebraicGeometry02/GeoVolumeTwo/EtaStrict.lean#L56-L60) follows [AlgebraicGeometry/Limits.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicGeometry/Limits.lean#L717-L721) by Andrew Yang. Copyright (c) 2022 Andrew Yang. All rights reserved.
- Cochain tensor signs for natural-number indices. [EtaCech.lean](MathGenome/Internal/AlgebraicGeometry02/Specs/GeoVolumeTwo/EtaCech.lean#L49-L56) follows [Algebra/Homology/ComplexShapeSigns.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/ComplexShapeSigns.lean#L168-L189) by Joël Riou. Copyright (c) 2023 Joël Riou. All rights reserved.
- Field structure from the Artinian power argument. [EtaSmoothNormal.lean](MathGenome/Internal/AlgebraicGeometry02/GeoVolumeTwo/EtaSmoothNormal.lean#L18-L23) follows [RingTheory/Artinian/Module.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Artinian/Module.lean#L528-L533) by Chris Hughes. Copyright (c) 2021 Chris Hughes. All rights reserved.
- Small object argument for the class of tests on cochain complexes. [SheafKInjective.lean](MathGenome/Internal/AlgebraicGeometry02/GeoVolumeTwo/SheafKInjective.lean#L212-L224) follows [CategoryTheory/Abelian/GrothendieckCategory/EnoughInjectives.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Abelian/GrothendieckCategory/EnoughInjectives.lean#L324-L336) by Joël Riou. Copyright (c) 2025 Joël Riou. All rights reserved.
- Cokernel comparison through homology. [EtaCech.lean](MathGenome/Internal/AlgebraicGeometry02/GeoVolumeTwo/EtaCech.lean#L911-L916) follows [CategoryTheory/Preadditive/Projective/Resolution.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Preadditive/Projective/Resolution.lean#L111-L116) by Kim Morrison, Joël Riou. Copyright (c) 2021 Kim Morrison. All rights reserved.
- Null-homotopy component formula. [EtaCupFoundation.lean](MathGenome/Internal/AlgebraicGeometry02/GeoVolumeTwo/EtaCupFoundation.lean#L748-L749) follows [Algebra/Homology/HomotopyCategory/HomComplex.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Homology/HomotopyCategory/HomComplex.lean#L558-L559) by Joël Riou. Copyright (c) 2023 Joël Riou. All rights reserved.
- Lifting nondegenerate simplices to a subcomplex. [MotFiltered.lean](MathGenome/Internal/AlgebraicGeometry02/GeoVolumeTwo/MotFiltered.lean#L657-L660) follows [AlgebraicTopology/SimplicialSet/Finite.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Finite.lean#L134-L137) by Joël Riou. Copyright (c) 2025 Joël Riou. All rights reserved.

## NT-LU · Local uniformity and logarithmic averages

- The proof of rapid decay for a real Gaussian on the complex plane in [QuadraticFormula.lean](MathGenome/Internal/LocalUniformity/LocalUniformity2026/QuadraticFormula.lean#L559-L597) uses the derivative estimates and proof pattern of MathGenome's earlier [Gaussian.lean](MathGenome/Internal/FourierSobolev/P102/U3/Gaussian.lean#L110-L148), specialized to this domain.
- The Euclidean lattice hypotheses in [InvProgression.lean](MathGenome/Internal/LocalUniformity/LocalUniformity2026/InvProgression.lean#L330-L334) use the same type class conventions as [Mathlib's Covolume.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/ZLattice/Covolume.lean#L196-L198) by Xavier Roblot, copyright 2024, Apache-2.0. The basis bound uses a separate induction.

## GEO-07-01 · Riemannian and Pseudo-Riemannian Geometry, Volume 1

- The [Jacobi and polar geometry developments](MathGenome/Internal/RiemannianGeometry01/Geo0701/C0211.lean) reuse [P2-02 geometry](MathGenome/Internal/TopologyRiemannianGeometry/P202Specs/Geometry/ConstantCurvaturePolar.lean), including definitions, proposition types and established theorems.
- Bundle operations and coordinate derivatives build on [GEO-06](MathGenome/Internal/SmoothManifoldCalculus/Specs/Geo06/SmoothBundleOperations.lean) and [P1-04](MathGenome/Internal/SmoothManifolds/Specs/SmoothManifolds/Tangent/Differential.lean). Corresponding interface types occur in [the curvature calculus](MathGenome/Internal/RiemannianGeometry01/Specs/Geo0701/C0201.lean) and the differential of an open isometry.
- Related local constructions include [weak derivative gluing](MathGenome/Internal/FourierSobolev/P102/U4/DifferenceQuotientConverse.lean#L365-L367), [a Sobolev gradient identity](MathGenome/Internal/LinearPDE/P201/Elliptic/WeakDirichlet.lean#L237-L240) and [the local second derivative test](MathGenome/Internal/VariationalMethods/VariationalNotes/Classical/LegendreHadamard.lean#L176-L179). MathGenome Lean code is distributed under Apache-2.0.

## GEO-05 · Metric and Coarse Geometry

- The [squared distance comparison](MathGenome/Internal/MetricAndCoarseGeometry/Specs/Geo05/KSquare.lean) and [projection inequality](MathGenome/Internal/MetricAndCoarseGeometry/Geo05/KProjection.lean) build on [CAT(0) comparison](MathGenome/Internal/LinearAlgebraicGroups/LinearAlgebraicGroups/Geometry/CAT0Comparison.lean) and [projection onto convex sets](MathGenome/Internal/LinearAlgebraicGroups/LinearAlgebraicGroups/Geometry/Projection.lean) from the linear algebraic groups volume.
- The [compact ball enlargement](MathGenome/Internal/MetricAndCoarseGeometry/Geo05/CompactBallGrowth.lean) uses a finite subcover argument that also occurs in [circular exhaustion](MathGenome/Internal/ComplexAnalysis/D12Complex/Ch14/CircularExhaustion.lean). MathGenome Lean code is distributed under Apache-2.0.

## NT-OC · Strong Aperiodicity, Local Uniformity and Dynamical Orthogonality of Multiplicative Functions

- This volume extends the Lean development in [NT-LU](MathGenome/LocalUniformity.lean). The [spectral lift](MathGenome/Internal/OrdinaryCorrelations/OrdinaryV89/SpectralLift.lean), [common spectrum](MathGenome/Internal/OrdinaryCorrelations/OrdinaryV89/CommonSpectrum.lean), [disjoint error estimate](MathGenome/Internal/OrdinaryCorrelations/OrdinaryV89/PerronDisjoint.lean) and [transfer argument](MathGenome/Internal/OrdinaryCorrelations/OrdinaryV89/Transfer.lean) adapt parts of the earlier [lift](MathGenome/Internal/LocalUniformity/LocalUniformity2026/Lift.lean), [spectral comparison](MathGenome/Internal/LocalUniformity/LocalUniformity2026/CommonSpectrum.lean), [disjoint intervals](MathGenome/Internal/LocalUniformity/LocalUniformity2026/DisjointError.lean) and [transfer criterion](MathGenome/Internal/LocalUniformity/LocalUniformity2026/TransferCriterion.lean). MathGenome Lean code is distributed under Apache-2.0.
- The [geometric summability argument](MathGenome/Internal/OrdinaryCorrelations/OrdinaryV89/ShiftClosure.lean) also occurs in the [complex analysis volume](MathGenome/Internal/ComplexAnalysis/D12Complex/Ch11/SphericalCompleteness.lean). The manifold hypotheses in [ApVectorFields](MathGenome/Internal/OrdinaryCorrelations/Specs/OrdinaryV89/ApVectorFields.lean) use the conventions of [Mathlib's integral curve API](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/IntegralCurve/Basic.lean), © the mathlib contributors, Apache-2.0.

## NT-SL · Correlations and Shift Limits of Multiplicative Functions

- This volume builds on [NT-OC](MathGenome/OrdinaryCorrelations.lean) and [NT-LU](MathGenome/LocalUniformity.lean), both distributed under Apache-2.0. In particular, the argument for [short centred rows](MathGenome/Internal/ShiftLimits/ShiftLimits/Mixing/CentredShort.lean) adapts [the affine short estimate](MathGenome/Internal/OrdinaryCorrelations/OrdinaryV89/AffineShort.lean). The [simultaneous model](MathGenome/Internal/ShiftLimits/Specs/ShiftLimits/Analytic/Simultaneous.lean) retains the hypotheses of [the earlier model](MathGenome/Internal/LocalUniformity/Specs/LocalUniformity2026/SimultaneousModel.lean).
- Several integration, contour and metric-space formulations share conventions with earlier MathGenome volumes. The study edition identifies the sources of the arithmetic methods, including the OpenAI argument on zero-free regions. The OpenAI joint Dickman law is cited for comparison.

## NT-OS · Structure and Randomness of Ordinary Shift Limits of Complex-Valued Multiplicative Functions

- This volume draws on [NT-LU](MathGenome/LocalUniformity.lean), [NT-OC](MathGenome/OrdinaryCorrelations.lean) and [NT-SL](MathGenome/ShiftLimits.lean), all distributed under Apache-2.0. The [weighted sampling hypotheses](MathGenome/Internal/ComplexShiftLimits/Specs/ComplexShiftLimits/Companion/WeightedSampling.lean) extend the framework of [NT-SL sampling](MathGenome/Internal/ShiftLimits/Specs/ShiftLimits/Coding/Sampling.lean). The argument for [recovering the array](MathGenome/Internal/ComplexShiftLimits/ComplexShiftLimits/Companion/RecoverArray.lean) shares steps with [affine recovery](MathGenome/Internal/OrdinaryCorrelations/OrdinaryV89/AffineRecover.lean).
- The arithmetic companion uses the [NT-LU separation estimates](MathGenome/Internal/LocalUniformity/Specs/LocalUniformity2026/ZSeparate.lean) in the [common column construction](MathGenome/Internal/ComplexShiftLimits/Specs/ComplexShiftLimits/Companion/CommonColumns.lean). The lecture notes give the mathematical references.

## NT-AS · Finite Coprime Rank and the Structure of Arithmetic Shift Limits

- This volume builds on [NT-LU](MathGenome/LocalUniformity.lean), [NT-OC](MathGenome/OrdinaryCorrelations.lean), [NT-SL](MathGenome/ShiftLimits.lean) and [NT-OS](MathGenome/ComplexShiftLimits.lean), distributed under Apache-2.0. Its [projection statements](MathGenome/Internal/ArithmeticShiftLaws/Specs/ArithmeticShiftLaws/Projections.lean) adapt [NT-OS projection limits](MathGenome/Internal/ComplexShiftLimits/Specs/ComplexShiftLimits/ProjectionLimits.lean).
- The [prime-step estimates](MathGenome/Internal/ArithmeticShiftLaws/Specs/ArithmeticShiftLaws/D9PrimeSteps.lean) use the [NT-SL prime-step framework](MathGenome/Internal/ShiftLimits/Specs/ShiftLimits/Coding/PrimeSteps.lean). The [two-scale averaging statements](MathGenome/Internal/ArithmeticShiftLaws/Specs/ArithmeticShiftLaws/DPhaseAverage.lean) share the conventions of [NT-OC affine averaging](MathGenome/Internal/OrdinaryCorrelations/Specs/OrdinaryV89/AffinePhaseAverage.lean) and [NT-OS two-scale averaging](MathGenome/Internal/ComplexShiftLimits/Specs/ComplexShiftLimits/Companion/TwoScaleAverage.lean).
- The [Fourier estimates](MathGenome/Internal/ArithmeticShiftLaws/Specs/ArithmeticShiftLaws/GFourier.lean) draw on [NT-LU separation](MathGenome/Internal/LocalUniformity/Specs/LocalUniformity2026/ZSeparate.lean). The lecture notes give the mathematical references.

## GEO-07-02 · Riemannian and Pseudo-Riemannian Geometry, Volume II

- The formal development builds on MathGenome v0.48.0 under Apache-2.0. It uses and adapts arguments from [Riemannian geometry I](MathGenome/RiemannianGeometry01.lean), [smooth manifolds](MathGenome/SmoothManifolds.lean), [manifold calculus](MathGenome/SmoothManifoldCalculus.lean) and [topology and Riemannian geometry](MathGenome/TopologyRiemannianGeometry.lean). In particular the [pseudo-Riemannian radial calculation](MathGenome/Internal/RiemannianGeometry02/Geo0702/Causal/PseudoGauss.lean) shares the coordinate computation of the [Gauss lemma](MathGenome/Internal/TopologyRiemannianGeometry/P202/Geometry/GaussLemma.lean).
- The accompanying notes retain the mathematical sources of the comparison, holonomy, causality and spin arguments. Original expository text is made available under CC BY 4.0. Third-party lectures and books are not distributed with this edition.

## GEO-11 · Lie Groups, Homogeneous Spaces and Transformation Groups

- The Lean development uses and adapts work from MathGenome v0.49.0 under Apache-2.0. The [factorization through a leaf](MathGenome/Internal/LieGroupsAndHomogeneousSpaces/GeoEleven/C02/TangentFactorization.lean) uses the local saturation argument of [maximal integral leaves](MathGenome/Internal/SmoothManifoldCalculus/Geo06/MaximalIntegralLeaves.lean). The [compact rank-one map](MathGenome/Internal/LieGroupsAndHomogeneousSpaces/GeoEleven/C05/CompactRankOneLie.lean) shares the matrix formula in [simple modules for the rank-one Lie algebra](MathGenome/Internal/LieAlgebrasAndRepresentations/LieAlgebrasAndRepresentations/Sl2SimpleModules.lean).
- The treatment of invariant integration uses the [Haar measure interfaces](MathGenome/Internal/HarmonicAnalysis01/Specs/AN06/Groups/Haar.lean). The geometric arguments use the earlier volumes on [smooth manifolds](MathGenome/SmoothManifolds.lean), [topology and Riemannian geometry](MathGenome/TopologyRiemannianGeometry.lean), [Riemannian geometry I](MathGenome/RiemannianGeometry01.lean) and [Riemannian geometry II](MathGenome/RiemannianGeometry02.lean).
- The notes identify mathematical sources and prerequisites. Original expository writing is available under CC BY 4.0. Third-party books and lecture files are excluded from the public distribution.

## CD-I and CD-II · No Invariant Line Fields

The MathGenome lecture editions are by Zihao Ye, Zhangchi Chen and Xuanxuan Zhao. The original papers are by Zihao Ye and Zhangchi Chen.

- [Part I. Exponential Maps](https://hexagonmath.org/2612.05603v1). The independent lectures distinguish the target puzzle piece from the plane, state the boundary condition in Corollary 13.4 and fix the interior section in Lemma 4.4(iii). The source paper and its working revision are not distributed here.
- [Part II. Rational Maps](https://hexagonmath.org/2612.05773v1), used under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The lectures reorganize the proofs and add estimates, exercises and links to the formal development. The original authors retain their rights in the source material.

See the source sections in the lectures for the methods and references used in the arguments. The licenses of third-party materials remain in effect.
