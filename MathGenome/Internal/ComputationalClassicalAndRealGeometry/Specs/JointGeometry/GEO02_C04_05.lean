import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_05_Count
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_05_Dimension
import Mathlib.RingTheory.Finiteness.Defs

namespace Specs.JointGeometry.GEO02.C04_05

open ModuleDefs ResolutionDefs StandardTerms ModuleDivision ModuleBuchberger
open HilbertCount GradedPieces C04_05_Dimension
open _root_.P103.HilbertSerreLength (RationalPresentation EventuallyPolynomial)

/-- For any Gröbner basis, the inclusion–exclusion series gives the
Hilbert function of the shifted module quotient in every integer degree. -/
def seriesOfBasisType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (shifts : Fin r → ℤ)
    (N : Submodule (Polynomial k n) (FreeModule k n r)) (o : TermOrder n r)
    (G : Fin s → FreeModule k n r) (hG : ∀ i, G i ≠ 0),
    isHomogeneousSubmodule shifts N → isGroebnerBasis o G N →
    hilbertSeries shifts N = headSeries shifts (heads o G hG)

/-- The homogeneous finite generation hypothesis suffices to obtain a
homogeneous Gröbner basis and hence an inclusion–exclusion formula. -/
def seriesOfSubmoduleType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} (shifts : Fin r → ℤ)
    (N : Submodule (Polynomial k n) (FreeModule k n r)) (o : TermOrder n r),
    N.FG → isHomogeneousSubmodule shifts N →
    ∃ (s : ℕ) (G : Fin s → FreeModule k n r) (hG : ∀ i, G i ≠ 0),
      (∀ i, ∃ d, isHomogeneous shifts d (G i)) ∧ isGroebnerBasis o G N ∧
      hilbertSeries shifts N = headSeries shifts (heads o G hG)

/-- The series can be obtained from finite coded homogeneous monic input
by the module Buchberger algorithm. -/
def seriesOfCodedInputType : Prop :=
  ∀ {k : Type*} [Field k] {n r s : ℕ} (E : _root_.JointGeometry.EffectiveField k)
    (storage : _root_.JointGeometry.StorageOrder n) (o : TermOrder n r) (shifts : Fin r → ℤ)
    (G : Fin s → CodedVector E.toEffectiveRing storage r)
    (hG : ∀ i, (G i).denote ≠ 0)
    (hm : ∀ i, leadingCoefficient o (G i).denote (hG i) = 1),
    ∀ N : Submodule (Polynomial k n) (FreeModule k n r),
    generated (fun i => (G i).denote) = N →
    isHomogeneousSubmodule shifts N →
    (∀ i, ∃ d, isHomogeneous shifts d (G i).denote) →
    ∃ B : CodedState E storage o,
      Relation.ReflTransGen State.Step (State.start (fun i => (G i).denote) hG hm) B.denote ∧
      B.pending = ∅ ∧ B.denote.Homogeneous shifts ∧ isGroebnerBasis o B.denote.basis N ∧
      hilbertSeries shifts N = headSeries shifts B.denote.head

/-- The reduced pole order and eventual polynomial are for the very same
coefficient sequence as the rank-one inclusion–exclusion formula. -/
def quotientAlgebraSeriesType : Prop :=
  ∀ {k : Type*} [Field k] {n : ℕ} (I : Ideal (Polynomial k n)), I ≠ ⊤ →
    (∀ (e : ℕ) (f : Polynomial k n), f ∈ I → MvPolynomial.homogeneousComponent e f ∈ I) →
    ∃ (d : ℕ) (p : _root_.Polynomial ℤ) (q : _root_.Polynomial ℚ),
      ringKrullDim (Polynomial k n ⧸ I) = (d : WithBot ℕ∞) ∧
      RationalPresentation (standardFieldHilbertFunction I) 0 p d ∧
      (d = 0 ∨ p.eval 1 ≠ 0) ∧
      (∀ (e : ℕ) (a : _root_.Polynomial ℤ),
        RationalPresentation (standardFieldHilbertFunction I) 0 a e → d ≤ e) ∧
      EventuallyPolynomial (standardFieldHilbertFunction I) q ∧
      (d = 0 → q = 0 ∧ ∃ J : ℤ, ∀ j ≥ J, standardFieldHilbertFunction I j = 0) ∧
      (0 < d → q ≠ 0 ∧ q.natDegree = d - 1) ∧
      ∀ {s : ℕ} (o : TermOrder n 1) (G : Fin s → FreeModule k n 1) (hG : ∀ i, G i ≠ 0),
        isGroebnerBasis o G (rankOneSubmodule I) →
        standardFieldHilbertFunction I = headSeries (fun _ : Fin 1 => 0) (heads o G hG)

end Specs.JointGeometry.GEO02.C04_05
