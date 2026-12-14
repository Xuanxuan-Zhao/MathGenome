import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.FejerRecovery
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TorusBasis
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Algebra.Module.ZLattice.Basic

/-! Appendix B.1 of the adopted source. The order parameter `n` denotes the
paper's positive integer `N = n + 1`. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace LocalUniformity.PositiveApproximationSpec

open AN06.Fourier.TorusSpec AN06.Fourier.FejerKernelSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Circle := AddCircle (1 : ℝ)
abbrev UnitTorus (d : ℕ) := Torus 1 d
abbrev circleHaar : Measure Circle := AddCircle.haarAddCircle

/-- The positive part of the triangular Fourier multiplier. -/
def weight (n : ℕ) (m : ℤ) : ℝ := max 0 (1 - (m.natAbs : ℝ) / (n + 1 : ℝ))

def frequencyBox (d n : ℕ) : Finset (Frequency d) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ)

def firstMoment (n : ℕ) : ℝ :=
  ∫ t, ‖t‖ * (fejerKernel n t).re ∂circleHaar

def rate (n : ℕ) : ℝ := Real.log (2 * (n + 1 : ℝ)) / (n + 1 : ℝ)

def mean (d n : ℕ) (f : UnitTorus d → ℂ) : UnitTorus d → ℂ :=
  convolution 1 d f (fejerProduct d n)

def circleKernelStatement : Prop :=
  ∀ n : ℕ, (∀ t, (fejerKernel n t).im = 0 ∧ 0 ≤ (fejerKernel n t).re) ∧
    (∫ t, fejerKernel n t ∂circleHaar) = 1 ∧
    ∀ m : ℤ, (∫ t, fejerKernel n t * fourier (-m) t ∂circleHaar) = (weight n m : ℂ)

def productKernelStatement : Prop :=
  ∀ d n : ℕ, (∀ x, (fejerProduct d n x).im = 0 ∧ 0 ≤ (fejerProduct d n x).re) ∧
    (∫ x, fejerProduct d n x ∂haar 1 d) = 1 ∧
    ∀ k : Frequency d, coefficient 1 d (fejerProduct d n) k = ∏ j, (weight n (k j) : ℂ)

def polynomialStatement : Prop :=
  ∀ (d n : ℕ) (f : UnitTorus d → ℂ), Integrable f (haar 1 d) →
    ∀ x, mean d n f x = ∑ k ∈ frequencyBox d n,
      (∏ j, (weight n (k j) : ℂ)) * coefficient 1 d f k * mode 1 d k x

def firstMomentStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, firstMoment n ≤ C * rate n

def approximationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d n : ℕ) (f : UnitTorus d → ℂ) (L : ℝ≥0),
    LipschitzWith L f → ∀ x, ‖mean d n f x - f x‖ ≤ C * (d : ℝ) * (L : ℝ) * rate n

def supBoundStatement : Prop :=
  ∀ (d n : ℕ) (f : C(UnitTorus d, ℂ)) (B : ℝ),
    (∀ x, ‖f x‖ ≤ B) → ∀ x, ‖mean d n f x‖ ≤ B

def uniformStatement : Prop := AN06.Fourier.FejerRecoverySpec.FejerUniform

def uniqueStatement : Prop :=
  ∀ (d : ℕ) (f g : C(UnitTorus d, ℂ)),
    (∀ k, coefficient 1 d f k = coefficient 1 d g k) → f = g

def hilbertStatement : Prop :=
  ∀ d : ℕ, ∃ b : HilbertBasis (Frequency d) ℂ (Lp ℂ 2 (haar 1 d)),
    (∀ k, b k = AN06.Fourier.TorusBasisSpec.modeL2 1 d k) ∧
    ∀ f : Lp ℂ 2 (haar 1 d),
      (∀ k, b.repr f k = coefficient 1 d f k) ∧
      HasSum (fun k => coefficient 1 d f k • b k) f ∧
      HasSum (fun k => ‖coefficient 1 d f k‖ ^ 2) (‖f‖ ^ 2)

/-- Quotient by the integer span of a real basis, so every full lattice is
presented by any choice of its lattice basis. -/
abbrev LatticeTorus {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ E) :=
  E ⧸ (Submodule.span ℤ (Set.range b)).toAddSubgroup

/-- A full lattice in a finite-dimensional normed real space admits the
integer-span presentation used by `LatticeTorus`. -/
def fullLatticeBasisStatement : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ],
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, Submodule.span ℤ (Set.range b) = Γ

/-- The lattice coordinates identify the quotient topology and addition with
the product torus. In these coordinates the metric used for the rate is the
sup metric. -/
def latticeCoordinatesStatement : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E),
    ∃ e : LatticeTorus b ≃+ UnitTorus d,
      Continuous e ∧ Continuous e.symm ∧
      ∀ (x : E) (j : Fin d), e (QuotientAddGroup.mk x) j = (b.equivFun x j : Circle)

/-- Haar probability, Fourier modes, and the kernel on the quotient are
transported through the lattice coordinates. -/
def latticeHaar {X : Type*} [MeasurableSpace X] {d : ℕ} (e : X ≃ UnitTorus d) : Measure X :=
  Measure.map e.symm (haar 1 d)

def latticeCoefficient {X : Type*} [MeasurableSpace X] {d : ℕ}
    (e : X ≃ UnitTorus d) (f : X → ℂ) (k : Frequency d) : ℂ :=
  ∫ x, f x * mode 1 d (-k) (e x) ∂latticeHaar e

def latticeMean {X : Type*} [MeasurableSpace X] [Sub X] {d : ℕ}
    (e : X ≃ UnitTorus d) (n : ℕ) (f : X → ℂ) (x : X) : ℂ :=
  ∫ y, f (x - y) * fejerProduct d n (e y) ∂latticeHaar e

/-- Change of variables to a full lattice torus. The displayed `e` is
the coordinate equivalence furnished by `latticeCoordinatesStatement`. -/
def latticeFourierStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {d : ℕ} (b : Module.Basis (Fin d) ℝ E),
      letI : MeasurableSpace (LatticeTorus b) := borel _
      ∀ (e : LatticeTorus b ≃+ UnitTorus d), Continuous e → Continuous e.symm →
        IsProbabilityMeasure (latticeHaar e.toEquiv) ∧
        (latticeHaar e.toEquiv).IsAddHaarMeasure ∧
        (∀ n : ℕ,
          (∀ y, (fejerProduct d n (e y)).im = 0 ∧ 0 ≤ (fejerProduct d n (e y)).re) ∧
          (∫ y, fejerProduct d n (e y) ∂latticeHaar e.toEquiv) = 1 ∧
          ∀ k : Frequency d,
            latticeCoefficient e.toEquiv (fun y => fejerProduct d n (e y)) k =
              ∏ j, (weight n (k j) : ℂ)) ∧
        (∀ (n : ℕ) (j : Fin d),
          (∫ y, ‖e y j‖ * (fejerProduct d n (e y)).re ∂latticeHaar e.toEquiv) = firstMoment n) ∧
        (∀ (f : C(LatticeTorus b, ℂ)) (n : ℕ) (x : LatticeTorus b),
          latticeMean e.toEquiv n f x = ∑ k ∈ frequencyBox d n,
            (∏ j, (weight n (k j) : ℂ)) * latticeCoefficient e.toEquiv f k *
              mode 1 d k (e x)) ∧
        (∀ (f : C(LatticeTorus b, ℂ)) (n : ℕ) (x : LatticeTorus b) (B : ℝ),
          (∀ y, ‖f y‖ ≤ B) → ‖latticeMean e.toEquiv n f x‖ ≤ B) ∧
        (∀ (f : C(LatticeTorus b, ℂ)) (n : ℕ) (x : LatticeTorus b) (L : ℝ≥0),
          LipschitzWith L (f ∘ e.symm : UnitTorus d → ℂ) →
          ‖latticeMean e.toEquiv n f x - f x‖ ≤ C * (d : ℝ) * (L : ℝ) * rate n) ∧
        (∀ f : C(LatticeTorus b, ℂ), TendstoUniformly (fun n => latticeMean e.toEquiv n f) f atTop) ∧
        (∀ f g : C(LatticeTorus b, ℂ),
          (∀ k, latticeCoefficient e.toEquiv f k = latticeCoefficient e.toEquiv g k) → f = g) ∧
        ∃ basis : HilbertBasis (Frequency d) ℂ (Lp ℂ 2 (latticeHaar e.toEquiv)),
          (∀ k, ∀ᵐ x ∂latticeHaar e.toEquiv, basis k x = mode 1 d k (e x)) ∧
          ∀ f : Lp ℂ 2 (latticeHaar e.toEquiv),
            (∀ k, basis.repr f k = latticeCoefficient e.toEquiv f k) ∧
            HasSum (fun k => latticeCoefficient e.toEquiv f k • basis k) f ∧
            HasSum (fun k => ‖latticeCoefficient e.toEquiv f k‖ ^ 2) (‖f‖ ^ 2)

end LocalUniformity.PositiveApproximationSpec
