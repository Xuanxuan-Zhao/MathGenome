import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvVertical

namespace LocalUniformity.InvCommonModelSpec

universe u v

open InvRankDataSpec InvSizeSpec InvPolySpec InvVerticalSpec

/-- The correlation at one shift, with the fixed two-variable factor of the invariant. -/
def Correlates {t : ℕ} (A : ℝ) (C N : ℕ) (f : IntegerSequence)
    (φ : ShiftTest.{u,v} t) (h : ℕ) (B : Nilsequence.{u,v} t) : Prop :=
  LargeMean A C (finiteAverage (initialSegment N) fun n =>
    derivative N f h n * φ.eval h n * B.eval n)

/-- The input invariant with its set of shifts and its fixed factor exposed. -/
def RankCorrelationOn {t : ℕ} (A : ℝ) (C N l : ℕ) (f : IntegerSequence)
    (H : Finset ℕ) (φ : ShiftTest.{u,v} t) : Prop :=
  1 ≤ t ∧ OneBoundedOnSegment N f ∧ H ⊆ initialSegment N ∧ Dense A C H.card N ∧
  φ.IsControlled A C ∧ HasFourShiftProperty A C H φ ∧
  ∀ h ∈ H, ∃ B : Nilsequence.{u,v} t,
    B.IsControlled A C ∧ RankAtMost B.manifold l ∧ Correlates A C N f φ h B

/-- One ambient lattice and filtration for all retained shifts, with the same
real functional on the last bracket space. -/
structure CommonModel (t l : ℕ) where
  group : NilpotentLieGroup.{u,v}
  manifold : FilteredNilmanifold group t
  dimension : ℕ
  basis : AdaptedIntegralBasis manifold dimension
  centralDimension : ℕ
  centralBasis : Module.Basis (Fin centralDimension) ℝ (lastBracketSpace manifold l)
  frequency : lastBracketSpace manifold l →ₗ[ℝ] ℝ

def CommonModel.sequence {t l : ℕ} (M : CommonModel.{u,v} t l)
    (p : M.manifold.AdaptedPolynomial) (F : M.manifold.Quotient → ℂ) :
    Nilsequence.{u,v} t :=
  ⟨M.group, M.manifold, M.dimension, M.basis, p, F⟩

def CommonModel.IsControlled {t l : ℕ} (M : CommonModel.{u,v} t l)
    (A : ℝ) (C : ℕ) : Prop :=
  RankAtMost M.manifold l ∧ ControlledCount A C M.centralDimension ∧
  CentralBasisBounds M.basis M.centralBasis A C ∧
  FrequencyHeight M.centralBasis (Q A C) M.frequency

/-- The common-model invariant retains the correlations and their fixed
factor, with normalized trajectories and individually varying observables. -/
def CommonCorrelationOn {t l : ℕ} (A : ℝ) (C N : ℕ) (f : IntegerSequence)
    (H : Finset ℕ) (φ : ShiftTest.{u,v} t) (M : CommonModel.{u,v} t l) : Prop :=
  1 ≤ t ∧ OneBoundedOnSegment N f ∧ H ⊆ initialSegment N ∧ Dense A C H.card N ∧
  φ.IsControlled A C ∧ HasFourShiftProperty A C H φ ∧ M.IsControlled A C ∧
  ∀ h ∈ H, ∃ (p : M.manifold.AdaptedPolynomial) (F : M.manifold.Quotient → ℂ),
    InvMultidegreeDataSpec.ControlledObservable M.basis A C F ∧
    FilteredLieGroup.AdaptedPolynomial.eval p 0 = 1 ∧
    (∀ i j, |M.basis.basis.repr (p.coefficient i) j| ≤ Q A C) ∧
    HasVerticalFrequency M.manifold M.frequency F ∧
    Correlates A C N f φ h (M.sequence p F)

def commonModelStatement.{a,b} : Prop :=
  ∀ t C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (N l : ℕ) (f : IntegerSequence)
    (H : Finset ℕ) (φ : ShiftTest.{a,b} t),
    2 ≤ A → 1 ≤ l → l ≤ t →
    RankCorrelationOn A C N l f H φ →
    ∃ (K : Finset ℕ) (M : CommonModel.{a,b} t l),
      K ⊆ H ∧ CommonCorrelationOn A D N f K φ M

def zeroFrequencyStatement.{a,b} : Prop :=
  ∀ t C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (N l : ℕ) (f : IntegerSequence)
    (H : Finset ℕ) (φ : ShiftTest.{a,b} t) (M : CommonModel.{a,b} t l),
    2 ≤ A → 1 ≤ l → l ≤ t →
    CommonCorrelationOn A C N f H φ M → M.frequency = 0 →
    RankCorrelationOn A D N (l - 1) f H φ

end LocalUniformity.InvCommonModelSpec
