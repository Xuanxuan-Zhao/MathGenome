import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Symmetric

open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09.RangeSpec
open SymmetricSpec

def symmetric_closure :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (S : Operator ℂ H H) → symmetric S → S.IsClosable ∧ symmetric S.closure

def shift_norm_sq :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (S : Operator ℂ H H) → symmetric S → ∀ (z : ℂ) (x : S.domain),
      ‖S x - z • (x : H)‖ ^ 2 =
        ‖S x - (z.re : ℂ) • (x : H)‖ ^ 2 + |z.im| ^ 2 * ‖(x : H)‖ ^ 2

def shift_orthogonal :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (S : Operator ℂ H H) → symmetric S → ∀ z : ℂ,
      (S.toFun - z • S.domain.subtype).range.orthogonal =
        (OperatorDomainsSpec.shiftValue (starRingEnd ℂ z) S.adjoint).ker

def shift_range_closed :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (S : Operator ℂ H H) → symmetric S → S.IsClosed → ∀ z : ℂ, z.im ≠ 0 →
      _root_.IsClosed ((S.toFun - z • S.domain.subtype).range : Set H)

def selfAdjoint_iff_ranges :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (S : Operator ℂ H H) → symmetric S →
    (selfAdjoint S ↔ (S.toFun - (-Complex.I) • S.domain.subtype).range = ⊤ ∧
      (S.toFun - Complex.I • S.domain.subtype).range = ⊤)

def essential_iff_dense_ranges :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (S : Operator ℂ H H) → symmetric S →
    (essentiallySelfAdjoint S ↔ Dense ((S.toFun - (-Complex.I) • S.domain.subtype).range : Set H) ∧
      Dense ((S.toFun - Complex.I • S.domain.subtype).range : Set H))

def essential_iff_deficiencies :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (S : Operator ℂ H H) → symmetric S →
    (essentiallySelfAdjoint S ↔ deficiencyPlus S = ⊥ ∧ deficiencyMinus S = ⊥)

def closed_essential_iff_selfAdjoint :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (S : Operator ℂ H H) → symmetric S → S.IsClosed →
    (essentiallySelfAdjoint S ↔ selfAdjoint S)

def nonreal_mem_resolvent :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (S : Operator ℂ H H) → selfAdjoint S → ∀ z : ℂ, z.im ≠ 0 → z ∈ GraphSpec.resolventSet S

def nonreal_inverse :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (S : Operator ℂ H H) → selfAdjoint S → ∀ z : ℂ, z.im ≠ 0 →
      ∃ R : H →L[ℂ] H, (∀ x : S.domain, R (S x - z • (x : H)) = (x : H)) ∧
        (∀ y : H, ∃ x : S.domain, (x : H) = R y ∧ S x - z • (x : H) = y) ∧
        ‖R‖ ≤ |z.im|⁻¹

end FourVolumeAnalysis.AN09.RangeSpec
