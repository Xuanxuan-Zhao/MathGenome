import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BoundaryAdjoint

noncomputable section
open MeasureTheory
open scoped ComplexConjugate ContDiff
namespace FourVolumes.AN05.D01_BASIC
open BoundaryAdjoint

/-- Weighted square in the coordinate basis, written as a complex self-pairing. -/
def square {n : ℕ} (G : Set (Cn n)) (φ : Cn n → ℝ) (f : Cn n → ℂ) : ℂ :=
  ∫ z in G, f z * conj (f z) * Real.exp (-φ z) ∂lebesgueVolume n

/-- q + 1 is the degree in the identity, including the top degree. -/
def Expected.basic : Prop :=
  ∀ {n q : ℕ} {G : Set (Cn n)} {r φ : Cn n → ℝ} {A : BoundaryAtlas n},
    q + 1 ≤ n → SmoothBoundedDomain G → IsDefiningFunction ∞ G r →
    IsOutwardAtlas G A → UpToClosure 2 G φ →
    ∀ v : Cn n → AntiFiber n (q+1),
    (∀ I, UpToClosure ∞ G (fun z => v z I)) → adjointBoundary G r v →
    (∑ K : AntiIndex n (q+2), square G φ
      (formDelBar (fun I J z => antiCoord (q+1) I J (v z)) ∅ K.val)) +
    (∑ J : AntiIndex n q, square G φ (fun z => formalAdjoint φ v z J)) =
    (∑ I : AntiIndex n (q+1), ∑ j, square G φ (partialZBar j (fun z => v z I))) +
    (∑ J : AntiIndex n q, ∑ j, ∑ k, ∫ z in G,
      partialZ j (partialZBar k (fun x => (φ x : ℂ))) z *
      signedCoeff j J (v z) * conj (signedCoeff k J (v z)) *
      Real.exp (-φ z) ∂lebesgueVolume n) +
    (∑ J : AntiIndex n q, ∑ j, ∑ k, surfaceIntegral A (fun z =>
      partialZ j (partialZBar k (fun x => (r x : ℂ))) z *
      signedCoeff j J (v z) * conj (signedCoeff k J (v z)) *
      Real.exp (-φ z) / gradientLength r z))

/-- One atlas on the given smooth domain works for all weights and forms. -/
def Expected.basicOnSmoothDomain : Prop :=
  ∀ {n q : ℕ} {G : Set (Cn n)} {r : Cn n → ℝ},
    q + 1 ≤ n → SmoothBoundedDomain G → IsDefiningFunction ∞ G r →
    ∃ A : BoundaryAtlas n, IsOutwardAtlas G A ∧
    ∀ φ : Cn n → ℝ, UpToClosure 2 G φ →
    ∀ v : Cn n → AntiFiber n (q+1),
    (∀ I, UpToClosure ∞ G (fun z => v z I)) → adjointBoundary G r v →
    (∑ K : AntiIndex n (q+2), square G φ
      (formDelBar (fun I J z => antiCoord (q+1) I J (v z)) ∅ K.val)) +
    (∑ J : AntiIndex n q, square G φ (fun z => formalAdjoint φ v z J)) =
    (∑ I : AntiIndex n (q+1), ∑ j, square G φ (partialZBar j (fun z => v z I))) +
    (∑ J : AntiIndex n q, ∑ j, ∑ k, ∫ z in G,
      partialZ j (partialZBar k (fun x => (φ x : ℂ))) z *
      signedCoeff j J (v z) * conj (signedCoeff k J (v z)) *
      Real.exp (-φ z) ∂lebesgueVolume n) +
    (∑ J : AntiIndex n q, ∑ j, ∑ k, surfaceIntegral A (fun z =>
      partialZ j (partialZBar k (fun x => (r x : ℂ))) z *
      signedCoeff j J (v z) * conj (signedCoeff k J (v z)) *
      Real.exp (-φ z) / gradientLength r z))

end FourVolumes.AN05.D01_BASIC
