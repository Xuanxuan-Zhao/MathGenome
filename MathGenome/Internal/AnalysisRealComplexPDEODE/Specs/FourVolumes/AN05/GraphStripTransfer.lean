import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphSmoothing
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.NormalSymbol

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace FourVolumes.AN05.GraphStripTransfer
open NormalSymbol Tangential GraphSmoothing

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {n m l : ℕ}

def pack (e : E ≃L[ℂ] Fiber m) (f : F ≃L[ℂ] Fiber l) (T : E →L[ℂ] F) : Mat m l :=
  (f.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)).restrictScalars ℝ

def Expected.weak_to_strip : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {n m l : ℕ}
    (e : E ≃L[ℂ] Fiber m) (f : F ≃L[ℂ] Fiber l)
    (L : System n E F) (A : E →L[ℂ] F)
    {a : ℝ}, 0 < a →
  ∀ {O K V : Set (FaceSpace n)}, IsOpen O → Bornology.IsBounded O →
    IsCompact K → K ⊆ V → IsOpen V → closure V ⊆ O →
    let U := O ×ˢ Ioo (-a) 0
    let W := V ×ˢ Ioo (-a) 0
    (∀ p ∈ U, L.A p = A) →
    (∀ i, ∀ p ∈ closure U, ContDiffAt ℝ ∞ (L.B i) p) →
    ContinuousOn L.C (closure U) →
    ∃ (B : Tang n → Coeff (n*2-1) m l) (c : Coeff (n*2-1) m l),
      (∀ i, SmoothNear a K (B i)) ∧ BoundedZero a c ∧
      (∀ p ∈ W, (∀ i, B i p = pack e f (L.B i p)) ∧ c p = pack e f (L.C p)) ∧
      (∀ (u : Flat n → E), ∀ p ∈ W, DifferentiableAt ℝ u p →
        applySystem (pack e f A) B c (e ∘ u) p =
          f (L.A p (fderiv ℝ u p (0,1)) +
            (∑ i, L.B i p (fderiv ℝ u p (axis i,0))) + L.C p (u p))) ∧
      ∀ (v : Flat n → E) (w : Flat n → F), MemLp v 2 (volume.restrict U) →
        MemLp w 2 (volume.restrict U) →
        (∀ᵐ p ∂volume.restrict U, p.1 ∉ K → v p = 0) → L.Weak U v w →
        ∃ y, Graph a (pack e f A) B c (U.indicator (e ∘ v)) y

end FourVolumes.AN05.GraphStripTransfer
