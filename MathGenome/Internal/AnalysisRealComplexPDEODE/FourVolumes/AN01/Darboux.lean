import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Partitions
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Darboux

namespace FourVolumes.AN01
open SingleVariableAnalysis

abbrev BoundedOnInterval := Riemann.BoundedOnInterval
noncomputable abbrev lowerSum := @Riemann.lowerSum
noncomputable abbrev upperSum := @Riemann.upperSum
noncomputable abbrev lowerIntegral := @Riemann.lowerIntegral
noncomputable abbrev upperIntegral := @Riemann.upperIntegral
abbrev RealIntegrable := Riemann.RealIntegrable
noncomputable abbrev realIntegral := @Riemann.realIntegral
abbrev OrientedRealIntegrable := Riemann.OrientedRealIntegrable
noncomputable abbrev orientedRealIntegral := @Riemann.orientedRealIntegral

abbrev FineTaggedLimit (f : ℝ → ℝ) (a b I : ℝ) :=
  Riemann.FineTaggedLimit f a b I

theorem commonValue (f : ℝ → ℝ) {a b : ℝ} (h : RealIntegrable f a b)
    (hab : a ≤ b) (hf : BoundedOnInterval f a b) :
    realIntegral f h = lowerIntegral f hab hf ∧ realIntegral f h = upperIntegral f hab hf :=
  Riemann.realIntegral_common_value f h hab hf

theorem singletonIntegrable (f : ℝ → ℝ) (a : ℝ) : RealIntegrable f a a :=
  Riemann.realIntegrable_degenerate f a

theorem singletonIntegral (f : ℝ → ℝ) (a : ℝ) (h : RealIntegrable f a a) :
    realIntegral f h = 0 :=
  Riemann.realIntegral_degenerate f a h

theorem orientation (f : ℝ → ℝ) {a b : ℝ} (h : RealIntegrable f a b) :
    ∃ (hf : OrientedRealIntegrable f a b) (hr : OrientedRealIntegrable f b a),
      orientedRealIntegral f hf = realIntegral f h ∧
      orientedRealIntegral f hr = -realIntegral f h := by
  have hab : a ≤ b := h.choose
  have hf : OrientedRealIntegrable f a b := by
    change RealIntegrable f (min a b) (max a b)
    rwa [min_eq_left hab, max_eq_right hab]
  have hr : OrientedRealIntegrable f b a := by
    change RealIntegrable f (min b a) (max b a)
    rwa [min_eq_right hab, max_eq_left hab]
  have e := Riemann.oriented_real_agreement f hab hf h
  exact ⟨hf, hr, e, (Riemann.oriented_real_symmetry f b a hr hf).trans (congrArg Neg.neg e)⟩

theorem fineTaggedLimit_iff (f : ℝ → ℝ) (a b I : ℝ) :
    FineTaggedLimit f a b I ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (P : Partition a b) (t : Tagging P), mesh P < δ →
          |(∑ i : Fin P.n, f (t i) * width P i) - I| < ε := by
  change (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (P : Partition a b) (t : Tagging P), mesh P < δ →
      ‖(∑ i : Fin P.n, width P i • f (t i)) - I‖ < ε) ↔ _
  simp only [Real.norm_eq_abs, smul_eq_mul, mul_comm]

end FourVolumes.AN01
