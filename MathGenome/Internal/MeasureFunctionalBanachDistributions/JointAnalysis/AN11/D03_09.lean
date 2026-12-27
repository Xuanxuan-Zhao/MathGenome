import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Differences
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Gagliardo
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_09
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.HigherDifferenceNorm

noncomputable section
open MeasureTheory P102.Fractional Filter
open scoped ENNReal NNReal
open Specs.JointAnalysis.AN11.Fractional
open Specs.FourierAN06.Scales
open FourierAN06.Scales.HigherDifference
namespace JointAnalysis.AN11.Fractional

variable {X 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  {a b p q : ℝ≥0∞} {d : ℕ}

private lemma twoTerms {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    [Fact (1 ≤ p)] {w f g : X → E}
    (hw : AEStronglyMeasurable w μ) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ x ∂μ, ‖w x‖ₑ ≤ a * ‖f x‖ₑ + b * ‖g x‖ₑ) :
    eLpNorm w p μ ≤ a * eLpNorm f p μ + b * eLpNorm g p μ := by
  refine (eLpNorm_mono_enorm_ae (g := (fun x => a * ‖f x‖ₑ) +
    (fun x => b * ‖g x‖ₑ)) hw ?_).trans ((eLpNorm_add_le Fact.out).trans ?_)
  · simpa only [Pi.add_apply, enorm_eq_self] using h
  · rw [eLpNorm_const_mul_ennreal hf.enorm.aestronglyMeasurable,
      eLpNorm_const_mul_ennreal hg.enorm.aestronglyMeasurable,
      eLpNorm_enorm f hf, eLpNorm_enorm g hg]

private structure Control (μ : Measure X) (w f g : X → 𝕜) (a b : ℝ≥0∞) : Prop where
  meas : AEStronglyMeasurable w μ
  base : ∀ᵐ x ∂μ, ‖w x‖ₑ ≤ a * ‖f x‖ₑ + b * ‖g x‖ₑ
  diff : ∃ S : Set X, (∀ᵐ x ∂μ, x ∈ S) ∧ ∀ x ∈ S, ∀ y ∈ S,
    ‖w x - w y‖ₑ ≤ a * ‖f x - f y‖ₑ + b * ‖g x - g y‖ₑ

private lemma product {f g : X → 𝕜} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    Control μ (fun x => f x * g x) g f (eLpNorm f ∞ μ) (eLpNorm g ∞ μ) := by
  rw [eLpNorm_exponent_top hf, eLpNorm_exponent_top hg]
  refine ⟨hf.mul hg, ?_, {x | ‖f x‖ₑ ≤ eLpNormEssSup f μ ∧ ‖g x‖ₑ ≤ eLpNormEssSup g μ},
    (enorm_ae_le_eLpNormEssSup f μ).and (enorm_ae_le_eLpNormEssSup g μ), ?_⟩
  · filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
    rw [enorm_mul]
    exact le_add_right (mul_le_mul_left hx _)
  · intro x hx y hy
    rw [show f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) by ring]
    refine (enorm_add_le _ _).trans ?_
    rw [enorm_mul, enorm_mul]
    exact add_le_add (mul_le_mul_left hx.1 _) (mul_le_mul_left hy.2 _)

private lemma composition {f : X → 𝕜} {F : 𝕜 → 𝕜} {L : ℝ≥0}
    (hf : AEStronglyMeasurable f μ) (h : LocalMap μ f F L) :
    Control μ (fun x => F (f x)) f f L 0 := by
  classical
  let := borel 𝕜
  let : BorelSpace 𝕜 := ⟨rfl⟩
  obtain ⟨hz, S, hS, h0, hs, hL⟩ := h
  refine ⟨?_, ?_, f ⁻¹' S, hs, ?_⟩
  · have hm := hL.continuousOn.measurable_piecewise
      (continuous_const (y := (0 : 𝕜))).continuousOn hS
    apply (hm.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable.congr
    filter_upwards [hs] with x hx
    simp [Set.piecewise, hx]
  · filter_upwards [hs] with x hx
    simpa [edist_eq_enorm_sub, hz] using hL hx h0
  · intro x hx y hy
    simpa [edist_eq_enorm_sub] using hL (show f x ∈ S from hx) (show f y ∈ S from hy)

variable [Fact (1 ≤ p)]

private lemma Control.realize {w : X → 𝕜} {f g : Lp 𝕜 p μ}
    (h : Control μ w f g a b) (ha : a < ∞) (hb : b < ∞) :
    ∃ u : Lp 𝕜 p μ, u =ᵐ[μ] w ∧ ‖u‖ₑ ≤ a * ‖f‖ₑ + b * ‖g‖ₑ := by
  have H := twoTerms (p := p) h.meas (Lp.aestronglyMeasurable f)
    (Lp.aestronglyMeasurable g) h.base
  have m : MemLp w p μ := H.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ha (Lp.memLp f), ENNReal.mul_lt_top hb (Lp.memLp g)⟩)
  refine ⟨m.toLp w, m.coeFn_toLp, ?_⟩
  rw [Lp.enorm_def, eLpNorm_congr_ae m.coeFn_toLp, Lp.enorm_def, Lp.enorm_def]
  exact H

private lemma combine {x y u v z t : ℝ≥0∞} (hx : x ≤ a * u + b * v)
    (hy : y ≤ a * z + b * t) : x + y ≤ a * (u + z) + b * (v + t) := by
  rw [mul_add, mul_add, add_add_add_comm]
  exact add_le_add hx hy

section Intrinsic
variable {G : Set (Domain d)} {s : ℝ}

private lemma graphNorm (f : Space 𝕜 G s p) :
    ‖f‖ₑ = ‖firstProjection f‖ₑ + ‖f.val.snd‖ₑ := by
  change ‖f.val‖ₑ = ‖f.val.fst‖ₑ + _
  rw [← ofReal_norm, WithLp.prod_norm_eq_of_L1,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]

private lemma intrinsic {f g : Space 𝕜 G s p} {w : Domain d → 𝕜}
    (h : Control (domainMeasure G) w (firstProjection f) (firstProjection g) a b)
    (ha : a < ∞) (hb : b < ∞) :
    ∃ u : Space 𝕜 G s p, firstProjection u =ᵐ[domainMeasure G] w ∧
      ‖u‖ₑ ≤ a * ‖f‖ₑ + b * ‖g‖ₑ := by
  obtain ⟨u, hu, h0⟩ := h.realize ha hb
  have hi : AEStronglyMeasurable (increment ⇑u) (pairMeasure G s p) :=
    increment_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have H : eLpNorm (increment ⇑u) p (pairMeasure G s p) ≤
      a * ‖f.val.snd‖ₑ + b * ‖g.val.snd‖ₑ := by
    rw [Lp.enorm_def, Lp.enorm_def]
    apply twoTerms hi (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    obtain ⟨S, hS, hd⟩ := h.diff
    have pairs : ∀ᵐ z ∂pairMeasure G s p, z.1 ∈ S ∧ z.2 ∈ S := by
      apply (withDensity_absolutelyContinuous _ _).ae_le
      exact (Measure.quasiMeasurePreserving_fst.ae hS).and
        (Measure.quasiMeasurePreserving_snd.ae hS)
    filter_upwards [pairs, increment_congr (s := s) (p := p) hu, f.property, g.property]
      with z hpair hz hf hg
    rw [hz, hf, hg]
    exact hd _ hpair.1 _ hpair.2
  have m : MemLp (increment ⇑u) p (pairMeasure G s p) := H.trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ha enorm_lt_top,
      ENNReal.mul_lt_top hb enorm_lt_top⟩)
  let v : Space 𝕜 G s p := ⟨WithLp.toLp 1 (u, m.toLp _), m.coeFn_toLp⟩
  refine ⟨v, hu, ?_⟩
  rw [graphNorm, graphNorm f, graphNorm g]
  apply combine h0
  change ‖m.toLp _‖ₑ ≤ _
  rw [Lp.enorm_def, eLpNorm_congr_ae m.coeFn_toLp]
  exact H

theorem sobolevEstimates : sobolevEstimatesType := by
  intro d 𝕜 _ G s p _ _ _ _ _ M f hf
  constructor
  · intro g hg
    exact intrinsic (f := g) (g := f) (product (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _)) hf hg
  · intro F L hL
    simpa only [zero_mul, add_zero] using intrinsic (f := f) (g := f)
      (composition (Lp.aestronglyMeasurable _) hL) ENNReal.coe_lt_top ENNReal.zero_lt_top
end Intrinsic

omit [Fact (1 ≤ p)] in
private lemma diffAE (u : EuclideanLp d p) (h : Euclidean d) :
    difference 1 h u =ᵐ[volume] fun x => u (x + h) - u x := by
  simp only [difference, Specs.FourierAN06.Scales.HigherDifference.difference, pow_one]
  apply (Lp.coeFn_sub (translate h u) u).trans
  filter_upwards [translate_ae h u] with x hx
  exact congrArg (· - u x) hx

private lemma diffEstimate {f g u : EuclideanLp d p} {w : Euclidean d → ℂ}
    (H : Control volume w f g a b) (hu : u =ᵐ[volume] w) (h : Euclidean d) :
    ‖difference 1 h u‖ₑ ≤ a * ‖difference 1 h f‖ₑ + b * ‖difference 1 h g‖ₑ := by
  simp only [Lp.enorm_def]
  apply twoTerms (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable _)
  obtain ⟨S, hS, hD⟩ := H.diff
  have shift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae (hS.and hu)
  filter_upwards [diffAE u h, diffAE f h, diffAE g h, shift, hS, hu]
    with x ux fx gx hs hx ex
  rw [ux, fx, gx, ex, hs.2]
  exact hD _ hs.1 _ hx

private lemma modulusEstimate {f g u : EuclideanLp d p} {w : Euclidean d → ℂ}
    (H : Control volume w f g a b) (hu : u =ᵐ[volume] w) (t : ℝ) :
    modulus 1 u t ≤ a * modulus 1 f t + b * modulus 1 g t := by
  refine iSup_le fun h => iSup_le fun hh => (diffEstimate H hu h).trans ?_
  have aux (v : EuclideanLp d p) : ‖difference 1 h v‖ₑ ≤ modulus 1 v t :=
    le_iSup_of_le h (le_iSup (fun _ : ‖h‖ ≤ t => ‖difference 1 h v‖ₑ) hh)
  exact add_le_add (mul_le_mul_right (aux f) _) (mul_le_mul_right (aux g) _)

variable [Fact (1 ≤ q)]

private lemma continuousEstimate {f g u : EuclideanLp d p} {w : Euclidean d → ℂ}
    (H : Control volume w f g a b) (hu : u =ᵐ[volume] w)
    (h0 : ‖u‖ₑ ≤ a * ‖f‖ₑ + b * ‖g‖ₑ) (s : ℝ) :
    continuousNorm 1 s q u ≤ a * continuousNorm 1 s q f + b * continuousNorm 1 s q g := by
  apply combine h0
  apply twoTerms (weightedModulus_measurable 1 s u).aestronglyMeasurable
    (weightedModulus_measurable 1 s f).aestronglyMeasurable
    (weightedModulus_measurable 1 s g).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  simp only [enorm_eq_self, weightedModulus, Specs.FourierAN06.Scales.HigherDifference.weightedModulus]
  refine (mul_le_mul_right (modulusEstimate H hu t) _).trans_eq ?_
  rw [mul_add, mul_left_comm _ a, mul_left_comm _ b]

theorem besovEstimates : besovEstimatesType := by
  intro d hd r s p q hp hq hs hs1 B M
  obtain ⟨⟨A, D, hA, hAf, hD, hDf, bounds⟩, _⟩ :=
    @Differences.firstDifferences d hd r s p q hp hq hs hs1
  have hC := ENNReal.mul_lt_top hAf hDf
  refine ⟨A * D, pos_iff_ne_zero.mpr (mul_ne_zero hA.ne' hD.ne'), hC, ?_⟩
  have aux {f g : EuclideanLp d p} {w : Euclidean d → ℂ} {a b : ℝ≥0∞}
      (H : Control volume w f g a b) (ha : a < ∞) (hb : b < ∞)
      (hf : B f < ∞) (hg : B g < ∞) :
      ∃ u : EuclideanLp d p, u =ᵐ[volume] w ∧ B u < ∞ ∧
        B u ≤ A * D * (a * B f + b * B g) := by
    obtain ⟨u, hu, h0⟩ := H.realize ha hb
    have estimate : B u ≤ A * D * (a * B f + b * B g) := by
      calc
        B u ≤ A * continuousNorm 1 s q u := (bounds u).1
        _ ≤ A * (a * continuousNorm 1 s q f + b * continuousNorm 1 s q g) :=
          mul_le_mul_right (continuousEstimate H hu h0 s) _
        _ ≤ A * (a * (D * B f) + b * (D * B g)) :=
          mul_le_mul_right (add_le_add (mul_le_mul_right (bounds f).2 _)
            (mul_le_mul_right (bounds g).2 _)) _
        _ = _ := by rw [mul_assoc A D, mul_add D, mul_left_comm a D, mul_left_comm b D]
    exact ⟨u, hu, estimate.trans_lt (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ha hf, ENNReal.mul_lt_top hb hg⟩)), estimate⟩
  intro f hf mf
  constructor
  · intro g hg mg
    exact aux (f := g) (g := f) (product (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _)) mf mg hg hf
  · intro F L hL
    simpa only [zero_mul, add_zero] using aux (f := f) (g := f)
      (composition (Lp.aestronglyMeasurable _) hL) ENNReal.coe_lt_top ENNReal.zero_lt_top hf hf

end JointAnalysis.AN11.Fractional
