import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C03_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FractionalSemigroup
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ComplexPrimitive

open MeasureTheory Set
namespace JointExpansions.AN16

theorem fractionalVolterra : Expected.fractionalVolterra :=
  ⟨fractionalIntegralLaw, fractionalSemigroup⟩

private theorem initialIntegrable {c T : ℝ} {f : ℝ → ℂ} (hf : LaplaceMem c 1 f)
    (ht : 0 ≤ T) : IntervalIntegrable f volume 0 T := by
  have hi : IntervalIntegrable (fun t : ℝ => Complex.exp (-(c : ℂ)*t) * f t) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (absoluteLaplace f c hf).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have hw : Continuous (fun t : ℝ => Complex.exp ((c : ℂ)*t)) := by fun_prop
  simpa only [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel,
    Complex.exp_zero, one_mul] using hi.continuousOn_mul hw.continuousOn

private theorem orderOne (f : ℝ → ℂ) :
    fractionalIntegral 1 f =ᵐ[halfLine] (fun x => ∫ t in (0 : ℝ)..x, f t) := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  change 0 < x at hx
  rw [fractionalOne, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]

private theorem fractionalInjective {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    {f g : ℝ → ℂ} (hf : LaplaceMem c 1 f) (hg : LaplaceMem c 1 g)
    (he : fractionalIntegral a f =ᵐ[halfLine] fractionalIntegral a g) : f =ᵐ[halfLine] g := by
  apply ((absoluteLines c f).1 hf).2 g hg
  funext τ
  let s := (c : ℂ) + Complex.I * τ
  have hs : s.re = c := by simp [s]
  have e := (laplaceCongr _ _ he c 1 s).2.1
  rw [(fractionalIntegralLaw c a hc ha f hf).2.2.2 s hs,
      (fractionalIntegralLaw c a hc ha g hg).2.2.2 s hs] at e
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) e

theorem abelInversion : Expected.abelInversion := by
  intro c a hc ha ha1 g hg solution primitive
  have hb : 0 < 1-a := sub_pos.mpr ha1
  have comp (f : ℝ → ℂ) (hf : LaplaceMem c 1 f) :
      fractionalIntegral (1-a) (fractionalIntegral a f) =ᵐ[halfLine]
        (fun x => ∫ t in (0 : ℝ)..x, f t) := by
    have e := fractionalSemigroup c (1-a) a hc hb ha f hf
    rw [sub_add_cancel] at e
    exact e.trans (orderOne f)
  have unique (f h) (hf : solution f) (hh : solution h) : f =ᵐ[halfLine] h :=
    fractionalInjective hc ha hf.1 hh.1 (hf.2.trans hh.2.symm)
  have sufficesG (G) (hG : primitive G) : solution (deriv G) := by
    obtain ⟨he, hAC, h0, hd⟩ := hG
    refine ⟨hd, fractionalInjective hc hb
      (fractionalIntegralLaw c a hc ha _ hd).2.1 hg ?_⟩
    refine (comp _ hd).trans (Filter.EventuallyEq.trans ?_ he.symm)
    unfold halfLine
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    change 0 < x at hx
    rw [(complexFTC (hAC x hx.le)).2.2, h0, sub_zero]
  refine ⟨⟨?_, fun ⟨G, hG⟩ => ⟨_, sufficesG G hG⟩⟩,
    fun G hG => ⟨sufficesG G hG, fun f hf => unique f _ hf (sufficesG G hG)⟩, unique⟩
  rintro ⟨f, hf, he⟩
  let G := fun x => ∫ t in (0 : ℝ)..x, f t
  have H (T : ℝ) (hT : 0 ≤ T) :=
    complexPrimitive (initialIntegrable hf hT) (left_mem_uIcc (a := (0 : ℝ)) (b := T))
  refine ⟨G, ?_, fun T ht => (H T ht).1, by simp [G], ?_⟩
  · rw [← fractionalCongr _ _ _ he]
    exact comp f hf
  · have hd : deriv G =ᵐ[halfLine] f := by
      have hall : ∀ᵐ x : ℝ, ∀ n : ℕ, x ∈ uIcc (0 : ℝ) (n : ℝ) → HasDerivAt G (f x) x :=
        ae_all_iff.mpr fun n => (ae_restrict_iff' measurableSet_uIcc).mp
          (H n (Nat.cast_nonneg n)).2.2
      unfold halfLine
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hall] with x hx hpos
      obtain ⟨n, hn⟩ := exists_nat_gt x
      change 0 < x at hpos
      exact (hx n (Icc_subset_uIcc ⟨hpos.le, hn.le⟩)).deriv
    exact (laplaceCongr _ _ hd c 1 0).2.2.mpr hf

end JointExpansions.AN16
