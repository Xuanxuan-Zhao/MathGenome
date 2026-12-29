import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ConeConvolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
import MathGenome.Internal.FourierSobolev.P102.U2.Young
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace
open private weightInt from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ConeDecay
namespace JointExpansions.AN19.C04_02
variable {n : ℕ}

private lemma pos (x : E n) : 0 < rho x := by unfold rho; positivity
private lemma one (x : E n) : 1 ≤ rho x := by
  unfold rho
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg ‖x‖]

private def W (s : ℝ) (F : E n → ℂ) (x : E n) := rho x ^ s * ‖F x‖
private lemma wc (s : ℝ) {F : E n → ℂ} (h : Continuous F) : Continuous (W s F) := by
  have hr : Continuous (rho (n := n)) := by unfold rho; fun_prop
  exact (hr.rpow_const (fun x => Or.inl (pos x).ne')).mul h.norm

private lemma wiff (s : ℝ) {F : E n → ℂ} (h : Continuous F) (S : Set (E n)) :
    weightedSquareFiniteOn s F S ↔ MemLp (W s F) 2 (volume.restrict S) := by
  rw [memLp_two_iff_integrable_sq (wc s h).aestronglyMeasurable]
  unfold weightedSquareFiniteOn IntegrableOn euclideanVolume
  apply iff_of_eq
  congr 1
  funext x
  unfold W
  rw [mul_pow, mul_comm (2 : ℝ), Real.rpow_mul (pos x).le, Real.rpow_two]

private lemma kernel (f : SchwartzTests n) (s : ℝ) :
    Integrable (W s f) ∧ MemLp (W s f) 2 volume := by
  have hi (t : ℝ) (ht : 0 ≤ t) : Integrable (W t f) := by
    obtain ⟨m,hm⟩ := exists_nat_gt t
    apply (weightInt f 0 m).mono' (wc t f.continuous).aestronglyMeasurable
    filter_upwards with x
    simp only [W, pow_zero, mul_one, Real.norm_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (pos x).le t) (norm_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (Real.rpow_le_rpow_of_exponent_le (one x) hm.le).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (pos x).le (Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [norm_nonneg x]⟩) m
  have aux (t : ℝ) : Integrable (W t f) := by
    refine (hi |t| (abs_nonneg _)).mono' (wc t f.continuous).aestronglyMeasurable ?_
    filter_upwards with x
    rw [W, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (pos x).le _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one x)
      (le_abs_self t)) (norm_nonneg _)
  refine ⟨aux s, (memLp_two_iff_integrable_sq (wc s f.continuous).aestronglyMeasurable).mpr ?_⟩
  apply ((aux (s*2)).mul_const (SchwartzMap.seminorm ℝ 0 0 f)).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [W, Real.rpow_mul (pos x).le,
    Real.rpow_two, mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (f.norm_le_seminorm ℝ x) (norm_nonneg _)

private def tailWeight (x : E n) := rho x ^ (-((n : ℝ)+1))
private lemma tailLp : MemLp (tailWeight (n := n)) 2 volume := by
  have hr : Continuous (rho (n := n)) := by unfold rho; fun_prop
  apply (memLp_two_iff_integrable_sq (hr.rpow_const
    (fun x => Or.inl (pos x).ne')).aestronglyMeasurable).mpr
  convert! (integrable_rpow_neg_one_add_norm_sq (E := E n) (μ := volume)
    (r := 2*((n : ℝ)+1)) (by rw [finrank_euclideanSpace_fin]; linarith)) using 1
  funext x
  dsimp [rho]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_two,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private lemma convInt {f g : E n → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (x : E n) : Integrable (fun y => f (x-y)*g y) :=
  (hf.comp_measurePreserving (volume.measurePreserving_sub_left x)).integrable_mul hg

private lemma convBound {f g : E n → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∃ C : ℝ, ∀ x, (∫ y, f (x-y)*g y) ≤ C := by
  refine ⟨(∫ y, f y ^ 2) + ∫ y, g y ^ 2, fun x => ?_⟩
  rw [← integral_sub_left_eq_self (fun y => f y ^ 2) volume x,
    ← integral_add (hf.integrable_sq.comp_sub_left x) hg.integrable_sq]
  apply integral_mono (convInt hf hg x) ((hf.integrable_sq.comp_sub_left x).add hg.integrable_sq)
  intro y
  dsimp
  nlinarith [sq_nonneg (f (x-y) - g y), sq_nonneg (f (x-y) + g y)]

private lemma tailBound {F : E n → ℂ} {Δ : Set (E n)} (hr : rapidOn F Δ) (s : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ Δ, rho x ^ s * ‖F x‖ ≤ D * tailWeight x := by
  obtain ⟨m,hm⟩ := exists_nat_gt (s + (n + 1 : ℝ))
  obtain ⟨D,hD⟩ := hr m
  refine ⟨|D|, abs_nonneg _, fun x hx => ?_⟩
  unfold tailWeight
  rw [Real.rpow_neg (pos x).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (pos _) _),
    mul_comm _ ‖F x‖, mul_assoc, ← Real.rpow_add (pos x)]
  apply le_trans _ ((hD x hx).trans (le_abs_self D))
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one x) hm.le) (norm_nonneg _)

private lemma good (f : SchwartzTests n) (F : E n → ℂ) (hF : Continuous F)
    (Γ : Set (E n)) (hm : MeasurableSet Γ) (s : ℝ) (hs : weightedSquareFiniteOn s F Γ) :
    ∃ k g : E n → ℝ, Integrable k ∧ MemLp k 2 volume ∧ MemLp g 2 volume ∧
      ∀ x, rho x ^ s * ‖∫ y in Γ, f (x-y) * F y‖ ≤
        (2 : ℝ) ^ (|s|/2) * ∫ y, k (x-y) * g y := by
  let k := W |s| f
  let g := Γ.indicator (W s F)
  have hg : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr ((wiff s hF Γ).mp hs)
  obtain ⟨hi,hk⟩ := kernel f |s|
  refine ⟨k,g,hi,hk,hg,fun x => ?_⟩
  rw [← integral_indicator hm, ← Real.norm_of_nonneg (Real.rpow_nonneg (pos x).le s),
    ← norm_smul, ← integral_smul, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((convInt hk hg x).const_mul _)
  filter_upwards with y
  by_cases hy : y ∈ Γ
  · rw [Set.indicator_of_mem hy, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (pos x).le s), norm_mul]
    dsimp only [k,g,W]
    rw [Set.indicator_of_mem hy, W]
    have hp := C01_02.weight_add s y (x-y)
    rw [add_sub_cancel] at hp
    convert! mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg (f (x-y)))
      (norm_nonneg (F y))) using 1
    ring
  · simp [g,hy]

private lemma estimate (v : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport v))
    (ψ : TestSpace (n := n) ⊤) (Γ Δ : Set (E n)) (ho : JointAnalysis.AN11.IsOpenCone Γ)
    (hc : ∀ ξ ∈ Δ, ∀ t : ℝ, 0 < t → t • ξ ∈ Δ)
    (hi : closure (Δ ∩ Metric.sphere 0 1) ⊆ Γ)
    (s : ℝ) (hs : weightedSquareFiniteOn s (compactFourier v h) Γ) :
    ∃ k g : E n → ℝ, Integrable k ∧ MemLp k 2 volume ∧ MemLp g 2 volume ∧
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x ∈ Δ, W s (localizedFourier v ψ) x ≤
        A * (∫ y, k (x-y)*g y) + B * tailWeight x := by
  obtain ⟨_,_,_,_,_,hv,_⟩ := CompactTransform.compact v h
  let f := fourierSchwartz n (P102.U4.testToSchwartz n ℂ ψ)
  have hf : fourier ψ = ⇑f :=
    (TemperedTransform.forward_apply (P102.U4.testToSchwartz n ℂ ψ)).symm
  obtain ⟨k,g,hk,hk',hg,hgood⟩ := good f _ hv.continuous Γ ho.1.measurableSet s hs
  rw [← hf] at hgood
  obtain ⟨D,hD,hbad⟩ := tailBound (ConeConvolution.outside v h ψ Γ Δ ho hc hi) s
  let c := ((2 * (Real.pi : ℂ)) ^ n)⁻¹
  refine ⟨k,g,hk,hk',hg,‖c‖ * 2 ^ (|s|/2),‖c‖ * D,by positivity,by positivity,fun x hx => ?_⟩
  obtain ⟨hint,he⟩ := ConeConvolution.cutoff v h ψ x
  rw [W, he, ← integral_add_compl ho.1.measurableSet hint, norm_mul, mul_left_comm,
    mul_assoc ‖c‖, mul_assoc ‖c‖ D, ← left_distrib]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (pos x).le s)).trans ?_
  rw [mul_add]
  exact add_le_add (hgood x) (hbad x hx)

theorem shrink : Expected.shrink := by
  intro n v h ψ Γ Δ ho hc hi
  constructor
  · intro s hs
    obtain ⟨k,g,hk,_,hg,A,B,_,_,hb⟩ := estimate v h ψ Γ Δ ho hc hi s hs
    obtain ⟨_,_,_,_,_,_,ht,_⟩ := CompactTransform.localized v ψ
    have hw := wc s ht.continuous
    rw [wiff s ht.continuous]
    have hy := (P102.U2.Young.young volume (r := 2) le_rfl (by norm_num) (by norm_num)
      (by simp) (memLp_one_iff_integrable.mpr hk) hg).2.1
    have ha := ((hy.const_mul A).add ((tailLp (n := n)).const_mul B)).mono_measure
      (Measure.restrict_le_self (s := Δ))
    apply ha.mono hw.aestronglyMeasurable
    apply (ae_restrict_iff₀ (nullMeasurableSet_le hw.norm.aemeasurable
      ha.aestronglyMeasurable.norm.aemeasurable)).mpr
    filter_upwards with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ W s (localizedFourier v ψ) x from
      mul_nonneg (Real.rpow_nonneg (pos x).le s) (norm_nonneg _))]
    exact (hb x hx).trans (le_abs_self _)
  · intro hs N
    obtain ⟨k,g,_,hk,hg,A,B,hA,hB,hb⟩ := estimate v h ψ Γ Δ ho hc hi N (hs N)
    obtain ⟨C,hC⟩ := convBound hk hg
    refine ⟨A*C+B,fun x hx => ?_⟩
    have H := hb x hx
    rw [W, Real.rpow_natCast, mul_comm] at H
    apply H.trans
    refine add_le_add (mul_le_mul_of_nonneg_left (hC x) hA) (mul_le_of_le_one_right hB ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (one x) (by apply neg_nonpos.mpr; positivity)

theorem changeCutoff : Expected.changeCutoff := by
  intro n Ω u χ a ha
  let q := fun x => a x / χ x
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport a
    · simp only [q,div_eq_mul_inv]
      exact a.contDiff.contDiffAt.mul (χ.contDiff.contDiffAt.inv (ha x hx))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change a y = 0 at hy
      simp [q,hy]
  have hcomp : HasCompactSupport q := by
    change HasCompactSupport (fun y => a y / χ y)
    simp only [div_eq_mul_inv]
    exact a.hasCompactSupport.mul_right (f' := fun y => (χ y)⁻¹)
  let b : TestSpace (n := n) ⊤ := ⟨q,hq,hcomp,Set.subset_univ _⟩
  have he : localizedFourier u a = localizedFourier (JointAnalysis.AN11.localize u χ) b := by
    funext ξ
    unfold localizedFourier JointAnalysis.AN11.localizedFourier
      JointAnalysis.AN11.Expected.localizedFourierValue
    dsimp only
    unfold JointAnalysis.AN11.localize
    rw [(JointAnalysis.AN11.localize_spec u χ).2]
    congr 1
    ext x
    let z := JointAnalysis.AN11.Expected.planeWaveValue
      (WithLp.toLp 2 (fun j => (frequencyScale n ξ j : ℂ)))
    change z.val x * a x = z.val x * (a x / χ x) * χ x
    by_cases hx : x ∈ tsupport a
    · rw [mul_assoc, div_mul_cancel₀ _ (ha x hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨b,fun x => rfl,he,fun Γ Δ ho hc hi => ?_⟩
  obtain ⟨h,he',_⟩ := CompactTransform.localized u χ
  rw [he,he']
  exact shrink _ h b Γ Δ ho hc hi

end JointExpansions.AN19.C04_02
