import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyBox
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Geometry.Manifold.PartitionOfUnity

namespace LocalUniformity.Eisenstein.ZEnergy

open MeasureTheory Filter Set Function BoxSpec
open scoped ContDiff ENNReal Topology

noncomputable section

private def side (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Ioc a b)

private theorem side_probability {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (side a b) := by
  constructor
  simp [side, Real.volume_Ioc, ENNReal.inv_mul_cancel
    (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr h))) ENNReal.ofReal_ne_top]

private theorem normalized_box {n : ℕ} {a b : Fin n → ℝ} (h : ∀ i, a i < b i) :
    Measure.pi (fun i => side (a i) (b i)) =
      (ENNReal.ofReal (∏ i, (b i - a i)))⁻¹ • volume.restrict (box a b) := by
  have (i : Fin n) := side_probability (h i)
  apply Measure.pi_eq
  intro s hs
  have hbox : MeasurableSet (box a b) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  rw [show univ.pi s ∩ box a b = univ.pi (fun i => s i ∩ Ioc (a i) (b i)) by
    ext x
    simp only [box, mem_inter_iff, Set.mem_pi, mem_univ, true_implies]
    exact forall_and.symm]
  rw [volume_pi_pi, ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.mpr (h i).le),
    ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr ENNReal.ofReal_ne_top),
    ← Finset.prod_mul_distrib]
  congr 1 with i
  simp [side, Measure.restrict_apply (hs i)]

private theorem compact_memLp {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] [SecondCountableTopology E] {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) {f : X → E}
    (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (hμ.mono hC)

private theorem interval_pair {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖f s - f t‖ ^ 2 ≤ (b - a) ^ 2 * ∫ r, ‖deriv f r‖ ^ 2 ∂side a b := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hμ : μ.real univ = b - a := by
    simp [μ, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hLp : MemLp (deriv f) 2 μ := compact_memLp isCompact_Icc
    ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ hr => Ioc_subset_Icc_self hr)
    hf.continuous_deriv_one
  have hint := hLp.norm.integrable (by norm_num)
  have ordered (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      ‖f y - f x‖ ≤ ∫ r, ‖deriv f r‖ ∂μ := by
    rw [← intervalIntegral.integral_deriv_eq_sub' f rfl
      (fun z _ => hf.differentiable_one z) hf.continuous_deriv_one.continuousOn]
    refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
    rw [intervalIntegral.integral_of_le hxy]
    exact setIntegral_mono_set hint (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ fun r hr => ⟨hx.1.trans_lt hr.1, hr.2.trans hy.2⟩)
  have hp : ‖f s - f t‖ ≤ ∫ r, ‖deriv f r‖ ∂μ := by
    rcases le_total t s with h | h
    · exact ordered t s ht hs h
    · rw [norm_sub_rev]
      exact ordered s t hs ht h
  have hsq := norm_integral_sq_le hLp.norm
  rw [hμ, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hsq
  refine (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans ?_
  simp only [Real.norm_of_nonneg (norm_nonneg _)] at hsq
  rw [side, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
    smul_eq_mul]
  convert hsq using 1
  change (b - a) ^ 2 * ((b - a)⁻¹ * (∫ r, ‖deriv f r‖ ^ 2 ∂μ)) = _
  field_simp

private theorem pointwise_partial {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : ContDiff ℝ 1 f) (x : Fin n → ℝ) (i : Fin n) (r : ℝ) :
    deriv (fun t => f (Function.update x i t)) r = boxPartial f i (Function.update x i r) := by
  exact ((hf.differentiable_one _).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_update x i r)).deriv

/-- Each coordinate can be taken from either of two independent box samples. -/
private theorem measurePreserving_mix {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (choose : Fin n → Bool) :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fun i => if choose i then p.1 i else p.2 i)
      ((Measure.pi ν).prod (Measure.pi ν)) (Measure.pi ν) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) ν ν
  let F (i : Fin n) : ℝ × ℝ → ℝ := if choose i then Prod.fst else Prod.snd
  have hF (i : Fin n) : MeasurePreserving (F i) ((ν i).prod (ν i)) (ν i) := by
    rcases h : choose i with _ | _
    · simpa [F, h] using (measurePreserving_snd : MeasurePreserving
        Prod.snd ((ν i).prod (ν i)) (ν i))
    · simpa [F, h] using (measurePreserving_fst : MeasurePreserving
        Prod.fst ((ν i).prod (ν i)) (ν i))
  convert (measurePreserving_pi _ _ hF).comp he.symm using 1
  ext p i
  cases h : choose i <;> simp [F, h, MeasurableEquiv.arrowProdEquivProdArrow]


private def mix {n : ℕ} (k : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i => if i.val < k then p.1 i else p.2 i

private theorem mix_next {n : ℕ} (i : Fin n) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    mix (i.val + 1) p = Function.update (mix i.val p) i (p.1 i) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [mix]
  · have hv : j.val ≠ i.val := fun hv => h (Fin.ext hv)
    have hi : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [mix, Function.update_of_ne h, hi]

private theorem integrate_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} (h : MeasurePreserving T μ ν)
    {g : Y → ℝ} (hg : Integrable g ν) :
    ∫ x, g (T x) ∂μ = ∫ y, g y ∂ν := by
  have hgm : AEStronglyMeasurable g (μ.map T) := h.map_eq.symm ▸ hg.aestronglyMeasurable
  rw [← integral_map h.measurable.aemeasurable hgm, h.map_eq]

private theorem box_probability_bound {n : ℕ} {a b : Fin n → ℝ} {δ : ℝ}
    (h : ∀ i, a i < b i ∧ b i - a i ≤ δ) {f : (Fin n → ℝ) → ℂ}
    (hf : ContDiff ℝ 1 f) :
    let μ := Measure.pi (fun i => side (a i) (b i))
    (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ) ≤
      (n : ℝ) * δ ^ 2 * ∫ x, ∑ i : Fin n, ‖boxPartial f i x‖ ^ 2 ∂μ := by
  let X := Fin n → ℝ
  let ν (i : Fin n) := side (a i) (b i)
  let μ := Measure.pi ν
  have (i : Fin n) : IsProbabilityMeasure (ν i) := side_probability (h i).1
  let K : Set X := Icc a b
  have hμ : ∀ᵐ x ∂μ, x ∈ K := by
    change ∀ᵐ x ∂Measure.pi (fun i => side (a i) (b i)), x ∈ K
    rw [normalized_box (fun i => (h i).1)]
    refine Measure.ae_smul_measure ?_ _
    exact (ae_restrict_mem (μ := volume) (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)).mono
      fun x hx => ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2⟩
  have hp : ∀ᵐ p : X × X ∂μ.prod μ, p.1 ∈ K ∧ p.2 ∈ K :=
    (measurePreserving_fst.quasiMeasurePreserving.ae hμ).and
      (measurePreserving_snd.quasiMeasurePreserving.ae hμ)
  let D (i : Fin n) (x : X) := ‖boxPartial f i x‖ ^ 2
  have hD (i : Fin n) : Continuous (D i) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2
  have hDi (i : Fin n) : Integrable (D i) μ :=
    (compact_memLp isCompact_Icc hμ (hD i)).integrable (by norm_num)
  let Q (i : Fin n) (x : X) := ∫ z, D i (Function.update x i (z i)) ∂μ
  have hupdate (i : Fin n) : MeasurePreserving
      (fun p : X × X => Function.update p.1 i (p.2 i)) (μ.prod μ) μ := by
    convert measurePreserving_mix ν (fun j => decide (j ≠ i)) using 1
    ext p j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  have hQ (i : Fin n) : Integrable (Q i) μ :=
    ((hupdate i).integrable_comp_of_integrable (hDi i)).integral_prod_left
  have hQeq (i : Fin n) : (∫ x, Q i x ∂μ) = ∫ x, D i x ∂μ := by
    exact (integral_prod _ ((hupdate i).integrable_comp_of_integrable (hDi i))).symm.trans
      (integrate_preserving (hupdate i) (hDi i))
  have hmix (k : ℕ) : MeasurePreserving (mix (n := n) k) (μ.prod μ) μ := by
    convert measurePreserving_mix ν (fun j => decide (j.val < k)) using 1
    ext p j
    simp [mix]
  have hstep (p : X × X) (hp : p.1 ∈ K ∧ p.2 ∈ K) (i : Fin n) :
      ‖f (mix (i.val + 1) p) - f (mix i.val p)‖ ^ 2 ≤ δ ^ 2 * Q i (mix i.val p) := by
    let x := mix i.val p
    have hx : Function.update x i (p.2 i) = x := by
      rw [← Function.update_eq_self i x]
      simp [x, mix]
    have hh := interval_pair (h i).1 (f := fun r => f (Function.update x i r))
      (hf.comp (contDiff_update 1 x i)) (s := p.1 i) (t := p.2 i)
      ⟨hp.1.1 i, hp.1.2 i⟩ ⟨hp.2.1 i, hp.2.2 i⟩
    change ‖f (Function.update x i (p.1 i)) - f (Function.update x i (p.2 i))‖ ^ 2 ≤ _ at hh
    simp_rw [pointwise_partial hf] at hh
    rw [hx, ← mix_next] at hh
    have hq : Q i x = ∫ r, D i (Function.update x i r) ∂ν i := by
      exact integrate_preserving (measurePreserving_eval ν i)
        ((compact_memLp isCompact_Icc
          (by
            refine Measure.ae_smul_measure ?_ _
            exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
              fun _ hr => Ioc_subset_Icc_self hr)
          ((hD i).comp (by fun_prop))).integrable (by norm_num))
    rw [hq]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr (h i).1.le) (h i).2 2)
      (integral_nonneg fun _ => sq_nonneg _))
  have hpair (p : X × X) (hp : p.1 ∈ K ∧ p.2 ∈ K) :
      ‖f p.1 - f p.2‖ ^ 2 ≤
        (n : ℝ) * δ ^ 2 * ∑ i : Fin n, Q i (mix i.val p) := by
    let diff (i : ℕ) := f (mix (i + 1) p) - f (mix i p)
    have htel : (∑ i : Fin n, diff i.val) = f p.1 - f p.2 := by
      rw [Fin.sum_univ_eq_sum_range diff]
      have hfirst : mix n p = p.1 := by
        funext i
        exact ite_eq_left i.isLt
      have hlast : mix 0 p = p.2 := by
        funext i
        exact ite_eq_right (Nat.not_lt_zero _)
      simpa [diff, hfirst, hlast] using Finset.sum_range_sub (fun i => f (mix i p)) n
    rw [← htel]
    calc
      _ ≤ (∑ i : Fin n, ‖diff i.val‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (n : ℝ) * ∑ i : Fin n, ‖diff i.val‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq
          (s := Finset.univ) (f := fun i : Fin n => ‖diff i.val‖)
      _ ≤ (n : ℝ) * ∑ i : Fin n, δ ^ 2 * Q i (mix i.val p) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hstep p hp i) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]
  let mean := ∫ y, f y ∂μ
  change (∫ x, ‖f x - mean‖ ^ 2 ∂μ) ≤ _
  have hpInt : Integrable (fun p : X × X => ‖f p.1 - f p.2‖ ^ 2) (μ.prod μ) :=
    (compact_memLp (isCompact_Icc.prod isCompact_Icc) hp
      ((hf.continuous.comp continuous_fst).sub (hf.continuous.comp continuous_snd))).norm.integrable_sq
  have hQi (i : Fin n) : Integrable (fun p : X × X => Q i (mix i.val p)) (μ.prod μ) :=
    (hmix i.val).integrable_comp_of_integrable (hQ i)
  calc
    _ ≤ ∫ p : X × X, ‖f p.1 - f p.2‖ ^ 2 ∂μ.prod μ := by
      rw [integral_prod _ hpInt]
      refine integral_mono_ae
        ((compact_memLp isCompact_Icc hμ (hf.continuous.sub continuous_const)).norm.integrable_sq)
        hpInt.integral_prod_left (ae_of_all _ fun x => ?_)
      have hlp : MemLp (fun y => f x - f y) 2 μ :=
        compact_memLp isCompact_Icc hμ (continuous_const.sub hf.continuous)
      have hh := norm_integral_sq_le hlp
      rw [integral_sub (integrable_const _) ((compact_memLp isCompact_Icc hμ
        hf.continuous).integrable (by norm_num)), integral_const] at hh
      simpa [mean, measureReal_def] using hh
    _ ≤ ∫ p : X × X, (n : ℝ) * δ ^ 2 * ∑ i : Fin n, Q i (mix i.val p) ∂μ.prod μ := by
      exact integral_mono_ae hpInt ((integrable_finsetSum _ fun i _ => hQi i).const_mul _)
        (hp.mono hpair)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hQi i),
        integral_finsetSum _ (fun i _ => hDi i)]
      congr 1
      exact Finset.sum_congr rfl fun i _ =>
        (integrate_preserving (hmix i.val) (hQ i)).trans (hQeq i)


private theorem globalize_box {n : ℕ} {a b : Fin n → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hK : Icc a b ⊆ U) {f : (Fin n → ℝ) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : (Fin n → ℝ) → ℂ, ContDiff ℝ 1 g ∧ ∀ x ∈ Icc a b, g =ᶠ[𝓝 x] f := by
  obtain ⟨W, hW, hKW, hWU⟩ := normal_exists_closure_subset isClosed_Icc hU hK
  obtain ⟨V, hV, hKV, hVW⟩ := normal_exists_closure_subset isClosed_Icc hW hKW
  obtain ⟨c, hc, _, hcs, hc1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hW isClosed_closure hVW
  let g (x : Fin n → ℝ) := c x • f x
  refine ⟨g, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact hc.contDiffAt.smul
        ((hf x hx).contDiffAt (hU.mem_nhds hx) |>.of_le (by simp))
    · have hzero : g =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
          (show x ∈ (closure W)ᶜ from fun h => hx (hWU h))] with y hy
        have hyc : c y = 0 := notMem_support.mp (fun hs => hy (subset_closure (hcs ▸ hs)))
        simp [g, hyc]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · filter_upwards [hV.mem_nhds (hKV hx)] with y hy
    simp [g, (hc1 y).mp (subset_closure hy)]

/-- The squared error after subtracting the Lebesgue mean on a box is bounded
by the dimension times the squared maximal side length and the derivative energy. -/
theorem box_poincare : boxPoincareStatement := by
  intro n
  refine ⟨n, Nat.cast_nonneg _, ?_⟩
  intro a b δ _ h U hU hK f hf
  obtain ⟨g, hg, hfg⟩ := globalize_box hU hK hf
  have hbox : MeasurableSet (box a b) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hae : ∀ᵐ x ∂volume.restrict (box a b), x ∈ Icc a b :=
    (ae_restrict_mem hbox).mono fun x hx =>
      ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2⟩
  have hgf : g =ᵐ[volume.restrict (box a b)] f :=
    hae.mono fun x hx => (hfg x hx).eq_of_nhds
  have hmean : boxMean a b g = boxMean a b f :=
    congrArg ((∏ i, (b i - a i))⁻¹ • ·) (integral_congr_ae hgf)
  have hleft : (∫ x in box a b, ‖g x - boxMean a b g‖ ^ 2) =
      ∫ x in box a b, ‖f x - boxMean a b f‖ ^ 2 := by
    rw [hmean]
    exact integral_congr_ae (hgf.mono fun _ hx => by simp only [hx])
  have hright : (∫ x in box a b, ∑ i : Fin n, ‖boxPartial g i x‖ ^ 2) =
      ∫ x in box a b, ∑ i : Fin n, ‖boxPartial f i x‖ ^ 2 := by
    exact integral_congr_ae (hae.mono fun x hx => by simp only [boxPartial, (hfg x hx).fderiv_eq])
  rw [← hleft, ← hright]
  have hprob := box_probability_bound h hg
  dsimp only at hprob
  have hm : 0 < ∏ i, (b i - a i) :=
    Finset.prod_pos fun i _ => sub_pos.mpr (h i).1
  rw [normalized_box (fun i => (h i).1)] at hprob
  simp only [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le] at hprob
  change (∏ i, (b i - a i))⁻¹ * (∫ x in box a b, ‖g x - boxMean a b g‖ ^ 2) ≤
    (n : ℝ) * δ ^ 2 * ((∏ i, (b i - a i))⁻¹ *
      ∫ x in box a b, ∑ i : Fin n, ‖boxPartial g i x‖ ^ 2) at hprob
  refine le_of_mul_le_mul_left ?_ (inv_pos.mpr hm)
  simpa only [mul_left_comm, mul_comm, mul_assoc] using hprob

end
end LocalUniformity.Eisenstein.ZEnergy
