import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeightedSeries
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PeetreGrowth
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import MathGenome.Internal.FourierSobolev.P102.U4.SchwartzRestriction

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open P102.Specs.U3 (Euclidean Test WeakTempered)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.ScaledKernels
open Specs.JointAnalysis.AN11.Peetre Specs.JointAnalysis.AN11.WeightedSeries
open AN06.Fourier hiding Euclidean
namespace JointAnalysis.AN11.WeightedSeries
variable {d : ℕ} {a : Axis d}

private lemma of_bound (v : ℕ → WeakTempered d) (P : Seminorm ℂ (Test d))
    (hP : Continuous P) (h : ∀ j : ℕ, ∀ η : Test d, ‖v j η‖ ≤ ((2 : ℝ)^j)⁻¹ * P η) :
    Converges v := by
  have hg : HasSum (fun j : ℕ => ((2 : ℝ)^j)⁻¹) 2 := by
    simpa only [inv_pow, show (1 - (2 : ℝ)⁻¹)⁻¹ = 2 by norm_num] using
      hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have hs (η : Test d) : Summable (fun j => v j η) :=
    .of_norm_bounded (hg.mul_right (P η)).summable (fun j => h j η)
  let L : Test d →ₗ[ℂ] ℂ :=
    { toFun := fun η => ∑' j, v j η
      map_add' := fun x y => by simp only [map_add, (hs x).tsum_add (hs y)]
      map_smul' := fun c x => by simp only [map_smul, RingHom.id_apply, (hs x).tsum_const_smul] }
  have hc : Continuous L := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun x => norm_nonneg _) (fun x =>
      (hs x).hasSum.norm_le_of_bounded (hg.mul_right (P x)) (fun j => h j x))
      (by simpa using (hP.tendsto 0).const_mul 2)
  exact ⟨⟨P,hP,h⟩, (⟨L,hc⟩ : Test d →L[ℂ] ℂ), fun η => (hs η).hasSum⟩

private def Growth (u : ℕ → WeakTempered d) :=
  ∃ (b : ℝ) (P : Seminorm ℂ (Test d)), Continuous P ∧ ∀ j : ℕ, ∀ η : Test d,
    ‖u j η‖ ≤ ((2 : ℝ)^j)^b * P η

private lemma filtered (ha : Valid a) (u : ℕ → WeakTempered d) (hu : Growth u)
    (ψ : ℕ → Symbol d) (m : Symbol d) (hm : ∀ᶠ x in 𝓝 0, m.val x = 0)
    (he : ∀ j, ψ (j+1) = rescale a (j+1) m) :
    Converges (fun j => block ψ j (u j)) := by
  obtain ⟨b,P,hP,H⟩ := hu
  obtain ⟨N,hN⟩ := exists_nat_gt (b+1)
  obtain ⟨q,hq,h⟩ := ScaledKernels.rapid ha m hm P hP N
  let L : Test d →L[ℂ] ℂ := block ψ 0 (u 0)
  let R := (normSeminorm ℂ ℂ).comp L.toLinearMap
  apply of_bound _ (R + q) (L.continuous.norm.add hq)
  intro j η
  rw [add_apply]
  cases j with
  | zero =>
    rw [pow_zero, inv_one, one_mul]
    exact le_add_of_nonneg_right (apply_nonneg q η)
  | succ j =>
    rw [(ScaledKernels.action ψ (u _) _).2.1, he]
    refine (H _ _).trans ((mul_le_mul_of_nonneg_left (h _ _) (by positivity)).trans ?_)
    rw [← mul_assoc, ← div_eq_mul_inv]
    apply mul_le_mul _ (le_add_of_nonneg_left (apply_nonneg R η)) (apply_nonneg q η) (by positivity)
    rw [← Real.rpow_natCast ((2 : ℝ)^(j+1)) N, ← Real.rpow_sub (by positivity), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)

private lemma components {w : Euclidean d → ℝ} {s : ℝ} {p q : ℝ≥0∞}
    (hp : 0 < p) (hq : 0 < q) {u : ℕ → WeakTempered d} {g : ℕ → Euclidean d → ℂ}
    (hg : ∀ j, Represents (u j) (g j))
    (hs : bSize w s p q g < ∞ ∨ (p < ∞ ∧ fSize w s p q g < ∞)) :
    ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ j, MemLp (g j) p (spatial w p) ∧
      eLpNorm (g j) p (spatial w p) ≤ ENNReal.ofReal (((2 : ℝ)^j)^(-s)) * M := by
  have hmeas (j) : AEStronglyMeasurable (g j) (spatial w p) :=
    (hg j).choose.1.continuous.aestronglyMeasurable
  obtain ⟨M,hM,H⟩ : ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ j, factor s j * eLpNorm (g j) p (spatial w p) ≤ M := by
    rcases hs with h|⟨_,h⟩
    · refine ⟨_,h,fun j => ?_⟩
      simpa [bSize] using enorm_le_eLpNorm_count
        (fun i => factor s i * eLpNorm (g i) p (spatial w p)) j hq.ne'
    · refine ⟨_,h,fun j => ?_⟩
      rw [← eLpNorm_enorm _ (hmeas j), ← eLpNorm_const_mul_ennreal_of_pos hp]
      unfold fSize
      apply eLpNorm_mono_enorm (aemeasurable_const.mul (hmeas j).enorm |>.aestronglyMeasurable)
      intro x
      simpa using enorm_le_eLpNorm_count (fun i => factor s i * ‖g i x‖ₑ) j hq.ne'
  refine ⟨M,hM,fun j => ?_⟩
  have he : ENNReal.ofReal (((2 : ℝ)^j)^(-s)) * factor s j = 1 := by
    unfold factor
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hl := mul_le_mul_right (H j) (ENNReal.ofReal (((2 : ℝ)^j)^(-s)))
  rw [← mul_assoc, he, one_mul] at hl
  exact ⟨hl.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM), hl⟩

private lemma pairing_growth {u : ℕ → WeakTempered d} {g : ℕ → Euclidean d → ℂ}
    (hg : ∀ j, Represents (u j) (g j)) (b t : ℝ) (K : ℝ≥0∞) (hK : K < ∞)
    (h : ∀ j : ℕ, ∀ᵐ x, ‖g j x‖ₑ ≤
      ENNReal.ofReal (((2 : ℝ)^j)^b * (1 + ‖x‖^2)^t) * K) : Growth u := by
  let W := fun x : Euclidean d => ((1 + ‖x‖^2)^t : ℝ)
  have hw : (Complex.ofReal ∘ W).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow _ t)
  let A := SchwartzMap.smulLeftCLM ℂ (Complex.ofReal ∘ W)
  let L := (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (Euclidean d))).comp A
  refine ⟨b,K.toNNReal • (normSeminorm ℂ _).comp L.toLinearMap,
    continuous_const.mul L.continuous.norm,fun j η => ?_⟩
  obtain ⟨hr,he⟩ := hg j
  rw [← he, Tempered.regularFunction_apply]
  change _ ≤ _ * (K.toReal * ‖(A η).toLp 1 volume‖)
  have heq : ‖(A η).toLp 1 volume‖ = ∫ x, ‖A η x‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [(A η).coeFn_toLp 1 volume] with x hx using congrArg norm hx
  rw [heq, ← mul_assoc, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((A η).integrable.norm.const_mul _)
  filter_upwards [h j] with x hx
  have H := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK).ne hx
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), toReal_enorm] at H
  change _ ≤ _ * ‖SchwartzMap.smulLeftCLM ℂ _ η x‖
  rw [SchwartzMap.smulLeftCLM_apply_apply hw, norm_smul, Function.comp_apply,
    Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ W x by unfold W; positivity), norm_mul]
  exact (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans (by unfold W; exact le_of_eq (by ring))


variable [NeZero d]

private lemma array_growth (ha : Valid a) {w : Euclidean d → ℝ} (hw : Allowed a w)
    {s : ℝ} {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) (C : ℝ)
    {u : ℕ → WeakTempered d} {g : ℕ → Euclidean d → ℂ}
    (hg : ∀ j, Represents (u j) (g j))
    (hu : ∀ j, Supported (u j) {ξ | rho a ξ ≤ C * 2^j})
    (hs : bSize w s p q g < ∞ ∨ (p < ∞ ∧ fSize w s p q g < ∞)) : Growth u := by
  obtain ⟨M,hM,H⟩ := components hp hq hg hs
  by_cases ht : p = ∞
  · subst p
    apply pairing_growth hg (-s) 0 M hM
    intro j
    have hh := (H j).2
    simp only [spatial, ite_true, eLpNorm_exponent_top (hg j).choose.1.continuous.aestronglyMeasurable] at hh
    filter_upwards [ae_le_eLpNormEssSup (f := g j)] with x hx
    simpa using hx.trans hh
  simp only [spatial, ite_eq_right ht] at H
  obtain ⟨l,hl⟩ := Diagonal.membership hw
  have hp' := ENNReal.toReal_pos hp.ne' ht
  have hl' : 1 < l := hl.1
  obtain ⟨r,hr,hrr⟩ := exists_between (lt_min (show (0:ℝ) < 1 by norm_num)
    (div_pos hp' (zero_lt_one.trans hl')))
  obtain ⟨hr1,hrl⟩ := lt_min_iff.mp hrr
  have hrp := hrl.trans_le (div_le_self hp'.le hl'.le)
  have hw' : Ah a (p.toReal / r) w := Diagonal.persistent hl ((le_div_iff₀ hr).mpr (by
    rw [mul_comm]; exact ((lt_div_iff₀ (zero_lt_one.trans hl')).mp hrl).le))
  let t := Q a / r
  have ht0 : 0 ≤ t := div_nonneg (Finset.sum_nonneg fun i _ => zero_le_one.trans (ha i)) hr.le
  obtain ⟨_,D,_,hD,h⟩ := Peetre.growth ha hr hr1 hrp hw' C (t+1) (lt_add_one _)
  rw [ENNReal.ofReal_toReal ht] at h
  apply pairing_growth hg (t + -s) t (D * ENNReal.ofReal ((3:ℝ)^t) * M)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top) hM)
  intro j
  filter_upwards with x
  have hx : rho a x ≤ 1 + ‖x‖^2 := by
    apply ciSup_le
    intro i
    have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact (Real.rpow_le_rpow (abs_nonneg _) (show |x i| ≤ 1 + ‖x‖^2 by
      nlinarith [sq_nonneg (‖x‖-1)]) (div_nonneg zero_le_one (zero_le_one.trans (ha i)))).trans
        (Real.rpow_le_self_of_one_le (by simp) (div_le_self zero_le_one (ha i)))
  have hx0 : 0 ≤ rho a x := (Real.rpow_nonneg (abs_nonneg _) _).trans
    (le_ciSup (Set.finite_range (fun i => |x i| ^ (1/a i))).bddAbove (0 : Fin d))
  refine (h j _ (hu j) _ (hg j) (H j).1 x).2.2.trans ?_
  refine (mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity : 0 ≤ 2 + rho a x)
      (show 2 + rho a x ≤ 3 * (1 + ‖x‖^2) by nlinarith) ht0) (by positivity))) D) (H j).2).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity), Real.rpow_add (by positivity)]
  change D * ENNReal.ofReal (((2:ℝ)^j)^t * _) * _ ≤ _
  repeat rw [ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by ac_rfl)

private lemma annulus (ha : Valid a) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ m : Symbol d, (∀ᶠ x in 𝓝 0, m.val x = 0) ∧
      ∀ x, rho a x ≤ C → c ≤ rho a x → ∀ᶠ y in 𝓝 x, m.val y = 1 := by
  obtain ⟨χ,hχ⟩ := ScaledKernels.cutoff ha C
  have hnear : ∀ᶠ x in 𝓝 (0 : Euclidean d), rho a x < c := by
    have h : box a 0 c ∈ 𝓝 (0 : Euclidean d) := by
      unfold box
      simp only [Set.ofPred_forall]
      apply Filter.iInter_mem.mpr
      intro i
      have hp := Real.rpow_pos_of_pos hc (a i)
      exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).continuousAt
        (Ioo_mem_nhds (sub_lt_self _ hp) (lt_add_of_pos_right _ hp))
    rw [← Diagonal.ball ha _ hc] at h
    simpa only [Set.mem_ofPred_eq,sub_zero] using (eventually_mem_set.mpr h)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hnear
  let f : ContDiffBump (0 : Euclidean d) := ⟨δ/4,δ/2,by positivity,by linarith⟩
  let n : Symbol d := ⟨Complex.ofReal ∘ f, Complex.ofRealCLM.contDiff.comp f.contDiff,
    f.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  refine ⟨⟨χ.val - χ.val*n.val, χ.property.1.sub (χ.property.1.mul n.property.1),
    χ.property.2.sub χ.property.2.mul_right⟩, ?_, ?_⟩
  · filter_upwards [f.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self f.rIn_pos)] with x hx
    change f x = 1 at hx
    change χ.val x - χ.val x * (f x : ℂ) = 0
    simp [hx]
  intro x hx hl
  have hd : δ ≤ dist x 0 := le_of_not_gt (fun e => (h e).not_ge hl)
  filter_upwards [((continuous_id.dist continuous_const).continuousAt (x := x)).eventually
    (lt_mem_nhds (show δ/2 < dist x 0 by linarith)) ,hχ x hx] with y hy hy'
  change χ.val y - χ.val y * (f y : ℂ) = 1
  have hz : f y = 0 := f.zero_of_le_dist (le_of_lt hy)
  simp [hy',hz]

theorem synthesis : synthesisType := by
  intro d hd a ha w hw s p q hp hq c C hc _ u g hg hu hs
  have hb (j) : Supported (u j) {ξ | rho a ξ ≤ C * 2^j} :=
    fun η h => hu j η (fun ξ hξ => h ξ hξ.1)
  have H := array_growth ha hw hp hq C hg hb hs
  constructor
  · obtain ⟨χ,hχ⟩ := ScaledKernels.cutoff ha C
    obtain ⟨m,hm,h⟩ := annulus ha hc C
    let ψ : ℕ → Symbol d
      | 0 => rescale a 0 χ
      | j+1 => rescale a (j+1) m
    have he : (fun j => block ψ j (u j)) = u := by
      funext j
      cases j with
      | zero => exact ScaledKernels.reproduce ha C 0 χ hχ _ (hb 0)
      | succ j =>
        let n := rescale a (j+1) m
        change Tempered.multiplier n.val _ = _
        rw [Tempered.multiplier_apply, ContinuousLinearEquiv.symm_apply_eq]
        ext φ
        rw [Tempered.multiply_apply, ← sub_eq_zero, ← map_sub]
        apply hu
        intro x hx
        let t := (2 : ℝ)^(j+1)
        have ht : 0 < t := by unfold t; positivity
        have h1 : rho a (dilation a t⁻¹ x) ≤ C := by
          rw [Diagonal.homogeneous ha (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_comm t]
          exact hx.1
        have h2 : c ≤ rho a (dilation a t⁻¹ x) := by
          rw [Diagonal.homogeneous ha (inv_pos.mpr ht), le_inv_mul_iff₀ ht, mul_comm t]
          exact hx.2 (Nat.succ_ne_zero _)
        have hn : n.val.HasTemperateGrowth :=
          (n.property.2.toSchwartzMap n.property.1).hasTemperateGrowth
        filter_upwards [((dilation a t⁻¹).continuous_of_finiteDimensional.tendsto x).eventually
          (h _ h1 h2)] with y hy
        change SchwartzMap.smulLeftCLM ℂ n.val φ y - φ y = 0
        change n.val y = 1 at hy
        rw [Tempered.schwartzMultiply_apply hn, hy, one_mul, sub_self]
    exact he ▸ filtered ha u H ψ m hm (fun _ => rfl)
  · rintro ψ ⟨m,hm,he⟩
    exact filtered ha u H ψ m hm he

omit [NeZero d] in
private lemma profile {φ : ℕ → Symbol d} (h : Admissible a φ) :
    ∃ m : Symbol d, (∀ᶠ x in 𝓝 0, m.val x = 0) ∧
      ∀ j, φ (j+1) = rescale a (j+1) m := by
  rcases h with ⟨χ,hχ,rfl⟩ | ⟨m,hm,he,_⟩
  · let e : Euclidean d ≃ₗ[ℝ] Euclidean d :=
      { dilation a 2 with
        invFun := dilation a (2:ℝ)⁻¹
        left_inv := ScaledKernels.dilate_cancel a (by norm_num)
        right_inv := by
          intro x
          simpa using ScaledKernels.dilate_cancel a (t := (2:ℝ)⁻¹) (by norm_num) x }
    let n : Symbol d := ⟨χ.val ∘ dilation a 2,
      χ.property.1.comp (dilation a 2).toContinuousLinearMap.contDiff,
      χ.property.2.comp_homeomorph e.toContinuousLinearEquiv.toHomeomorph⟩
    refine ⟨⟨χ.val - n.val,χ.property.1.sub n.property.1,χ.property.2.sub n.property.2⟩,?_,?_⟩
    · have ht : Tendsto (dilation a 2) (𝓝 0) (𝓝 0) := by
        simpa using ((dilation a 2).continuous_of_finiteDimensional.tendsto 0)
      filter_upwards [hχ,ht.eventually hχ] with x hx hy
      change χ.val x - χ.val (dilation a 2 x) = 0
      rw [hx,hy,sub_self]
    intro j
    apply Subtype.ext
    funext x
    change χ.val _ - χ.val (dilation a ((2:ℝ)^j)⁻¹ x) =
      χ.val (dilation a ((2:ℝ)^(j+1))⁻¹ x) -
        χ.val (dilation a 2 (dilation a ((2:ℝ)^(j+1))⁻¹ x))
    apply congrArg (fun z => χ.val (dilation a ((2:ℝ)^(j+1))⁻¹ x) - χ.val z)
    ext i
    change ((2:ℝ)^j)⁻¹ ^ a i * x i =
      (2:ℝ)^a i * (((2:ℝ)^(j+1))⁻¹ ^ a i * x i)
    rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity), pow_succ,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  · exact ⟨m,hm,he⟩

open private contraction from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ScaledKernels

omit [NeZero d] in
private lemma compact_resolution (ha : Valid a) {φ : ℕ → Symbol d} (hφ : Admissible a φ)
    (u : WeakTempered d) (η : Test d) (hc : HasCompactSupport η) :
    HasSum (fun j => block φ j u (schwartzFourier d η)) (u (schwartzFourier d η)) := by
  obtain ⟨m,hm,he⟩ := profile hφ
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hm
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  have ht : Tendsto (fun j : ℕ => ((2:ℝ)^j)⁻¹ * R) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).mul_const R
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  let s := Finset.range (N+1)
  let f := fun j => SchwartzMap.smulLeftCLM ℂ (φ j).val η
  have hf (j) (x) : f j x = (φ j).val x * η x :=
    Tempered.schwartzMultiply_apply
      (show (φ j).val.HasTemperateGrowth from
        ((φ j).property.2.toSchwartzMap (φ j).property.1).hasTemperateGrowth) η x
  have hz (j) (hj : j ∉ s) (x) : (φ j).val x * η x = 0 := by
    by_cases hx : η x = 0
    · rw [hx,mul_zero]
    simp only [s,Finset.mem_range,not_lt] at hj
    cases j with
    | zero => omega
    | succ k =>
      rw [he]
      apply mul_eq_zero_of_left
      apply h
      rw [dist_zero_right]
      let L := (dilation a ((2:ℝ)^(k+1))⁻¹).toContinuousLinearMap
      exact (L.le_opNorm x).trans_lt ((mul_le_mul
        (contraction ha (one_le_pow₀ (by norm_num))) (hR x (subset_tsupport η hx))
          (norm_nonneg _) (by positivity)).trans_lt (hN _ (by omega)))
  have heq : ∑ j ∈ s, f j = η := by
    ext x : 1
    rw [sum_apply]
    simp_rw [hf]
    exact (hasSum_sum_of_ne_finset_zero (s := s) (f := fun j => (φ j).val x * η x)
      (fun j hj => hz j hj x)).unique (by simpa using (Diagonal.partition ha hφ x).mul_right (η x))
  have hb (j) : block φ j u (schwartzFourier d η) = Tempered.fourier d u (f j) := by
    rw [(ScaledKernels.action φ u j).2.1, transposeFilter,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  simp_rw [hb]
  have hs : HasSum (fun j => Tempered.fourier d u (f j))
      (∑ j ∈ s, Tempered.fourier d u (f j)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hzero : f j = 0 := by
      ext x : 1
      rw [hf, hz j hj]
      rfl
    rw [hzero,map_zero]
  rw [← map_sum,heq] at hs
  exact hs

theorem resolution : resolutionType := by
  intro d hd a ha φ hφ u η
  obtain ⟨m,hm,he⟩ := profile hφ
  let L : Test d →L[ℂ] ℂ := u
  have h : Growth (fun _ => u) := by
    refine ⟨0,(normSeminorm ℂ ℂ).comp L.toLinearMap,L.continuous.norm,fun j x => ?_⟩
    rw [Real.rpow_zero,one_mul]
    exact le_rfl
  obtain ⟨v,hv⟩ := (filtered ha _ h φ m hm he).2
  have eq : Tempered.fourier d v = Tempered.fourier d u := by
    apply DFunLike.coe_injective
    apply (P102.U4.testToSchwartz_denseRange d ℂ).equalizer
      (Tempered.fourier d v).continuous (Tempered.fourier d u).continuous
    funext x
    exact (hv _).unique (compact_resolution ha hφ u (P102.U4.testToSchwartz d ℂ x)
      x.hasCompactSupport)
  have hs := hv η
  rw [(Tempered.fourier d).injective eq] at hs
  exact hs

end JointAnalysis.AN11.WeightedSeries
