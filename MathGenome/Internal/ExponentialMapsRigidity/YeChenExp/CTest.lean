import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTest
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit

open Filter Set Metric
open scoped Function Topology NNReal

namespace YeChenExp

open Specs.YeChenExp.CTest
open Specs.YeChenExp.Limits (HolomorphicConvergesOn)
open private approx_of_deriv deriv_ne_zero_of_univalent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit

private theorem chart_bijective {chart : ℂ → ℂ}
    (h : ∃ b a : ℂ, a ≠ 0 ∧ ∀ z, chart z = b + a * z) : Function.Bijective chart := by
  obtain ⟨b, a, ha, he⟩ := h
  constructor
  · intro x y hxy
    rw [he, he] at hxy
    exact mul_left_cancel₀ ha (add_left_cancel hxy)
  · intro y
    refine ⟨a⁻¹ * (y - b), ?_⟩
    rw [he, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    ring

private theorem chart_return {f chart : ℂ → ℂ} (hs : Function.Surjective chart)
    (k : ℕ) (z : ℂ) : chart (returnMap f chart univ k z) = (f^[k]) (chart z) := by
  apply (returnMap_spec (U := univ) (t := k) (Z := z) ?_).2
  obtain ⟨w, hw⟩ := hs ((f^[k]) (chart z))
  exact ⟨mem_univ _, w, mem_univ _, hw⟩

private theorem return_add {f chart : ℂ → ℂ} (h : Function.Bijective chart)
    (m n : ℕ) (z : ℂ) :
    returnMap f chart univ (m + n) z =
      returnMap f chart univ m (returnMap f chart univ n z) := by
  apply h.injective
  simp only [chart_return h.surjective, Function.iterate_add_apply]

private theorem return_differentiable {f chart : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∃ b a : ℂ, a ≠ 0 ∧ ∀ z, chart z = b + a * z) (k : ℕ) :
    Differentiable ℂ (returnMap f chart univ k) := by
  have hs := (chart_bijective h).surjective
  obtain ⟨b, a, ha, he⟩ := h
  have hform : returnMap f chart univ k = fun z => ((f^[k]) (chart z) - b) / a := by
    funext z
    apply (eq_div_iff ha).mpr
    have hv := chart_return (f := f) hs k z
    rw [he (returnMap f chart univ k z)] at hv
    linear_combination hv
  have hd : Differentiable ℂ chart := by
    rw [funext he]
    fun_prop
  rw [hform]
  exact (((hf.iterate k).comp hd).sub_const b).div_const a

private theorem plane_eval {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {G : ℂ → ℂ}
    {a : ι → ℂ} {z : ℂ} (hF : PlaneConverges l F G) (hG : ContinuousAt G z)
    (ha : Tendsto a l (𝓝 z)) : Tendsto (fun i => F i (a i)) l (𝓝 (G z)) := by
  exact tendsto_comp_of_locally_uniform_limit hG ha fun u hu =>
    ⟨closedBall z 1, closedBall_mem_nhds _ zero_lt_one,
      (hF (isCompact_closedBall z 1) (subset_univ _)).2 u hu⟩

private theorem plane_eval_const {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {G : ℂ → ℂ}
    (hF : PlaneConverges l F G) (z : ℂ) : Tendsto (fun i => F i z) l (𝓝 (G z)) :=
  (hF (isCompact_singleton (x := z)) (subset_univ _)).2.tendsto_at (mem_singleton z)

private theorem translation_derivatives {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    {c : ℂ} (hF : PlaneConverges l F (fun z => z - c)) (hhol : ∀ i, Differentiable ℂ (F i)) :
    PlaneConverges l (fun i => deriv (F i)) (fun _ => 1) := by
  have h : HolomorphicConvergesOn l (fun _ => univ) univ F (fun z => z - c) :=
    ⟨⟨isOpen_univ, fun z _ => ((hasDerivAt_id z).sub_const c).differentiableAt⟩,
      Eventually.of_forall fun i => ⟨isOpen_univ, fun z _ => hhol i z⟩, hF⟩
  have he : deriv (fun z : ℂ => z - c) = fun _ => 1 :=
    funext fun z => ((hasDerivAt_id z).sub_const c).deriv
  simpa only [iteratedDeriv_one, he] using
    iteratedDeriv_compactConvergesOn l (fun _ => univ) univ F (fun z => z - c) h 1

private theorem translation_eventually_univalent {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → ℂ} (hhol : ∀ i, Differentiable ℂ (F i))
    (hder : PlaneConverges l (fun i => deriv (F i)) (fun _ => 1)) (R : ℝ) :
    ∀ᶠ i in l, UnivalentOn (ball 0 R) (F i) := by
  have h := Metric.tendstoUniformlyOn_iff.mp
    (hder (isCompact_closedBall 0 R) (subset_univ _)).2 (1 / 2) (by norm_num)
  filter_upwards [h] with i hi
  refine ⟨⟨isOpen_ball, fun z _ => hhol i z⟩, ?_⟩
  let c : ℝ≥0 := 1 / 2
  have hbound (z : ℂ) (hz : z ∈ ball 0 R) : ‖deriv (F i) z - 1‖₊ ≤ c := by
    have hz' := hi z (ball_subset_closedBall hz)
    rw [dist_comm, dist_eq_norm] at hz'
    exact_mod_cast hz'.le
  apply (approx_of_deriv one_ne_zero (convex_ball 0 R) (fun z _ => hhol i z) hbound).injOn
  right
  change (c : ℝ) < ‖((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 1 one_ne_zero) :
    ℂ ≃L[ℂ] ℂ).symm : ℂ →L[ℂ] ℂ)‖⁻¹
  have he : (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 1 one_ne_zero) : ℂ ≃L[ℂ] ℂ)
      = ContinuousLinearEquiv.refl ℂ ℂ := by
    ext z
    simp [ContinuousLinearEquiv.unitsEquivAut_apply]
  rw [he]
  norm_num [c]

private theorem approach_bounded {ι : Type*} (U : Ultrafilter ι) {a : ι → ℂ}
    (ha : ∃ B : ℝ, ∀ᶠ i in U.toFilter, ‖a i‖ ≤ B) :
    ∃ z : ℂ, Tendsto a U.toFilter (𝓝 z) := by
  obtain ⟨B, hB⟩ := ha
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds' (U.map a)
    (by change ∀ᶠ i in U.toFilter, a i ∈ closedBall 0 B
        simpa only [mem_closedBall, dist_zero_right] using hB)
  exact ⟨z, hz⟩

private theorem marked_noncollapse {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    {a : ι → ℂ} {B R₀ : ℝ} (hB : ∀ᶠ i in l, ‖a i‖ ≤ B ∧ ‖F i (a i)‖ ≤ B)
    (huniv : ∀ R : ℝ, ∀ᶠ i in l, UnivalentOn (ball 0 R) (F i))
    (htrap : ∀ R : ℝ, R₀ ≤ R →
      ∀ᶠ i in l, ¬ MapsTo (F i) (closedBall 0 R) (ball 0 R)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in l, η ≤ ‖deriv (F i) (a i)‖ := by
  obtain ⟨_, C, _, hC, htwo⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  let R := max R₀ (max B 0 + 1)
  have hR : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hBR : B + 1 ≤ R := (add_le_add (le_max_left B 0) le_rfl).trans (le_max_right _ _)
  let η := 1 / (C * (2 * R) + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  filter_upwards [hB, huniv (2 * R), htrap R (le_max_left _ _)] with i hBi hu ht
  by_contra! hd
  apply ht
  intro z hz
  have hza : ‖z - a i‖ ≤ 2 * R := by
    have hz' := mem_closedBall.mp hz
    rw [dist_zero_right] at hz'
    exact (norm_sub_le _ _).trans (by linarith [hBi.1])
  have hdiff : ‖F i z - F i (a i)‖ < 1 := by
    by_cases he : z = a i
    · simp [he]
    have har : a i ∈ closedBall 0 ((1 / 2 : ℝ) * (2 * R)) := by
      rw [mem_closedBall, dist_zero_right]
      linarith [hBi.1]
    have hzr : z ∈ closedBall 0 ((1 / 2 : ℝ) * (2 * R)) := by
      convert hz using 2
      ring
    have hb := ((htwo (F i) 0 (2 * R) (by positivity) hu _ har _ hzr).2 (Ne.symm he)).2
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))] at hb
    have h₁ := hb.trans (mul_le_mul_of_nonneg_left hza (by positivity))
    have h₂ : C * ‖deriv (F i) (a i)‖ * (2 * R) < C * η * (2 * R) := by gcongr
    have h₃ : C * η * (2 * R) < 1 := by
      dsimp [η]
      rw [mul_one_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith
    exact lt_trans (h₁.trans_lt h₂) h₃
  rw [mem_ball, dist_zero_right]
  exact (norm_le_norm_sub_add (F i z) (F i (a i))).trans_lt (by linarith [hBi.2])

/-- Koebe's secant estimate on expanding disks makes the error of the marked
affine approximation tend to zero uniformly on each fixed compact set. -/
private theorem marked_affine_limit {ι : Type*} (U : Ultrafilter ι)
    {F : ι → ℂ → ℂ} {a : ι → ℂ} {B D : ℝ} (hD : 0 < D)
    (hB : ∀ᶠ i in U.toFilter, ‖a i‖ ≤ B ∧ ‖F i (a i)‖ ≤ B)
    (hder : ∀ᶠ i in U.toFilter, ‖deriv (F i) (a i)‖ ≤ D)
    (huniv : ∀ R : ℝ, ∀ᶠ i in U.toFilter, UnivalentOn (ball 0 R) (F i)) :
    ∃ b d : ℂ, PlaneConverges U.toFilter F (fun z => b + d * z) := by
  let slope i := deriv (F i) (a i)
  let offset i := F i (a i) - slope i * a i
  have hoff : ∃ M : ℝ, ∀ᶠ i in U.toFilter, ‖offset i‖ ≤ M := by
    refine ⟨B + D * max B 0, ?_⟩
    filter_upwards [hB, hder] with i hi hd
    calc
      ‖offset i‖ ≤ ‖F i (a i)‖ + ‖slope i * a i‖ := norm_sub_le _ _
      _ ≤ B + D * max B 0 := by
        rw [norm_mul]
        exact add_le_add hi.2 (mul_le_mul hd (hi.1.trans (le_max_left _ _))
          (norm_nonneg _) hD.le)
  obtain ⟨b, hb⟩ := approach_bounded U hoff
  obtain ⟨d, hd⟩ := approach_bounded U ⟨D, hder⟩
  obtain ⟨C, hC, hsec⟩ := koebe_halfDiskQuotients
  refine ⟨b, d, fun K hK _ => ⟨Eventually.of_forall fun _ => subset_univ _, ?_⟩⟩
  obtain ⟨S, hS⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let L := max (max S B) 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  have hSL : S ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hBL : B ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let R := 2 * L + 3 * C * (2 * L) * (2 * L) * D / ε + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hLR : L ≤ R / 2 := by
    have hpos : 0 ≤ 3 * C * (2 * L) * (2 * L) * D / ε := by positivity
    dsimp [R]
    linarith
  filter_upwards [hB, hder, huniv R, Metric.tendsto_nhds.mp hb _ (show 0 < ε / 3 by positivity),
    Metric.tendsto_nhds.mp hd _ (show 0 < ε / (3 * L) by positivity)] with i hi hdi hui hbi hsi
  intro z hz
  have hzL : ‖z‖ ≤ L := (by simpa using hS hz : ‖z‖ ≤ S).trans hSL
  have haL : ‖a i‖ ≤ L := hi.1.trans hBL
  have hza : ‖z - a i‖ ≤ 2 * L := (norm_sub_le _ _).trans (by linarith)
  have herr : ‖F i z - (offset i + slope i * z)‖ < ε / 3 := by
    by_cases he : z = a i
    · rw [he]
      have : F i (a i) - (offset i + slope i * a i) = 0 := by dsimp [offset]; ring
      rw [this, norm_zero]
      positivity
    have haR : a i ∈ closedBall (0 : ℂ) (R / 2) := by
      simpa only [mem_closedBall, dist_zero_right] using haL.trans hLR
    have hzR : z ∈ closedBall (0 : ℂ) (R / 2) := by
      simpa only [mem_closedBall, dist_zero_right] using hzL.trans hLR
    have haOpen := closedBall_subset_ball (half_lt_self hR) haR
    have hd0 : slope i ≠ 0 := deriv_ne_zero_of_univalent hui haOpen
    have hza0 : z - a i ≠ 0 := sub_ne_zero.mpr he
    have hq := (hsec (F i) 0 R hR hui _ haR _ hzR).2 (Ne.symm he)
    have heq : F i z - (offset i + slope i * z) =
        (((F i z - F i (a i)) / (z - a i)) / slope i - 1) * (z - a i) * slope i := by
      dsimp [offset]
      field_simp
      ring
    rw [heq, norm_mul, norm_mul]
    calc
      _ ≤ (C * (‖z - a i‖ / R)) * ‖z - a i‖ * D :=
        mul_le_mul (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) hdi (norm_nonneg _) (by positivity)
      _ ≤ (C * ((2 * L) / R)) * (2 * L) * D := by gcongr
      _ < ε / 3 := by
        rw [show C * ((2 * L) / R) * (2 * L) * D = C * (2 * L) * (2 * L) * D / R by ring,
          div_lt_iff₀ hR]
        have hh : (ε / 3) * R = (ε / 3) * (2 * L + 1) + C * (2 * L) * (2 * L) * D := by
          dsimp [R]
          field_simp
          ring
        rw [hh]
        linarith [show 0 < (ε / 3) * (2 * L + 1) by positivity]
  have he : ‖(offset i + slope i * z) - (b + d * z)‖ < 2 * (ε / 3) := by
    have hmul : ‖(slope i - d) * z‖ < ε / 3 := by
      rw [norm_mul]
      have hs' : ‖slope i - d‖ < ε / (3 * L) := by simpa only [dist_eq_norm] using hsi
      calc
        _ ≤ ‖slope i - d‖ * L := mul_le_mul_of_nonneg_left hzL (norm_nonneg _)
        _ < (ε / (3 * L)) * L := mul_lt_mul_of_pos_right hs' hL
        _ = ε / 3 := by field_simp
    have hbb : ‖offset i - b‖ < ε / 3 := by simpa only [dist_eq_norm] using hbi
    rw [show (offset i + slope i * z) - (b + d * z) =
      (offset i - b) + (slope i - d) * z by ring]
    exact (norm_add_le _ _).trans_lt (by linarith)
  rw [dist_comm, dist_eq_norm]
  calc
    _ ≤ ‖F i z - (offset i + slope i * z)‖ + ‖(offset i + slope i * z) - (b + d * z)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (F i z) (offset i + slope i * z) (b + d * z)
    _ < ε := by linarith

private theorem affine_commutes_translation {ι : Type*} {l : Filter ι} [l.NeBot]
    {F P : ι → ℂ → ℂ} {b d : ℂ} (hF : PlaneConverges l F (fun z => b + d * z))
    (hP : PlaneConverges l P (fun z => z + Complex.I))
    (hc : ∀ᶠ i in l, F i (P i 0) = P i (F i 0)) : d = 1 := by
  have h₁ := plane_eval hF (by fun_prop) (plane_eval_const hP 0)
  have h₂ := plane_eval hP (by fun_prop) (plane_eval_const hF 0)
  have he := tendsto_nhds_unique (h₁.congr' hc) h₂
  simp only [zero_add, mul_zero, add_zero] at he
  exact mul_right_cancel₀ Complex.I_ne_zero (by linear_combination he)

theorem intermediate_return_limits : intermediate_return_limits_type := by
  intro ι U f chart p T t β Z h ht
  obtain ⟨hf, _, haff, _, _, _, hp, hT, R₀, htrap⟩ := h
  obtain ⟨htime, B, hB⟩ := ht
  let q i := T i - t i
  let F := planeReturn f chart t
  let G := planeReturn f chart q
  let H := planeReturn f chart T
  let P := planeReturn f chart p
  let Y i := F i (Z i)
  have hchart i := chart_bijective (haff i)
  have hdiff (k : ι → ℕ) (i : ι) :
      Differentiable ℂ (planeReturn f chart k i) := return_differentiable hf (haff i) _
  have hcom : ∀ᶠ i in U.toFilter, H i = G i ∘ F i := by
    filter_upwards [htime] with i hi
    have hsum : q i + t i = T i := Nat.sub_add_cancel hi.2.le
    funext z
    change returnMap f (chart i) univ (T i) z =
      returnMap f (chart i) univ (q i) (returnMap f (chart i) univ (t i) z)
    rw [← hsum, return_add (hchart i)]
  have hHder := translation_derivatives hT (hdiff T)
  have huni (k : ι → ℕ) (hk : ∀ᶠ i in U.toFilter, k i ≤ T i) (R : ℝ) :
      ∀ᶠ i in U.toFilter, UnivalentOn (ball 0 R) (planeReturn f chart k i) := by
    filter_upwards [hk, translation_eventually_univalent (hdiff T) hHder R] with i hi hu
    refine ⟨⟨isOpen_ball, fun z _ => hdiff k i z⟩, fun x hx y hy he => hu.2 hx hy ?_⟩
    have hsum : (T i - k i) + k i = T i := Nat.sub_add_cancel hi
    change returnMap f (chart i) univ (k i) x = returnMap f (chart i) univ (k i) y at he
    change returnMap f (chart i) univ (T i) x = returnMap f (chart i) univ (T i) y
    rw [← hsum, return_add (hchart i), return_add (hchart i), he]
  have hunF := huni t (htime.mono fun _ hi => hi.2.le)
  have hunG := huni q (Eventually.of_forall fun i => Nat.sub_le (T i) (t i))
  have hnotrap (k : ι → ℕ) (hk : ∀ᶠ i in U.toFilter, 1 ≤ k i ∧ k i ≤ T i)
      (R : ℝ) (hR : R₀ ≤ R) :
      ∀ᶠ i in U.toFilter, ¬ MapsTo (planeReturn f chart k i) (closedBall 0 R) (ball 0 R) := by
    filter_upwards [hk, htrap R hR] with i hi hh
    exact hh _ hi.1 hi.2
  have hGmark : ∀ᶠ i in U.toFilter, ‖Y i‖ ≤ B + ‖(β : ℂ) * Complex.I‖ + 1 ∧
      ‖G i (Y i)‖ ≤ B + ‖(β : ℂ) * Complex.I‖ + 1 := by
    have hnear := Metric.tendstoUniformlyOn_iff.mp
      (hT (isCompact_closedBall 0 B) (subset_univ _)).2 1 zero_lt_one
    filter_upwards [hB, hnear, hcom] with i hi hn hc
    refine ⟨hi.2.trans (by linarith [norm_nonneg ((β : ℂ) * Complex.I)]), ?_⟩
    change ‖(G i ∘ F i) (Z i)‖ ≤ _
    rw [← hc]
    have hn' := hn (Z i) (by simpa only [mem_closedBall, dist_zero_right] using hi.1)
    rw [dist_comm, dist_eq_norm] at hn'
    exact (norm_le_norm_sub_add _ (Z i - (β : ℂ) * Complex.I)).trans
      (by linarith [norm_sub_le (Z i) ((β : ℂ) * Complex.I)])
  obtain ⟨ηF, hηF, hlF⟩ := marked_noncollapse hB hunF
    (hnotrap t (htime.mono fun _ hi => ⟨hi.1, hi.2.le⟩))
  obtain ⟨ηG, hηG, hlG⟩ := marked_noncollapse hGmark hunG
    (hnotrap q (htime.mono fun i hi => ⟨Nat.sub_pos_of_lt hi.2, Nat.sub_le _ _⟩))
  have hprod : ∀ᶠ i in U.toFilter, ‖deriv (G i) (Y i)‖ * ‖deriv (F i) (Z i)‖ ≤ 2 := by
    have hn := Metric.tendstoUniformlyOn_iff.mp
      (hHder (isCompact_closedBall 0 B) (subset_univ _)).2 1 zero_lt_one
    filter_upwards [hB, hcom, hn] with i hi hc hd
    have hchain : deriv (H i) (Z i) = deriv (G i) (Y i) * deriv (F i) (Z i) := by
      rw [hc]
      exact ((hdiff q i (Y i)).hasDerivAt.comp (Z i) (hdiff t i (Z i)).hasDerivAt).deriv
    have hd' := hd (Z i) (by simpa only [mem_closedBall, dist_zero_right] using hi.1)
    rw [dist_comm, dist_eq_norm] at hd'
    rw [← norm_mul, ← hchain]
    apply (norm_le_norm_sub_add _ (1 : ℂ)).trans
    change ‖deriv (H i) (Z i) - 1‖ < 1 at hd'
    rw [norm_one]
    linarith
  have huF : ∀ᶠ i in U.toFilter, ‖deriv (F i) (Z i)‖ ≤ 2 / ηG := by
    filter_upwards [hlG, hprod] with i hg hi
    exact (le_div_iff₀ hηG).mpr (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans hi)
  have huG : ∀ᶠ i in U.toFilter, ‖deriv (G i) (Y i)‖ ≤ 2 / ηF := by
    filter_upwards [hlF, hprod] with i hf' hi
    exact (le_div_iff₀ hηF).mpr ((mul_le_mul_of_nonneg_left hf' (norm_nonneg _)).trans hi)
  obtain ⟨b, d, hF⟩ := marked_affine_limit U (div_pos (by norm_num) hηG) hB huF hunF
  obtain ⟨c, e, hG⟩ := marked_affine_limit U (div_pos (by norm_num) hηF) hGmark huG hunG
  have hcomm (k : ι → ℕ) : ∀ᶠ i in U.toFilter,
      planeReturn f chart k i (P i 0) = P i (planeReturn f chart k i 0) := by
    apply Eventually.of_forall
    intro i
    change returnMap f (chart i) univ (k i) (returnMap f (chart i) univ (p i) 0) = _
    rw [← return_add (hchart i), Nat.add_comm, return_add (hchart i)]
  have hd := affine_commutes_translation hF hp (hcomm t)
  have he := affine_commutes_translation hG hp (hcomm q)
  have hF' : PlaneConverges U.toFilter F (fun z => z + b) := by simpa [hd, add_comm] using hF
  have hG' : PlaneConverges U.toFilter G (fun z => z + c) := by simpa [he, add_comm] using hG
  have hc : c = -(β : ℂ) * Complex.I - b := by
    have hcomp := plane_eval hG' (by fun_prop) (plane_eval_const hF' 0)
    have heq : ∀ᶠ i in U.toFilter, G i (F i 0) = H i 0 :=
      hcom.mono fun i hi => (congrFun hi 0).symm
    have hv := tendsto_nhds_unique (hcomp.congr' heq) (plane_eval_const hT 0)
    simp only [zero_add, zero_sub] at hv
    linear_combination hv
  refine ⟨b, hF', ?_⟩
  rw [show (fun w : ℂ => w - (β : ℂ) * Complex.I - b) = (fun w => w + c) by
    funext w
    rw [hc]
    ring]
  exact hG'

private theorem nonnegative_of_approx {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → ℝ} {a b : ℝ} (hf : Tendsto f l (𝓝 b))
    (h : ∀ δ > (0 : ℝ), ∀ᶠ i in l, a - δ ≤ f i) : a ≤ b := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hb := ge_of_tendsto hf (h δ hδ)
  linarith

theorem intermediate_return_test : intermediate_return_test_type := by
  intro ι U f chart p T t β Z YT Yt ε h ht htest
  obtain ⟨v, hv, hcomp⟩ := intermediate_return_limits U f chart p T t β Z h ht
  obtain ⟨hε, hYT, hYt, htest⟩ := htest
  have h₁ : Tendsto Yt U.toFilter (𝓝 (-v)) := by
    have hYt' : (fun i => planeReturn f chart (fun i => T i - t i) i (YT i)) =ᶠ[U.toFilter] Yt :=
      hYt.mono fun _ hi => hi.symm
    have ht' := (plane_eval hcomp (by fun_prop) hYT).congr' hYt'
    simpa only [sub_self, zero_sub] using ht'
  have h₂ : Tendsto (fun i => planeReturn f chart t i 0) U.toFilter (𝓝 v) := by
    simpa only [zero_add] using plane_eval_const hv 0
  have hnorm : 1 ≤ ‖v‖ := by
    simpa only [norm_neg] using nonnegative_of_approx h₁.norm (fun δ hδ =>
      (htest δ hδ).mono fun _ hi => hi.1)
  have hre₁ : 0 ≤ ε * (-v).re := nonnegative_of_approx
    (tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp h₁))
    (fun δ hδ => (htest δ hδ).mono fun _ hi => by simpa only [zero_sub, Function.comp_apply] using hi.2.1)
  have hre₂ : 0 ≤ ε * v.re := nonnegative_of_approx
    (tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp h₂))
    (fun δ hδ => (htest δ hδ).mono fun _ hi => by simpa only [zero_sub, Function.comp_apply] using hi.2.2)
  have hre : v.re = 0 := by
    rcases hε with hε | hε <;> rw [hε, Complex.neg_re] at hre₁ <;> rw [hε] at hre₂ <;> linarith
  have heq : v = (v.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hre]
  rw [heq] at hv hcomp hnorm
  exact ⟨v.im, by simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using hnorm,
    hv, hcomp⟩

theorem intermediate_return_condition : intermediate_return_condition_type := by
  intro ι U f chart p T β h htest t Z ht
  obtain ⟨YT, Yt, ε, hmarks⟩ := htest t Z ht
  obtain ⟨θ, hθ, hlim, _⟩ := intermediate_return_test U f chart p T t β Z YT Yt ε h ht hmarks
  exact ⟨θ, hθ, hlim⟩

end YeChenExp
