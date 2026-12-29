import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GUnconditionalLogs
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBodyPolar
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GVolumeInterior
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.TautoSet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace A056.Geometry.LogBody
variable {n : ℕ} {K : Set (E n)}

private lemma flip_apply (s : Fin n → Bool) (x : E n) (i : Fin n) :
    flipSigns s x i = if s i then -x i else x i := rfl

private lemma flip_twice (s : Fin n → Bool) (x : E n) :
    flipSigns s (flipSigns s x) = x := by
  ext i
  simp only [flip_apply]
  split <;> simp

lemma Unconditional.interior_mem (hu : Unconditional K) (s : Fin n → Bool)
    {x : E n} (hx : x ∈ interior K) : flipSigns s x ∈ interior K := by
  have hc : Continuous (flipSigns s) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    by_cases h : s i <;> simp [h] <;> fun_prop
  apply interior_maximal (t := flipSigns s ⁻¹' interior K) _ (isOpen_interior.preimage hc)
  · simpa [mem_preimage, flip_twice] using hx
  · intro z hz
    simpa [flip_twice] using hu s _ (interior_subset (show flipSigns s z ∈ interior K from hz))

lemma all_flips (h : ∀ i : Fin n, ∀ x ∈ K, flipSigns (fun j => decide (j = i)) x ∈ K) :
    Unconditional K := by
  intro s x hx
  have aux (t : Finset (Fin n)) : flipSigns (fun j => decide (j ∈ t)) x ∈ K := by
    induction t using Finset.induction_on with
    | empty =>
      convert hx using 1
      ext i
      simp [flip_apply]
    | @insert i t hi ih =>
      convert h i _ ih using 1
      ext j
      by_cases e : j = i <;> simp [flip_apply, e, hi]
  convert aux (Finset.univ.filter fun i => s i) using 1
  simp

lemma Unconditional.zero_mem (hu : Unconditional K) (hv : Convex ℝ K)
    (hne : (interior K).Nonempty) : 0 ∈ interior K := by
  obtain ⟨x,hx⟩ := hne
  have h := hu.interior_mem (fun _ => true) hx
  have e : flipSigns (fun _ => true) x = -x := by ext; simp [flip_apply]
  rw [e] at h
  simpa using hv.interior hx h (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)

lemma Unconditional.polar (hu : Unconditional K) : Unconditional (diamondPolar K) := by
  intro s x hx y hy
  have e : ⟪flipSigns s x, y⟫ = ⟪x, flipSigns s y⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [flip_apply]
    split <;> simp
  rw [e]
  exact hx _ (hu s y hy)

lemma Unconditional.decrease (hu : Unconditional K) (hv : Convex ℝ K)
    {x y : E n} (hx : x ∈ interior K) (hy : ∀ i, 0 < y i) (hle : ∀ i, y i ≤ x i) :
    y ∈ interior K := by
  let z (t : Finset (Fin n)) : E n := WithLp.toLp 2 fun j => if j ∈ t then y j else x j
  have aux (t : Finset (Fin n)) : z t ∈ interior K := by
    induction t using Finset.induction_on with
    | empty => simpa [z] using hx
    | @insert i t hi ih =>
      have hp := (hy i).trans_le (hle i)
      let b := (x i - y i) / (2 * x i)
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (hle i)) (by positivity)
      have h1 : 0 ≤ 1 - b := sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2 * x i)).2
        (by linarith [hy i]))
      have eq : z (insert i t) = (1-b) • z t + b • flipSigns (fun j => decide (j = i)) (z t) := by
        ext j
        by_cases e : j = i
        · subst j
          simp [z, flip_apply, hi, b]
          field_simp
          ring
        · by_cases hj : j ∈ t <;> simp [z, flip_apply, e, hj]
          <;> ring
      rw [eq]
      exact hv.interior ih (hu.interior_mem _ ih) h1 hb (by ring)
  simpa [z] using aux Finset.univ

private lemma contExp : Continuous (coordExp (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (PiLp.continuous_apply 2 _ i).rexp)

private lemma posSet : {x | 0 < density K x} = coordExp ⁻¹' interior K := by
  ext x
  simp only [density, mem_ofPred_eq, indicator]
  split <;> simp_all [Real.exp_pos]

private lemma dn (x : E n) : 0 ≤ density K x :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x

private lemma dm : Measurable (density K) := by
  apply Measurable.indicator _ (isOpen_interior.preimage contExp).measurableSet
  exact (Real.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
    PiLp.continuous_apply 2 _ i)).measurable

private lemma weighted {L T : Set (E n)} (x y : E n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : coordExp x ∈ interior K → coordExp y ∈ interior L →
      coordExp (a • x + b • y) ∈ interior T) :
    density K x ^ a * density L y ^ b ≤ density T (a • x + b • y) := by
  by_cases hx : coordExp x ∈ interior K
  · by_cases hy : coordExp y ∈ interior L
    · unfold density
      rw [indicator_of_mem (mem_preimage.mpr hx), indicator_of_mem (mem_preimage.mpr hy),
        indicator_of_mem (mem_preimage.mpr (h hx hy)), ← Real.exp_mul, ← Real.exp_mul,
        ← Real.exp_add]
      simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
    · rw [show density L y = 0 from indicator_of_notMem (show y ∉ coordExp ⁻¹' interior L from hy) _, Real.zero_rpow hb.ne', mul_zero]
      exact dn _
  · rw [show density K x = 0 from indicator_of_notMem (show x ∉ coordExp ⁻¹' interior K from hx) _, Real.zero_rpow ha.ne', zero_mul]
    exact dn _

private lemma regular (hc : IsCompact K) (hv : Convex ℝ K) (hu : Unconditional K)
    (hz : 0 ∈ interior K) (hi : Integrable (density K)) : Regular (density K) := by
  refine ⟨dn, hi, ?_, ?_, ?_, ?_, ?_⟩
  · rw [posSet]
    exact isOpen_interior.preimage contExp
  · rw [posSet]
    have ht : Tendsto (fun r : ℝ => WithLp.toLp 2 (fun _ : Fin n => r)) (𝓝[>] 0) (𝓝 (0 : E n)) := by
      have h : Continuous (fun r : ℝ => WithLp.toLp 2 (fun _ : Fin n => r)) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
      exact (h.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨r,hr,h⟩ := (eventually_mem_nhdsWithin.and
      (ht.eventually (isOpen_interior.eventually_mem hz))).exists
    refine ⟨WithLp.toLp 2 (fun _ => Real.log r), ?_⟩
    simpa [coordExp, Real.exp_log (show 0 < r from hr)] using h
  · rw [posSet]
    apply ContinuousOn.congr (f := fun x : E n => Real.exp (∑ i, x i))
    · exact (Real.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
        PiLp.continuous_apply 2 _ i)).continuousOn
    · exact fun _ hx => indicator_of_mem hx _
  · intro x y a b ha hb hab
    apply weighted x y ha hb
    intro hx hy
    apply hu.decrease hv (hv.interior hx hy ha.le hb.le hab) (fun i => Real.exp_pos _)
    intro i
    exact convexOn_exp.2 (mem_univ (x i)) (mem_univ (y i)) ha.le hb.le hab
  · obtain ⟨R,hR,hs⟩ := hc.isBounded.subset_closedBall_lt 0 0
    refine ⟨Real.exp (∑ _ : Fin n, 2 * R), 1, Real.exp_pos _, zero_lt_one, fun x => ?_⟩
    by_cases hx : coordExp x ∈ interior K
    · unfold density
      rw [indicator_of_mem (mem_preimage.mpr hx), ← Real.exp_add, Real.exp_le_exp]
      have hn : ‖x‖ ≤ ∑ i, ‖x i‖ := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
      have hl : (∑ i, x i) + ∑ i, ‖x i‖ ≤ ∑ _ : Fin n, 2 * R := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        have hh := (PiLp.norm_apply_le (coordExp x) i).trans
          (mem_closedBall_zero_iff.mp (hs (interior_subset hx)))
        change ‖Real.exp (x i)‖ ≤ R at hh
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hh
        rw [Real.norm_eq_abs, abs_eq_max_neg]
        cases max_choice (x i) (-x i) with
        | inl h => rw [h]; linarith [Real.add_one_le_exp (x i)]
        | inr h => rw [h]; linarith
      linarith
    · rw [show density K x = 0 from indicator_of_notMem (show x ∉ coordExp ⁻¹' interior K from hx) _]
      positivity

private abbrev X (n : ℕ) := Fin n → ℝ
private def signedExp (s : Fin n → Bool) (x : X n) : X n :=
  fun i => if s i then -Real.exp (x i) else Real.exp (x i)

private def jac (s : Fin n → Bool) (x : X n) : X n →L[ℝ] X n :=
  ContinuousLinearMap.pi fun i => signedExp s x i • (ContinuousLinearMap.proj i : X n →L[ℝ] ℝ)

private lemma deriv_signed (s : Fin n → Bool) (x : X n) :
    HasFDerivAt (signedExp s) (jac s x) x := by
  unfold jac signedExp
  apply hasFDerivAt_pi.mpr
  intro i
  have h := (hasFDerivAt_apply (𝕜 := ℝ) i x).exp
  by_cases e : s i
  · simp only [e, if_true]
    convert h.neg using 1
    ext z
    change -Real.exp (x i) * z i = -(Real.exp (x i) * z i)
    exact neg_mul _ _
  · simpa [e] using h

private lemma abs_jac (s : Fin n → Bool) (x : X n) :
    |(jac s x).det| = Real.exp (∑ i, x i) := by
  have e : LinearMap.toMatrix' (jac s x).toLinearMap = Matrix.diagonal (signedExp s x) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    change signedExp s x i * ((Pi.single j 1 : X n) i) = _
    by_cases h : i = j <;> simp [h]
  change |LinearMap.det (jac s x).toLinearMap| = _
  rw [← LinearMap.det_toMatrix', e, Matrix.det_diagonal, Finset.abs_prod, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  unfold signedExp
  split <;> simp [abs_of_pos (Real.exp_pos _)]

private def logDomain (K : Set (E n)) : Set (X n) :=
  (WithLp.toLp 2) ⁻¹' (coordExp ⁻¹' interior K)

private lemma orthant (s : Fin n → Bool) :
    MeasurableSet (signedExp s '' logDomain K) ∧
    volume (signedExp s '' logDomain K) = ∫⁻ x, ENNReal.ofReal (density K x) := by
  have hm : MeasurableSet (logDomain K) :=
    ((isOpen_interior.preimage contExp).preimage (PiLp.continuous_toLp 2 _)).measurableSet
  have hd : ∀ x ∈ logDomain K, HasFDerivWithinAt (signedExp s) (jac s x) (logDomain K) x :=
    fun x _ => (deriv_signed s x).hasFDerivWithinAt
  have hi : InjOn (signedExp s) (logDomain K) := by
    intro x _ y _ he
    funext i
    have hh := congrFun he i
    by_cases e : s i <;> simpa [signedExp,e] using hh
  refine ⟨measurable_image_of_fderivWithin hm hd hi, ?_⟩
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hm hd hi,
    ← lintegral_indicator hm,
    ← (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp
      (show Measurable (fun x => ENNReal.ofReal (density K x)) from dm.ennreal_ofReal)]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ logDomain K
  · rw [indicator_of_mem h, abs_jac]
    rw [density, indicator_of_mem (show WithLp.toLp 2 x ∈ coordExp ⁻¹' interior K from h)]
  · rw [indicator_of_notMem h, density, indicator_of_notMem
      (show WithLp.toLp 2 x ∉ coordExp ⁻¹' interior K from h), ENNReal.ofReal_zero]

private lemma integral_density (hc : IsCompact K) (hv : Convex ℝ K) (hu : Unconditional K) :
    Integrable (density K) ∧ (∫ x, density K x) = (volume K).toReal / 2^n := by
  let S (s : Fin n → Bool) := signedExp s '' logDomain K
  have hdis : Pairwise (fun s t => Disjoint (S s) (S t)) := by
    intro s t h
    apply disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
    apply h
    funext i
    have e := congrFun he i
    cases hs : s i <;> cases ht : t i <;> simp [signedExp,hs,ht] at e ⊢ <;>
      linarith [Real.exp_pos (x i), Real.exp_pos (y i)]
  have ha : ∀ᵐ x : X n, ∀ i, x i ≠ 0 :=
    ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i 0
  have he : (⋃ s, S s) =ᵐ[volume] (WithLp.toLp 2 ⁻¹' interior K) := by
    filter_upwards [ha] with x hx
    apply propext
    rw [mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨s,y,hy,rfl⟩
      exact hu.interior_mem s (show coordExp (WithLp.toLp 2 y) ∈ interior K from hy)
    · intro h
      let s (i : Fin n) := decide (x i < 0)
      let y (i : Fin n) := Real.log |x i|
      have eq : signedExp s y = x := by
        funext i
        simp only [signedExp,s,y,Real.exp_log (abs_pos.mpr (hx i)), decide_eq_true_eq]
        split
        · rename_i hi; simp [abs_of_neg hi]
        · rename_i hi; simp [abs_of_nonneg (le_of_not_gt hi)]
      refine ⟨s,y,?_,eq⟩
      have hf := hu.interior_mem s h
      rw [← eq] at hf
      change flipSigns s (flipSigns s (coordExp (WithLp.toLp 2 y))) ∈ interior K at hf
      rwa [flip_twice] at hf
  have hi : volume (interior K) = volume K := by
    have eq : interior K = K \ frontier K := by
      rw [frontier, hc.isClosed.closure_eq]
      have := interior_subset (s := K)
      tauto_set
    rw [eq, measure_sdiff_null (volume_frontier_eq_zero K hc hv)]
  let I := ∫⁻ x, ENNReal.ofReal (density K x)
  have hm : volume K = (2:ℝ≥0∞)^n * I := by
    rw [← hi, ← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      isOpen_interior.measurableSet.nullMeasurableSet, ← measure_congr he,
      measure_iUnion hdis (fun s => (orthant s).1), tsum_fintype]
    simp [S, (orthant (K := K) _).2, I]
  have hp : 0 < (2:ℝ≥0∞)^n := by positivity
  have hfin : I < ∞ := by
    by_contra! hh
    have ht := hc.measure_lt_top (μ := volume)
    rw [hm, top_unique hh, ENNReal.mul_top hp.ne'] at ht
    exact lt_irrefl _ ht
  have hn : 0 ≤ᵐ[volume] density K := Eventually.of_forall dn
  refine ⟨⟨dm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn dm.aestronglyMeasurable, hm,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    eq_div_iff (by positivity), mul_comm]

private lemma ball_flips : Unconditional (unitBody (E n) : Set (E n)) := by
  intro s x hx
  have eq : ‖flipSigns s x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp only [flip_apply]
    split <;> simp
  change x ∈ closedBall (0 : E n) 1 at hx
  change flipSigns s x ∈ closedBall (0 : E n) 1
  rw [mem_closedBall_zero_iff] at hx ⊢
  exact (le_of_sq_le_sq eq.le (norm_nonneg _)).trans hx

private lemma mid_mem {x y : E n} (hx : coordExp x ∈ interior K)
    (hy : coordExp y ∈ interior (diamondPolar K)) :
    coordExp ((1/2:ℝ) • x + (1/2:ℝ) • y) ∈ interior (unitBody (E n) : Set (E n)) := by
  have ht : Tendsto (fun r : ℝ => r • coordExp y) (𝓝[>] 1) (𝓝 (coordExp y)) := by
    have hc : Continuous (fun r : ℝ => r • coordExp y) := by fun_prop
    have h := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
    rw [one_smul] at h
    exact h
  obtain ⟨r,hr,h⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (isOpen_interior.eventually_mem hy))).exists
  have h1 : 1 < r := hr
  have hp : r • coordExp y ∈ diamondPolar K := interior_subset h
  have hi := hp _ (interior_subset hx)
  rw [real_inner_smul_left] at hi
  have hl : ⟪coordExp y, coordExp x⟫ < 1 := by
    by_contra! hh
    nlinarith
  change _ ∈ interior (closedBall (0 : E n) 1)
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff]
  have eq : ‖coordExp ((1/2:ℝ) • x + (1/2:ℝ) • y)‖ ^ 2 = ⟪coordExp y, coordExp x⟫ := by
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change ‖Real.exp ((1/2:ℝ) * x i + (1/2:ℝ) * y i)‖ ^ 2 = Real.exp (x i) * Real.exp (y i)
    rw [Real.norm_eq_abs, sq_abs, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  nlinarith

theorem unconditionalLogs : unconditionalLogsSpec := by
  intro n _ K hc hv hn hs
  have hu := all_flips hs
  have hz := hu.zero_mem hv hn
  obtain ⟨_,_,hpv,hpc,hpz,_⟩ := diamondPolar_body hc hv hz
  have hpu := hu.polar
  let B := unitBody (E n)
  have hbz : 0 ∈ interior (B : Set (E n)) := by
    change (0 : E n) ∈ interior (closedBall 0 1)
    rw [interior_closedBall _ one_ne_zero]
    exact mem_ball_self zero_lt_one
  obtain ⟨ik,ek⟩ := integral_density hc hv hu
  obtain ⟨ip,ep⟩ := integral_density hpc hpv hpu
  obtain ⟨ib,eb⟩ := integral_density B.isCompact B.convex ball_flips
  refine ⟨hz,hu,hpz,hpu,regular hc hv hu hz ik,regular hpc hpv hpu hpz ip,
    regular B.isCompact B.convex ball_flips hbz ib, ?_, ek, ep, eb⟩
  intro x y
  exact weighted x y (by norm_num) (by norm_num) fun hx hy => mid_mem hx hy

end A056.Geometry.LogBody
