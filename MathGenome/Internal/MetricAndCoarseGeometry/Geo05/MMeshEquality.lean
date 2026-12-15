import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MWMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MMeshEquality

/-! Equality in the quadratic cost bound for a finite displacement mesh. -/

open MeasureTheory unitInterval
open scoped BigOperators

universe u

namespace Geo05

open private map_probability_map from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MGlue
open private transportCost_map from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MWMetric
open Specs.MMeshEquality (meshTime)

variable {X : Type u} [MetricSpace X]

private def meshStep {n : ℕ} (z : Fin (n + 1) → X) (i : Fin n) : ℝ :=
  dist (z i.castSucc) (z i.succ)

private def meshEndDist {n : ℕ} (z : Fin (n + 1) → X) : ℝ :=
  dist (z 0) (z (Fin.last n))

/-- Extend the finite sequence for use with the polygon inequality on natural indices. -/
private def extendMesh {n : ℕ} (z : Fin (n + 1) → X) (k : ℕ) : X :=
  if hk : k ≤ n then z ⟨k, Nat.lt_succ_of_le hk⟩ else z 0

omit [MetricSpace X] in
private theorem extendMesh_at {n : ℕ} (z : Fin (n + 1) → X) (i : Fin (n + 1)) :
    extendMesh z i.val = z i := by
  simp [extendMesh, Nat.lt_succ_iff.mp i.isLt]

private theorem meshEndDist_le_sum {n : ℕ} (z : Fin (n + 1) → X) :
    meshEndDist z ≤ ∑ i : Fin n, meshStep z i := by
  have h := dist_le_range_sum_dist (extendMesh z) n
  rw [← Fin.sum_univ_eq_sum_range] at h
  change dist (extendMesh z (0 : Fin (n + 1)).val) (extendMesh z (Fin.last n).val) ≤ _ at h
  simp only [extendMesh_at] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  change dist (extendMesh z i.castSucc.val) (extendMesh z i.succ.val) = _
  rw [extendMesh_at, extendMesh_at]
  rfl

/-- Keep the variance term in the quadratic polygon bound, to recover the
length of every step when the bound is attained. -/
private theorem mesh_variance_bound {n : ℕ} (hn : 0 < n) (z : Fin (n + 1) → X) :
    (n : ℝ) * (∑ i : Fin n, (meshStep z i - meshEndDist z / n) ^ 2) + meshEndDist z ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, meshStep z i ^ 2 := by
  let r := meshEndDist z / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ r := div_nonneg dist_nonneg hn'.le
  have hnr : (n : ℝ) * r = meshEndDist z := by
    exact mul_div_cancel₀ _ hn'.ne'
  have hsum := meshEndDist_le_sum z
  have hcross : 0 ≤ r * ((∑ i : Fin n, meshStep z i) - meshEndDist z) :=
    mul_nonneg hr (sub_nonneg.mpr hsum)
  have hvariance :
      (∑ i : Fin n, (meshStep z i - r) ^ 2) =
        (∑ i : Fin n, meshStep z i ^ 2) -
          (2 * r) * (∑ i : Fin n, meshStep z i) + (n : ℝ) * r ^ 2 := by
    calc
      _ = ∑ i : Fin n, (meshStep z i ^ 2 - (2 * r) * meshStep z i + r ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [nsmul_eq_mul]
  have hbound : (∑ i : Fin n, (meshStep z i - r) ^ 2) + (n : ℝ) * r ^ 2 ≤
      ∑ i : Fin n, meshStep z i ^ 2 := by
    rw [hvariance]
    nlinarith only [hcross, congrArg (fun x : ℝ => x * r) hnr]
  change (n : ℝ) * (∑ i : Fin n, (meshStep z i - r) ^ 2) + meshEndDist z ^ 2 ≤ _
  calc
    _ = (n : ℝ) * ((∑ i : Fin n, (meshStep z i - r) ^ 2) + (n : ℝ) * r ^ 2) := by
      rw [← hnr]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hn'.le

private theorem meshPair_le_of_steps {n : ℕ} (z : Fin (n + 1) → X) {r : ℝ}
    (hstep : ∀ i, meshStep z i = r) {i j : Fin (n + 1)} (hij : i ≤ j) :
    dist (z i) (z j) ≤ ((j.val : ℝ) - i.val) * r := by
  have h := dist_le_Ico_sum_of_dist_le (f := extendMesh z) (d := fun _ => r)
      (show i.val ≤ j.val from hij) (fun {k} _ hk => by
        let l : Fin n := ⟨k, lt_of_lt_of_le hk (Nat.lt_succ_iff.mp j.isLt)⟩
        change dist (extendMesh z l.castSucc.val) (extendMesh z l.succ.val) ≤ r
        rw [extendMesh_at, extendMesh_at]
        exact (hstep l).le)
  rw [extendMesh_at, extendMesh_at, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub (show i.val ≤ j.val from hij)] at h
  exact h

private theorem meshPair_eq_of_quadratic_eq {n : ℕ} (hn : 0 < n) (z : Fin (n + 1) → X)
    (heq : (n : ℝ) * (∑ i : Fin n, meshStep z i ^ 2) = meshEndDist z ^ 2)
    (i j : Fin (n + 1)) :
    dist (z i) (z j) = |(i.val : ℝ) - j.val| * meshEndDist z / n := by
  let r := meshEndDist z / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnr : (n : ℝ) * r = meshEndDist z := mul_div_cancel₀ _ hn'.ne'
  have hvar := mesh_variance_bound hn z
  rw [heq] at hvar
  have hzero : (∑ i : Fin n, (meshStep z i - r) ^ 2) = 0 := by
    have hle : (n : ℝ) * (∑ i : Fin n, (meshStep z i - r) ^ 2) ≤ 0 := by
      change (n : ℝ) * (∑ i : Fin n, (meshStep z i - r) ^ 2) + _ ≤ _ at hvar
      linarith only [hvar]
    exact le_antisymm (nonpos_of_mul_nonpos_right hle hn')
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hstep (k : Fin n) : meshStep z k = r := by
    apply sub_eq_zero.mp
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero k (Finset.mem_univ k))
  have hordered (i j : Fin (n + 1)) (hij : i ≤ j) :
      dist (z i) (z j) = ((j.val : ℝ) - i.val) * r := by
    have hl := meshPair_le_of_steps z hstep (Fin.zero_le i)
    have hr := meshPair_le_of_steps z hstep (Fin.le_last j)
    have ht := dist_triangle4 (z 0) (z i) (z j) (z (Fin.last n))
    change meshEndDist z ≤ _ at ht
    simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, sub_zero] at hl hr
    exact le_antisymm (meshPair_le_of_steps z hstep hij) (by nlinarith only [hl, hr, ht, hnr])
  rcases le_total i j with h | h
  · rw [hordered i j h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub]
    exact (mul_div_assoc ..).symm
  · rw [dist_comm, hordered j i h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    exact (mul_div_assoc ..).symm

private theorem meshTime_zero (n : ℕ) : meshTime (0 : Fin (n + 1)) = 0 := by
  apply Subtype.ext
  change ((0 : Fin (n + 1)).val : ℝ) / n = 0
  simp

private theorem meshTime_last {n : ℕ} (hn : 0 < n) : meshTime (Fin.last n) = 1 := by
  apply Subtype.ext
  change (n : ℝ) / n = 1
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

private theorem meshTime_step {n : ℕ} (i : Fin n) :
    dist (meshTime i.castSucc) (meshTime i.succ) = 1 / (n : ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(i.val : ℝ) / n - ((i.val + 1 : ℕ) : ℝ) / n| = _
  rw [← sub_div, Nat.cast_add, Nat.cast_one, show (i.val : ℝ) - (i.val + 1) = -1 by ring,
    neg_div, abs_neg, abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))]

/-- An optimal mesh law has optimal endpoints and almost surely has the distance
identities of a constant-speed segment. -/
theorem optimal_mesh_endpoints : Specs.MMeshEquality.optimalMeshEndpoints.{u} := by
  intro X _ _ _ _ m hm a b p n hn P hmarg hlinks
  change MetricSpace (WassersteinSpace X) at m
  change WassersteinSpace X at a b
  change @GeodesicSegment (WassersteinSpace X) m a b at p
  let _ : MetricSpace (WassersteinSpace X) := m
  let law := WassersteinSpace.equivProbabilityMeasure X
  change ∀ a b : WassersteinSpace X, dist a b = W2 (law a) (law b) at hm
  change ∀ i, P.map (fun z => z i) = law (p.val (meshTime i)) at hmarg
  let D := W2 (law a) (law b)
  let E : (Fin (n + 1) → X) → X × X := fun z => (z 0, z (Fin.last n))
  have hE : Measurable E :=
    ((continuous_apply 0).prodMk (continuous_apply (Fin.last n))).measurable
  have hcouple : P.map E ∈ couplings (law a) (law b) := by
    constructor
    · rw [map_probability_map P hE measurable_fst]
      have h := hmarg (0 : Fin (n + 1))
      rw [meshTime_zero, p.val.source] at h
      exact h
    · rw [map_probability_map P hE measurable_snd]
      have h := hmarg (Fin.last n)
      rw [meshTime_last hn, p.val.target] at h
      exact h
  have hcost : transportCost (P.map E) =
      ∫ z, meshEndDist z ^ 2 ∂P.toMeasure := transportCost_map P hE
  have hlo := w2_sq_le_transportCost (law a) (law b) _ hcouple
  rw [hcost] at hlo
  change D ^ 2 ≤ _ at hlo
  have hstepCost (i : Fin n) :
      (∫ z, meshStep z i ^ 2 ∂P.toMeasure) = (D / n) ^ 2 := by
    let F : (Fin (n + 1) → X) → X × X := fun z => (z i.castSucc, z i.succ)
    let a' := p.val (meshTime i.castSucc)
    let b' := p.val (meshTime i.succ)
    have hF : Measurable F :=
      ((continuous_apply i.castSucc).prodMk (continuous_apply i.succ)).measurable
    have hopt : IsOptimalCoupling (law a') (law b') (P.map F) := hlinks i
    have hspeed : W2 (law a') (law b') = D / n := by
      rw [← hm a' b']
      change dist (p.val (meshTime i.castSucc)) (p.val (meshTime i.succ)) = _
      rw [p.property (meshTime i.castSucc) (meshTime i.succ), meshTime_step i, hm a b]
      dsimp only [D]
      ring
    change (∫ z, dist (F z).1 (F z).2 ^ 2 ∂P.toMeasure) = _
    rw [← transportCost_map P hF,
      (isOptimalCoupling_iff_cost_eq_w2_sq _ _ _ hopt.1).mp hopt, hspeed]
  let S : (Fin (n + 1) → X) → ℝ := fun z => (n : ℝ) * ∑ i : Fin n, meshStep z i ^ 2
  let T : (Fin (n + 1) → X) → ℝ := fun z => meshEndDist z ^ 2
  have hiStep (i : Fin n) : Integrable (fun z => meshStep z i ^ 2) P.toMeasure := by
    have hc : Continuous (fun z => meshStep z i ^ 2) :=
      ((continuous_apply (A := fun _ : Fin (n + 1) => X) i.castSucc).dist
        (continuous_apply i.succ)).pow 2
    exact hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hiS : Integrable S P.toMeasure :=
    (integrable_finsetSum _ fun i _ => hiStep i).const_mul _
  have hiT : Integrable T P.toMeasure := by
    have hc : Continuous T :=
      ((continuous_apply (A := fun _ : Fin (n + 1) => X) 0).dist
        (continuous_apply (Fin.last n))).pow 2
    exact hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hS : (∫ z, S z ∂P.toMeasure) = D ^ 2 := by
    dsimp only [S]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hiStep i)]
    simp_rw [hstepCost]
    simp [nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hnonneg (z : Fin (n + 1) → X) : 0 ≤ S z - T z := by
    apply sub_nonneg.mpr
    have h := mesh_variance_bound hn z
    have hv : 0 ≤ (n : ℝ) * ∑ i : Fin n, (meshStep z i - meshEndDist z / n) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (le_add_of_nonneg_left hv).trans h
  have hdiff : (∫ z, S z - T z ∂P.toMeasure) = 0 := by
    have hnonnegInt := integral_nonneg (μ := P.toMeasure) (f := fun z => S z - T z) hnonneg
    rw [integral_sub hiS hiT, hS] at hnonnegInt ⊢
    change D ^ 2 ≤ ∫ z, T z ∂P.toMeasure at hlo
    linarith only [hnonnegInt, hlo]
  have hIntT : (∫ z, T z ∂P.toMeasure) = D ^ 2 := by
    rw [integral_sub hiS hiT, hS, sub_eq_zero] at hdiff
    exact hdiff.symm
  have hzero := (integral_eq_zero_iff_of_nonneg hnonneg (hiS.sub hiT)).mp hdiff
  constructor
  · change IsOptimalCoupling (law a) (law b) (P.map E)
    exact (isOptimalCoupling_iff_cost_eq_w2_sq _ _ _ hcouple).mpr (hcost.trans hIntT)
  · filter_upwards [hzero] with z hz
    exact meshPair_eq_of_quadratic_eq hn z (sub_eq_zero.mp hz)

end Geo05
