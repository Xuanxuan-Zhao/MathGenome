import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.WholeSlabs
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SlabStep
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SmoothSeries
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.WholeSlabs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.CovectorData (dFunction functionGerm germDifferential)
open Geo0701.PseudoMetricData.Specs (PseudoMetric gradient differential sharp)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.TimeFunctions Specs.Geo0702.Causal.WholeSlabs
open Set Filter
open scoped BigOperators Topology

universe u

noncomputable section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

open private smoothScalar scalarSmooth past_smul from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SliceBumps
open private smooth_germ_val gradientLinear from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SlabStep

private theorem differential_eq (f : GlobalSmooth S) (p : M) (v : TangentSpace S p) :
    differential f p v = dFunction S f.val (scalarSmooth f) p v := by
  change v.val (P202.ConnectionData.scalarGerm S f.val p) =
    v.val (functionGerm S f.val (scalarSmooth f) p)
  congr 1
  exact Subtype.ext (smooth_germ_val f p)

/-- Scalar convergence on all test vectors gives convergence of the gradients
in any linear coordinates on the tangent fiber. -/
private theorem hasSum_gradient_coordinates
    (g : PseudoMetric S) (p : M) (f : ℕ → GlobalSmooth S) (F : GlobalSmooth S)
    (a : ℕ → ℝ)
    (h : ∀ v : TangentSpace S p,
      HasSum (fun j => a j * differential (f j) p v) (differential F p v))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : TangentSpace S p ≃ₗ[ℝ] E) :
    HasSum (fun j => e (a j • gradient g (f j) p)) (e (gradient g F p)) := by
  let b := Module.finBasis ℝ E
  let B := b.equivFun.toContinuousLinearEquiv
  have hcoord : HasSum (fun j => B (e (a j • gradient g (f j) p))) (B (e (gradient g F p))) := by
    apply Pi.hasSum.mpr
    intro i
    let l : TangentSpace S p →ₗ[ℝ] ℝ :=
      (b.coord i).comp e.toLinearMap
    let v := sharp g p l
    have hpair (w : TangentSpace S p) : l w = g.form p w v := by
      rw [g.symmetric p w v]
      change l w = ((sharp g p).symm (sharp g p l)) w
      rw [LinearEquiv.symm_apply_apply]
    change HasSum (fun j => l (a j • gradient g (f j) p)) (l (gradient g F p))
    simp only [map_smul, hpair, LinearMap.smul_apply, smul_eq_mul]
    have hp (f' : GlobalSmooth S) : g.form p (gradient g f' p) v = differential f' p v :=
      Geo0701.PseudoMetricData.gradient_pairing g f' p v
    simp only [hp]
    exact h v
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using (HasSum.mapL B.symm.toContinuousLinearMap hcoord)

private theorem strict_past_sum {E : Type*} [NormedAddCommGroup E]
    (w : ℕ → ℝ × E) (z : ℝ × E) (hs : HasSum w z)
    (hw : ∀ j, (w j).1 ≤ -‖(w j).2‖) (i : ℕ) (hi : (w i).1 < -‖(w i).2‖) :
    z.1 < -‖z.2‖ := by
  classical
  let C : Set (ℝ × E) := {x | x.1 ≤ -‖x.2‖}
  have hclosed : IsClosed C := isClosed_le continuous_fst continuous_snd.norm.neg
  have hadd {x y : ℝ × E} (hx : x ∈ C) (hy : y ∈ C) : x + y ∈ C := by
    change x.1 + y.1 ≤ -‖x.2 + y.2‖
    exact (add_le_add hx hy).trans (by linarith [norm_add_le x.2 y.2])
  have hfin (s : Finset ℕ) : ∑ j ∈ s, w j ∈ C := by
    induction s using Finset.induction_on with
    | empty => simp [C]
    | @insert j s hj ih => rw [Finset.sum_insert hj]; exact hadd (hw j) ih
  have hrest : z - w i ∈ C := by
    have ht : Tendsto (fun s : Finset ℕ => ∑ j ∈ s, w j) atTop (𝓝 z) := hs
    apply hclosed.mem_of_tendsto (ht.sub_const (w i))
    filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with s hs
    have hiS : i ∈ s := hs (Finset.mem_singleton_self i)
    rw [← Finset.sum_erase_add _ _ hiS, add_sub_cancel_right]
    exact hfin (s.erase i)
  have hstrict : (w i + (z - w i)).1 < -‖(w i + (z - w i)).2‖ := by
    change (w i).1 + (z - w i).1 < -‖(w i).2 + (z - w i).2‖
    exact (add_lt_add_of_lt_of_le hi hrest).trans_le
      (by linarith [norm_add_le (w i).2 (z - w i).2])
  simpa only [add_sub_cancel] using hstrict

/-- Apply the compact-test step on an exhaustion, then normalize its positive smooth sum. -/
theorem wholeSlabStep : WholeSlabStep.{u} := by
  intro n M _ S X hX t ht k
  classical
  let : T2Space M := S.topologicalManifold.hausdorff
  let : SecondCountableTopology M := S.topologicalManifold.secondCountable
  let : LocallyCompactSpace M :=
    SmoothManifolds.TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let A : Set M := {p | (k : ℝ) - 1 ≤ t p ∧ t p ≤ (k : ℝ) + 1}
  let K := CompactExhaustion.choice M
  have hc : IsClosed A :=
    (isClosed_le continuous_const ht.1.1).inter (isClosed_le ht.1.1 continuous_const)
  have hcover : (⋃ j, interior (K j)) = univ :=
    iUnion_eq_univ_iff.mpr fun p =>
      let ⟨j, hj⟩ := K.exists_mem p
      ⟨j + 1, K.subset_interior_succ j hj⟩
  have hstep (j : ℕ) :
      ∃ f : GlobalSmooth S, IsSlabStep X t ((k : ℝ) - 2) ((k : ℝ) + 2) (K j ∩ A) f :=
    SlabStep.slabStep X hX t ht _ _ _ _ (by linarith) (by linarith) (by linarith)
      _ ((K.isCompact j).inter_right hc) inter_subset_right
  choose f hf using hstep
  obtain ⟨a, ha, hF, hvSum, _, hdSum⟩ :=
    SmoothSeries.positive_smooth_series S K (fun _ _ h => K.subset h) K.isCompact hcover
      (fun j => (f j).val) (fun j => scalarSmooth (f j)) (fun j p => by
        rw [Real.norm_eq_abs, abs_le]
        exact (hf j).1 (mem_univ p))
  let F : GlobalSmooth S := smoothScalar _ hF
  let d : ℝ := ∑' j, a j
  have haSum : Summable a :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).of_nonneg_of_le
      (fun j => (ha j).1.le) (fun j => (ha j).2)
  have hd : 0 < d := by
    apply (ha 0).1.trans_le
    simpa only [Finset.sum_singleton] using haSum.sum_le_tsum {0} (fun j _ => (ha j).1.le)
  let s : GlobalSmooth S := d⁻¹ • F
  have hsval (p : M) : s.val p = F.val p / d := by
    change globalEvaluation S p (d⁻¹ • F) = _
    rw [map_smul, smul_eq_mul, div_eq_inv_mul]
    rfl
  let g := X.metric.toPseudoMetric
  let o := X.timeOrientation
  have hsgrad (p : M) : gradient g s p = d⁻¹ • gradient g F p :=
    (gradientLinear g p).map_smul d⁻¹ F
  have hdGrad (p : M) (v : TangentSpace S p) :
      HasSum (fun j => a j * differential (f j) p v) (differential F p v) := by
    simp only [differential_eq]
    exact hdSum p v
  have hstrict (p : M) (i : ℕ) (hi : gradient g (f i) p ∈ o.past p) :
      gradient g s p ∈ o.past p := by
    obtain ⟨e, _, _, hpast, _, _⟩ := ConeAlgebra.adaptedCoordinates o p
    let w := fun j => e (a j • gradient g (f j) p)
    have hw (j : ℕ) : (w j).1 ≤ -‖(w j).2‖ := by
      rcases (hf j).2.2.2.1 p with hz | hj
      · change gradient g (f j) p = 0 at hz
        simp [w, hz]
      · exact ((hpast _).mp (past_smul o p hj (ha j).1)).le
    have hwi : (w i).1 < -‖(w i).2‖ := (hpast _).mp (past_smul o p hi (ha i).1)
    have hsum := hasSum_gradient_coordinates g p f F a (hdGrad p) e
    rw [hsgrad]
    exact past_smul o p ((hpast _).mpr (strict_past_sum w _ hsum hw i hwi)) (inv_pos.mpr hd)
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _
    have hl : -d ≤ F.val p := by
      change -(∑' j, a j) ≤ ∑' j, a j * (f j).val p
      rw [← tsum_neg]
      exact haSum.neg.tsum_le_tsum (fun j => by
        have h := mul_le_mul_of_nonneg_left ((hf j).1 (mem_univ p)).1 (ha j).1.le
        rwa [mul_neg_one] at h) (hvSum p)
    have hu : F.val p ≤ d :=
      (hvSum p).tsum_le_tsum (fun j => by
        have h := mul_le_mul_of_nonneg_left ((hf j).1 (mem_univ p)).2 (ha j).1.le
        rwa [mul_one] at h) haSum
    rw [mem_Icc, hsval]
    exact ⟨(le_div_iff₀ hd).mpr (by rwa [neg_one_mul]), (div_le_iff₀ hd).mpr (by rwa [one_mul])⟩
  · intro p hp
    rw [hsval]
    apply (div_eq_iff hd.ne').mpr
    change (∑' j, a j * (f j).val p) = -1 * d
    have hval (j : ℕ) := (hf j).2.1 p hp
    simp only [hval, mul_neg_one, tsum_neg, neg_one_mul, d]
  · intro p hp
    rw [hsval]
    apply (div_eq_iff hd.ne').mpr
    change (∑' j, a j * (f j).val p) = 1 * d
    have hval (j : ℕ) := (hf j).2.2.1 p hp
    simp only [hval, mul_one, one_mul, d]
  · intro p
    by_cases h : ∃ j, gradient g (f j) p ∈ o.past p
    · obtain ⟨i, hi⟩ := h
      exact Or.inr (hstrict p i hi)
    · left
      have hz j : gradient g (f j) p = 0 := ((hf j).2.2.2.1 p).resolve_right (fun hj => h ⟨j, hj⟩)
      have hdiff (j : ℕ) (v : TangentSpace S p) : differential (f j) p v = 0 := by
        calc
          differential (f j) p v = g.form p (gradient g (f j) p) v :=
            (Geo0701.PseudoMetricData.gradient_pairing g (f j) p v).symm
          _ = 0 := by rw [hz j, map_zero, LinearMap.zero_apply]
      have hFzero : differential F p = 0 := by
        ext v
        have hv := hdGrad p v
        simp only [hdiff, mul_zero] at hv
        exact hv.unique hasSum_zero
      rw [hsgrad, Geo0701.PseudoMetricData.Specs.gradient, hFzero, map_zero, smul_zero]
  · intro p hp
    obtain ⟨i, hi⟩ := K.exists_mem p
    exact hstrict p i ((hf i).2.2.2.2 p ⟨hi, hp⟩)

end

end Geo0702.Causal.WholeSlabs
