import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_06
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

namespace JointAnalysis.AN08
open Filter Topology
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem trace_forward {L : ℝ} (hL : 1 ≤ L) (h : HasLambdaBAP 𝕜 X L) :
    Specs.boundedTraceTest 𝕜 X L := by
  intro n x f
  have hp : 0 < L := zero_lt_one.trans_le hL
  let A := {F : X →L[𝕜] X | F ∈ finiteRank 𝕜 X X ∧ ‖F‖ ≤ 1}
  let t := fun F : X →L[𝕜] X => ∑ i, f i (F (x i))
  have hb : BddAbove ((fun F => ‖t F‖) '' A) := by
    refine ⟨∑ i, ‖f i‖ * ‖x i‖, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    apply ((f i).le_opNorm _).trans
    exact mul_le_mul_of_nonneg_left ((F.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hF.2)) (norm_nonneg _)
  obtain ⟨ι, p, ne, d, F, hF, ht⟩ := (hasLambdaBAP_iff_net 𝕜 X L hL).mp h
  have lim : Tendsto (fun j => t (F j)) atTop (𝓝 (∑ i, f i (x i))) :=
    tendsto_finsetSum _ fun i _ => ((f i).continuous.tendsto _).comp (ht (x i))
  apply le_of_tendsto lim.norm
  refine Eventually.of_forall fun j => ?_
  let G := (L : 𝕜)⁻¹ • F j
  have hG : G ∈ A := by
    refine ⟨(finiteRank 𝕜 X X).smul_mem _ (hF j).1, ?_⟩
    dsimp [G]
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hp, inv_mul_le_iff₀ hp, mul_one]
    exact (hF j).2
  have he : t (F j) = (L : 𝕜) * t G := by
    simp only [t, G, smul_apply, map_smul, smul_eq_mul,
      Finset.mul_sum, mul_inv_cancel_left₀ (RCLike.ofReal_ne_zero.mpr hp.ne' : (L : 𝕜) ≠ 0)]
  change ‖t (F j)‖ ≤ L * sSup ((fun F => ‖t F‖) '' A)
  rw [he, norm_mul, RCLike.norm_ofReal, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (le_csSup hb ⟨G, hG, rfl⟩) hp.le

private def attainable (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X]
    {n : ℕ} (x : Fin n → X) (L : ℝ) : Set (Fin n → X) :=
  (fun F : X →L[𝕜] X => fun i => F (x i)) '' {F | F ∈ finiteRank 𝕜 X X ∧ ‖F‖ ≤ L}

private theorem tuple_closure {L : ℝ} (hL : 1 ≤ L) (h : Specs.boundedTraceTest 𝕜 X L)
    {n : ℕ} (x : Fin n → X) : x ∈ closure (attainable 𝕜 x L) := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hc : Convex ℝ (attainable 𝕜 x L) := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩ a b ha hb hab
    let M := finiteRank 𝕜 X X
    refine ⟨(a : 𝕜) • F + (b : 𝕜) • G,
      ⟨M.add_mem (M.smul_mem _ hF.1) (M.smul_mem _ hG.1), ?_⟩, ?_⟩
    · apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg ha, abs_of_nonneg hb]
      exact (add_le_add (mul_le_mul_of_nonneg_left hF.2 ha)
        (mul_le_mul_of_nonneg_left hG.2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])
    · funext i
      simp only [Pi.add_apply, Pi.smul_apply, add_apply,
        smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  by_contra hx
  obtain ⟨g, r, hr, hxr⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hc.closure isClosed_closure hx
  let f := fun i => g.comp (ContinuousLinearMap.single 𝕜 (fun _ : Fin n => X) i)
  have expand (y : Fin n → X) : (∑ i, f i (y i)) = g y := by
    change (∑ i, g (Pi.single i (y i))) = g y
    rw [← map_sum, Finset.univ_sum_single]
  have test := h n x f
  rw [expand] at test
  apply (not_le_of_gt hxr)
  refine (RCLike.re_le_norm _).trans (test.trans ?_)
  rw [← le_div_iff₀' hp]
  apply csSup_le
  · exact ⟨_, 0, ⟨(finiteRank 𝕜 X X).zero_mem, by simp⟩, rfl⟩
  rintro _ ⟨F, ⟨hf, hn⟩, rfl⟩
  let y := fun i => F (x i)
  obtain ⟨c, hcn, he⟩ := RCLike.exists_norm_eq_mul_self (g y)
  have hm : ((L : 𝕜) * c) • y ∈ attainable 𝕜 x L := by
    refine ⟨((L : 𝕜) * c) • F, ⟨(finiteRank 𝕜 X X).smul_mem _ hf, ?_⟩, rfl⟩
    rw [norm_smul, norm_mul, hcn, mul_one, RCLike.norm_ofReal, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le hn
  have bound := hr _ (subset_closure hm)
  rw [map_smul, smul_eq_mul, mul_assoc, ← he, ← RCLike.ofReal_mul, RCLike.ofReal_re] at bound
  change ‖∑ i, f i (y i)‖ ≤ r / L
  rw [expand, le_div_iff₀' hp]
  exact bound.le

/-- AN08-C06-11. Completeness is unnecessary for the finite tests. -/
theorem hasLambdaBAP_iff_boundedTraceTest (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (L : ℝ) (hL : 1 ≤ L) :
    HasLambdaBAP 𝕜 X L ↔ Specs.boundedTraceTest 𝕜 X L := by
  refine ⟨trace_forward hL, fun h => (hasLambdaBAP_iff_finite 𝕜 X L hL).mpr ?_⟩
  intro S hS η hη
  let := hS.fintype
  let e := Fintype.equivFin S
  let x := fun i => (e.symm i).val
  obtain ⟨y, ⟨F, ⟨hf, hn⟩, rfl⟩, hd⟩ :=
    Metric.mem_closure_iff.mp (tuple_closure hL h x) η hη
  refine ⟨F, hf, hn, fun z hz => ?_⟩
  rw [dist_comm, dist_eq_norm] at hd
  have hi := (norm_le_pi_norm _ (e ⟨z, hz⟩)).trans_lt hd
  simpa [Pi.sub_apply, x] using hi

theorem hasMAP_iff_boundedTraceTest (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasMetricApproximationProperty 𝕜 X ↔ Specs.boundedTraceTest 𝕜 X 1 :=
  hasLambdaBAP_iff_boundedTraceTest 𝕜 X 1 le_rfl

end JointAnalysis.AN08
