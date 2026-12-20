import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.SlabStep
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SingleLevelStep
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.SlabStep

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData (scalarGerm)
open P202.Geometry.ScalarCalculus (scalarGerm_val)
open Geo0701.PseudoMetricData.Specs (PseudoMetric gradient differential)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.TimeFunctions Specs.Geo0702.Causal.SlabStep
open Set
open scoped BigOperators

universe u v

noncomputable section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

open private past_add from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SingleLevelStep
open private past_smul from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SliceBumps

private theorem smooth_germ_val (f : GlobalSmooth S) (p : M) :
    (scalarGerm S f.val p).val = Filter.Germ.ofFun f.val :=
  scalarGerm_val ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
    ((SmoothManifolds.mem_globalSmoothAlgebra_iff S f.val).mp f.property p))

private def gradientLinear (g : PseudoMetric S) (p : M) :
    GlobalSmooth S →ₗ[ℝ] TangentSpace S p where
  toFun f := gradient g f p
  map_add' f h := by
    have hg : scalarGerm S (f + h).val p = scalarGerm S f.val p + scalarGerm S h.val p := by
      apply Subtype.ext
      change (scalarGerm S (f + h).val p).val =
        (scalarGerm S f.val p).val + (scalarGerm S h.val p).val
      rw [smooth_germ_val, smooth_germ_val, smooth_germ_val]
      rfl
    have hd : differential (f + h) p = differential f p + differential h p := by
      apply LinearMap.ext
      intro w
      change w.val (scalarGerm S (f + h).val p) =
        w.val (scalarGerm S f.val p) + w.val (scalarGerm S h.val p)
      rw [hg, map_add]
    simp only [Geo0701.PseudoMetricData.Specs.gradient, hd, map_add]
  map_smul' r f := by
    have hg : scalarGerm S (r • f).val p = r • scalarGerm S f.val p := by
      apply Subtype.ext
      change (scalarGerm S (r • f).val p).val = r • (scalarGerm S f.val p).val
      rw [smooth_germ_val, smooth_germ_val]
      rfl
    have hd : differential (r • f) p = r • differential f p := by
      apply LinearMap.ext
      intro w
      change w.val (scalarGerm S (r • f).val p) = r • w.val (scalarGerm S f.val p)
      rw [hg, map_smul]
    simp only [Geo0701.PseudoMetricData.Specs.gradient, hd, map_smul, RingHom.id_apply]

private theorem past_or_zero_add {g : LorentzMetric S} (o : TimeOrientation g) (p : M)
    {v w : TangentSpace S p} (hv : v = 0 ∨ v ∈ o.past p) (hw : w = 0 ∨ w ∈ o.past p) :
    v + w = 0 ∨ v + w ∈ o.past p := by
  rcases hv with hv | hv
  · simpa [hv] using hw
  · exact Or.inr (past_add o p hv hw)

private theorem sum_past_or_zero {ι : Type v} {g : LorentzMetric S}
    (o : TimeOrientation g) (p : M) (s : Finset ι) (w : ι → TangentSpace S p)
    (hw : ∀ i ∈ s, w i = 0 ∨ w i ∈ o.past p) :
    (∑ i ∈ s, w i) = 0 ∨ (∑ i ∈ s, w i) ∈ o.past p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact past_or_zero_add o p (hw i (Finset.mem_insert_self i s))
      (ih fun j hj => hw j (Finset.mem_insert_of_mem hj))

/-- Average the single-level steps of a finite subcover, including a step at A. -/
theorem slabStep : SlabStepType.{u} := by
  intro n M _ S X hX t ht a A B b ha hAB hb K hK hslab
  classical
  obtain ⟨_, uA, _, _, huA⟩ :=
    SingleLevelStep.singleLevelStep X hX t ht a A b ha (hAB.trans_lt hb)
  have hstep (x : K) :
      ∃ (V : Set M) (f : GlobalSmooth S), IsOpen V ∧ x.val ∈ V ∧ IsSlabStep X t a b V f := by
    obtain ⟨V, f, hV, hxV, hf⟩ :=
      SingleLevelStep.singleLevelStep X hX t ht a (t x.val) b
        (ha.trans_le (hslab x.property).1) ((hslab x.property).2.trans_lt hb)
    exact ⟨V, f, hV, hxV rfl, hf⟩
  choose V f hV hxV hf using hstep
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV (fun x hx => mem_iUnion_of_mem ⟨x, hx⟩
    (hxV ⟨x, hx⟩))
  let d : ℝ := (s.card : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let u : GlobalSmooth S := d⁻¹ • (uA + ∑ i ∈ s, f i)
  have heval (p : M) : u.val p = (uA.val p + ∑ i ∈ s, (f i).val p) / d := by
    change globalEvaluation S p (d⁻¹ • (uA + ∑ i ∈ s, f i)) = _
    simp only [map_smul, map_add, map_sum, smul_eq_mul, div_eq_mul_inv]
    exact mul_comm _ _
  let g := X.metric.toPseudoMetric
  let o := X.timeOrientation
  have hgrad (p : M) : gradient g u p =
      d⁻¹ • (gradient g uA p + ∑ i ∈ s, gradient g (f i) p) := by
    change gradientLinear g p u = d⁻¹ •
      (gradientLinear g p uA + ∑ i ∈ s, gradientLinear g p (f i))
    simp only [u, map_smul, map_add, map_sum]
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _
    have hlow : (∑ _i ∈ s, (-1 : ℝ)) ≤ ∑ i ∈ s, (f i).val p :=
      Finset.sum_le_sum fun i _ => (hf i).1 (mem_univ p) |>.1
    have hhigh : (∑ i ∈ s, (f i).val p) ≤ ∑ _i ∈ s, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => (hf i).1 (mem_univ p) |>.2
    simp at hlow hhigh
    change u.val p ∈ Icc (-1) 1
    rw [heval]
    exact ⟨(le_div_iff₀ hd).2 (by dsimp [d]; linarith [(huA.1 (mem_univ p)).1]),
      (div_le_iff₀ hd).2 (by dsimp [d]; linarith [(huA.1 (mem_univ p)).2])⟩
  · intro p hp
    rw [heval, huA.2.1 p hp, Finset.sum_congr rfl (fun i _ => (hf i).2.1 p hp)]
    apply (div_eq_iff hd.ne').2
    simp [d, add_comm]
  · intro p hp
    rw [heval, huA.2.2.1 p hp, Finset.sum_congr rfl (fun i _ => (hf i).2.2.1 p hp)]
    apply (div_eq_iff hd.ne').2
    simp [d, add_comm]
  · intro p
    change gradient g u p = 0 ∨ gradient g u p ∈ o.past p
    rw [hgrad]
    rcases past_or_zero_add o p (huA.2.2.2.1 p)
      (sum_past_or_zero o p s (fun i => gradient g (f i) p)
        (fun i _ => (hf i).2.2.2.1 p)) with hz | hpos
    · exact Or.inl ((congrArg (fun w : TangentSpace S p => d⁻¹ • w) hz).trans (smul_zero _))
    · exact Or.inr (past_smul o p hpos (inv_pos.mpr hd))
  · intro p hp
    obtain ⟨i, hi, hpV⟩ := mem_iUnion₂.mp (hs hp)
    change gradient g u p ∈ o.past p
    rw [hgrad]
    apply past_smul o p _ (inv_pos.mpr hd)
    rw [← Finset.sum_erase_add _ _ hi, ← add_assoc, add_comm]
    exact past_add o p ((hf i).2.2.2.2 p hpV)
      (past_or_zero_add o p (huA.2.2.2.1 p)
        (sum_past_or_zero o p (s.erase i) (fun j => gradient g (f j) p)
          (fun j _ => (hf j).2.2.2.1 p)))

end

end Geo0702.Causal.SlabStep
