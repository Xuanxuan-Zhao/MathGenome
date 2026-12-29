import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C05_COMPARISON
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.MaximumPrinciple
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.LinearIVP
import Mathlib.Tactic.FieldSimp

namespace JointExpansions.AN15
open Set
local notation "J" => Icc (0 : ℝ) 1

private lemma scalar_initial {η : ℝ} {a b f : ℝ → ℝ} (hη : 0 < η)
    (ha : ContinuousOn a J) (hb : ContinuousOn b J) (hf : ContinuousOn f J)
    (α σ : ℝ) :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u J ∧ EqOn (scalarOp η a b u) f J ∧
      u 0 = α ∧ derivWithin u J 0 = σ := by
  have h0 : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have h := secondOrderIVP zero_lt_one h0 (fun t => -b t / η) (fun t => -a t / η)
    (fun t => f t / η) α σ (hb.neg.div_const _) (ha.neg.div_const _) (hf.div_const _)
  obtain ⟨z, ⟨_, hz, hc, hd⟩, _⟩ := h
  let u := fun t => (z t).1
  let v := fun t => (z t).2
  let g := fun t => -b t / η * u t + -a t / η * v t + f t / η
  have cg : ContinuousOn g J := hc.snd
  have du (t) (ht : t ∈ J) : HasDerivWithinAt u (v t) J t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  have dv (t) (ht : t ∈ J) : HasDerivWithinAt v (g t) J t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  have ud := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  have d (t) (ht : t ∈ J) := (du t ht).derivWithin (ud t ht)
  have dd (t) (ht : t ∈ J) : HasDerivWithinAt (derivWithin u J) (g t) J t :=
    (dv t ht).congr_of_mem d ht
  have e (t) (ht : t ∈ J) := (dd t ht).derivWithin (ud t ht)
  refine ⟨u, ?_, ?_, congrArg Prod.fst hz, (d 0 h0).trans (congrArg Prod.snd hz)⟩
  · apply (contDiffOn_succ_iff_derivWithin (n := 1) ud).2
    refine ⟨fun t ht => (du t ht).differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_one_iff_derivWithin ud).2
      ⟨fun t ht => (dd t ht).differentiableWithinAt, cg.congr (fun t ht => e t ht)⟩
  · intro t ht
    unfold scalarOp
    rw [e t ht, d t ht]
    unfold g
    field_simp
    ring

private lemma op_linear (η : ℝ) (a b : ℝ → ℝ) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u J) (hv : ContDiffOn ℝ 2 v J) (c : ℝ)
    (x : ℝ) (hx : x ∈ J) :
    scalarOp η a b (fun t => u t - c * v t) x =
      scalarOp η a b u x - c * scalarOp η a b v x := by
  have ud := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  have d (t) (ht : t ∈ J) :=
    (((hu.differentiableOn (by norm_num) t ht).hasDerivWithinAt).sub
      ((hv.differentiableOn (by norm_num) t ht).hasDerivWithinAt.const_mul c)).derivWithin (ud t ht)
  have du : ContDiffOn ℝ 1 (derivWithin u J) J := hu.derivWithin ud (by norm_num)
  have dv : ContDiffOn ℝ 1 (derivWithin v J) J := hv.derivWithin ud (by norm_num)
  have dd := ((du.differentiableOn one_ne_zero x hx).hasDerivWithinAt.sub
    ((dv.differentiableOn one_ne_zero x hx).hasDerivWithinAt.const_mul c))
  have dd' := (dd.congr_of_mem d hx).derivWithin (ud x hx)
  unfold scalarOp
  erw [dd', d x hx]
  ring

private lemma op_difference (η : ℝ) (a b : ℝ → ℝ) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u J) (hv : ContDiffOn ℝ 2 v J)
    (x : ℝ) (hx : x ∈ J) :
    scalarOp η a b (fun t => u t - v t) x =
      scalarOp η a b u x - scalarOp η a b v x := by
  simpa only [one_mul] using op_linear η a b hu hv 1 x hx

theorem scalarComparison : ScalarComparisonSpec := by
  refine ⟨maximumPrinciple, ?_⟩
  intro η a b ψ hη ha hb hn hψ hp hl
  have mp := maximumPrinciple η a b ψ hη ha hb hn hψ hp hl
  have compare (u v : ℝ → ℝ) (hu : ContDiffOn ℝ 2 u J) (hv : ContDiffOn ℝ 2 v J)
      (he : EqOn (scalarOp η a b u) (scalarOp η a b v) J)
      (h0 : u 0 = v 0) (h1 : u 1 = v 1) (x) (hx : x ∈ J) : u x ≤ v x := by
    apply sub_nonpos.mp
    apply mp (fun t => u t - v t) (hu.sub hv) _ (sub_nonpos.mpr h0.le)
      (sub_nonpos.mpr h1.le) x hx
    intro t ht
    rw [op_difference η a b hu hv t ht, he ht, sub_self]
  have uniq (u v : ℝ → ℝ) (hu : ContDiffOn ℝ 2 u J) (hv : ContDiffOn ℝ 2 v J)
      (he : EqOn (scalarOp η a b u) (scalarOp η a b v) J)
      (h0 : u 0 = v 0) (h1 : u 1 = v 1) : EqOn u v J :=
    fun x hx => le_antisymm (compare u v hu hv he h0 h1 x hx)
      (compare v u hv hu he.symm h0.symm h1.symm x hx)
  constructor
  · intro f hf α β
    obtain ⟨u, hu, eu, u0, _⟩ := scalar_initial hη ha hb hf α 0
    obtain ⟨v, hv, ev, v0, dv⟩ := scalar_initial hη ha hb
      (continuousOn_const (c := (0 : ℝ))) 0 1
    have v1 : v 1 ≠ 0 := by
      intro h
      have ez : EqOn (scalarOp η a b v) (scalarOp η a b (fun _ => 0)) J := by
        intro x hx
        rw [ev hx]
        simp [scalarOp]
      have vz := uniq v (fun _ => 0) hv contDiffOn_const ez v0 h
      have h0 : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
      have dz : HasDerivWithinAt v 0 J 0 :=
        (hasDerivWithinAt_const (0 : ℝ) J (0 : ℝ)).congr_of_mem (fun _ ht => vz ht) h0
      exact one_ne_zero (dv.symm.trans (dz.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0)))
    let c := (u 1 - β) / v 1
    let y := fun t => u t - c * v t
    have hy : ContDiffOn ℝ 2 y J := hu.sub (contDiffOn_const.mul hv)
    have ey : EqOn (scalarOp η a b y) f J := by
      intro x hx
      unfold y
      rw [op_linear η a b hu hv c x hx, eu hx, ev hx, mul_zero, sub_zero]
    have y0 : y 0 = α := by simp [y, u0, v0]
    have y1 : y 1 = β := by
      unfold y c
      rw [div_mul_cancel₀ _ v1]
      ring
    refine ⟨y, hy, ey, y0, y1, ?_⟩
    intro z hz ez z0 z1
    exact uniq z y hz hy (ez.trans ey.symm) (z0.trans y0.symm) (z1.trans y1.symm)
  · intro f y v w hy ey hv hw _ hr h0 h1 x hx
    have lower := mp (fun t => y t - v t - w t) ((hy.sub hv).sub hw)
    have upper := mp (fun t => v t - y t - w t) ((hv.sub hy).sub hw)
    obtain ⟨l0, r0⟩ := abs_le.mp h0
    obtain ⟨l1, r1⟩ := abs_le.mp h1
    apply abs_le.mpr
    constructor
    · have h := lower (by
        intro t ht
        rw [op_difference η a b (hy.sub hv) hw t ht, op_difference η a b hy hv t ht, ey ht]
        linarith [(abs_le.mp (hr t ht)).2]) (by linarith) (by linarith) x hx
      linarith
    · exact sub_nonpos.mp (upper (by
        intro t ht
        rw [op_difference η a b (hv.sub hy) hw t ht, op_difference η a b hv hy t ht, ey ht]
        linarith [(abs_le.mp (hr t ht)).1]) (sub_nonpos.mpr r0) (sub_nonpos.mpr r1) x hx)

end JointExpansions.AN15
