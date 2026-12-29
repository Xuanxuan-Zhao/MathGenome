import Mathlib.Topology.MetricSpace.Contracting
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.NearIdentity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

open scoped NNReal Topology
open ContinuousLinearMap

namespace JointExpansions.AN15
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem smoothInverse (F G : E → E) (hf : ContDiff ℝ 1 F)
    (hl : Function.LeftInverse G F) (hr : Function.RightInverse G F)
    (hi : ∀ p, Function.Injective (fderiv ℝ F p)) : ContDiff ℝ 1 G := by
  let := FiniteDimensional.complete ℝ E
  apply contDiff_iff_contDiffAt.mpr
  intro q
  obtain ⟨p, rfl⟩ := hr.surjective q
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ F p).toLinearMap
    (hi p)).toContinuousLinearEquiv
  have hd : HasFDerivAt F (e : E →L[ℝ] E) p :=
    (hf.differentiable one_ne_zero p).hasFDerivAt
  have h := hf.contDiffAt (x := p)
  apply (h.to_localInverse hd one_ne_zero).congr_of_eventuallyEq
  exact (h.hasStrictFDerivAt' hd one_ne_zero).localInverse_unique
    (Filter.Eventually.of_forall hl)

omit [FiniteDimensional ℝ E] in
private theorem sliceDiff {W : ℝ × E → E} (hw : ContDiff ℝ 1 W) (t : ℝ) :
    Differentiable ℝ (fun z => W (t,z)) :=
  (hw.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero

private theorem jointSmooth (W V : ℝ × E → E) (hw : ContDiff ℝ 1 W)
    (hl : ∀ t y, V (t,y + W (t,y)) = y)
    (hr : ∀ t x, V (t,x) + W (t,V (t,x)) = x)
    (hb : ∀ t y, ‖fderiv ℝ (fun z => W (t,z)) y‖ < 1) :
    ContDiff ℝ 1 V := by
  let F := fun p : ℝ × E => (p.1,p.2 + W p)
  let G := fun p : ℝ × E => (p.1,V p)
  suffices ContDiff ℝ 1 G from this.snd
  apply smoothInverse F G (contDiff_fst.prodMk (contDiff_snd.add hw))
    (fun p => Prod.ext rfl (hl _ _)) (fun p => Prod.ext rfl (hr _ _))
  rintro ⟨t,y⟩
  have d := (hw.differentiable one_ne_zero (t,y)).hasFDerivAt
  have df := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add d)
  rw [show fderiv ℝ F (t,y) = _ from df.fderiv]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨s,v⟩ h
  change (s,v + fderiv ℝ W (t,y) (s,v)) = (0,0) at h
  obtain ⟨rfl,hv⟩ := Prod.mk.inj h
  have ds := d.comp y ((hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id y))
  have b := hb t y
  rw [show fderiv ℝ (fun z => W (t,z)) y = _ from ds.fderiv] at b
  refine Prod.ext rfl ?_
  change v = 0
  by_contra hn
  have a := lt_of_le_of_lt (le_opNorm _ v) (mul_lt_mul_of_pos_right b (norm_pos_iff.mpr hn))
  change ‖fderiv ℝ W (t,y) (0,v)‖ < 1 * ‖v‖ at a
  rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hv), norm_neg, one_mul] at a
  exact lt_irrefl _ a

omit [FiniteDimensional ℝ E] in
private theorem inverseBound (W V : ℝ × E → E) (hw : ContDiff ℝ 1 W)
    (hv : ContDiff ℝ 1 V) (hr : ∀ t x, V (t,x) + W (t,V (t,x)) = x)
    (k : ℝ) (hk : k < 1) (hb : ∀ t y, ‖fderiv ℝ (fun z => W (t,z)) y‖ ≤ k)
    (t : ℝ) (x : E) :
    ‖fderiv ℝ (fun z => V (t,z)) x - ContinuousLinearMap.id ℝ E‖ ≤ k / (1-k) := by
  let A := fderiv ℝ (fun z => W (t,z)) (V (t,x))
  let B := fderiv ℝ (fun z => V (t,z)) x
  let I := ContinuousLinearMap.id ℝ E
  have d := (sliceDiff hv t x).hasFDerivAt
  have e : HasFDerivAt (fun z => V (t,z) + W (t,V (t,z))) (B + A.comp B) x :=
    d.add (((sliceDiff hw t (V (t,x))).hasFDerivAt).comp (g := fun z => W (t,z)) x d)
  rw [show (fun z => V (t,z) + W (t,V (t,z))) = _root_.id from funext (hr t)] at e
  have he : B + A.comp B = I := e.unique (hasFDerivAt_id x)
  have ha : ‖A‖ ≤ k := hb _ _
  have hn := (norm_nonneg A).trans ha
  have he' : B - I = -(A.comp B) := by rw [← he, sub_add_cancel_left]
  have h : ‖B - I‖ ≤ k * (‖B - I‖ + 1) := by
    calc
      _ = ‖A.comp B‖ := by rw [he', norm_neg]
      _ ≤ ‖A‖ * ‖B‖ := opNorm_comp_le _ _
      _ ≤ k * (‖B - I‖ + 1) := by
        apply mul_le_mul ha _ (norm_nonneg _) hn
        exact (norm_le_norm_sub_add B I).trans (add_le_add_right norm_id_le _)
  apply (le_div_iff₀ (sub_pos.mpr hk)).mpr
  change ‖B - I‖ * (1-k) ≤ k
  linarith

theorem nearIdentity :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : ℝ × E → E) (M L δ : ℝ),
    ContDiff ℝ 1 U →
    (∀ t y, ‖U (t,y)‖ ≤ M) →
    (∀ t y, ‖fderiv ℝ (fun z => U (t,z)) y‖ ≤ L) →
    |δ| * L < 1 →
    ∃ V : ℝ × E → E, ContDiff ℝ 1 V ∧
      (∀ t y, V (t, y + δ • U (t,y)) = y) ∧
      (∀ t x, V (t,x) + δ • U (t,V (t,x)) = x) ∧
      (∀ t x, ‖V (t,x) - x‖ ≤ |δ| * M) ∧
      (∀ t x, ‖fderiv ℝ (fun z => V (t,z)) x - ContinuousLinearMap.id ℝ E‖ ≤
        |δ| * L / (1 - |δ| * L)) := by
  intro E _ _ _ U M L δ hu hm hl hk
  let := FiniteDimensional.complete ℝ E
  let W := fun p => δ • U p
  have hw : ContDiff ℝ 1 W := hu.const_smul δ
  have hb (t : ℝ) (y : E) : ‖fderiv ℝ (fun z => W (t,z)) y‖ ≤ |δ| * L := by
    have d : HasFDerivAt (fun z => W (t,z))
        (δ • fderiv ℝ (fun z => U (t,z)) y) y :=
      (sliceDiff hu t y).hasFDerivAt.const_smul δ
    rw [d.fderiv, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hl _ _) (abs_nonneg _)
  let k : ℝ≥0 := ⟨|δ| * L, (norm_nonneg _).trans (hb 0 0)⟩
  let T := fun (t : ℝ) (x y : E) => x - W (t,y)
  have hc (t : ℝ) (x : E) : ContractingWith k (T t x) := by
    have lip : LipschitzWith k (fun z => W (t,z)) :=
      lipschitzWith_of_nnnorm_fderiv_le (sliceDiff hw t) (fun y => hb t y)
    refine ⟨hk, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro y z
    unfold T
    rw [dist_sub_left]
    exact lip.dist_le_mul y z
  let V := fun p : ℝ × E => ContractingWith.fixedPoint _ (hc p.1 p.2)
  have left (t : ℝ) (y : E) : V (t,y + W (t,y)) = y := by
    apply Eq.symm
    apply (hc t (y + W (t,y))).fixedPoint_unique
    exact add_sub_cancel_right y _
  have right (t : ℝ) (x : E) : V (t,x) + W (t,V (t,x)) = x := by
    have h : x - W (t,V (t,x)) = V (t,x) := (hc t x).fixedPoint_isFixedPt
    exact (eq_sub_iff_add_eq.mp h.symm)
  have hv := jointSmooth W V hw left right (fun t y => (hb t y).trans_lt hk)
  refine ⟨V,hv,left,right,?_,inverseBound W V hw hv right _ hk hb⟩
  intro t x
  rw [norm_sub_rev, sub_eq_of_eq_add' (right t x).symm]
  unfold W
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hm _ _) (abs_nonneg _)

end JointExpansions.AN15
