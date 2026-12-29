import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseGeometry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section
open scoped ContDiff
open Module Filter Topology
namespace JointExpansions.AN19

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {N : ℕ} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}

private lemma expandVec (t : E N) :
    ∑ j, t j • (EuclideanSpace.single j (1 : ℝ) : E N) = t := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr t

private lemma smoothAtPhase (h : IsPhase Ω φ) {q} (hq : q ∈ Ω) :
    ContDiffAt ℝ ∞ φ q := h.2.1.contDiffAt (h.1.1.mem_nhds hq)

private lemma baseEq (h : IsPhase Ω φ) {q} (hq : q ∈ Ω) :
    (phaseLift φ q).2 = (fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ Z (E N)) := by
  have d := ((smoothAtPhase h hq).differentiableAt (by simp)).hasFDerivAt
  exact (d.comp q.1 ((hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk
    (hasFDerivAt_const q.2 q.1 (𝕜 := ℝ)))).fderiv

private lemma radial (h : IsPhase Ω φ) {q} (hq : q ∈ Ω) :
    fderiv ℝ φ q (0, q.2) = φ q := by
  have d := ((smoothAtPhase h hq).differentiableAt (by simp)).hasFDerivAt
  let c := fun r : ℝ => (q.1, r • q.2)
  have dc : HasDerivAt c (0, q.2) 1 := by
    simpa using (hasDerivAt_const (1 : ℝ) q.1).prodMk ((hasDerivAt_id' (1 : ℝ)).smul_const q.2)
  have de : HasFDerivAt φ (fderiv ℝ φ q) (c 1) := by simpa [c] using d
  have e : HasDerivAt (φ ∘ c) (φ q) 1 := by
    apply HasDerivAt.congr_of_eventuallyEq (f := fun r : ℝ => r * φ q)
    · simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (φ q)
    · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
      exact h.2.2 q hq r hr
  exact (de.comp_hasDerivAt 1 dc).unique e

private lemma scaleDiff (h : IsPhase Ω φ) {q} (hq : q ∈ Ω) {r : ℝ} (hr : 0 < r)
    (v : Z × E N) :
    fderiv ℝ φ (q.1, r • q.2) (v.1, r • v.2) = r * fderiv ℝ φ q v := by
  let S := (ContinuousLinearMap.fst ℝ Z (E N)).prod (r • ContinuousLinearMap.snd ℝ Z (E N))
  have hs : S q ∈ Ω := (h.1.2 q hq).2 r hr
  have d := ((smoothAtPhase h hs).differentiableAt (by simp)).hasFDerivAt.comp q S.hasFDerivAt
  have e := ((smoothAtPhase h hq).differentiableAt (by simp)).hasFDerivAt.const_smul r
  have he : φ ∘ S =ᶠ[𝓝 q] r • φ := by
    filter_upwards [h.1.1.mem_nhds hq] with p hp
    exact h.2.2 p hp r hr
  exact DFunLike.congr_fun (d.unique (e.congr_of_eventuallyEq he)) v

private lemma transposeInj {B : (Z × E N) →ₗ[ℝ] Dual ℝ (E N)}
    {A : Fin N → (Z × E N) →L[ℝ] ℝ} (hi : LinearIndependent ℝ A)
    (ha : ∀ j v, A j v = B v (EuclideanSpace.single j 1)) :
    Function.Injective B.flip := by
  intro x y e
  suffices x - y = 0 from sub_eq_zero.mp this
  let t := x - y
  have ht : B.flip t = 0 := by simp [t, e]
  have hz : ∑ j, t j • A j = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    simp only [smul_apply, ha, zero_apply]
    have hv : B v t = 0 := DFunLike.congr_fun ht v
    simpa only [map_sum, map_smul] using
      (congrArg (B v) (expandVec t)).trans hv
  ext j
  exact Fintype.linearIndependent_iff.mp hi (fun i => t i) hz j

set_option maxHeartbeats 1000000 in
theorem phaseGeometry : Expected.phaseGeometry := by
  intro Z _ _ _ N Ω φ h
  let P := (ContinuousLinearMap.compL ℝ (E N) (Z × E N) ℝ).flip
    (ContinuousLinearMap.inr ℝ Z (E N))
  let Q := (ContinuousLinearMap.compL ℝ Z (Z × E N) ℝ).flip
    (ContinuousLinearMap.inl ℝ Z (E N))
  let G := fun q => P (fderiv ℝ φ q)
  let F := fun q : Z × E N => (q.1, Q (fderiv ℝ φ q))
  have sm (q) (hq : q ∈ Ω) : ContDiffAt ℝ ∞ (fderiv ℝ φ) q :=
    (smoothAtPhase h.1 hq).fderiv_right (by simp)
  have fe (q) (hq : q ∈ Ω) : phaseLift φ =ᶠ[𝓝 q] F := by
    filter_upwards [h.1.1.1.mem_nhds hq] with p hp
    exact Prod.ext rfl (baseEq h.1 hp)
  have ce : criticalSet Ω φ = {q ∈ Ω | G q = 0} := by
    ext q
    refine and_congr_right fun _ => ⟨fun hc => ?_, fun hc j => ?_⟩
    · ext t
      rw [← expandVec t, map_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [map_smul, show G q (EuclideanSpace.single j 1) = 0 from hc j, smul_zero]
    · exact DFunLike.congr_fun hc (EuclideanSpace.single j 1)
  refine ⟨fun q hq => (P.contDiff.contDiffAt.comp q (sm q hq)).contDiffWithinAt,
    ce, fun q hq => ?_, ?_⟩
  · exact ((contDiffAt_fst.prodMk (Q.contDiff.contDiffAt.comp q (sm q hq))).congr_of_eventuallyEq
      (fe q hq)).contDiffWithinAt
  intro q hq
  let B : (Z × E N) →ₗ[ℝ] Dual ℝ (E N) :=
    (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ G q).toLinearMap
  let L := fderiv ℝ (phaseLift φ) q
  let H := fderiv ℝ (fderiv ℝ φ) q
  have d := ((sm q hq.1).differentiableAt (by simp)).hasFDerivAt
  have dg : HasFDerivAt G (P.comp H) q := P.hasFDerivAt.comp q d
  have dl : L = (ContinuousLinearMap.fst ℝ Z (E N)).prod (Q.comp H) :=
    ((hasFDerivAt_fst.prodMk (Q.hasFDerivAt.comp q d)).congr_of_eventuallyEq (fe q hq.1)).fderiv
  have be (v : Z × E N) (t : E N) : B v t = H v (0,t) := by
    change fderiv ℝ G q v t = _
    rw [dg.fderiv]
    rfl
  have hi : Function.Injective B.flip := by
    apply transposeInj (h.2 q hq).1
    intro j v
    rw [be]
    unfold phasePartial
    rw [(d.clm_apply (hasFDerivAt_const (0, EuclideanSpace.single j (1 : ℝ)) q)).fderiv]
    change fderiv ℝ φ q 0 + H v _ = _
    rw [map_zero, zero_add]
  have sur : Function.Surjective B := LinearMap.flip_injective_iff₂.mp hi
  have gq : G q = 0 := (show q ∈ {p ∈ Ω | G p = 0} from ce ▸ hq).2
  have sym (v w) : H v w = H w v :=
    (smoothAtPhase h.1 hq.1).isSymmSndFDerivAt (by simp) v w
  have fstL (v) : (L v).1 = v.1 := by rw [dl]; rfl
  have sndL (v) (hv : v ∈ LinearMap.ker B) (w : Z × E N) :
      (L v).2 w.1 = H v w := by
    rw [dl]
    change H v (w.1, 0) = _
    have van : H v (0, w.2) = 0 :=
      (be v w.2).symm.trans (DFunLike.congr_fun (LinearMap.mem_ker.mp hv) w.2)
    calc
      _ = H v ((w.1, 0) + (0, w.2)) := by rw [map_add, van, add_zero]
      _ = _ := by simp
  refine ⟨sur, ?_, (h.2 q hq).2, ?_, ?_, ?_⟩
  · have rank := B.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_prod] at rank
    exact Nat.add_left_cancel (rank.trans (Nat.add_comm _ _))
  · intro r hr
    have hm := (h.1.1.2 q hq.1).2 r hr
    constructor
    · refine ⟨hm, fun j => ?_⟩
      have eq := scaleDiff h.1 hq.1 hr (0, EuclideanSpace.single j 1)
      change fderiv ℝ φ (q.1, r • q.2) (0, r • EuclideanSpace.single j 1) =
        r * phasePartial φ j q at eq
      rw [hq.2 j, mul_zero, show ((0 : Z), r • (EuclideanSpace.single j 1 : E N)) =
        r • ((0 : Z), EuclideanSpace.single j 1) by simp, map_smul, smul_eq_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_left hr.ne'
    · refine Prod.ext rfl ?_
      change (phaseLift φ (q.1, r • q.2)).2 = r • (phaseLift φ q).2
      rw [baseEq h.1 hm, baseEq h.1 hq.1]
      apply ContinuousLinearMap.ext
      intro z
      change fderiv ℝ φ (q.1, r • q.2) (z,0) = r * fderiv ℝ φ q (z,0)
      simpa only [smul_zero] using scaleDiff h.1 hq.1 hr (z, 0)
  · intro v hv w hw e
    change L v = L w at e
    have ef : v.1 = w.1 := (fstL v).symm.trans ((congrArg Prod.fst e).trans (fstL w))
    refine Prod.ext ef (hi ?_)
    apply LinearMap.ext
    intro u
    change B u v.2 = B u w.2
    have hh : H u v = H u w := by
      rw [sym u v, sym u w, ← sndL v hv, ← sndL w hw, e]
    have splitH (a : Z × E N) : H u a = H u (a.1,0) + B u a.2 := by
      rw [be, ← map_add]
      simp
    rw [splitH v, splitH w, ef] at hh
    exact add_left_cancel hh
  · intro v hv
    constructor
    · have er : (fun p => G p p.2) =ᶠ[𝓝 q] φ := by
        filter_upwards [h.1.1.1.mem_nhds hq.1] with p hp
        exact radial h.1 hp
      have eq := ((dg.clm_apply hasFDerivAt_snd).congr_of_eventuallyEq er.symm).fderiv
      rw [fstL, baseEq h.1 hq.1]
      change fderiv ℝ φ q (v.1,0) = 0
      have van : fderiv ℝ φ q (0,v.2) = 0 := DFunLike.congr_fun gq v.2
      have ev := DFunLike.congr_fun eq v
      change fderiv ℝ φ q v = G q v.2 + H v (0,q.2) at ev
      rw [gq, zero_apply, zero_add, ← be, show B v = 0 from hv] at ev
      calc
        _ = fderiv ℝ φ q ((v.1,0) + (0,v.2)) := by rw [map_add, van, add_zero]
        _ = 0 := by simpa using ev
    · intro w hw
      rw [fstL, fstL, sndL v hv w, sndL w hw v, sym]
end JointExpansions.AN19
