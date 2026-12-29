import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Abs
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerFiberAtlas
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerFrameChange
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates
import Batteries.Tactic.OpenPrivate
import Mathlib.Geometry.Manifold.PartitionOfUnity

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerFrameChange
noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Bolker.FiberAtlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
  {F : Family Y X r} {C : Set (Rel l n)} {z : E n × E n}
open Conversion AN15 Module
variable {N : ℕ} {φ : Space l n N → ℝ} {q : Space l n N}

theorem fiber_rank (sm : ContDiffAt ℝ ∞ φ q) (hi : Immersion φ q) :
    Function.Surjective (fiberMap φ q) ∧ n ≤ l ∧
    finrank ℝ (LinearMap.ker (fiberMap φ q)) = l-n := by
  have sur : Function.Surjective (fiberMap φ q) := by
    apply LinearMap.flip_injective_iff₂.mp
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have van (u : U l N) : hess φ q (right v) (left u) = 0 := by
      rw [show hess φ q (right v) (left u) = hess φ q (left u) (right v) from
        sm.isSymmSndFDerivAt (by simp) _ _]
      exact DFunLike.congr_fun hv u
    apply hi v
    · intro t
      change hess φ q (right v) ((0,0),t) = 0
      simpa [left] using van (0,t)
    · intro y
      simpa [left] using van (y,0)
  have hd := (fiberMap φ q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, Subspace.dual_finrank_eq] at hd
  rw [show finrank ℝ (V n N) = n+N by simp [V,E],show finrank ℝ (U l N) = l+N by simp [U,E]] at hd
  exact ⟨sur,by omega,by omega⟩

/-- Retain both the input derivative and the defining equations for the
critical set. On their zero-frequency-part locus negate the x derivative
to obtain the twisted input projection. -/
def inputEquations (φ : Space l n N → ℝ) (q : Space l n N) :
    E n × (V n N →L[ℝ] ℝ) :=
  (q.1.2,(fderiv ℝ φ q).comp right)

theorem input_submersion (sm : ContDiffAt ℝ ∞ φ q) (hi : Immersion φ q) :
    Function.Surjective (fderiv ℝ (inputEquations φ) q) ∧
    finrank ℝ (LinearMap.ker (fderiv ℝ (inputEquations φ) q).toLinearMap) = l-n := by
  let A := (ContinuousLinearMap.compL ℝ (V n N) (Space l n N) ℝ).flip right
  let B := (ContinuousLinearMap.snd ℝ (E l) (E n)).comp
    (ContinuousLinearMap.fst ℝ (E l × E n) (E N))
  have eq : fderiv ℝ (inputEquations φ) q = B.prod (A.comp (hess φ q)) :=
    (B.hasFDerivAt.prodMk (A.hasFDerivAt.comp q
      ((sm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt)).fderiv
  rw [eq]
  have sur : Function.Surjective (B.prod (A.comp (hess φ q))) := by
    rintro ⟨x,g⟩
    let w : Space l n N := ((0,x),0)
    obtain ⟨u,hu⟩ := (fiber_rank sm hi).1 (g - A (hess φ q w)).toLinearMap
    have he : A (hess φ q (left u)) = g - A (hess φ q w) :=
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun hu v
    refine ⟨left u + w, Prod.ext ?_ ?_⟩
    · change B (left u + w) = x
      simp [B,left,w]
    · change A (hess φ q (left u + w)) = g
      rw [map_add,map_add,he,sub_add_cancel]
  refine ⟨sur,?_⟩
  have hd := (B.prod (A.comp (hess φ q))).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_prod,
    ← (LinearMap.toContinuousLinearMap :
      Dual ℝ (V n N) ≃ₗ[ℝ] (V n N →L[ℝ] ℝ)).finrank_eq, Subspace.dual_finrank_eq] at hd
  rw [show finrank ℝ (V n N) = n+N by simp [V,E], show finrank ℝ (Space l n N) = l+n+N by simp [Space,E], show finrank ℝ (E n) = n by simp [E]] at hd
  generalize (finrank ℝ (LinearMap.ker (B.prod (A.comp (hess φ q))).toLinearMap)) = d at *
  omega

/-- The regular level is exactly the fiber with the input sign twisted.
The θ components of the level enforce criticality. -/
theorem input_level (P : FioLimits.Patch Y X N) (hq : q ∈ P.Ω) (p : Axis n) :
    inputEquations P.φ q =
      (p.1,(-p.2).comp (ContinuousLinearMap.fst ℝ (E n) (E N))) ↔
    q ∈ criticalSet P.Ω P.φ ∧ (lift P q).2 = p := by
  have sm := (P.rep.2.1.1.2.1.contDiffAt
    (P.rep.2.1.1.1.1.mem_nhds hq)).differentiableAt (by simp)
  have dx (x : E n) :
      fderiv ℝ (fun z => P.φ ((q.1.1,z),q.2)) q.1.2 x =
        fderiv ℝ P.φ q ((0,x),0) := by
    have h := sm.hasFDerivAt.comp q.1.2
      (((hasFDerivAt_const (𝕜 := ℝ) q.1.1 q.1.2).prodMk (hasFDerivAt_id q.1.2)).prodMk
        (hasFDerivAt_const q.2 q.1.2))
    exact DFunLike.congr_fun h.fderiv x
  constructor
  · intro he
    have hh (x : E n) (t : E N) : fderiv ℝ P.φ q ((0,x),t) = -p.2 x :=
      DFunLike.congr_fun (congrArg Prod.snd he) (x,t)
    refine ⟨⟨hq,fun j => ?_⟩, Prod.ext (show q.1.2 = p.1 from (Prod.mk.inj he).1) ?_⟩
    · change fderiv ℝ P.φ q ((0,0),EuclideanSpace.single j 1) = 0
      rw [hh,map_zero,neg_zero]
    · apply ContinuousLinearMap.ext
      intro x
      change -fderiv ℝ (fun z => P.φ ((q.1.1,z),q.2)) q.1.2 x = p.2 x
      rw [dx,hh,neg_neg]
  · rintro ⟨hc,rfl⟩
    refine Prod.ext rfl (ContinuousLinearMap.ext fun v => ?_)
    have ht : fderiv ℝ P.φ q (0,v.2) = 0 := by
      let G := (fderiv ℝ P.φ q).comp (ContinuousLinearMap.inr ℝ (E l × E n) (E N))
      change G v.2 = 0
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v.2]
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul,show G (EuclideanSpace.basisFun (Fin N) ℝ j) = 0 from by rw [EuclideanSpace.basisFun_apply]; exact hc.2 j, smul_zero]
    change fderiv ℝ P.φ q ((0,v.1),v.2) =
      -(-fderiv ℝ (fun z => P.φ ((q.1.1,z),q.2)) q.1.2 v.1)
    rw [neg_neg,dx,← add_zero (fderiv ℝ P.φ q ((0,v.1),0)),← ht,← map_add]
    simp
open FioLimits
lemma lift_derivatives (P : Patch Y X N) {p : Space l n N} (hp : p ∈ P.Ω) :
    (∀ y, (lift P p).1.2 y = fderiv ℝ P.φ p ((y,0),0)) ∧
    (∀ x, (lift P p).2.2 x = -fderiv ℝ P.φ p ((0,x),0)) ∧
    (∀ v, (phaseLift P.φ p).2 v = fderiv ℝ P.φ p (v,0)) := by
  have d := ((P.rep.2.1.1.2.1.contDiffAt
    (P.rep.2.1.1.1.1.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨fun y => ?_,fun x => ?_,fun v => ?_⟩
  · have h := d.comp p.1.1
      (((hasFDerivAt_id (𝕜 := ℝ) p.1.1).prodMk (hasFDerivAt_const p.1.2 p.1.1)).prodMk
        (hasFDerivAt_const p.2 p.1.1))
    exact DFunLike.congr_fun h.fderiv y
  · have h := d.comp p.1.2
      (((hasFDerivAt_const (𝕜 := ℝ) p.1.1 p.1.2).prodMk (hasFDerivAt_id p.1.2)).prodMk
        (hasFDerivAt_const p.2 p.1.2))
    exact congrArg Neg.neg (DFunLike.congr_fun h.fderiv x)
  · have h := d.comp p.1
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
    exact DFunLike.congr_fun h.fderiv v

open Module AN15

theorem smooth_local_retraction {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {f : D → H} {p : D} (hs : ContDiffAt ℝ ∞ f p)
    (hi : Function.Injective (fderiv ℝ f p)) :
    ∃ g : H → D, ContDiffAt ℝ ∞ g (f p) ∧ ∀ᶠ u in 𝓝 p, g (f u) = u := by
  obtain ⟨L,hL⟩ := (fderiv ℝ f p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let A := L.toContinuousLinearMap
  have sm : ContDiffAt ℝ ∞ (A ∘ f) p := A.contDiff.contDiffAt.comp p hs
  have eq : A.comp (fderiv ℝ f p) =
      (ContinuousLinearEquiv.refl ℝ D).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x => DFunLike.congr_fun hL x
  have hd := A.hasFDerivAt.comp p (hs.differentiableAt (by simp)).hasFDerivAt
  rw [eq] at hd
  let b := sm.toOpenPartialHomeomorph (A ∘ f) hd (by simp)
  have hp : p ∈ b.source := sm.mem_toOpenPartialHomeomorph_source hd _
  refine ⟨b.symm ∘ A,?_,?_⟩
  · exact (sm.to_localInverse hd (by simp)).comp (f p) A.contDiff.contDiffAt
  · filter_upwards [b.open_source.mem_nhds hp] with x hx
    exact b.left_inv hx

def dataEquations (φ : Space l n N → ℝ) (q : Space l n N) :
    E l × (U l N →L[ℝ] ℝ) :=
  (q.1.1,(fderiv ℝ φ q).comp Bolker.left)

theorem data_immersion {φ : Space l n N → ℝ} {q : Space l n N}
    (sm : ContDiffAt ℝ ∞ φ q) (hi : Immersion φ q) :
    ContDiffAt ℝ ∞ (dataEquations φ) q ∧ Function.Injective (fderiv ℝ (dataEquations φ) q) := by
  let A := (ContinuousLinearMap.compL ℝ (U l N) (Space l n N) ℝ).flip Bolker.left
  let B := (ContinuousLinearMap.fst ℝ (E l) (E n)).comp
    (ContinuousLinearMap.fst ℝ (E l × E n) (E N))
  have hs := sm.fderiv_right (m := ∞) (by simp)
  have eq : fderiv ℝ (dataEquations φ) q = B.prod (A.comp (hess φ q)) :=
    (B.hasFDerivAt.prodMk (A.hasFDerivAt.comp q (hs.differentiableAt (by simp)).hasFDerivAt)).fderiv
  refine ⟨B.contDiff.contDiffAt.prodMk (A.contDiff.contDiffAt.comp q hs),?_⟩
  rw [eq]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨⟨y,x⟩,t⟩ hv
  have hy : y = 0 := congrArg Prod.fst hv
  subst y
  have van (u : U l N) : hess φ q (Bolker.right (x,t)) (Bolker.left u) = 0 :=
    DFunLike.congr_fun (congrArg Prod.snd hv) u
  have hxt : (x,t) = (0 : V n N) := by
    apply hi
    · intro w
      change hess φ q (Bolker.right (x,t)) ((0,0),w) = 0
      simpa [Bolker.left] using van (0,w)
    · intro w
      simpa [Bolker.left] using van (w,0)
  exact congrArg (fun v : V n N => ((0,v.1),v.2)) hxt

def extendData (a : Axis l) : E l × (U l N →L[ℝ] ℝ) :=
  (a.1,a.2.comp (ContinuousLinearMap.fst ℝ (E l) (E N)))

lemma critical_data (P : Patch Y X N) {p} (hp : p ∈ criticalSet P.Ω P.φ) :
    dataEquations P.φ p = extendData (lift P p).1 := by
  have ht (t : E N) : fderiv ℝ P.φ p (0,t) = 0 := by
    let G := (fderiv ℝ P.φ p).comp (ContinuousLinearMap.inr ℝ (E l × E n) (E N))
    change G t = 0
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr t]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, EuclideanSpace.basisFun_apply,show G (EuclideanSpace.single j 1) = 0 from hp.2 j, smul_zero]
  refine Prod.ext rfl (ContinuousLinearMap.ext fun v => ?_)
  change fderiv ℝ P.φ p ((v.1,0),v.2) = (lift P p).1.2 v.1
  rw [(lift_derivatives P hp.1).1,← add_zero (fderiv ℝ P.φ p ((v.1,0),0)),← ht v.2,← map_add]
  simp

theorem inverse_data (P : Patch Y X N) {p} (hp : p ∈ criticalSet P.Ω P.φ)
    (hi : Immersion P.φ p) :
    ∃ g : Axis l → Space l n N, ContDiffAt ℝ ∞ g (lift P p).1 ∧
      ∀ᶠ q in 𝓝 p, q ∈ criticalSet P.Ω P.φ → g (lift P q).1 = q := by
  have sm := P.rep.2.1.1.2.1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds hp.1)
  obtain ⟨s,d⟩ := data_immersion sm hi
  obtain ⟨g,hg,he⟩ := smooth_local_retraction s d
  rw [critical_data P hp] at hg
  refine ⟨g ∘ extendData, hg.comp _ ?_,?_⟩
  · let A := (ContinuousLinearMap.compL ℝ (U l N) (E l) ℝ).flip
      (ContinuousLinearMap.fst ℝ (E l) (E N))
    exact contDiffAt_fst.prodMk (A.contDiff.contDiffAt.comp _ contDiffAt_snd)
  · filter_upwards [he] with q hq hcrit
    rw [Function.comp_apply,← critical_data P hcrit]
    exact hq


lemma normalized_mem {a : Space l n N → ℂ} {K : Set (Space l n N)}
    (hk : IsCompact K) (hs : ∀ p ∈ tsupport a, p.2 ≠ 0 → (p.1,‖p.2‖⁻¹ • p.2) ∈ K)
    {p} (hp : p ∈ phaseEssentialSupport a) : (p.1,‖p.2‖⁻¹ • p.2) ∈ K := by
  let G := fun p : Space l n N => (p.1,‖p.2‖⁻¹ • p.2)
  let S := {p : Space l n N | p.2 ≠ 0 ∧ G p ∉ K}
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    have hc : ContinuousAt G q := continuousAt_fst.prodMk
      ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.mpr hq.1)).smul continuousAt_snd)
    exact inter_mem (continuousAt_snd.eventually_ne hq.1)
      (hc (hk.isClosed.isOpen_compl.mem_nhds hq.2))
  by_contra hn
  apply hp.2
  refine ⟨S,⟨op,fun q hq => ⟨hq.1,?_⟩⟩,⟨hp.1,hn⟩,?_⟩
  · intro R hR
    have e : G (q.1,R • q.2) = G q := by
      simp [G,norm_smul,Real.norm_of_nonneg hR.le,mul_inv_rev,mul_smul,
        inv_smul_smul₀ hR.ne']
    exact ⟨smul_ne_zero hR.ne' hq.1, e.symm ▸ hq.2⟩
  · have van (ds : List (Space l n N)) : ∀ q ∈ S, partials ds a q = 0 := by
      induction ds with
      | nil =>
        intro q hq
        by_contra h
        exact hq.2 (hs q (subset_tsupport a h) hq.1)
      | cons v ds ih =>
        intro q hq
        have hz : partials ds a =ᶠ[𝓝 q] 0 := (op.eventually_mem hq).mono ih
        change fderiv ℝ (partials ds a) q v = 0
        rw [hz.fderiv_eq]
        simp
    intro m v w
    refine ⟨0,le_rfl,fun q hq => ?_⟩
    rw [van _ q hq.1,norm_zero,zero_mul]

lemma essential_scale {a : Space l n N → ℂ} {p} (hp : p ∈ phaseEssentialSupport a)
    {R : ℝ} (hr : 0 < R) : (p.1,R • p.2) ∈ phaseEssentialSupport a := by
  refine ⟨smul_ne_zero hr.ne' hp.1,?_⟩
  rintro ⟨V,hV,hv,hb⟩
  have hh := (hV.2 _ hv).2 R⁻¹ (inv_pos.mpr hr)
  exact hp.2 ⟨V,hV,by simpa only [inv_smul_smul₀ hr.ne'] using hh,hb⟩

lemma lift_phase (P : Patch Y X N) {p} (hp : p ∈ P.Ω) :
    (phaseLift P.φ p).2 = (lift P p).1.2.coprod (-(lift P p).2.2) := by
  obtain ⟨a,b,c⟩ := lift_derivatives P hp
  apply ContinuousLinearMap.ext
  intro v
  rw [c,ContinuousLinearMap.coprod_apply,a,neg_apply,b,neg_neg,← map_add]
  simp

lemma compact_active (P : Patch Y X N) {K : Set (Space l n N)}
    (hk : IsCompact K) (hs : K ⊆ P.Ω) :
    IsCompact (K ∩ (criticalSet P.Ω P.φ ∩ phaseEssentialSupport P.a)) := by
  obtain ⟨hg,he,_⟩ := phaseGeometry P.rep.2.1
  let G := fun p => (fderiv ℝ P.φ p).comp (ContinuousLinearMap.inr ℝ (E l × E n) (E N))
  have eq : K ∩ (criticalSet P.Ω P.φ ∩ phaseEssentialSupport P.a) =
      (K ∩ G ⁻¹' {0}) ∩ closure (phaseEssentialSupport P.a) := by
    rw [he]
    ext p
    constructor
    · rintro ⟨h,⟨_,e⟩,a⟩
      exact ⟨⟨h,e⟩,subset_closure a⟩
    · rintro ⟨⟨h,e⟩,a⟩
      refine ⟨h,⟨hs h,e⟩,(P.rep.2.1.1.1.2 _ (hs h)).1,?_⟩
      rintro ⟨V,hV,hp,hb⟩
      obtain ⟨q,hq,ha⟩ := mem_closure_iff.mp a V hV.1 hp
      exact ha.2 ⟨V,hV,hq,hb⟩
  rw [eq]
  have hc : ContinuousOn G K := hg.continuousOn.mono hs
  exact (hk.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hk.isClosed isClosed_singleton)
    Set.inter_subset_left).inter_right isClosed_closure


lemma lift_smooth (P : Patch Y X N) {p} (hp : p ∈ P.Ω) :
    ContDiffAt ℝ ∞ (lift P) p := by
  have sm := P.rep.2.1.1.2.1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds hp)
  unfold lift
  refine (contDiffAt_fst.fst.prodMk ?_).prodMk (contDiffAt_fst.snd.prodMk (ContDiffAt.neg ?_))
  · apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_fst.fst (by simp)
    exact sm.comp (p,p.1.1) ((contDiffAt_snd.prodMk contDiffAt_fst.fst.snd).prodMk
      contDiffAt_fst.snd)
  · apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_fst.snd (by simp)
    exact sm.comp (p,p.1.2) ((contDiffAt_fst.fst.fst.prodMk contDiffAt_snd).prodMk
      contDiffAt_fst.snd)

/-- A fixed nonzero lifted covector fixes the radius over each angular
critical point. Compactness uses the essential support at infinity. -/
theorem compact_branches (F : Family Y X r) (c : Rel l n) (j : Fin r) :
    IsCompact (branches F c j) := by
  let P := F.P j
  obtain ⟨K,hk,hsub,hs⟩ := P.rep.2.2.1
  let A := K ∩ active F j
  have ha : IsCompact A := compact_active P hk hsub
  let D := ‖c.1.2.coprod (-c.2.2)‖
  rcases (branches F c j).eq_empty_or_nonempty with he|⟨p,hp⟩
  · rw [he]; exact isCompact_empty
  have dpos : 0 < D := by
    unfold D
    rw [← hp.2,← lift_phase P hp.1.1.1]
    exact norm_pos_iff.mpr (P.rep.2.1.2 _ hp.1.1).2
  let R := fun q => D / ‖(phaseLift P.φ q).2‖
  let G := fun q : Space l n (F.N j) => (q.1,R q • q.2)
  obtain ⟨_,_,hc,hr⟩ := phaseGeometry P.rep.2.1
  have hc' : ContinuousOn R A := continuousOn_const.div
    ((hc.continuousOn.mono fun _ h => hsub h.1).snd.norm)
    (fun q h => norm_ne_zero_iff.mpr (P.rep.2.1.2 q h.2.1).2)
  have hg : IsCompact (G '' A) :=
    ha.image_of_continuousOn (continuousOn_fst.prodMk (hc'.smul continuousOn_snd))
  have hsub' : G '' A ⊆ active F j := by
    rintro _ ⟨q,hq,rfl⟩
    have pos : 0 < R q := div_pos dpos (norm_pos_iff.mpr (P.rep.2.1.2 q hq.2.1).2)
    exact ⟨((hr q hq.2.1).2.2.2.1 _ pos).1,essential_scale hq.2.2 pos⟩
  have eq : branches F c j = (G '' A) ∩ lift P ⁻¹' {c} := by
    ext q
    constructor
    · rintro ⟨hq,hc⟩
      have pos := norm_pos_iff.mpr hq.2.1
      let w := (q.1,‖q.2‖⁻¹ • q.2)
      obtain ⟨hw,he⟩ := (hr q hq.1).2.2.2.1 _ (inv_pos.mpr pos)
      have hw' : w ∈ A := ⟨normalized_mem hk hs hq.2,hw,essential_scale hq.2 (inv_pos.mpr pos)⟩
      have e : R w = ‖q.2‖ := by
        have hD : ‖(phaseLift P.φ q).2‖ = D := by
          rw [lift_phase P hq.1.1,hc]
        unfold R w
        rw [he,Prod.snd,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,hD]
        field_simp
      refine ⟨⟨w,hw',?_⟩,hc⟩
      unfold G
      rw [e]
      exact Prod.ext rfl (smul_inv_smul₀ pos.ne' q.2)
    · exact fun h => ⟨hsub' h.1,h.2⟩
  rw [eq]
  have cl : ContinuousOn (lift P) (G '' A) := fun q h =>
    (lift_smooth P (hsub' h).1.1).continuousAt.continuousWithinAt
  exact hg.of_isClosed_subset (cl.preimage_isClosed_of_isClosed hg.isClosed isClosed_singleton)
    Set.inter_subset_left

theorem finite_branches {m : ℝ} (h : Hyp F C m) (c : Rel l n) (j : Fin r) :
    (branches F c j).Finite := by
  apply (compact_branches F c j).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  obtain ⟨g,_,hg⟩ := inverse_data (F.P j) hp.1.1 (h.immersed j p hp.1)
  obtain ⟨S,hs,ho,hm⟩ := mem_nhds_iff.mp hg
  refine ⟨S,ho,Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hm,hp⟩,?_⟩⟩
  intro q hq
  have h1 := hs hq.1 hq.2.1.1
  have h2 := hg.self_of_nhds hp.1.1
  rw [hq.2.2] at h1
  rw [hp.2] at h2
  exact h1.symm.trans h2


open private weightRatio from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

lemma smooth_leading (P : Patch Y X N) :
    ∃ a : Space l n N → ℂ, ContDiffOn ℝ ∞ a P.Ω ∧ ∀ p ∈ P.Ω,
      Tendsto (fun R : ℝ => (R ^ (-phaseOrder (l+n) N P.order) : ℝ) •
        P.a (p.1,R • p.2)) atTop (𝓝 (a p)) := by
  have hc := P.rep.2.2.2.1
  rw [finrank_prod,show finrank ℝ (E l) = l by simp [E],
    show finrank ℝ (E n) = n by simp [E]] at hc
  let μ := phaseOrder (l+n) N P.order
  obtain ⟨_,χ,b,hχ,hb,hrem⟩ := hc
  refine ⟨b 0,(hb 0).1.mono (fun p hp => ⟨(P.rep.1 hp).1,(P.rep.2.1.1.1.2 p hp).1⟩), fun p hp => ?_⟩
  have hbase := (P.rep.1 hp).1
  have hn := (P.rep.2.1.1.1.2 p hp).1
  obtain ⟨B,hB,h⟩ := (hrem 1 (by decide)).2 {p.1} (Set.singleton_subset_iff.mpr hbase)
    isCompact_singleton [] []
  obtain ⟨D,hD⟩ := weightRatio (isCompact_singleton (x := ((0 : E 0),p.2)))
    (by rintro _ rfl; exact hn) (μ-1)
  obtain ⟨M,hM⟩ := hχ.2.2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_const_nhds.div_atTop (a := B * D) tendsto_id)
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_gt_atTop (M / ‖p.2‖)] with R hR hr
  have pos := zero_lt_one.trans_le hR
  have cut : χ (R • p.2) = 1 := hM _ (by
    rw [norm_smul,Real.norm_of_nonneg pos.le]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hr)
  have bound : ‖P.a (p.1,R • p.2) - (R ^ μ : ℝ) • b 0 p‖ ≤
      B * rho (R • p.2) ^ (μ-1) := by
    have hv := h (p.1,R • p.2) ⟨rfl,Set.mem_univ _⟩
    simpa [partials,cut,(hb 0).2 _ hbase _ hn _ pos,μ] using hv
  have factor : (R ^ (-μ) : ℝ) • (P.a (p.1,R • p.2) - (R ^ μ : ℝ) • b 0 p) =
      (R ^ (-μ) : ℝ) • P.a (p.1,R • p.2) - b 0 p := by
    rw [smul_sub,smul_smul,← Real.rpow_add pos,neg_add_cancel,Real.rpow_zero,one_smul]
  change ‖(R ^ (-μ) : ℝ) • P.a (p.1,R • p.2) - b 0 p‖ ≤ B * D / R
  rw [← factor,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg pos.le _)]
  apply (mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg pos.le _)).trans
  have hd := hD R hR (0,p.2) rfl
  change (rho (R • p.2) / R) ^ (μ-1) ≤ D at hd
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hB) pos.le)
  rw [Real.div_rpow (show 0 ≤ rho (R • p.2) from Real.sqrt_nonneg _) pos.le,Real.rpow_sub_one pos.ne',
    Real.rpow_neg pos.le]
  apply le_of_eq
  field_simp

lemma leading_zero (P : Patch Y X N) {p : Space l n N} {a : ℂ}
    (hp : p ∈ P.Ω) (hn : p ∉ phaseEssentialSupport P.a)
    (ha : Tendsto (fun R : ℝ => (R ^ (-phaseOrder (l+n) N P.order) : ℝ) •
        P.a (p.1,R • p.2)) atTop (𝓝 a)) : a = 0 := by
  have hne := (P.rep.2.1.1.1.2 p hp).1
  obtain ⟨V,hV,hv,hb⟩ := not_not.mp (fun h => hn ⟨hne,h⟩)
  let μ := phaseOrder (l+n) N P.order
  obtain ⟨B,hB,h⟩ := hb (μ-1) [] []
  obtain ⟨D,hD⟩ := weightRatio (isCompact_singleton (x := ((0 : E 0),p.2)))
    (by rintro _ rfl; exact hne) (μ-1)
  apply tendsto_nhds_unique ha
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_const_nhds.div_atTop (a := B * D) tendsto_id)
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (1 / ‖p.2‖)] with R hR hr
  have pos := zero_lt_one.trans_le hR
  have bound : ‖P.a (p.1,R • p.2)‖ ≤ B * rho (R • p.2) ^ (μ-1) := by
    have he : 1 ≤ ‖R • p.2‖ := by
      rw [norm_smul,Real.norm_of_nonneg pos.le]
      exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mp hr
    simpa [partials] using h (p.1,R • p.2) ⟨(hV.2 p hv).2 R pos,he⟩
  change ‖(R ^ (-μ) : ℝ) • P.a (p.1,R • p.2)‖ ≤ B * D / R
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg pos.le _)]
  apply (mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg pos.le _)).trans
  have hd := hD R hR (0,p.2) rfl
  change (rho (R • p.2) / R) ^ (μ-1) ≤ D at hd
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hB) pos.le)
  rw [Real.div_rpow (show 0 ≤ rho (R • p.2) from Real.sqrt_nonneg _) pos.le,Real.rpow_sub_one pos.ne',
    Real.rpow_neg pos.le]
  apply le_of_eq
  field_simp

def RegularFrame (F : Family Y X r) (A : SplitBase l n) (c : Rel l n) :=
  ∀ j, ∀ q ∈ branches F c j,
    (jac (fun u : Space A.i A.k (F.N j) => (F.P j).φ (A.B u.1,u.2))
       (A.B.symm q.1,q.2)).det ≠ 0

theorem total_unique {A : SplitBase l n} {c : Rel l n} {s t : ℂ}
    (hs : Total F A c s) (ht : Total F A c t) : s = t := by
  obtain ⟨b,rfl,hb⟩ := hs
  obtain ⟨d,rfl,hd⟩ := ht
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨S,a,hS,ha,he⟩ := hb j
  obtain ⟨T,e,hT,hh,hf⟩ := hd j
  have eq : S = T := Finset.coe_injective (hS.trans hT.symm)
  subst T
  rw [he,hf]
  apply Finset.sum_congr rfl
  intro q hq
  rw [tendsto_nhds_unique (ha q hq).2 (hh q hq).2]

theorem total_exists {m : ℝ} (h : Hyp F C m) {A : SplitBase l n} {c : Rel l n}
    (hr : RegularFrame F A c) : ∃! s, Total F A c s := by
  classical
  choose a _ ha using fun j => smooth_leading (F.P j)
  let S := fun j => (finite_branches h c j).toFinset
  let b := fun j => ∑ q ∈ S j,
    Conversion.transition (fun u : Space A.i A.k (F.N j) => (F.P j).φ (A.B u.1,u.2))
      (A.B.symm q.1,q.2) (a j q)
  suffices ht : Total F A c (∑ j, b j) from ⟨_,ht,fun _ hu => total_unique hu ht⟩
  refine ⟨b,rfl,fun j => ⟨S j,a j,Set.Finite.coe_toFinset _,?_,rfl⟩⟩
  intro q hq
  have hmem := (Set.Finite.mem_toFinset (finite_branches h c j)).mp hq
  exact ⟨hr j q hmem,ha j q hmem.1.1.1⟩


private theorem inverse_near {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {f : D → H} {p : D}
    (hs : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x)
    (dim : finrank ℝ D = finrank ℝ H)
    (hi : ∀ v, fderiv ℝ f p v = 0 → v = 0) :
    ∃ G : H → D, (∀ᶠ x in 𝓝 p, G (f x) = x) ∧
      ∀ᶠ y in 𝓝 (f p), ContDiffAt ℝ ∞ G y ∧ f (G y) = y := by
  have inj := (injective_iff_map_eq_zero (fderiv ℝ f p)).mpr hi
  let L := (LinearEquiv.ofBijective (fderiv ℝ f p).toLinearMap ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv
  have hF := hs.self_of_nhds
  have hd : HasFDerivAt f (L : D →L[ℝ] H) p :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  let b := hF.toOpenPartialHomeomorph f hd (by simp)
  have hp : p ∈ b.source := hF.mem_toOpenPartialHomeomorph_source hd _
  refine ⟨b.symm, (b.open_source.eventually_mem hp).mono fun _ hx => b.left_inv hx, ?_⟩
  have hb : Tendsto b.symm (𝓝 (b p)) (𝓝 p) := by
    simpa [b.left_inv hp] using (b.symm.continuousAt (b.map_source hp)).tendsto
  have inv : ∀ᶠ u in 𝓝 p, (fderiv ℝ f u).IsInvertible :=
    (hF.fderiv_right (m := 1) (by simp)).continuousAt.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem
        (show (fderiv ℝ f p).IsInvertible from ⟨L,rfl⟩))
  change ∀ᶠ x in 𝓝 (b p), _
  filter_upwards [hb.eventually inv,hb.eventually hs,
    b.open_target.eventually_mem (b.map_source hp)] with x hx hy hz
  obtain ⟨l,he⟩ := hx
  have db : HasFDerivAt f (l : D →L[ℝ] H) (b.symm x) := by
    rw [he]; exact (hy.differentiableAt (by simp)).hasFDerivAt
  exact ⟨b.contDiffAt_symm hz db hy,b.right_inv hz⟩

theorem submersion_coordinates {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {f : D → H} {p : D} {e : ℕ}
    (hs : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x)
    (h : Function.Surjective (fderiv ℝ f p))
    (hd : finrank ℝ (LinearMap.ker (fderiv ℝ f p).toLinearMap) = e) :
    ∃ (T : D →L[ℝ] E e) (G : H × E e → D),
      (∀ᶠ x in 𝓝 p, G (f x,T x) = x) ∧
      ∀ᶠ y in 𝓝 (f p,T p), ContDiffAt ℝ ∞ G y ∧ f (G y) = y.1 ∧ T (G y) = y.2 := by
  let A := (fderiv ℝ f p).toLinearMap
  let K := LinearMap.ker A
  let B : K ≃ₗ[ℝ] E e := LinearEquiv.ofFinrankEq _ _ (hd.trans (by simp [E]))
  obtain ⟨R,hr⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let T := (B.toLinearMap.comp R).toContinuousLinearMap
  let J := fun x => (f x,T x)
  have hj : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ J x :=
    hs.mono fun _ hx => hx.prodMk T.contDiff.contDiffAt
  have dim : finrank ℝ D = finrank ℝ (H × E e) := by
    have hh := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr h,finrank_top] at hh
    rw [finrank_prod,← B.finrank_eq]
    exact hh.symm
  have hi (v) (hv : fderiv ℝ J p v = 0) : v = 0 := by
    have eq := ((hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk
      T.hasFDerivAt).fderiv
    rw [show fderiv ℝ J p = _ from eq] at hv
    have hvK : v ∈ K := congrArg Prod.fst hv
    have he : B (R v) = 0 := congrArg Prod.snd hv
    have he' : R v = (⟨v,hvK⟩ : K) := DFunLike.congr_fun hr ⟨v,hvK⟩
    rw [he'] at he
    exact congrArg Subtype.val (B.injective (he.trans (map_zero B).symm))
  obtain ⟨G,hg,hl⟩ := inverse_near hj dim hi
  exact ⟨T,G,hg,hl.mono fun y hy => ⟨hy.1,congrArg Prod.fst hy.2,congrArg Prod.snd hy.2⟩⟩

variable {N : ℕ}

def targetInput (z : E n × E n) : E n × (V n N →L[ℝ] ℝ) :=
  ((object z).1,(-(object z).2).comp (ContinuousLinearMap.fst ℝ (E n) (E N)))

lemma target_smooth (n N : ℕ) : ContDiff ℝ ∞ (targetInput (n := n) (N := N)) := by
  let A := (ContinuousLinearMap.compL ℝ (V n N) (E n) ℝ).flip
    (ContinuousLinearMap.fst ℝ (E n) (E N))
  exact contDiff_fst.prodMk (A.contDiff.comp
    (((InnerProductSpace.toDual ℝ (E n)).toContinuousLinearEquiv.contDiff.comp contDiff_snd).neg))

theorem branch_param (P : Patch Y X N) {q : Space l n N}
    (hq : q ∈ criticalSet P.Ω P.φ) (hi : Immersion P.φ q) (hz : (lift P q).2 = object z) :
    ∃ (T : Space l n N →L[ℝ] E (l-n)) (g : Param l n → Space l n N),
      g (z,T q) = q ∧ (∀ᶠ p in 𝓝 (z,T q), ContDiffAt ℝ ∞ g p ∧
        g p ∈ criticalSet P.Ω P.φ ∧ (lift P (g p)).2 = object p.1 ∧ T (g p) = p.2) ∧
      ∀ᶠ v in 𝓝 q, ∀ a, v ∈ criticalSet P.Ω P.φ → (lift P v).2 = object a → g (a,T v) = v := by
  have sm (x) (hx : x ∈ P.Ω) := P.rep.2.1.1.2.1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds hx)
  obtain ⟨sur,dim⟩ := input_submersion (sm q hq.1) hi
  have hsm : ∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ (inputEquations P.φ) x := by
    let A := (ContinuousLinearMap.compL ℝ (V n N) (Space l n N) ℝ).flip Bolker.right
    filter_upwards [P.rep.2.1.1.1.1.mem_nhds hq.1] with x hx
    exact contDiffAt_fst.snd.prodMk (A.contDiff.contDiffAt.comp x
      ((sm x hx).fderiv_right (m := ∞) (by simp)))
  obtain ⟨T,G,hG,hg⟩ := submersion_coordinates hsm sur dim
  let A := fun p : Param l n => (targetInput (N := N) p.1,p.2)
  have ha : ContDiff ℝ ∞ A := ((target_smooth n N).comp contDiff_fst).prodMk contDiff_snd
  have eq : inputEquations P.φ q = targetInput (N := N) z :=
    (input_level P hq.1 _).mpr ⟨hq,hz⟩
  rw [eq] at hg
  have he : G (A (z,T q)) = q := by
    have h := hG.self_of_nhds
    rw [eq] at h
    exact h
  refine ⟨T,G ∘ A,he,?_,?_⟩
  · have hc : Tendsto (G ∘ A) (𝓝 (z,T q)) (𝓝 q) := by
      have ht := (hg.self_of_nhds.1.continuousAt.comp (f := A)
        (ha.continuous.continuousAt (x := (z,T q)))).tendsto
      rwa [show (G ∘ A) (z,T q) = q from he] at ht
    filter_upwards [(ha.continuous.tendsto (z,T q)).eventually hg,
      hc (P.rep.2.1.1.1.1.mem_nhds hq.1)] with p hp hv
    have hh := (input_level P hv (object p.1)).mp hp.2.1
    exact ⟨hp.1.comp _ ha.contDiffAt,hh.1,hh.2,hp.2.2⟩
  · filter_upwards [hG] with v hv a hcrit ha'
    rw [(input_level P hcrit.1 _).mpr ⟨hcrit,ha'⟩] at hv
    exact hv

/-- A regular parametrization into an embedded patch of the same dimension
covers a relative neighborhood, with smooth ambient inverse coordinates. -/
theorem embedded_inverse {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {S : Set H} {f : D → H} {p : D} {d : ℕ}
    {T : Submodule ℝ H} (hd : finrank ℝ D = d)
    (hp : EmbeddedPatchAt S (f p) d T)
    (hs : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x ∧ f x ∈ S)
    (hi : Function.Injective (fderiv ℝ f p)) :
    ∃ g : H → D, (∀ᶠ x in 𝓝 p, g (f x) = x) ∧
      ∀ᶠ y in 𝓝 (f p), ContDiffAt ℝ ∞ g y ∧ (y ∈ S → f (g y) = y) := by
  obtain ⟨U,V,a,b,hu,hv,hp',_,ha,hb,he,hl,_⟩ := hp
  have inv (y) (hy : y ∈ V) (hy' : y ∈ S) : b y ∈ U ∧ a (b y) = y := by
    obtain ⟨x,hx,rfl⟩ := (show y ∈ a '' U by rw [he]; exact ⟨hy,hy'⟩)
    rw [hl hx]
    exact ⟨hx,rfl⟩
  have hf := hs.self_of_nhds.1
  have hc : ∀ᶠ x in 𝓝 p, f x ∈ V := hf.continuousAt (hv.mem_nhds hp')
  have hsm : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ (b ∘ f) x := by
    filter_upwards [hc,hs] with x hx hh
    exact (hb.contDiffAt (hv.mem_nhds hx)).comp x hh.1
  have eq : f =ᶠ[𝓝 p] a ∘ (b ∘ f) := by
    filter_upwards [hc,hs] with x hx hh
    exact (inv _ hx hh.2).2.symm
  have hd' : finrank ℝ D = finrank ℝ (E d) := by simp [E,hd]
  have inj (v) (hv' : fderiv ℝ (b ∘ f) p v = 0) : v = 0 := by
    have da := ((ha.contDiffAt (hu.mem_nhds
      (inv _ hp' hs.self_of_nhds.2).1)).differentiableAt (by simp)).hasFDerivAt
    have db := (hsm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    apply hi
    rw [map_zero,eq.fderiv_eq, (da.comp p db).fderiv,
      ContinuousLinearMap.comp_apply,hv',map_zero]
  obtain ⟨G,hG,hg⟩ := inverse_near hsm hd' inj
  have ht : Tendsto G (𝓝 ((b ∘ f) p)) (𝓝 p) := by
    simpa only [hG.self_of_nhds] using hg.self_of_nhds.1.continuousAt.tendsto
  have hb' := (hb.contDiffAt (hv.mem_nhds hp')).continuousAt.tendsto
  refine ⟨G ∘ b,hG,?_⟩
  filter_upwards [hv.mem_nhds hp',hb'.eventually hg,(ht.comp hb').eventually eq] with y hy hy' hh
  refine ⟨hy'.1.comp _ (hb.contDiffAt (hv.mem_nhds hy)),fun hys => ?_⟩
  exact hh.trans ((congrArg a hy'.2).trans (inv y hy hys).2)


def unobject (p : Axis n) : E n × E n :=
  (p.1,(InnerProductSpace.toDual ℝ (E n)).symm p.2)

lemma unobject_object (z : E n × E n) : unobject (object z) = z :=
  Prod.ext rfl ((InnerProductSpace.toDual ℝ (E n)).symm_apply_apply z.2)

lemma unobject_smooth (n : ℕ) : ContDiff ℝ ∞ (unobject (n := n)) :=
  contDiff_fst.prodMk
    ((InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)

theorem retract_inj {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : D → H} {p : D} {g : H → D}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g (f p))
    (he : ∀ᶠ x in 𝓝 p, g (f x) = x) : Function.Injective (fderiv ℝ f p) := by
  have hd := ((hg.differentiableAt (by simp)).hasFDerivAt.comp p
    (hf.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      (show id =ᶠ[𝓝 p] g ∘ f from he.mono fun _ h => h.symm)
  have eq := hd.unique (hasFDerivAt_id p)
  have inv (v) : fderiv ℝ g (f p) (fderiv ℝ f p v) = v := DFunLike.congr_fun eq v
  exact Function.LeftInverse.injective inv

/-- Smooth relation coordinates extending the prescribed object coordinates.
The second inverse coordinate is a smooth ambient function. The last
clause recovers the full relation point locally from its data projection. -/
theorem sheet_coordinates {m : ℝ} (h : Hyp F C m)
    {c : Rel l n} (j : Fin r) {q} (hq : q ∈ branches F c j) (hz : c.2 = object z) :
    ∃ (g : Param l n → Rel l n) (inv : Rel l n → E (l-n)) (t : E (l-n))
      (R : Axis l → Rel l n) (D : Axis l → Space l n (F.N j)),
      g (z,t) = c ∧
      (∀ᶠ p in 𝓝 (z,t), ContDiffAt ℝ ∞ g p ∧ ContDiffAt ℝ ∞ inv (g p) ∧
        g p ∈ C ∧ (g p).2 = object p.1 ∧ inv (g p) = p.2) ∧
      (∀ᶠ a in 𝓝 c, a ∈ C → g (unobject a.2,inv a) = a) ∧
      ContDiffAt ℝ ∞ R c.1 ∧ (∀ᶠ a in 𝓝 c, a ∈ C → R a.1 = a) ∧
      ContDiffAt ℝ ∞ D c.1 ∧ D c.1 = q ∧
      (∀ᶠ v in 𝓝 q, v ∈ criticalSet (F.P j).Ω (F.P j).φ → D (lift (F.P j) v).1 = v) ∧
      (∀ᶠ a in 𝓝 c, a ∈ C → D a.1 ∈ criticalSet (F.P j).Ω (F.P j).φ ∧
        lift (F.P j) (D a.1) = a) ∧
      (∀ᶠ a in 𝓝 c, ContDiffAt ℝ ∞ inv a) ∧
      ∃ H : Rel l n → Space l n (F.N j), ∀ᶠ a in 𝓝 c,
        ContDiffAt ℝ ∞ H a ∧ (a ∈ C → D a.1 = H a) := by
  obtain ⟨hq,rfl⟩ := hq
  have hc : lift (F.P j) q ∈ relevant F := Set.mem_iUnion.mpr ⟨j,q,hq,rfl⟩
  obtain ⟨T,hT⟩ := h.embedded _ hc
  let P := F.P j
  have hi := h.immersed j q hq
  obtain ⟨L,k,hk,hk',_⟩ := branch_param P hq.1 hi hz
  obtain ⟨D,hd,hd'⟩ := inverse_data P hq.1 hi
  let p : Param l n := (z,L q)
  let g := lift P ∘ k
  have eq : g p = lift P q := congrArg (lift P) hk
  have kt : Tendsto k (𝓝 p) (𝓝 q) := by
    simpa only [hk] using hk'.self_of_nhds.1.continuousAt.tendsto
  have hg : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ g x ∧ g x ∈ C := by
    filter_upwards [hk',kt.eventually (eventually_nhdsWithin_iff.mp (h.germs j q hq))] with x hx hy
    exact ⟨(lift_smooth P hx.2.1.1).comp x hx.1,hy hx.2.1⟩
  let B := fun a : Rel l n => (unobject a.2,L (D a.1))
  have hb : ContDiffAt ℝ ∞ B (g p) := by
    rw [eq]
    exact ((unobject_smooth n).contDiffAt.comp _ contDiffAt_snd).prodMk
      (L.contDiff.contDiffAt.comp _ (hd.comp _ contDiffAt_fst))
  have hr : ∀ᶠ x in 𝓝 p, D (g x).1 = k x := by
    filter_upwards [hk',kt.eventually hd'] with x hx hy
    exact hy hx.2.1
  have he : ∀ᶠ x in 𝓝 p, B (g x) = x := by
    filter_upwards [hr,hk'] with x hx hy
    refine Prod.ext ?_ ?_
    · change unobject (lift P (k x)).2 = x.1
      rw [hy.2.2.1,unobject_object]
    · change L (D (g x).1) = x.2
      rw [hx,hy.2.2.2]
  have hdg := retract_inj hg.self_of_nhds.1 hb he
  have dim : finrank ℝ (Param l n) = l+n := by
    have hle := (fiber_rank (P.rep.2.1.1.2.1.contDiffAt
      (P.rep.2.1.1.1.1.mem_nhds hq.1.1)) hi).2.1
    simp [Param,E]
    omega
  have hem : EmbeddedPatchAt C (g p) (l+n) T := eq.symm ▸ hT
  obtain ⟨b,hb',hbg⟩ := embedded_inverse dim hem hg hdg
  have hbp : b (g p) = p := hb'.self_of_nhds
  have bt : Tendsto b (𝓝 (g p)) (𝓝 p) := by
    simpa only [hbp] using hbg.self_of_nhds.1.continuousAt.tendsto
  refine ⟨g,fun a => (b a).2,L q,lift P ∘ D,D,eq,?_,?_,?_,?_,hd,hd'.self_of_nhds hq.1,hd',?_,?_,?_⟩
  · filter_upwards [hg,hk',hb',hg.self_of_nhds.1.continuousAt.eventually hbg] with x hx hy hz' hu
    exact ⟨hx.1,hu.1.snd,hx.2,hy.2.2.1,congrArg Prod.snd hz'⟩
  · rw [← eq]
    filter_upwards [hbg,bt.eventually hk'] with a ha hk'' hac
    have e := ha.2 hac
    have ee : (g (b a)).2 = object (b a).1 := hk''.2.2.1
    rw [e] at ee
    rw [ee,unobject_object]
    exact e
  · have e := hd'.self_of_nhds hq.1
    exact (show ContDiffAt ℝ ∞ (lift P) (D (lift P q).1) by
      rw [e]; exact lift_smooth P hq.1.1).comp _ hd
  · rw [← eq]
    filter_upwards [hbg,bt.eventually hr] with a ha hda hac
    have e := ha.2 hac
    rw [e] at hda
    rw [Function.comp_apply,hda]
    exact e
  · rw [← eq]
    filter_upwards [hbg,bt.eventually hr,bt.eventually hk'] with a ha hda hka hac
    have e := ha.2 hac
    rw [e] at hda
    rw [hda]
    exact ⟨hka.2.1,e⟩

  · rw [← eq]
    exact hbg.mono fun _ ha => ha.1.snd
  · refine ⟨k ∘ b,?_⟩
    rw [← eq]
    filter_upwards [hbg,bt.eventually hr,bt.eventually hk'] with a ha hda hka
    refine ⟨hka.1.comp a ha.1,fun hac => ?_⟩
    rw [ha.2 hac] at hda
    exact hda

/-- Smooth relation coordinates extending the prescribed object coordinates.
The second inverse coordinate is a smooth ambient function. The last
clause recovers the full relation point locally from its data projection. -/
theorem relation_coordinates {m : ℝ} (h : Hyp F C m)
    {c : Rel l n} (hc : c ∈ relevant F) (hz : c.2 = object z) :
    ∃ (g : Param l n → Rel l n) (inv : Rel l n → E (l-n)) (t : E (l-n))
      (R : Axis l → Rel l n),
      g (z,t) = c ∧
      (∀ᶠ p in 𝓝 (z,t), ContDiffAt ℝ ∞ g p ∧ ContDiffAt ℝ ∞ inv (g p) ∧
        g p ∈ C ∧ (g p).2 = object p.1 ∧ inv (g p) = p.2) ∧
      (∀ᶠ a in 𝓝 c, a ∈ C → g (unobject a.2,inv a) = a) ∧
      ContDiffAt ℝ ∞ R c.1 ∧ (∀ᶠ a in 𝓝 c, a ∈ C → R a.1 = a) := by
  obtain ⟨j,q,hq,rfl⟩ := Set.mem_iUnion.mp hc
  obtain ⟨g,i,t,R,_,he,hg,ha,hs,hr,_⟩ := sheet_coordinates h j (q := q) ⟨hq,rfl⟩ hz
  exact ⟨g,i,t,R,he,hg,ha,hs,hr⟩

def reweight (P : Piece l n) (z : E n × E n) (w : Rel l n → ℝ) : Piece l n :=
  { P with weight := P.weight * (w ∘ P.point z) }

lemma reweight_valid {P : Piece l n} (hp : Piece.Valid F P z C)
    {w : Rel l n → ℝ} (hw : ContDiff ℝ ∞ w) (hn : ∀ x, 0 ≤ w x) :
    Piece.Valid F (reweight P z w) z C := by
  refine ⟨hp.op,?_,hp.supp.mul_right,tsupport_mul_subset_left.trans hp.inside,
    fun t => mul_nonneg (hp.nonneg t) (hn _),hp.density,hp.positive,hp.symbol,
    hp.chart,hp.jacobian,hp.total,hp.compatible⟩
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t ∈ tsupport P.weight
  · have hg : ContDiffAt ℝ ∞ (P.point z) t :=
      (hp.chart t (hp.inside ht)).1.comp t (contDiffAt_const.prodMk contDiffAt_id)
    exact hp.smooth.contDiffAt.mul (hw.contDiffAt.comp t hg)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with u hu
    simp [reweight,show P.weight u = 0 from hu]

lemma share_reweight (P : Piece l n) (w : Rel l n → ℝ) (c : Rel l n) :
    (reweight P z w).share z c = P.share z c * w c := by
  classical
  unfold Piece.share
  change (if P.inv c ∈ P.U ∧ P.point z (P.inv c) = c then
    P.weight (P.inv c) * w (P.point z (P.inv c)) else 0) = _
  split <;> rename_i h
  · rw [h.2]
  · rw [zero_mul]

open scoped Manifold in
theorem assemble {m : ℝ} (h : Hyp F C m) (hz : z.2 ≠ 0)
    (charts : ∀ c ∈ relevant F, c.2 = object z →
      ∃ P : Piece l n, Piece.Valid F P z C ∧
        ∀ᶠ a in 𝓝 c, a ∈ relevant F → a.2 = object z → P.share z a = 1) :
    ∃ v : ℝ, FiberIntegral F C z v := by
  classical
  let K := {c ∈ relevant F | c.2 = object z}
  have hk : IsCompact K := h.compact z hz
  choose P hp he using fun c : K => charts c c.property.1 c.property.2
  choose V hv ho hm using fun c : K => mem_nhds_iff.mp (he c)
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover V ho
    (fun c hc => Set.mem_iUnion.mpr ⟨⟨c,hc⟩,hm _⟩)
  let e := (Fintype.equivFin s).symm
  let i := fun j => (e j).val
  have cov : K ⊆ ⋃ j, V (i j) := by
    intro c hc
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hs hc)
    obtain ⟨ha,hc'⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j,hj⟩ := e.surjective ⟨a,ha⟩
    exact Set.mem_iUnion.mpr ⟨j,by simpa [i,hj] using hc'⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, Rel l n) hk.isClosed (fun j => V (i j)) (fun j => ho _) cov
  refine ⟨_,_,fun j => reweight (P (i j)) z (ρ j),fun j =>
    reweight_valid (hp _) (contMDiff_iff_contDiff.mp (ρ j).contMDiff) (ρ.nonneg j),?_,rfl⟩
  intro c hc hcz
  rw [← ρ.sum_eq_one (show c ∈ K from ⟨hc,hcz⟩), finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro j _
  rw [share_reweight]
  by_cases hj : ρ j c = 0
  · rw [hj,mul_zero]
  · rw [hv (i j) (hρ j (subset_closure hj)) hc hcz,one_mul]

lemma supported_of_nonzero {A : SplitBase l n} {c : Rel l n} {s : ℂ}
    (ht : Total F A c s) (hn : s ≠ 0) : c ∈ relevant F := by
  by_contra hc
  obtain ⟨b,rfl,hb⟩ := ht
  apply hn
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨S,a,he,_,hs⟩ := hb j
  rw [hs]
  apply Finset.sum_eq_zero
  intro q hq
  have hq' : q ∈ branches F c j := he ▸ (show q ∈ (S : Set _) from hq)
  exact (hc (Set.mem_iUnion.mpr ⟨j,q,hq'.1,hq'.2⟩)).elim

variable {m : ℝ}

/-- It suffices to produce the density and the joint symbol locally in
the object coordinates, with no compact support conditions on either. -/
theorem assemble_germs (changeFrame : FrameChange.Expected.nonzero_iff)
    (h : Hyp F C m) (hz : z.2 ≠ 0)
    (localData : ∀ c ∈ relevant F, c.2 = object z →
      ∀ (g : Param l n → Rel l n) (inv : Rel l n → E (l-n)) (t : E (l-n)),
      g (z,t) = c →
      (∀ᶠ p in 𝓝 (z,t), ContDiffAt ℝ ∞ g p ∧ ContDiffAt ℝ ∞ inv (g p) ∧
        g p ∈ C ∧ (g p).2 = object p.1 ∧ inv (g p) = p.2) →
      (∀ᶠ a in 𝓝 c, a ∈ C → g (unobject a.2,inv a) = a) →
      ∃ (A : SplitBase l n) (D : E (l-n) → ℝ) (s : E (l-n) → ℂ),
        ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ D u ∧ 0 < D u ∧ ContDiffAt ℝ ∞ s u ∧
          Measure.map (fderiv ℝ (project A ∘ g) (z,u)) volume =
            ENNReal.ofReal (D u)⁻¹ • volume ∧ Total F A (g (z,u)) (s u)) :
    ∃ v : ℝ, FiberIntegral F C z v := by
  apply assemble h hz
  intro c hc hcz
  obtain ⟨g,i,t,_,he,hg,hi,_⟩ := relation_coordinates h hc hcz
  obtain ⟨A,D,s,hd⟩ := localData c hc hcz g i t he hg hi
  have ht : Tendsto (fun u => (z,u)) (𝓝 t) (𝓝 (z,t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨W,hw,ho,hm⟩ := mem_nhds_iff.mp (hd.and (ht.eventually hg.eventually_nhds))
  obtain ⟨d,hd',hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hm)
  let b : ContDiffBump t := ⟨d/2,d,half_pos hd',half_lt_self hd'⟩
  let P : Piece l n := ⟨A,g,i,W,b,D,s⟩
  have tot : ∀ u ∈ W, Total F A (g (z,u)) (s u) := fun _ hu => (hw hu).1.2.2.2.2
  refine ⟨P,⟨ho,b.contDiff,b.hasCompactSupport,?_,b.nonneg',
    fun u hu => (hw hu).1.1.contDiffWithinAt,fun u hu => (hw hu).1.2.1,
    fun u hu => (hw hu).1.2.2.1.contDiffWithinAt,?_,fun u hu => (hw hu).1.2.2.2.1,
    tot,?_⟩,?_⟩
  · change tsupport (⇑b) ⊆ W
    rw [b.tsupport_eq]
    exact hsub
  · intro u hu
    have H := (hw hu).2
    exact ⟨H.self_of_nhds.1,H.self_of_nhds.2.1,H.mono fun _ hx => hx.2.2⟩
  · intro u hu B a ha hn
    exact (changeFrame h (supported_of_nonzero ha hn) ha (tot u hu)).mp hn
  · have ht' : Tendsto i (𝓝 c) (𝓝 t) := by
      rw [← he]
      simpa only [hg.self_of_nhds.2.2.2.2] using hg.self_of_nhds.2.1.continuousAt.tendsto
    filter_upwards [hi,ht' (ho.mem_nhds hm),ht'.eventually b.eventuallyEq_one] with a ha hu hb hr hz'
    obtain ⟨j,q,hq,rfl⟩ := Set.mem_iUnion.mp hr
    have eq := ha ((eventually_nhdsWithin_iff.mp (h.germs j q hq)).self_of_nhds hq.1)
    rw [hz',unobject_object] at eq
    unfold Piece.share
    rw [ite_eq_left ⟨hu,eq⟩]
    exact hb

theorem empty_fiber (h : Hyp F C m) (hz : z.2 ≠ 0)
    (he : ∀ c ∈ relevant F, c.2 ≠ object z) : ∃ v, FiberIntegral F C z v :=
  assemble h hz fun c hc hcz => (he c hc hcz).elim

section Density
variable {D H T : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup T] [NormedSpace ℝ T]

lemma smooth_det {f : T → D →L[ℝ] D} {t : T} (hf : ContDiffAt ℝ ∞ f t) :
    ContDiffAt ℝ ∞ (fun x => LinearMap.det (f x).toLinearMap) t := by
  classical
  let b := Module.finBasis ℝ D
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro j _
  simp only [LinearMap.toMatrix_apply]
  exact (b.coord (σ j)).toContinuousLinearMap.contDiff.contDiffAt.comp t
    (hf.clm_apply (contDiffAt_const (c := b j)))

variable [MeasurableSpace D] [BorelSpace D] [MeasurableSpace H] [BorelSpace H]
open MeasureTheory.Measure in
theorem smooth_density (μ : Measure D) [IsAddHaarMeasure μ]
    (ν : Measure H) [IsAddHaarMeasure ν] {f : T → D →L[ℝ] H} {t : T}
    (hf : ∀ᶠ x in 𝓝 t, ContDiffAt ℝ ∞ f x) (hi : (f t).IsInvertible) :
    ∃ d : T → ℝ, ∀ᶠ x in 𝓝 t, ContDiffAt ℝ ∞ d x ∧ 0 < d x ∧
      Measure.map (f x) μ = ENNReal.ofReal (d x)⁻¹ • ν := by
  obtain ⟨L,hL⟩ := hi
  let a := addHaarScalarFactor (μ.map L) ν
  have ha : 0 < (a : ℝ) := addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map L) ν
  have hμ : μ.map L = ENNReal.ofReal (a : ℝ) • ν := by
    rw [ENNReal.ofReal_coe_nnreal]
    exact isAddLeftInvariant_eq_smul _ _
  let g := fun x => L.symm.toContinuousLinearMap.comp (f x)
  let δ := fun x => LinearMap.det (g x).toLinearMap
  have hs : ∀ᶠ x in 𝓝 t, ContDiffAt ℝ ∞ δ x :=
    hf.mono fun x hx => smooth_det (contDiffAt_const.clm_comp hx)
  have ht : δ t ≠ 0 := by
    have he : (g t).toLinearMap = LinearMap.id := by
      ext v
      simp [g,← hL]
    simp [δ,he]
  refine ⟨fun x => |δ x| / (a : ℝ),?_⟩
  filter_upwards [hs,hs.self_of_nhds.continuousAt.eventually_ne ht] with x hx hn
  refine ⟨(hx.abs hn).div_const _,div_pos (abs_pos.mpr hn) ha,?_⟩
  have eq : ⇑(f x) = L ∘ (g x).toLinearMap := by
    funext v
    simp [g]
  rw [eq,← Measure.map_map L.continuous.measurable ((g x).toLinearMap.continuous_of_finiteDimensional.measurable),
    map_linearMap_addHaar_eq_smul_addHaar μ (f := (g x).toLinearMap) hn, Measure.map_smul, hμ,smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  simp [δ,abs_inv,div_eq_mul_inv,mul_comm]
  exact L.continuous.measurable.aemeasurable
end Density

theorem of_mixed_charts (changeFrame : FrameChange.Expected.nonzero_iff)
    (h : Hyp F C m) (hz : z.2 ≠ 0)
    (charts : ∀ c ∈ relevant F, c.2 = object z →
      ∀ (g : Param l n → Rel l n) (inv : Rel l n → E (l-n)) (t : E (l-n)),
      g (z,t) = c →
      (∀ᶠ p in 𝓝 (z,t), ContDiffAt ℝ ∞ g p ∧ ContDiffAt ℝ ∞ inv (g p) ∧
        g p ∈ C ∧ (g p).2 = object p.1 ∧ inv (g p) = p.2) →
      (∀ᶠ a in 𝓝 c, a ∈ C → g (unobject a.2,inv a) = a) →
      ∃ (A : SplitBase l n) (s : E (l-n) → ℂ),
        (fderiv ℝ (project A ∘ g) (z,t)).IsInvertible ∧
        (∀ᶠ p in 𝓝 (z,t), ContDiffAt ℝ ∞ (project A ∘ g) p) ∧
        ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ s u ∧ Total F A (g (z,u)) (s u)) :
    ∃ v : ℝ, FiberIntegral F C z v := by
  apply assemble_germs changeFrame h hz
  intro c hc hcz g i t he hg hi
  obtain ⟨A,s,hinv,hsm,hs⟩ := charts c hc hcz g i t he hg hi
  have ht : Tendsto (fun u => (z,u)) (𝓝 t) (𝓝 (z,t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hf : ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞
      (fun v => fderiv ℝ (project A ∘ g) (z,v)) u := by
    filter_upwards [ht.eventually hsm] with u hu
    exact (hu.fderiv_right (m := ∞) (by simp)).comp u (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨D,hd⟩ := smooth_density ((volume.prod volume).prod volume) (volume.prod volume) hf hinv
  refine ⟨A,D,s,?_⟩
  filter_upwards [hd,hs] with u hu hv
  exact ⟨hu.1,hu.2.1,hv.1,hu.2.2,hv.2⟩

theorem branches_near (F : Family Y X r) (j : Fin r) (c : Rel l n)
    {W : Set (Space l n (F.N j))} (ho : IsOpen W) (hs : branches F c j ⊆ W) :
    ∀ᶠ a in 𝓝 c, a.2 = c.2 → branches F a j ⊆ W := by
  let P := F.P j
  by_cases hn : c.2.2 = 0
  · filter_upwards with a ha q hq
    have nz : (lift P q).2.2 ≠ 0 := neg_ne_zero.mpr (P.legs q hq.1).2
    exact (nz (by rw [hq.2,ha,hn])).elim
  obtain ⟨K,hk,hsub,hsupp⟩ := P.rep.2.2.1
  let A := K ∩ active F j
  have ha : IsCompact A := compact_active P hk hsub
  let R := fun q => ‖c.2.2‖ / ‖(lift P q).2.2‖
  let G := fun q : Space l n (F.N j) => (q.1,R q • q.2)
  have nz (q) (hq : q ∈ active F j) : (lift P q).2.2 ≠ 0 :=
    neg_ne_zero.mpr (P.legs q hq).2
  have cl : ContinuousOn (lift P) (active F j) :=
    fun _ h => (lift_smooth P h.1.1).continuousAt.continuousWithinAt
  have cr : ContinuousOn R A := continuousOn_const.div
    (cl.snd.snd.norm.mono Set.inter_subset_right)
    (fun q h => norm_ne_zero_iff.mpr (nz q h.2))
  have hg : IsCompact (G '' A) :=
    ha.image_of_continuousOn (continuousOn_fst.prodMk (cr.smul continuousOn_snd))
  obtain ⟨_,_,_,hr⟩ := phaseGeometry P.rep.2.1
  have sub : G '' A ⊆ active F j := by
    rintro _ ⟨q,hq,rfl⟩
    have pos : 0 < R q := div_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr (nz _ hq.2))
    exact ⟨((hr q hq.2.1).2.2.2.1 _ pos).1,essential_scale hq.2.2 pos⟩
  have bad := (hg.inter_right ho.isClosed_compl).image_of_continuousOn
    (cl.mono (Set.inter_subset_left.trans sub))
  have avoid : c ∉ lift P '' (G '' A ∩ Wᶜ) := by
    rintro ⟨q,hq,eq⟩
    exact hq.2 (hs ⟨sub hq.1,eq⟩)
  filter_upwards [bad.isClosed.isOpen_compl.mem_nhds avoid] with a hbad he q hq
  by_contra hq'
  apply hbad
  refine ⟨q,⟨?_,hq'⟩,hq.2⟩
  have pos := norm_pos_iff.mpr hq.1.2.1
  let w := (q.1,‖q.2‖⁻¹ • q.2)
  obtain ⟨hw,eq⟩ := (hr q hq.1.1).2.2.2.1 _ (inv_pos.mpr pos)
  have hw' : w ∈ A := ⟨normalized_mem hk hsupp hq.1.2,hw,essential_scale hq.1.2 (inv_pos.mpr pos)⟩
  have e : (lift P w).2.2 = ‖q.2‖⁻¹ • c.2.2 := by
    apply ContinuousLinearMap.ext
    intro x
    have d := DFunLike.congr_fun (congrArg Prod.snd eq) (0,x)
    rw [lift_phase P hw.1,lift_phase P hq.1.1.1,hq.2,he] at d
    simpa [ContinuousLinearMap.coprod_apply,w] using d
  have er : R w = ‖q.2‖ := by
    unfold R
    rw [e,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le]
    have := norm_pos_iff.mpr hn
    field_simp
  refine ⟨w,hw',?_⟩
  unfold G
  rw [er]
  exact Prod.ext rfl (smul_inv_smul₀ pos.ne' q.2)

def frameJac (A : SplitBase l n) (P : Patch Y X N) (q : Space l n N) :=
  (jac (fun u : Space A.i A.k N => P.φ (A.B u.1,u.2)) (A.B.symm q.1,q.2)).det

def term (A : SplitBase l n) (P : Patch Y X N) (q : Space l n N) (a : ℂ) :=
  Conversion.transition (fun u : Space A.i A.k N => P.φ (A.B u.1,u.2))
    (A.B.symm q.1,q.2) a

def RegularNear (A : SplitBase l n) (P : Patch Y X N) (q : Space l n N) : Prop :=
  ∀ᶠ p in 𝓝 q, frameJac A P p ≠ 0 ∧ ContDiffAt ℝ ∞ (fun v => term A P v 1) p

lemma sheet_sum (h : Hyp F C m) {c : Rel l n} (hc : c ∈ C) (hz : c.2 = object z)
    (j : Fin r) (A : SplitBase l n)
    (hr : ∀ q ∈ branches F c j, RegularNear A (F.P j) q) :
    ∃ b : Rel l n → ℂ, ∀ᶠ a in 𝓝 c, ContDiffAt ℝ ∞ b a ∧
      (a ∈ C → a.2 = c.2 →
        ∃ (S : Finset (Space l n (F.N j))) (f : Space l n (F.N j) → ℂ),
          (S : Set _) = branches F a j ∧
          (∀ q ∈ S, frameJac A (F.P j) q ≠ 0 ∧
            Tendsto (fun R : ℝ => (R ^ (-phaseOrder (l+n) (F.N j) (F.P j).order) : ℝ) •
              (F.P j).a (q.1,R • q.2)) atTop (𝓝 (f q))) ∧
          b a = ∑ q ∈ S, term A (F.P j) q (f q)) := by
  classical
  let P := F.P j
  let I := ↥(branches F c j)
  let : Fintype I := (finite_branches h c j).fintype
  obtain ⟨f,hf,hl⟩ := smooth_leading P
  have sheets (q : I) : ∃ H : Rel l n → Space l n (F.N j),
      H c = q.val ∧
      (∀ᶠ p in 𝓝 q.val, p ∈ criticalSet P.Ω P.φ → H (lift P p) = p) ∧
      (∀ᶠ a in 𝓝 c, ContDiffAt ℝ ∞ H a ∧ H a ∈ P.Ω ∧ frameJac A P (H a) ≠ 0 ∧
        ContDiffAt ℝ ∞ (fun v => term A P v 1) (H a) ∧
        (a ∈ C → H a ∈ criticalSet P.Ω P.φ ∧ lift P (H a) = a)) := by
    obtain ⟨_,_,_,_,D,_,_,_,_,_,_,he,hd,ha,_,H,hH⟩ := sheet_coordinates h j q.property hz
    have eq := (hH.self_of_nhds.2 hc).symm.trans he
    have ht : Tendsto H (𝓝 c) (𝓝 q.val) := eq ▸ hH.self_of_nhds.1.continuousAt.tendsto
    refine ⟨H,eq,?_,?_⟩
    · have ht' : Tendsto (lift P) (𝓝 q.val) (𝓝 c) := by
        simpa only [q.property.2] using (lift_smooth (F.P j) q.property.1.1.1).continuousAt.tendsto
      filter_upwards [hd,ht'.eventually hH,eventually_nhdsWithin_iff.mp
        (h.germs j q.val q.property.1)] with p hp hh hg hp'
      exact (hh.2 (hg hp')).symm.trans (hp hp')
    · filter_upwards [ha,hH,ht.eventually (hr _ q.property),
        ht (P.rep.2.1.1.1.1.mem_nhds q.property.1.1.1)] with a ha' hh hr' ho
      refine ⟨hh.1,ho,hr'.1,hr'.2,fun hca => ?_⟩
      rw [← hh.2 hca]
      exact ha' hca
  choose H he hlift hh using sheets
  let W := fun q : I => interior {p | p ∈ criticalSet P.Ω P.φ → H q (lift P p) = p}
  have hw : branches F c j ⊆ ⋃ q, W q := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p,hp⟩,mem_interior_iff_mem_nhds.mpr (hlift ⟨p,hp⟩)⟩
  have inj : ∀ᶠ a in 𝓝 c, Function.Injective (fun q => H q a) := by
    unfold Function.Injective
    apply eventually_all.mpr
    intro q
    apply eventually_all.mpr
    intro v
    by_cases e : q = v
    · exact Eventually.of_forall fun _ _ => e
    have ne : H q c ≠ H v c := by rw [he,he]; exact fun h => e (Subtype.ext h)
    filter_upwards [((hh q).self_of_nhds.1.continuousAt.prodMk_nhds
      (hh v).self_of_nhds.1.continuousAt).eventually (isOpen_ne_fun continuous_fst
        continuous_snd |>.eventually_mem ne)] with a ha ea
    exact (ha ea).elim
  let B := fun p => term A P p (f p)
  refine ⟨fun a => ∑ q, B (H q a),?_⟩
  filter_upwards [inj,eventually_all.mpr hh,branches_near F j c
    (isOpen_iUnion fun q => isOpen_interior) hw] with a hi hH hsub
  constructor
  · apply ContDiffAt.sum
    intro q _
    have hB : B = fun p => f p * term A P p 1 := by
      ext p
      simp [B,term,Conversion.transition,mul_assoc]
    rw [hB]
    exact ((hf.contDiffAt (P.rep.2.1.1.1.1.mem_nhds (hH q).2.1)).mul
      (hH q).2.2.2.1).comp a (hH q).1
  intro hac hae
  let S := (finite_branches h a j).toFinset
  let T := Finset.univ.image (fun q => H q a)
  have sub : S ⊆ T := by
    intro p hp
    have hp' := (Set.Finite.mem_toFinset (finite_branches h a j)).mp hp
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (hsub hae hp')
    have eq : H q (lift P p) = p := interior_subset hq hp'.1.1
    rw [hp'.2] at eq
    exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,eq⟩
  refine ⟨S,f,Set.Finite.coe_toFinset _,?_,?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp (sub hp)
    exact ⟨(hH q).2.2.1,hl _ (hH q).2.1⟩
  · change ∑ q, B (H q a) = ∑ p ∈ S, B p
    rw [← Finset.sum_image hi.injOn]
    symm
    apply Finset.sum_subset sub
    intro p hp hn
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq,eq⟩ := (hH q).2.2.2.2 hac
    have hne : H q a ∉ phaseEssentialSupport P.a := fun hm =>
      hn ((Set.Finite.mem_toFinset (finite_branches h a j)).mpr ⟨⟨hq,hm⟩,eq⟩)
    simp [B,term,Conversion.transition,leading_zero P hq.1 hne (hl _ hq.1)]

theorem of_frames (changeFrame : FrameChange.Expected.nonzero_iff)
    (h : Hyp F C m) (hz : z.2 ≠ 0)
    (frames : ∀ c ∈ relevant F, c.2 = object z →
      ∀ (g : Param l n → Rel l n) (inv : Rel l n → E (l-n)) (t : E (l-n)),
      g (z,t) = c →
      (∀ᶠ p in 𝓝 (z,t), ContDiffAt ℝ ∞ g p ∧ ContDiffAt ℝ ∞ inv (g p) ∧
        g p ∈ C ∧ (g p).2 = object p.1 ∧ inv (g p) = p.2) →
      (∀ᶠ a in 𝓝 c, a ∈ C → g (unobject a.2,inv a) = a) →
      ∃ A : SplitBase l n, (fderiv ℝ (project A ∘ g) (z,t)).IsInvertible ∧
        (∀ᶠ p in 𝓝 (z,t), ContDiffAt ℝ ∞ (project A ∘ g) p) ∧
        ∀ j, ∀ q ∈ branches F c j, RegularNear A (F.P j) q) :
    ∃ v : ℝ, FiberIntegral F C z v := by
  apply of_mixed_charts changeFrame h hz
  intro c hc hcz g i t he hg hi
  obtain ⟨A,hinv,hsm,hr⟩ := frames c hc hcz g i t he hg hi
  have hC : c ∈ C := he ▸ hg.self_of_nhds.2.2.1
  choose b hb using fun j => sheet_sum h hC hcz j A (hr j)
  have ht : Tendsto (fun u => (z,u)) (𝓝 t) (𝓝 (z,t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have ht' : Tendsto (fun u => g (z,u)) (𝓝 t) (𝓝 c) := by
    rw [← he]
    exact hg.self_of_nhds.1.continuousAt.tendsto.comp ht
  refine ⟨A,fun u => ∑ j, b j (g (z,u)),hinv,hsm,?_⟩
  filter_upwards [ht.eventually hg,ht'.eventually (eventually_all.mpr hb)] with u hu ha
  refine ⟨ContDiffAt.sum fun j _ => (ha j).1.comp u
    (hu.1.comp u (contDiffAt_const.prodMk contDiffAt_id)),fun j => b j (g (z,u)),rfl,?_⟩
  exact fun j => (ha j).2 hu.2.2.1 (hu.2.2.2.1.trans hcz.symm)

end JointExpansions.AN19.Bolker.FiberAtlas
end
section Signature
open Filter Topology Matrix Polynomial
open scoped Matrix.Norms.Operator
noncomputable section
namespace JointExpansions.AN19.Bolker.FiberAtlas
open AN15
variable {d : ℕ}

private lemma diag_roots (v : Fin d → ℝ) :
    (Matrix.diagonal v).charpoly.roots = Multiset.map v Finset.univ.val := by
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private lemma diag_stable (v : Fin d → ℝ) (hv : (Matrix.diagonal v).det ≠ 0) :
    ∀ᶠ w in 𝓝 v, hessianSignature (Matrix.diagonal w) =
      hessianSignature (Matrix.diagonal v) := by
  rw [Matrix.det_diagonal,Finset.prod_ne_zero_iff] at hv
  have h : ∀ᶠ w in 𝓝 v, ∀ i, ((0 < w i) = (0 < v i)) ∧ ((w i < 0) = (v i < 0)) := by
    apply eventually_all.mpr
    intro i
    rcases lt_or_gt_of_ne (hv i (Finset.mem_univ _)) with h|h
    · filter_upwards [(continuous_apply i).continuousAt.eventually (gt_mem_nhds h)] with w hw
      change w i < 0 at hw
      simp [hw,h,hw.not_gt,h.not_gt]
    · filter_upwards [(continuous_apply i).continuousAt.eventually (lt_mem_nhds h)] with w hw
      change 0 < w i at hw
      simp [hw,h,hw.not_gt,h.not_gt]
  filter_upwards [h] with w hw
  simp only [hessianSignature,diag_roots,Multiset.countP_map]
  simp only [funext (fun i => (hw i).1),funext (fun i => (hw i).2)]

theorem signature_stable {A : Matrix (Fin d) (Fin d) ℝ} (hn : A.det ≠ 0) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian → hessianSignature B = hessianSignature A := by
  let r := ‖A‖ * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ + 1
  let K := Metric.closedBall (0 : Fin d → ℝ) r
  have hk : IsCompact K := isCompact_closedBall _ _
  have good : ∀ᶠ B in 𝓝 A, ∀ v ∈ K, B.charpoly = (Matrix.diagonal v).charpoly →
      hessianSignature B = hessianSignature A := by
    apply hk.eventually_forall_of_forall_eventually
    intro v _
    by_cases e : A.charpoly = (Matrix.diagonal v).charpoly
    · have ne : (Matrix.diagonal v).det ≠ 0 := by
        rw [Matrix.det_eq_sign_charpoly_coeff,← e,← Matrix.det_eq_sign_charpoly_coeff]
        exact hn
      filter_upwards [continuous_snd.continuousAt.eventually (diag_stable v ne)] with p hp he
      simpa only [hessianSignature,he,e] using hp
    · obtain ⟨t,ht⟩ := not_forall.mp (mt Polynomial.funext e)
      rw [Matrix.eval_charpoly,Matrix.eval_charpoly] at ht
      have hd : Continuous (fun v : Fin d → ℝ => Matrix.diagonal v) := by
        apply continuous_matrix
        intro i j
        by_cases h : i = j
        · subst j; simp; fun_prop
        · simp [Matrix.diagonal_apply_ne _ h]; exact continuous_const
      have op : IsOpen {p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) |
          (Matrix.scalar _ t - p.1).det ≠ (Matrix.scalar _ t - Matrix.diagonal p.2).det} :=
        isOpen_ne_fun (continuous_const.sub continuous_fst).matrix_det
          (continuous_const.sub (hd.comp continuous_snd)).matrix_det
      filter_upwards [op.eventually_mem ht] with p hp he
      apply (hp _).elim
      rw [← Matrix.eval_charpoly,← Matrix.eval_charpoly,he]
  have hlt : ∀ᶠ B in 𝓝 A, ‖B‖ * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ < r :=
    (continuous_norm.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by exact lt_add_one _))
  filter_upwards [good,hlt] with B hb hlt' hB
  apply hb hB.eigenvalues
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by unfold r; positivity)).mpr fun i =>
      (spectrum.norm_le_norm_mul_of_mem (hB.eigenvalues_mem_spectrum_real i)).trans hlt'.le
  · rw [hB.charpoly_eq,Matrix.charpoly_diagonal]
    simp
end JointExpansions.AN19.Bolker.FiberAtlas
end
end Signature
noncomputable section
open Filter Topology MeasureTheory Module

open TopologicalSpace
open scoped ContDiff Real
namespace JointExpansions.AN19.Bolker.FiberAtlas
open AN15 Conversion FioLimits
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {l n r N i k : ℕ} {X : Opens (E n)} {Y : Opens (E l)}

lemma jac_det {φ : Space i k N → ℝ} {q : Space i k N}
    (sm : ContDiffAt ℝ ∞ φ q) : (jac φ q).det = (H φ q).det := by
  unfold jac
  erw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
  congr 1
  ext a b
  let ev := ContinuousLinearMap.apply ℝ ℝ (axis (m := i) (k := k) (N := N) a)
  have hd := ev.hasFDerivAt.comp q ((sm.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv (axis b)

lemma smooth_transition {φ : Space i k N → ℝ} {q : Space i k N}
    (hs : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ φ p) (hn : (H φ q).det ≠ 0) :
    ∀ᶠ p in 𝓝 q, (jac φ p).det ≠ 0 ∧
      ContDiffAt ℝ ∞ (fun v => Conversion.transition φ v 1) p := by
  let M := fun v => Matrix.reindex finSumFinEquiv finSumFinEquiv (H φ v)
  have entry (p) (hp : ContDiffAt ℝ ∞ φ p) (a b : Idx k N) :
      ContDiffAt ℝ ∞ (fun v => H φ v a b) p :=
    (((hp.fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hd (p) (hp : ContDiffAt ℝ ∞ φ p) :
      ContDiffAt ℝ ∞ (fun v => (H φ v).det) p := by
    simp_rw [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
      (contDiffAt_prod fun j _ => entry _ hp _ _)
  have cm : ContinuousAt M q := by
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    intro b
    exact (entry q hs.self_of_nhds (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)).continuousAt
  have neq : (M q).det ≠ 0 := by rwa [Matrix.det_reindex_self]
  have eq : ∀ᶠ p in 𝓝 q, (jac φ p).det = (H φ p).det ∧
      (H φ p).det ≠ 0 ∧ sig (H φ p) = sig (H φ q) := by
    filter_upwards [hs,cm.eventually (signature_stable neq),
      (hd q hs.self_of_nhds).continuousAt.eventually_ne hn] with p hp he hne
    refine ⟨jac_det hp,hne,he (Matrix.IsHermitian.ext fun a b => ?_)⟩
    rw [star_trivial]
    exact hp.isSymmSndFDerivAt (by simp) _ _
  filter_upwards [hs,eq.eventually_nhds] with p hp he
  have h := he.self_of_nhds
  refine ⟨h.1.symm ▸ h.2.1,?_⟩
  let c := Complex.exp (Complex.I * π * ↑(sig (H φ q)) / 4)
  have hn' := abs_ne_zero.mpr h.2.1
  have hh : ContDiffAt ℝ ∞ (fun v => (1 : ℂ) * c * ↑(Real.sqrt |(H φ v).det|⁻¹)) p :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((((hd p hp).abs h.2.1).inv hn').sqrt (inv_ne_zero hn')))
  apply hh.congr_of_eventuallyEq
  filter_upwards [he] with v hv
  simp only [Conversion.transition,density,hv.1,hv.2.2,c]

lemma regular_of_hessian (A : SplitBase l n) (P : Patch Y X N) {q : Space l n N}
    (hq : q ∈ P.Ω)
    (hne : (H (fun u : Space A.i A.k N => P.φ (A.B u.1,u.2))
       (A.B.symm q.1,q.2)).det ≠ 0) : RegularNear A P q := by
  let R := fun u : Space A.i A.k N => (A.B u.1,u.2)
  let Q := fun p : Space l n N => (A.B.symm p.1,p.2)
  have sr : ContDiff ℝ ∞ R := (A.B.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have sq : ContDiff ℝ ∞ Q := (A.B.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have sm : ∀ᶠ u in 𝓝 (Q q), ContDiffAt ℝ ∞ (P.φ ∘ R) u := by
    have ho := P.rep.2.1.1.1.1
    have he : R (Q q) ∈ P.Ω := by simpa [R,Q] using hq
    filter_upwards [(sr.continuous.tendsto (Q q)) (ho.mem_nhds he)] with u hu
    exact (P.rep.2.1.1.2.1.contDiffAt (ho.mem_nhds hu)).comp _ sr.contDiffAt
  filter_upwards [(sq.continuous.tendsto q).eventually (smooth_transition sm hne)] with p hp
  exact ⟨hp.1,hp.2.comp p sq.contDiffAt⟩

open MeasureTheory.Measure in
lemma normalize (B : (E i × E k) ≃L[ℝ] (E l × E n)) (hd : 0 < l+n) :
    ∃ (L : (E i × E k) ≃L[ℝ] (E l × E n)) (s : ℝ), 0 < s ∧
      MeasurePreserving L ∧ ∀ x, L x = s • B x := by
  let μ : Measure (E i × E k) := volume.prod volume
  let ν : Measure (E l × E n) := volume.prod volume
  let a := addHaarScalarFactor (μ.map B) ν
  have ha : 0 < (a : ℝ) := addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map B) ν
  have hμ : μ.map B = ENNReal.ofReal (a : ℝ) • ν := by
    rw [ENNReal.ofReal_coe_nnreal]
    exact isAddLeftInvariant_eq_smul _ _
  let s := (a : ℝ) ^ ((finrank ℝ (E l × E n) : ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos ha _
  let S := (LinearEquiv.smulOfNeZero ℝ (E l × E n) s hs.ne').toContinuousLinearEquiv
  refine ⟨B.trans S,s,hs,⟨(B.trans S).continuous.measurable,?_⟩,fun _ => rfl⟩
  change Measure.map ((s • ·) ∘ B) μ = ν
  have hsm : Measurable (fun x : E l × E n => s • x) := S.continuous.measurable
  rw [← Measure.map_map hsm B.continuous.measurable,hμ,Measure.map_smul,
    map_addHaar_smul ν hs.ne',smul_smul,← ENNReal.ofReal_mul ha.le,
    Real.rpow_inv_natCast_pow ha.le (by simpa [E] using hd.ne'),
    abs_of_pos (inv_pos.mpr ha),mul_inv_cancel₀ ha.ne',ENNReal.ofReal_one,one_smul]
  exact hsm.aemeasurable

def Adapted (A : SplitBase l n) (I : Submodule ℝ (E l × E n)) : Prop :=
  ∀ x, x ∈ I ↔ ∃ u, A.B (u,0) = x

lemma adapted_exists (I : Submodule ℝ (E l × E n)) (hd : 0 < l+n) :
    ∃ A : SplitBase l n, Adapted A I := by
  obtain ⟨J,hj⟩ := I.exists_isCompl
  let i := finrank ℝ I
  let k := finrank ℝ J
  let R : E i ≃ₗ[ℝ] I := LinearEquiv.ofFinrankEq (E i) I (by simp [E,i])
  let T : E k ≃ₗ[ℝ] J := LinearEquiv.ofFinrankEq (E k) J (by simp [E,k])
  let B := ((R.prodCongr T).trans (I.prodEquivOfIsCompl J hj)).toContinuousLinearEquiv
  obtain ⟨L,s,hs,hL,eq⟩ := normalize B hd
  have he (u : E i) : L (u,0) = s • (R u : E l × E n) := by
    rw [eq]
    change s • ((R u : E l × E n) + (T 0 : E l × E n)) = _
    simp
  refine ⟨⟨i,k,L,hL⟩,fun x => ?_⟩
  change x ∈ I ↔ ∃ u, L (u,0) = x
  constructor
  · intro hx
    obtain ⟨u,hu⟩ := R.surjective (s⁻¹ • (⟨x,hx⟩ : I))
    exact ⟨u,by rw [he,hu]; exact smul_inv_smul₀ hs.ne' x⟩
  · rintro ⟨u,rfl⟩
    rw [he]
    exact I.smul_mem _ (R u).property

abbrev Base (l n : ℕ) := E l × E n

def base : Rel l n →L[ℝ] Base l n :=
  ((ContinuousLinearMap.fst ℝ (E l) (E l →L[ℝ] ℝ)).comp (ContinuousLinearMap.fst ℝ (Axis l) (Axis n))).prod
    ((ContinuousLinearMap.fst ℝ (E n) (E n →L[ℝ] ℝ)).comp (ContinuousLinearMap.snd ℝ (Axis l) (Axis n)))

def cov : Rel l n →L[ℝ] (Base l n →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c : Rel l n => c.1.2.coprod (-c.2.2)
      map_add' := by intros; apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.coprod_apply]; ring
      map_smul' := by intros; apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.coprod_apply,mul_add] }

lemma joint_zero {v : Rel l n} (hb : base v = 0) (hc : cov v = 0) : v = 0 := by
  have e1 := congrArg Prod.fst hb
  have e2 := congrArg Prod.snd hb
  refine Prod.ext (Prod.ext e1 ?_) (Prod.ext e2 ?_)
  · apply ContinuousLinearMap.ext
    intro x
    simpa [cov,ContinuousLinearMap.coprod_apply] using DFunLike.congr_fun hc (x,0)
  · apply ContinuousLinearMap.ext
    intro x
    simpa [cov,ContinuousLinearMap.coprod_apply] using DFunLike.congr_fun hc (0,x)

def projL (A : SplitBase l n) : Rel l n →L[ℝ] (E A.i × E A.k) :=
  ((ContinuousLinearMap.fst ℝ (E A.i) (E A.k)).comp (A.B.symm.toContinuousLinearMap.comp base)).prod
    ((InnerProductSpace.toDual ℝ (E A.k)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((A.B.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (E A.i) (E A.k))).precomp ℝ).comp cov))

lemma project_eq (A : SplitBase l n) : project A = ⇑(projL A) := rfl

def baseRange (L : Param l n →L[ℝ] Rel l n) :=
  LinearMap.range (base.comp L).toLinearMap

lemma proj_inj {L : Param l n →L[ℝ] Rel l n} (hl : Function.Injective L)
    (iso : ∀ v w, cov (L v) (base (L w)) = cov (L w) (base (L v)))
    {A : SplitBase l n} (ha : Adapted A (baseRange L)) :
    Function.Injective ((projL A).comp L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨u,hu⟩ := (ha (base (L v))).mp ⟨v,rfl⟩
  have hb : base (L v) = 0 := by
    have e : (A.B.symm (base (L v))).1 = 0 := congrArg Prod.fst hv
    rw [← hu,A.B.symm_apply_apply] at e
    change u = 0 at e
    rw [← hu,e]
    exact map_zero A.B
  apply hl
  rw [map_zero]
  apply joint_zero hb
  have e : (cov (L v)).comp (A.B.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (E A.i) (E A.k))) = 0 := by
    apply (InnerProductSpace.toDual ℝ (E A.k)).symm.injective
    rw [map_zero]
    exact congrArg Prod.snd hv
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨⟨a,b⟩,rfl⟩ := A.B.surjective x
  obtain ⟨w,hw⟩ := (ha (A.B (a,0))).mpr ⟨a,rfl⟩
  change base (L w) = _ at hw
  have ez : cov (L v) (A.B (0,b)) = 0 := DFunLike.congr_fun e b
  rw [show (a,b) = (a,(0 : E A.k)) + (0,b) by simp,map_add,map_add,ez,← hw,iso,hb,map_zero,add_zero]
  rfl

structure SheetTangent (L : Param l n →L[ℝ] Rel l n) (φ : Space l n N → ℝ)
    (q : Space l n N) (D : Param l n →L[ℝ] Space l n N) : Prop where
  inj : Function.Injective D
  first : ∀ v, (D v).1 = base (L v)
  second : ∀ v x, hess φ q (D v) (x,0) = cov (L v) x
  tangent : ∀ u, (∀ t, hess φ q u (0,t) = 0) ↔ ∃ v, D v = u

lemma SheetTangent.iso {L : Param l n →L[ℝ] Rel l n} {φ : Space l n N → ℝ}
    {q : Space l n N} {D : Param l n →L[ℝ] Space l n N}
    (h : SheetTangent L φ q D) (sm : ContDiffAt ℝ ∞ φ q) (v w) :
    cov (L v) (base (L w)) = cov (L w) (base (L v)) := by
  have he (a b) : hess φ q (D a) (D b) = cov (L a) (base (L b)) := by
    have ht := (h.tangent _).mpr ⟨a,rfl⟩ (D b).2
    calc
      _ = hess φ q (D a) (((D b).1,0) + (0,(D b).2)) := by simp
      _ = _ := by rw [map_add,ht,add_zero,h.first,h.second]
  rw [← he,← he]
  exact sm.isSymmSndFDerivAt (by simp) _ _

lemma tangent_of_sheet {g : Param l n → Rel l n} {p : Param l n}
    {b : Param l n → Space l n N} (P : Patch Y X N)
    (hg : ContDiffAt ℝ ∞ g p) (hi : Function.Injective (fderiv ℝ g p))
    (hb : ContDiffAt ℝ ∞ b p)
    (he : ∀ᶠ u in 𝓝 p, b u ∈ criticalSet P.Ω P.φ ∧ lift P (b u) = g u)
    (hd : n ≤ l) :
    SheetTangent (fderiv ℝ g p) P.φ (b p) (fderiv ℝ b p) := by
  let D := fderiv ℝ b p
  let L := fderiv ℝ g p
  have db := (hb.differentiableAt (by simp)).hasFDerivAt
  have dg := (hg.differentiableAt (by simp)).hasFDerivAt
  have hq := he.self_of_nhds.1
  have sm := P.rep.2.1.1.2.1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds hq.1)
  have hdφ := ((sm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have inj : Function.Injective D := by
    have de := (((lift_smooth P hq.1).differentiableAt (by simp)).hasFDerivAt.comp p db)
      |>.congr_of_eventuallyEq (show g =ᶠ[𝓝 p] lift P ∘ b from he.mono fun _ hx => hx.2.symm)
    rw [de.fderiv] at hi
    exact fun _ _ e => hi (congrArg (fderiv ℝ (lift P) (b p)) e)
  refine ⟨inj,?_,?_,?_⟩
  · intro v
    have eq : base ∘ g =ᶠ[𝓝 p] Prod.fst ∘ b := by
      filter_upwards [he] with u hu
      rw [Function.comp_apply,← hu.2]
      rfl
    have d := ((ContinuousLinearMap.fst ℝ (Base l n) (E N)).hasFDerivAt.comp p db)
      |>.congr_of_eventuallyEq eq
    exact DFunLike.congr_fun (d.unique (base.hasFDerivAt.comp p dg)) v
  · intro v x
    let ev := ContinuousLinearMap.apply ℝ ℝ (x,(0 : E N))
    let ev' := ContinuousLinearMap.apply ℝ ℝ x
    have eq : (ev'.comp cov) ∘ g =ᶠ[𝓝 p] ev ∘ (fderiv ℝ P.φ ∘ b) := by
      filter_upwards [he] with u hu
      rw [Function.comp_apply,← hu.2]
      have hy := DFunLike.congr_fun (lift_phase P hu.1.1) x
      exact hy.symm.trans ((lift_derivatives P hu.1.1).2.2 x)
    have d := (ev.hasFDerivAt.comp p (hdφ.comp p db)).congr_of_eventuallyEq eq
    exact DFunLike.congr_fun (d.unique ((ev'.comp cov).hasFDerivAt.comp p dg)) v
  · let T := ContinuousLinearMap.inr ℝ (Base l n) (E N)
    let G := fun q => (fderiv ℝ P.φ q).comp T
    let B := (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ G (b p)).toLinearMap
    obtain ⟨_,hcrit,_,hr⟩ := phaseGeometry P.rep.2.1
    have rank : finrank ℝ (LinearMap.ker B) = finrank ℝ (Base l n) := (hr _ hq).2.1
    have dG := (T.precomp ℝ).hasFDerivAt.comp (b p) hdφ
    change HasFDerivAt G ((T.precomp ℝ).comp (hess P.φ (b p))) (b p) at dG
    have sub : LinearMap.range D.toLinearMap ≤ LinearMap.ker B := by
      rintro _ ⟨v,rfl⟩
      have eq : (fun _ : Param l n => (0 : E N →L[ℝ] ℝ)) =ᶠ[𝓝 p] G ∘ b := by
        filter_upwards [he] with u hu
        have hc := hu.1
        rw [hcrit] at hc
        exact hc.2.symm
      have d := (dG.comp p db).congr_of_eventuallyEq eq
      have hh := DFunLike.congr_fun (d.unique (hasFDerivAt_const _ _)) v
      change (T.precomp ℝ) (hess P.φ (b p) (D v)) = 0 at hh
      change ((fderiv ℝ G (b p)) (D v)).toLinearMap = 0
      rw [dG.fderiv,ContinuousLinearMap.comp_apply,hh]
      rfl
    have ee : LinearMap.range D.toLinearMap = LinearMap.ker B := by
      apply Submodule.eq_of_le_of_finrank_eq sub
      rw [LinearMap.finrank_range_of_inj inj,rank]
      simp [Param,Base,E]
      omega
    intro u
    change _ ↔ u ∈ LinearMap.range D.toLinearMap
    rw [ee,LinearMap.mem_ker]
    change _ ↔ ((fderiv ℝ G (b p)) u).toLinearMap = 0
    rw [dG.fderiv]
    exact ⟨fun h => LinearMap.ext h,fun h t => DFunLike.congr_fun h t⟩

lemma hess_comp {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {f : M → ℝ} {q : D} (R : D →L[ℝ] M)
    (sm : ∀ᶠ x in 𝓝 (R q), ContDiffAt ℝ ∞ f x) (v w : D) :
    hess (f ∘ R) q v w = hess f (R q) (R v) (R w) := by
  have eq : fderiv ℝ (f ∘ R) =ᶠ[𝓝 q] (R.precomp ℝ) ∘ (fderiv ℝ f ∘ R) := by
    filter_upwards [(R.continuous.tendsto q).eventually sm] with x hx
    exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp x R.hasFDerivAt).fderiv
  have df := ((sm.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  have h := ((R.precomp ℝ).hasFDerivAt.comp q (df.comp q R.hasFDerivAt)).congr_of_eventuallyEq eq
  exact DFunLike.congr_fun (DFunLike.congr_fun h.fderiv v) w

lemma axes_inj (a : Idx k N → ℝ)
    (ha : (∑ j, a j • (axis j : Space i k N)) = 0) : a = 0 := by
  rw [Fintype.sum_sum_type] at ha
  funext j
  cases j with
  | inl j =>
    have he := congrArg (fun w : Space i k N => w.1.2 j) ha
    simpa [axis,Prod.fst_sum,Prod.snd_sum,Pi.single_apply] using he
  | inr j =>
    have he := congrArg (fun w : Space i k N => w.2 j) ha
    simpa [axis,Prod.snd_sum,Pi.single_apply] using he

lemma axes_det {φ : Space i k N → ℝ} {q : Space i k N}
    (triv : ∀ u : Space i k N, u.1.1 = 0 →
      (∀ t, hess φ q u (0,t) = 0) → (∀ y, hess φ q u ((0,y),0) = 0) → u = 0) :
    (H φ q).det ≠ 0 := by
  intro hz
  obtain ⟨a,ha,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let u := ∑ j, a j • (axis j : Space i k N)
  have h (j : Idx k N) : hess φ q u (axis j) = 0 := by
    have h' := congrFun he j
    simpa [u,map_sum,Matrix.mulVec,dotProduct,H,mul_comm] using h'
  apply ha
  apply axes_inj (i := i)
  apply triv u
  · unfold u
    simp [Fintype.sum_sum_type,axis,Prod.fst_sum]
  · intro t
    let L := (hess φ q u).comp (ContinuousLinearMap.inr ℝ (E i × E k) (E N))
    change L t = 0
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr t]
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul,EuclideanSpace.basisFun_apply,show L (EuclideanSpace.single j 1) = 0 from
      h (.inr j),smul_zero]
  · intro y
    let L := ((hess φ q u).comp (ContinuousLinearMap.inl ℝ (E i × E k) (E N))).comp
      (ContinuousLinearMap.inr ℝ (E i) (E k))
    change L y = 0
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr y]
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul,EuclideanSpace.basisFun_apply,show L (EuclideanSpace.single j 1) = 0 from
      h (.inl j),smul_zero]

lemma hessian_of_proj {L : Param l n →L[ℝ] Rel l n} {φ : Space l n N → ℝ}
    {q : Space l n N} {D : Param l n →L[ℝ] Space l n N}
    (h : SheetTangent L φ q D) (sm : ∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ φ x)
    (A : SplitBase l n) (hi : Function.Injective ((projL A).comp L)) :
    (H (fun u : Space A.i A.k N => φ (A.B u.1,u.2)) (A.B.symm q.1,q.2)).det ≠ 0 := by
  let R := A.B.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))
  let p := (A.B.symm q.1,q.2)
  have eq : R p = q := by simp [p,R]
  have he (u w) : hess (fun u : Space A.i A.k N => φ (A.B u.1,u.2)) p u w =
      hess φ q (R u) (R w) := by
    have hs : ∀ᶠ x in 𝓝 (R p), ContDiffAt ℝ ∞ φ x := by rwa [eq]
    have d := hess_comp R.toContinuousLinearMap (q := p) hs u w
    rw [ContinuousLinearEquiv.coe_coe,eq] at d
    exact d
  apply axes_det
  intro u hu ht hy
  have ht' (t) : hess φ q (R u) (0,t) = 0 := by
    have e := ht t
    rw [he] at e
    simpa [R] using e
  obtain ⟨v,hv⟩ := (h.tangent (R u)).mp ht'
  have hp : (projL A) (L v) = 0 := by
    apply Prod.ext
    · change (A.B.symm (base (L v))).1 = 0
      rw [← h.first,hv]
      change (A.B.symm (A.B u.1)).1 = 0
      rw [A.B.symm_apply_apply,hu]
    · let K := A.B.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (E A.i) (E A.k))
      have ez : (cov (L v)).comp K = 0 := by
        apply ContinuousLinearMap.ext
        intro y
        change cov (L v) (A.B (0,y)) = 0
        rw [← h.second,hv]
        have e := hy y
        rw [he] at e
        exact e
      change (InnerProductSpace.toDual ℝ (E A.k)).symm ((cov (L v)).comp K) = 0
      rw [ez,map_zero]
  have hv0 : v = 0 := hi (hp.trans (map_zero ((projL A).comp L)).symm)
  apply R.injective
  rw [← hv,hv0,map_zero,map_zero]

theorem exists_integral_conditional (changeFrame : FrameChange.Expected.nonzero_iff) :
    Expected.exists_integral := by
  intro l n r X Y F C m h z _ hz
  apply of_frames changeFrame h hz
  intro c hc hcz g inv t he hg _
  let p : Param l n := (z,t)
  let L := fderiv ℝ g p
  have sg : ContDiffAt ℝ ∞ g p := hg.self_of_nhds.1
  have hi : Function.Injective L := by
    let b := fun a : Rel l n => (unobject a.2,inv a)
    apply retract_inj (g := b) sg
    · exact ((unobject_smooth n).contDiffAt.comp _ contDiffAt_snd).prodMk hg.self_of_nhds.2.1
    · filter_upwards [hg] with x hx
      unfold b
      rw [hx.2.2.2.1,hx.2.2.2.2,unobject_object]
  obtain ⟨j₀,q₀,hq₀,he₀⟩ := Set.mem_iUnion.mp hc
  have sm (j) (q) (hq : q ∈ active F j) :=
    (F.P j).rep.2.1.1.2.1.contDiffAt ((F.P j).rep.2.1.1.1.1.mem_nhds hq.1.1)
  have hle := (fiber_rank (sm j₀ q₀ hq₀) (h.immersed j₀ q₀ hq₀)).2.1
  have tan (j) (q) (hq : q ∈ branches F c j) :
      ∃ D, SheetTangent L (F.P j).φ q D := by
    obtain ⟨_,_,_,_,D,_,_,_,_,_,sd,ed,_,hd,_⟩ := sheet_coordinates h j hq hcz
    let b := fun u => D (g u).1
    have sb : ContDiffAt ℝ ∞ b p := by
      have hd' : ContDiffAt ℝ ∞ D (g p).1 := by rw [show g p = c from he]; exact sd
      exact hd'.comp p sg.fst
    have eb : b p = q := by unfold b; rw [show g p = c from he,ed]
    have ht : Tendsto g (𝓝 p) (𝓝 c) := by rw [← he]; exact sg.continuousAt
    refine ⟨fderiv ℝ b p,?_⟩
    have hh := tangent_of_sheet (F.P j) sg hi sb
      (show ∀ᶠ u in 𝓝 p, b u ∈ criticalSet (F.P j).Ω (F.P j).φ ∧ lift (F.P j) (b u) = g u from
        (hg.and (ht.eventually hd)).mono fun _ hx => hx.2 hx.1.2.2.1) hle
    rw [eb] at hh
    exact hh
  obtain ⟨D₀,ht₀⟩ := tan j₀ q₀ ⟨hq₀,he₀⟩
  have hn : 0 < n := by
    by_contra! e
    have en : n = 0 := by omega
    subst n
    exact hz (Subsingleton.elim _ _)
  obtain ⟨A,ha⟩ := adapted_exists (baseRange L) (by omega)
  have inj := proj_inj hi (ht₀.iso (sm j₀ q₀ hq₀)) ha
  refine ⟨A,?_,?_,?_⟩
  · have dim : finrank ℝ (Param l n) = finrank ℝ (E A.i × E A.k) := by
      rw [A.B.toLinearEquiv.finrank_eq]
      simp [Param,E]
      omega
    let T := (projL A).comp L
    let e := (LinearEquiv.ofBijective T.toLinearMap
      ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv
    rw [project_eq,((projL A).hasFDerivAt.comp p (sg.differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact ⟨e,rfl⟩
  · rw [project_eq]
    exact hg.mono fun x hx => (projL A).contDiff.contDiffAt.comp x hx.1
  · intro j q hq
    obtain ⟨D,ht⟩ := tan j q hq
    apply regular_of_hessian A (F.P j) hq.1.1.1
    apply hessian_of_proj ht _ A inj
    have op := (F.P j).rep.2.1.1.1.1
    exact (op.eventually_mem hq.1.1.1).mono fun _ hx =>
      (F.P j).rep.2.1.1.2.1.contDiffAt (op.mem_nhds hx)

end JointExpansions.AN19.Bolker.FiberAtlas

theorem _root_.«JointExpansions».«AN19».«Bolker».«FiberAtlas».«exists_integral» : _root_.«JointExpansions».«AN19».«Bolker».«FiberAtlas».«Expected».«exists_integral» :=
  @_root_.«JointExpansions».«AN19».«Bolker».«FiberAtlas».«exists_integral_conditional» (@_root_.«JointExpansions».«AN19».«Bolker».«FrameChange».«nonzero_iff»)
