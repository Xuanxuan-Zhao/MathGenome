import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PoincareBall
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.HyperbolicHalfSpace
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf

set_option autoImplicit false

noncomputable section

namespace JointGeometry.PoincareBall

open P202.HyperboloidData (Spatial Ambient spatialDot graphPoint upperSheet ambientDifferential)
open JointGeometry.SpaceFormSpecs (Hyperboloid lorentz)
open PoincareBallSpecs (normSq)
open Set
open scoped BigOperators

abbrev domain := PoincareBallSpecs.domain
abbrev Ball := PoincareBallSpecs.Ball
abbrev toHyperboloid := @PoincareBallSpecs.toHyperboloid
abbrev fromHyperboloid := @PoincareBallSpecs.fromHyperboloid
abbrev ballMetric := @PoincareBallSpecs.ballMetric

variable {n : ℕ}

private lemma normSq_smooth : ContDiff ℝ (⊤ : ℕ∞) (normSq (n := n)) := by
  unfold normSq spatialDot
  fun_prop

private lemma domain_open : IsOpen (domain n) :=
  isOpen_lt normSq_smooth.continuous continuous_const

private lemma dot_add (x y z : Spatial n) :
    spatialDot (x + y) z = spatialDot x z + spatialDot y z := by
  simp only [spatialDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dot_smul (a : ℝ) (x y : Spatial n) :
    spatialDot (a • x) y = a * spatialDot x y := by
  simp only [spatialDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma dot_add_right (x y z : Spatial n) :
    spatialDot x (y + z) = spatialDot x y + spatialDot x z := by
  simp only [spatialDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_smul_right (a : ℝ) (x y : Spatial n) :
    spatialDot x (a • y) = a * spatialDot x y := by
  rw [P202.Geometry.HyperboloidModel.spatialDot_comm x, dot_smul,
    P202.Geometry.HyperboloidModel.spatialDot_comm y]

private lemma normSq_smul (a : ℝ) (x : Spatial n) : normSq (a • x) = a^2 * normSq x := by
  change spatialDot (a • x) (a • x) = a^2 * spatialDot x x
  rw [dot_smul, dot_smul_right]
  ring

private lemma forward_mem (p : Ball n) : toHyperboloid p.val ∈ upperSheet n 1 := by
  have hp : 0 < 1 - normSq p.val := sub_pos.mpr p.property
  have hs : 0 ≤ normSq p.val := P202.Geometry.HyperboloidModel.spatialDot_self_nonneg _
  constructor
  · change normSq ((2 / (1 - normSq p.val)) • p.val) -
      ((1 + normSq p.val) / (1 - normSq p.val)) *
      ((1 + normSq p.val) / (1 - normSq p.val)) = -(1 : ℝ)^2
    rw [normSq_smul]
    field_simp
    ring
  · change 0 < (1 + normSq p.val) / (1 - normSq p.val)
    exact div_pos (by linarith) hp

private lemma sheet_eq (X : Hyperboloid n) : normSq X.val.1 = X.val.2^2 - 1 := by
  have h : normSq X.val.1 - X.val.2 * X.val.2 = -(1 : ℝ)^2 := X.property.1
  linarith only [h, show X.val.2^2 = X.val.2 * X.val.2 from pow_two _]

private lemma time_add_pos (X : Hyperboloid n) : 0 < X.val.2 + 1 :=
  add_pos X.property.2 one_pos

private lemma inverse_denominator (X : Hyperboloid n) :
    1 - normSq (fromHyperboloid X.val) = 2 / (X.val.2 + 1) := by
  have hp := (time_add_pos X).ne'
  change 1 - normSq ((X.val.2 + 1)⁻¹ • X.val.1) = _
  rw [normSq_smul, sheet_eq]
  field_simp
  ring

private lemma inverse_mem (X : Hyperboloid n) : fromHyperboloid X.val ∈ domain n := by
  change normSq (fromHyperboloid X.val) < 1
  apply sub_pos.mp
  rw [inverse_denominator]
  exact div_pos (by norm_num) (time_add_pos X)

def ballEquiv (n : ℕ) : Ball n ≃ Hyperboloid n where
  toFun p := ⟨toHyperboloid p.val, forward_mem p⟩
  invFun X := ⟨fromHyperboloid X.val, inverse_mem X⟩
  left_inv p := by
    apply Subtype.ext
    have hp : 1 - normSq p.val ≠ 0 := (sub_pos.mpr p.property).ne'
    change (((1 + normSq p.val) / (1 - normSq p.val) + 1)⁻¹ : ℝ) •
      ((2 / (1 - normSq p.val)) • p.val) = p.val
    rw [smul_smul]
    have h : (1 + normSq p.val) / (1 - normSq p.val) + 1 =
        2 / (1 - normSq p.val) := by
      field_simp
      ring
    rw [h, inv_mul_cancel₀ (div_ne_zero two_ne_zero hp), one_smul]
  right_inv X := by
    apply Subtype.ext
    have hp := (time_add_pos X).ne'
    have hd := inverse_denominator X
    have hscale : 2 / (1 - normSq (fromHyperboloid X.val)) = X.val.2 + 1 := by
      rw [hd]
      field_simp
    apply Prod.ext
    · change (2 / (1 - normSq (fromHyperboloid X.val))) •
        ((X.val.2 + 1)⁻¹ • X.val.1) = X.val.1
      rw [hscale, smul_smul, mul_inv_cancel₀ hp, one_smul]
    · change (1 + normSq (fromHyperboloid X.val)) /
        (1 - normSq (fromHyperboloid X.val)) = X.val.2
      rw [show 1 + normSq (fromHyperboloid X.val) =
        2 - (1 - normSq (fromHyperboloid X.val)) by ring, sub_div, hscale, div_self]
      · ring
      · rw [hd]
        exact div_ne_zero two_ne_zero hp

private lemma forward_smoothAt (p : Spatial n) (hp : 1 - normSq p ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) toHyperboloid p := by
  change ContDiffAt ℝ (⊤ : ℕ∞)
    (fun x : Spatial n => ((2 / (1 - normSq x)) • x, (1 + normSq x) / (1 - normSq x))) p
  have hs := (normSq_smooth (n := n)).contDiffAt (x := p)
  fun_prop (disch := assumption)

private lemma forward_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (toHyperboloid (n := n)) (domain n) :=
  fun p hp => (forward_smoothAt p (sub_pos.mpr hp).ne').contDiffWithinAt

private lemma inverse_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
    (fromHyperboloid (n := n)) {X | -1 < X.2} := by
  intro X hX
  have hx : X.2 + 1 ≠ 0 := by
    change -1 < X.2 at hX
    linarith
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ (⊤ : ℕ∞) (fun Y : Ambient n => (Y.2 + 1)⁻¹ • Y.1) X
  fun_prop (disch := assumption)

private lemma inverse_chart_smooth : ContDiff ℝ (⊤ : ℕ∞)
    (fun x : Spatial n => fromHyperboloid (graphPoint 1 x)) := by
  apply contDiffOn_univ.mp
  apply inverse_smooth.comp
    (P202.Geometry.HyperboloidModel.graph_smooth n 1 one_pos).contDiffOn
  intro x _
  have h := (P202.Geometry.HyperboloidModel.graphPoint_mem one_pos x).2
  change -1 < (graphPoint 1 x).2
  linarith

private def directionalDerivative (p v : Spatial n) : Ambient n :=
  let h := 1 - normSq p
  let ds := 2 * spatialDot p v
  ((2 / h) • v + (2 * ds / h^2) • p, 2 * ds / h^2)

private lemma fderiv_forward (p v : Spatial n) (hp : 1 - normSq p ≠ 0) :
    fderiv ℝ toHyperboloid p v = directionalDerivative p v := by
  let c := fun t : ℝ => p + t • v
  have hc_i (i : Fin n) : HasDerivAt (fun t => c t i) (v i) 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  have hc : HasDerivAt c v 0 := hasDerivAt_pi.mpr hc_i
  have hc0 : c 0 = p := by simp [c]
  have ds : HasDerivAt (fun t => normSq (c t)) (2 * spatialDot p v) 0 := by
    have H := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hc_i i).mul (hc_i i))
    simpa [normSq, spatialDot, hc0, two_mul, Finset.sum_add_distrib, mul_comm] using H
  have dh := ds.const_sub 1
  have h0 : 1 - normSq (c 0) ≠ 0 := hc0 ▸ hp
  have deriv : HasDerivAt (fun t => toHyperboloid (c t)) (directionalDerivative p v) 0 := by
    apply HasDerivAt.prodMk
    · have hcoef := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).div dh h0
      have he : (0 * (1 - normSq (c 0)) - 2 * -(2 * spatialDot p v)) /
          (1 - normSq (c 0))^2 = 2 * (2 * spatialDot p v) / (1 - normSq p)^2 := by
        rw [hc0]
        ring
      rw [he] at hcoef
      have H := hcoef.smul hc
      rw [show (((fun _ : ℝ => (2 : ℝ)) / fun t => 1 - normSq (c t)) • c) =
          (fun t => (2 / (1 - normSq (c t))) • c t) by rfl] at H
      simpa only [directionalDerivative, hc0, Pi.div_apply, add_comm] using H
    · convert (ds.const_add 1).div dh h0 using 1
      simp only [hc0]
      congr 1
      ring
  have hd := (forward_smoothAt p hp).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm).unique deriv

theorem metric_pullback (p : Ball n) (v w : Spatial n) :
    lorentz (fderiv ℝ toHyperboloid p.val v) (fderiv ℝ toHyperboloid p.val w) =
      ballMetric p.val v w := by
  have hp : 1 - normSq p.val ≠ 0 := (sub_pos.mpr p.property).ne'
  rw [fderiv_forward _ _ hp, fderiv_forward _ _ hp]
  change spatialDot _ _ - _ = _
  simp only [directionalDerivative, dot_add, dot_add_right, dot_smul, dot_smul_right,
    PoincareBallSpecs.ballMetric]
  rw [P202.Geometry.HyperboloidModel.spatialDot_comm v p.val]
  change _ = 4 * spatialDot v w / (1 - normSq p.val)^2
  rw [show spatialDot p.val p.val = normSq p.val from rfl]
  field_simp
  ring

theorem coordinateIsometry : PoincareBallSpecs.Expected.coordinateIsometryType := by
  intro n _
  exact ⟨ballEquiv n, fun _ => rfl, fun _ => rfl, forward_smooth,
    inverse_smooth, inverse_chart_smooth, metric_pullback⟩

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  P202.ConnectionData P202.MetricData
open Filter

private def ballHomeomorph (n : ℕ) : Ball n ≃ₜ Hyperboloid n where
  toEquiv := ballEquiv n
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact forward_smooth.continuousOn.comp_continuous continuous_subtype_val
      (fun p => p.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact inverse_smooth.continuousOn.comp_continuous continuous_subtype_val
      (fun X => by
        change -1 < X.val.2
        linarith [show 0 < X.val.2 from X.property.2])

private def ballOrigin (n : ℕ) : Ball n :=
  ⟨0, by change normSq (0 : Spatial n) < 1; simp [normSq, spatialDot]⟩

private def ballChart (n : ℕ) : ModelChart n .euclidean (Ball n) :=
  (⟨domain n, domain_open⟩ : TopologicalSpace.Opens (Spatial n)).openPartialHomeomorphSubtypeCoe
    ⟨ballOrigin n⟩ |>.trans
    (P202.Geometry.HyperboloidModel.euclideanModelHomeomorph n).toOpenPartialHomeomorph

private lemma ballChart_apply (p : Ball n) : (ballChart n p).val = p.val := rfl

private lemma ballChart_source : (ballChart n).source = univ := by
  ext q
  simp [ballChart]

private lemma ballChart_target : (ballChart n).target = {x | x.val ∈ domain n} := by
  unfold ballChart
  rw [OpenPartialHomeomorph.trans_target,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  ext x
  simp [P202.Geometry.HyperboloidModel.euclideanModelHomeomorph]

private lemma ballChart_atlas : IsContDiffAtlas (⊤ : ℕ∞) {ballChart n} := by
  constructor
  · intro p
    exact ⟨ballChart n, mem_singleton _, ballChart_source ▸ mem_univ p⟩
  · intro c hc d hd
    rcases mem_singleton_iff.mp hc with rfl
    rcases mem_singleton_iff.mp hd with rfl
    constructor <;> intro x hx <;>
      refine ⟨univ, isOpen_univ, mem_univ _, id, contDiffOn_id, ?_⟩
    all_goals
      intro y hy _
      have he := (ballChart n).right_inv hy.1
      simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.symm_symm, id_eq] using
        congrArg Subtype.val he.symm

private def ballManifold (n : ℕ) : SmoothManifold n .euclidean (Ball n) where
  topologicalManifold :=
    { hausdorff := inferInstance
      secondCountable := inferInstance
      atlas := {ballChart n}
      covers := ballChart_atlas.1 }
  smoothStructure := ⟨maximalExtension (⊤ : ℕ∞) {ballChart n},
    SmoothManifolds.maximalExtension_isMaximal ballChart_atlas⟩

private lemma ballChart_mem : ballChart n ∈ (ballManifold n).smoothStructure.val :=
  SmoothManifolds.subset_maximalExtension ballChart_atlas (mem_singleton _)

private def ballCoordinates (p : Ball n) :
    TangentSpace (ballManifold n) p ≃ₗ[ℝ] Spatial n :=
  (tangentStructure (ballManifold n)).fiberCoordinates.equiv (ballChart n) ballChart_mem
    p (ballChart_source ▸ mem_univ p)

private lemma scalarDerivative_ball (p : Ball n) (v : TangentSpace (ballManifold n) p)
    (F : Spatial n → ℝ) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (domain n)) :
    scalarDerivative (ballManifold n) (fun q => F q.val) p v =
      fderiv ℝ F p.val (ballCoordinates p v) :=
  P202.Geometry.HyperbolicHalfSpace.scalarDerivative_localChart
    (ballManifold n) (ballChart n) ballChart_mem p (ballChart_source ▸ mem_univ p)
    _ F (domain n) domain_open p.property hF (fun _ => rfl) v

private lemma ballCoordinates_standard (p : Ball n)
    (v : TangentSpace (ballManifold n) p) (i : Fin n) :
    ballCoordinates p v i = scalarDerivative (ballManifold n) (fun q => q.val i) p v := by
  rw [scalarDerivative_ball p v (fun x => x i)
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffOn,
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) i p.val).fderiv]
  rfl

section Intrinsic

variable (T : SmoothManifold n .euclidean (Hyperboloid n))
  (c : ModelChart n .euclidean (Hyperboloid n)) (hc : c ∈ T.smoothStructure.val)
  (hs : c.source = univ) (hproj : ∀ X, (c X).val = X.val.1)

include hc hs hproj in
private lemma forward_smoothMap : IsSmoothMap (ballManifold n) T (ballHomeomorph n) := by
  intro p
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    (ballManifold n).smoothStructure.property.1 T.smoothStructure.property.1 _ p).mpr
  refine ⟨(ballHomeomorph n).continuous.continuousAt, ballChart n, ballChart_mem,
    c, hc, ballChart_source ▸ mem_univ p, hs ▸ mem_univ _, ?_⟩
  refine ⟨domain n, domain_open, p.property, (fun x => (toHyperboloid x).1),
    forward_smooth.fst, Eventually.of_forall ?_⟩
  intro q
  dsimp only
  rw [hproj]
  rfl

include hc hs hproj in
private lemma inverse_smoothMap : IsSmoothMap T (ballManifold n) (ballHomeomorph n).symm := by
  intro X
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    T.smoothStructure.property.1 (ballManifold n).smoothStructure.property.1 _ X).mpr
  refine ⟨(ballHomeomorph n).symm.continuous.continuousAt, c, hc, ballChart n,
    ballChart_mem, hs ▸ mem_univ _, ballChart_source ▸ mem_univ _, ?_⟩
  refine ⟨univ, isOpen_univ, mem_univ _,
    (fun x => fromHyperboloid (graphPoint 1 x)), inverse_chart_smooth.contDiffOn,
    Eventually.of_forall ?_⟩
  intro Y
  dsimp only
  rw [hproj, show graphPoint 1 Y.val.1 = Y.val from
    P202.Geometry.HyperboloidModel.graphPoint_projection Y]
  rfl

private lemma differential_ambient (p : Ball n) (v : TangentSpace (ballManifold n) p) :
    ambientDifferential T (ballHomeomorph n p)
      (SmoothManifolds.differential (ballManifold n) T (ballHomeomorph n)
        (forward_smoothMap T c hc hs hproj) p v) =
      fderiv ℝ toHyperboloid p.val (ballCoordinates p v) := by
  let hf := forward_smoothMap T c hc hs hproj
  have hinc := P202.Geometry.HyperboloidModel.inclusion_smoothAt one_pos T c hc hs hproj
    (ballHomeomorph n p)
  have hd := (forward_smoothAt p.val (sub_pos.mpr p.property).ne').differentiableAt (by simp)
  apply Prod.ext
  · funext i
    let proj : Ambient n →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (Spatial n) ℝ)
    change scalarDerivative T (fun X => X.val.1 i) _ _ = _
    rw [← P202.Geometry.PullbackConnections.scalar_chain_local (ballHomeomorph n) hf
      (fun X => X.val.1 i) p
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hinc.postcomp proj.contDiff)) v]
    change scalarDerivative (ballManifold n) (fun q => (toHyperboloid q.val).1 i) p v = _
    rw [scalarDerivative_ball p v _ (contDiffOn_pi.mp forward_smooth.fst i)]
    exact congrArg (fun L => L (ballCoordinates p v))
      (proj.hasFDerivAt.comp p.val hd.hasFDerivAt).fderiv
  · let proj := ContinuousLinearMap.snd ℝ (Spatial n) ℝ
    change scalarDerivative T (fun X => X.val.2) _ _ = _
    rw [← P202.Geometry.PullbackConnections.scalar_chain_local (ballHomeomorph n) hf
      (fun X => X.val.2) p
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hinc.postcomp proj.contDiff)) v]
    change scalarDerivative (ballManifold n) (fun q => (toHyperboloid q.val).2) p v = _
    rw [scalarDerivative_ball p v _ forward_smooth.snd]
    exact congrArg (fun L => L (ballCoordinates p v))
      (proj.hasFDerivAt.comp p.val hd.hasFDerivAt).fderiv

end Intrinsic

open P202.Geometry.KillingHopf (diffeomorphMetric diffeomorphIsometry
  cross_postcompose cross_metricPreserving_length)

theorem intrinsicIsometry : PoincareBallSpecs.Expected.intrinsicIsometryType := by
  intro n _ T g hchart hg
  obtain ⟨c, hc, hs, _, hproj⟩ := hchart
  let S := ballManifold n
  let e := ballHomeomorph n
  let he := forward_smoothMap T c hc hs hproj
  let hi := inverse_smoothMap T c hc hs hproj
  let d : Diffeomorph S.smoothStructure.val T.smoothStructure.val :=
    ⟨e.toEquiv, he, hi⟩
  let _ : ConnectedSpace (Hyperboloid n) :=
    (P202.Geometry.HyperboloidModel.projectionHomeomorph n 1 one_pos).connectedSpace_iff.mpr
      inferInstance
  let _ : ConnectedSpace (Ball n) := e.connectedSpace_iff.mpr inferInstance
  let h := diffeomorphMetric S T g e he hi
  let E := diffeomorphIsometry S T g e he hi
  let L := SmoothManifolds.differential S T e he
  have hL := SmoothManifolds.differential_spec S T e he
  have hE (p : Ball n) : E.linear p = L p :=
    (SmoothManifolds.differential_exists S T e he p).unique (E.differential p) (hL p)
  have hmetric : IsMetricPreserving h g e L := by
    intro p v w
    rw [← hE p]
    exact E.preserves p v w
  refine ⟨S, h, ballChart n, ballChart_mem, ballChart_source, ballChart_target,
    ballChart_apply, ballCoordinates, ballCoordinates_standard, ?_,
    d, (fun _ => rfl), (fun _ => rfl), L, hL, hmetric, ?_, E.distance⟩
  · intro p v w
    rw [← hmetric, hg, differential_ambient T c hc hs hproj p v,
      differential_ambient T c hc hs hproj p w]
    exact metric_pullback p _ _
  · intro a b γ
    exact ⟨cross_postcompose e he γ, fun _ => rfl,
      cross_metricPreserving_length h g e he L hL hmetric γ⟩

end JointGeometry.PoincareBall
