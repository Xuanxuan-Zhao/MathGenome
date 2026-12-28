import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Partition
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.DomainDefiningFunctions
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Bundles.Connections
open ConnectionCharts SmoothManifolds SmoothManifolds.ModelData Specs.Geo0702.Core.Principal
open Specs.Geo0702.Holonomy.PrincipalDifferential FormData
open private smooth_orbit smooth_rightAction from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
open private smooth_pullback_bundle smooth_comp smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private changeField from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
open private test_comp test_cast test_const test_id thetaMul thetaOne mulSm smId gaugeSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
open LieBrackets GeoEleven GeoEleven.GenomeAtlas
open private scalarSmooth_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeAffine
open Specs.Geo0702.Euler.ExteriorCalculus SmoothManifolds.VectorFieldData
open SmoothManifolds.TangentBundleData
open scoped Topology
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u v
local notation "TS" => TangentData.TangentSpace
variable {n d : ℕ} {M G P : Type u} [TopologicalSpace M]
  [TopologicalSpace G] [Group G] [TopologicalSpace P]
  {S : Manifold n .euclidean M}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  (B : SmoothPrincipalBundle S L H P)

private def evaluation (p : P) (v : TS B.totalManifold p) :
    PrincipalForm B 1 →ₗ[ℝ] PrincipalLieAlgebra L where
  toFun α := principalOneForm B α p v
  map_add' α β := by
    unfold principalOneForm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← map_add (principalLieCoordinates L).symm]
    apply congrArg (principalLieCoordinates L).symm
    funext i
    change (AlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm
      (ExteriorData.evaluate _ 1 ((α i).val p + (β i).val p)) v = _
    rw [map_add]
    rfl
  map_smul' r α := by
    unfold principalOneForm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, RingHom.id_apply]
    rw [← map_smul (principalLieCoordinates L).symm]
    apply congrArg (principalLieCoordinates L).symm
    funext i
    change (AlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm
      (ExteriorData.evaluate _ 1 (r • (α i).val p)) v = _
    rw [map_smul]
    rfl

private theorem combine {a b : ℝ} {α β : PrincipalForm B 1}
    (ha : Laws B a α) (hb : Laws B b β) : Laws B (a+b) (α+β) := by
  constructor
  · intro p ξ
    rw [add_smul, ← ha.1, ← hb.1]
    exact map_add (evaluation B p _) α β
  · intro p g v
    refine (map_add (evaluation B _ _) α β).trans ?_
    change principalOneForm B α _ _ + principalOneForm B β _ _ = _
    rw [ha.2,hb.2,← map_add]
    exact congrArg _ (map_add (evaluation B p v) α β).symm

private theorem scale {a : ℝ} {α : PrincipalForm B 1} (r : ℝ)
    (ha : Laws B a α) : Laws B (r*a) (r • α) := by
  constructor
  · intro p ξ
    rw [mul_smul, ← ha.1]
    exact map_smul (evaluation B p _) r α
  · intro p g v
    refine (map_smul (evaluation B _ _) r α).trans ?_
    change r • principalOneForm B α _ _ = _
    rw [ha.2,← map_smul]
    exact congrArg _ (map_smul (evaluation B p v) r α).symm

private def horizontal : Submodule ℝ (PrincipalForm B 1) where
  carrier := {α | Laws B 0 α}
  zero_mem' := by
    constructor
    · intro p ξ
      rw [zero_smul]
      exact map_zero (evaluation B p _)
    · intro p g v
      exact (map_zero (evaluation B _ _)).trans
        ((map_zero (principalAdjoint H g⁻¹)).symm.trans
          (congrArg _ (map_zero (evaluation B p v)).symm))
  add_mem' := fun ha hb => by simpa using combine B ha hb
  smul_mem' := fun r _ ha => by simpa using scale B r ha

open scoped Classical
private abbrev Index := ↥B.charts
variable (i : Index B)
private def coord (p : P) : G :=
  if hp : B.proj p ∈ i.val.baseSet then (i.val.trivialization ⟨p,hp⟩).2 else 1

private theorem coord_act (p : P) (hp : B.proj p ∈ i.val.baseSet) (g : G) :
    coord B i (B.action.act p g) = coord B i p * g := by
  have h : B.proj (B.action.act p g) ∈ i.val.baseSet := by rw [B.proj_act]; exact hp
  unfold coord
  rw [dif_pos h,dif_pos hp]
  exact i.val.equivariant ⟨p,hp⟩ g h

private theorem representative (p : P) :
    ∃ f : P → G, IsSmooth B.totalManifold L f ∧
      (B.proj p ∈ i.val.baseSet → f =ᶠ[𝓝 p] coord B i) := by
  by_cases hp : B.proj p ∈ i.val.baseSet
  · have ho := i.val.isOpen_baseSet.preimage B.continuous_proj
    obtain ⟨f,hf,hm,he⟩ := compress B.totalManifold p _ (ho.mem_nhds hp)
    obtain ⟨Z,hZ,_⟩ := B.smooth_charts i.val i.property
    have hs := smooth_comp hZ (differential_product _ _ Z.coordinates Z.manifold Z.atlas_eq).2.1
    refine ⟨_, smooth_comp (smooth_to_open ho f hf hm) hs, fun _ => ?_⟩
    filter_upwards [he] with q hq
    change (i.val.trivialization ⟨f q,hm q⟩).2 = _
    have h : B.proj q ∈ i.val.baseSet := (show f q = q from hq) ▸ (hm q)
    rw [coord,dif_pos h]
    exact congrArg (fun z => (i.val.trivialization z).2) (Subtype.ext hq)
  · exact ⟨_,constant_smooth B.totalManifold 1,fun h => (hp h).elim⟩

private def rep (p : P) := (representative B i p).choose
private theorem repSm (p : P) : IsSmooth B.totalManifold L (rep B i p) :=
  (representative B i p).choose_spec.1
private theorem agrees (p : P) (hp : B.proj p ∈ i.val.baseSet) :
    rep B i p =ᶠ[𝓝 p] coord B i := (representative B i p).choose_spec.2 hp

private def localMC (p : P) : TS B.totalManifold p →ₗ[ℝ] PrincipalLieAlgebra L :=
  (theta H (rep B i p p)).comp (differential _ _ _ (repSm B i p) p)

private theorem vertical (p : P) (hp : B.proj p ∈ i.val.baseSet) (ξ : PrincipalLieAlgebra L) :
    localMC B i p (principalFundamental B p ξ) = ξ := by
  refine (test_cast (localMC B i) (B.action.act_one p) _).trans ?_
  let q := B.action.act p 1
  have hq : B.proj q ∈ i.val.baseSet := by unfold q; rw [B.proj_act]; exact hp
  have hc : ContinuousAt (fun g => B.action.act p g) (1 : G) :=
    (smooth_orbit B p 1).1
  refine (test_comp (theta H) (repSm B i q) (smooth_orbit B p) 1 ξ).symm.trans ?_
  refine (test_germ (theta H) _ (mulSm H (constant_smooth L (coord B i p)) (smId L)) ?_ ξ).trans ?_
  · filter_upwards [hc.eventually (agrees B i q hq)] with g hg
    exact hg.trans (coord_act B i p hp g)
  · rw [thetaMul H (constant_smooth L (coord B i p)) (smId L),test_const,map_zero,zero_add,test_id,thetaOne]

private theorem equiv (p : P) (hp : B.proj p ∈ i.val.baseSet) (g : G) (v : TS B.totalManifold p) :
    localMC B i (B.action.act p g) (principalRightDifferential B g p v) =
      principalAdjoint H g⁻¹ (localMC B i p v) := by
  let q := B.action.act p g
  have hq : B.proj q ∈ i.val.baseSet := by unfold q; rw [B.proj_act]; exact hp
  have hc : ContinuousAt (fun y => B.action.act y g) p := (smooth_rightAction B g p).1
  refine (test_comp (theta H) (repSm B i q) (smooth_rightAction B g) p v).symm.trans ?_
  refine (test_germ (theta H) _ (mulSm H (repSm B i p) (constant_smooth B.totalManifold g)) ?_ v).trans ?_
  · filter_upwards [hc.eventually (agrees B i q hq), agrees B i p hp,
      (i.val.isOpen_baseSet.preimage B.continuous_proj).mem_nhds hp] with y hy he hm
    exact hy.trans ((coord_act B i y hm g).trans (congrArg (· * g) he.symm))
  · rw [thetaMul H (repSm B i p) (constant_smooth B.totalManifold g),test_const,add_zero]
    rfl

private theorem evZero (p : P) (v : TS B.totalManifold p) :
    ev (S := B.totalManifold) (L := L) 0 p v = 0 := map_zero (evaluation B p v)

private theorem smoothLocal (Y : SmoothField (cotangentValue B.totalManifold).tangent)
    (j : Fin d) (p : P) (hp : B.proj p ∈ i.val.baseSet) :
    SmoothManifolds.ScalarContDiffAt ⊤ B.totalManifold.smoothStructure.val
      (fun q => principalLieCoordinates L (localMC B i q (Y.val q)) j) p := by
  apply ScalarContDiffAt.congr (gaugeSmooth H 1 0 (repSm B i p) Y j p)
  filter_upwards [(i.val.isOpen_baseSet.preimage B.continuous_proj).mem_nhds hp,
    eventually_eventuallyEq_nhds.mpr (agrees B i p hp)] with q hq he
  unfold ConnectionCharts.gauge
  rw [evZero B,map_zero,zero_add,one_smul]
  exact congrArg (fun z => principalLieCoordinates L z j)
    (test_germ (theta H) (repSm B i p) (repSm B i q)
      (he.trans (agrees B i q hq).symm) (Y.val q))

private theorem weights :
    ∃ w : Index B → P → ℝ, IsSmoothPartition B.totalManifold.smoothStructure.val w ∧
      (∀ i, tsupport (w i) ⊆ B.proj ⁻¹' i.val.baseSet) ∧
      ∀ i p g, w i (B.action.act p g) = w i p := by
  obtain ⟨ρ,hs,hn,hf,ht,hu⟩ := Partition.smoothPartition S
    (fun i : Index B => i.val.baseSet) (fun i => i.val.isOpen_baseSet)
    (fun x => by obtain ⟨c,h,hx⟩ := B.covers x; exact ⟨⟨c,h⟩,hx⟩)
  have sub (i : Index B) : tsupport (ρ i ∘ B.proj) ⊆ B.proj ⁻¹' tsupport (ρ i) :=
    closure_minimal (fun _ h => subset_closure h) (isClosed_tsupport _ |>.preimage B.continuous_proj)
  refine ⟨fun i => ρ i ∘ B.proj, ⟨?_,fun i p => (hn i _).1,
    (hf.preimage_continuous B.continuous_proj).subset sub,fun p => ht _⟩,
    fun i _ h => hu i (sub i h),fun i p g => congrArg (ρ i) (B.proj_act p g)⟩
  intro i
  obtain ⟨_,_,a⟩ := GenomeAtlas.fromGenome (ContinuousLinearEquiv.refl ℝ (ModelData.Euclidean n)) S
  obtain ⟨_,_,b⟩ := GenomeAtlas.fromGenome
    (ContinuousLinearEquiv.refl ℝ (ModelData.Euclidean (n+d))) B.totalManifold
  exact (scalarSmooth_iff b _).mp (((scalarSmooth_iff a _).mpr (hs i)).comp
    ((GenomeAtlas.smoothMaps b a B.proj).1.mpr B.smooth_proj))

private theorem realize (r : ∀ p, TS B.totalManifold p →ₗ[ℝ] PrincipalLieAlgebra L)
    (sm : ∀ j : Fin d, CovectorData.IsOneForm (cotangentValue B.totalManifold)
      (fun p => (LinearMap.proj j).comp ((principalLieCoordinates L).toLinearMap.comp (r p)))) :
    ∃ ω : PrincipalForm B 1, ∀ p v, principalOneForm B ω p v = r p v := by
  let R := B.totalManifold
  let K := cotangentValue R
  let β (j : Fin d) (p : P) := (LinearMap.proj j).comp
    ((principalLieCoordinates L).toLinearMap.comp (r p))
  let ω : PrincipalForm B 1 := fun j =>
    ⟨fun q => (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TS R q))).symm (β j q),
     ((canonicalCalculusValue R).val.mem_forms 1 _).mpr
       (ExteriorDerivativeResults.oneForm_isForm K (formBundleValue R 1) _ (sm j))⟩
  have eval (p : P) (v : TS R p) : principalOneForm B ω p v = r p v := by
    apply (principalLieCoordinates L).symm_apply_eq.mpr
    funext j
    change ExteriorData.evaluate (TS R p) 1 ((ω j).val p) (fun _ => v) = _
    rw [CartanResults.evaluate_degree_one]
    exact LinearMap.congr_fun ((exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TS R p))).apply_symm_apply (β j p)) v
  exact ⟨ω,eval⟩

private theorem existence : Nonempty (PrincipalConnection B) := by
  obtain ⟨w,hw,hs,he⟩ := weights B
  let s (p : P) := (hw.2.2.1.point_finite p).toFinset
  have outside (p : P) (i : Index B) (hi : w i p ≠ 0) : i ∈ s p :=
    (hw.2.2.1.point_finite p).mem_toFinset.mpr (subset_closure hi)
  have inside (p : P) (i : Index B) (hi : i ∈ s p) : B.proj p ∈ i.val.baseSet :=
    hs i ((hw.2.2.1.point_finite p).mem_toFinset.mp hi)
  let R := B.totalManifold
  let r (p : P) : TS R p →ₗ[ℝ] PrincipalLieAlgebra L :=
    ∑ i ∈ s p, w i p • localMC B i p
  have value (p : P) (v : TS R p) :
      r p v = ∑ i ∈ s p, w i p • localMC B i p v := by
    simp [r,LinearMap.sum_apply]
    <;> rfl
  let K := cotangentValue R
  let β (j : Fin d) (p : P) := (LinearMap.proj j).comp
    ((principalLieCoordinates L).toLinearMap.comp (r p))
  have sm (j : Fin d) : CovectorData.IsOneForm K (β j) := by
    apply Geo0702.Holonomy.FrameConnectionForm.oneForm_of_smoothEvaluations
    intro X p
    obtain ⟨Y,hY⟩ := changeField K.tangent (P202.ConnectionData.originalField R X)
    let f (i : Index B) (q : P) := principalLieCoordinates L (localMC B i q (Y.val q)) j
    have h := DomainDefiningFunctions.scalarSmooth_weighted_finsum R
      (fun i : Index B => B.proj ⁻¹' i.val.baseSet) w f hw
      (fun i => smoothLocal B i Y j) hs
    apply FrameData.VectorSmoothAt.congr ((scalarContDiffAt_iff _ _ _ _).mp (h p))
    filter_upwards with q
    change _ = β j q ((P202.ConnectionData.originalField R X).val q)
    rw [← hY, finsum_eq_sum_of_support_subset _ (s := s q)
      (fun i hi => outside q i (left_ne_zero_of_mul hi))]
    change _ = principalLieCoordinates L (r q (Y.val q)) j
    rw [value,map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  obtain ⟨ω,eval⟩ := realize B r sm
  refine ⟨⟨ω,?_,?_⟩⟩
  · intro p ξ
    refine (eval p (principalFundamental B p ξ)).trans ?_
    rw [value]
    have total : ∑ i ∈ s p, w i p = 1 :=
      (finsum_eq_sum_of_support_subset _ (outside p)).symm.trans (hw.2.2.2 p)
    calc
      _ = ∑ i ∈ s p, w i p • ξ := Finset.sum_congr rfl fun i hi => by
        rw [vertical B i p (inside p i hi)]
      _ = ξ := by rw [← Finset.sum_smul,total,one_smul]
  · intro p g v
    refine (eval _ (principalRightDifferential B g p v)).trans ?_
    change _ = principalAdjoint H g⁻¹ (principalOneForm B ω p v)
    rw [eval,value,value,map_sum]
    let q := B.action.act p g
    have eq (y : P) (a : Index B → PrincipalLieAlgebra L) :
        ∑ i ∈ s y, w i y • a i = ∑ᶠ i, w i y • a i := by
      symm
      apply finsum_eq_sum_of_support_subset
      intro i hi
      apply outside y
      intro e
      exact hi (by dsimp only; rw [e,zero_smul])
    rw [eq q (fun i => localMC B i q (principalRightDifferential B g p v)),
      finsum_eq_sum_of_support_subset _ (s := s p) ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      unfold q
      rw [he,equiv B i p (inside p i hi),map_smul]
    · intro i hi
      apply outside p
      intro e
      apply hi
      unfold q
      dsimp only
      rw [he,e,zero_smul]

private theorem uniqueForm {ω η : PrincipalConnection B} (e : ω.form = η.form) : ω = η := by
  cases ω
  cases η
  cases e
  rfl

theorem result : resultType.{u,v} := by
  refine ⟨connection, ?_⟩
  intro n d M G P _ _ _ _ S L H B
  refine ⟨existence B, ⟨horizontal B,fun _ => Iff.rfl,?_,?_,?_⟩,?_⟩
  · intro I C
    obtain ⟨f,g⟩ := gluing B C 0
    refine ⟨fun α => f _ α.property,?_⟩
    intro A h
    obtain ⟨α,⟨ha,e⟩,hu⟩ := g A h
    exact ⟨⟨α,ha⟩,e,fun β hb => Subtype.ext (hu _ ⟨β.property,hb⟩)⟩
  · intro ω α
    have h : Laws B 1 (ω.form + α.val) := by
      simpa using combine B (conn_laws ω) (show Laws B 0 α.val from α.property)
    exact ⟨⟨_,fun p ξ => (h.1 p ξ).trans (one_smul ℝ ξ),h.2⟩,rfl,
      fun η e => uniqueForm B e⟩
  · intro ω η
    have h : Laws B 0 (η.form - ω.form) := by
      have hc := combine B (conn_laws η) (scale B (-1) (conn_laws ω))
      have e : η.form + (-1 : ℝ) • ω.form = η.form - ω.form :=
        (congrArg (η.form + ·) (neg_one_smul ℝ ω.form)).trans (sub_eq_add_neg _ _).symm
      rw [e, mul_one, add_neg_cancel] at hc
      exact hc
    refine ⟨⟨_,h⟩, (add_sub_cancel ω.form η.form).symm,fun β hb => Subtype.ext ?_⟩
    change β.val = η.form - ω.form
    exact (add_sub_cancel_left ω.form β.val).symm.trans (congrArg (· - ω.form) hb.symm)
  · intro m N _ T f hf
    exact ⟨⟨smooth_pullback_bundle B f f.continuous hf⟩,fun D ω => pullback_connection D ω⟩

end
end JointTopology.Bundles.Connections
