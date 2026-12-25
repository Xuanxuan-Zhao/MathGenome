import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_RoundModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SignCover
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringExamples
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GaussLemma
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage

set_option autoImplicit false

noncomputable section

namespace JointGeometry.SignCover

open Set Filter
open scoped Topology RealInnerProductSpace
open SpaceFormSpecs SignCoverSpecs RoundModelSpecs
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData
open P202.SpaceFormData (E EuclideanModel SphericalModel)
open P202.MetricData P202.CoveringMetricData

local notation "π" => sphereSignProjection

variable {n : ℕ}

private theorem projection_eq (p q : Sphere n) : π p = π q ↔ p = q ∨ p = -q :=
  SpaceForms.sphereSignProjection_eq_iff p q

private theorem projection_neg (p : Sphere n) : π (-p) = π p :=
  (projection_eq _ _).mpr (Or.inr rfl)

private theorem projection_surjective : Function.Surjective (@sphereSignProjection n) :=
  Quotient.mk_surjective

private theorem projection_covering : IsCoveringMap (@sphereSignProjection n) :=
  (P202.Topology.CoveringExamples.antipodal_quotientCovering n).isCoveringMap

private theorem projection_continuous : Continuous (@sphereSignProjection n) :=
  (P202Specs.Topology.CoveringExamples.antipodalProjection n).continuous

private theorem hemisphere_open (i : Fin (n+1)) (b : Bool) : IsOpen (hemisphere i b) := by
  have h : Continuous (fun p : Sphere n => p.val i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  cases b
  · exact isOpen_lt h continuous_const
  · exact isOpen_lt continuous_const h

private theorem neg_mem_hemisphere (i : Fin (n+1)) (b : Bool) (p : Sphere n) :
    -p ∈ hemisphere i b ↔ p ∈ hemisphere i (!b) := by
  cases b
  · change -(p.val i) < 0 ↔ 0 < p.val i
    exact neg_lt_zero
  · change 0 < -(p.val i) ↔ p.val i < 0
    exact neg_pos

private theorem hemisphere_disjoint (i : Fin (n+1)) :
    Disjoint (hemisphere i true) (hemisphere i false) := by
  rw [Set.disjoint_left]
  intro p hp hq
  exact (not_lt_of_gt (show 0 < p.val i from hp)) (show p.val i < 0 from hq)

private theorem hemisphere_cover (p : Sphere n) : ∃ i b, p ∈ hemisphere i b := by
  have hn := mem_sphere_zero_iff_norm.mp p.property
  have hp : ∃ i, p.val i ≠ 0 := by
    by_contra! h
    have he : p.val = 0 := by
      ext i
      exact h i
    simp [he] at hn
  obtain ⟨i, hi⟩ := hp
  rcases lt_or_gt_of_ne hi with h | h
  · exact ⟨i, false, h⟩
  · exact ⟨i, true, h⟩

private theorem hemisphere_injective (i : Fin (n+1)) (b : Bool) :
    InjOn (@sphereSignProjection n) (hemisphere i b) := by
  intro p hp q hq he
  rcases (projection_eq p q).mp he with h | rfl
  · exact h
  · have hp' := (neg_mem_hemisphere i b q).mp hp
    cases b
    · exact (Set.disjoint_left.mp (hemisphere_disjoint i) hp' hq).elim
    · exact (Set.disjoint_left.mp (hemisphere_disjoint i) hq hp').elim

private theorem hemisphere_images (i : Fin (n+1)) (b : Bool) :
    π '' hemisphere i b = π '' hemisphere i true := by
  cases b
  · ext z
    constructor <;> rintro ⟨p, hp, rfl⟩ <;>
      exact ⟨-p, (neg_mem_hemisphere i _ p).mpr hp, projection_neg p⟩
  · rfl

private instance : Nonempty (Sphere n) := by
  refine ⟨⟨EuclideanSpace.single 0 1, ?_⟩⟩
  rw [mem_sphere_zero_iff_norm]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one 0

private def sheet (i : Fin (n+1)) (b : Bool) :
    OpenPartialHomeomorph (Sphere n) (SphereSignQuotient n) := by
  classical
  let s := hemisphere i b
  let e : PartialEquiv (Sphere n) (SphereSignQuotient n) := {
    toFun := π
    invFun := fun z => if h : z ∈ π '' s then h.choose else Classical.choice inferInstance
    source := s
    target := π '' s
    map_source' := fun p hp => mem_image_of_mem _ hp
    map_target' := fun z hz => by rw [dite_eq_left hz]; exact hz.choose_spec.1
    left_inv' := fun p hp => by
      have h : π p ∈ π '' s := mem_image_of_mem (@sphereSignProjection n) hp
      rw [dite_eq_left h]
      exact hemisphere_injective i b h.choose_spec.1 hp h.choose_spec.2
    right_inv' := fun z hz => by rw [dite_eq_left hz]; exact hz.choose_spec.2 }
  exact OpenPartialHomeomorph.ofContinuousOpen e projection_continuous.continuousOn projection_covering.isOpenMap
    (hemisphere_open i b)

private theorem sheet_source (i : Fin (n+1)) (b : Bool) :
    (sheet i b).source = hemisphere i b := rfl

private theorem sheet_target (i : Fin (n+1)) (b : Bool) :
    (sheet i b).target = π '' hemisphere i true :=
  hemisphere_images i b

private theorem sheet_apply (i : Fin (n+1)) (b : Bool) (p : Sphere n) :
    sheet i b p = π p := rfl

private theorem sheet_fiber (i : Fin (n+1)) :
    π ⁻¹' (sheet i true).target = (sheet i true).source ∪ (sheet i false).source := by
  ext p
  constructor
  · rintro ⟨q, hq, hqp⟩
    rcases (projection_eq _ _).mp hqp with rfl | h
    · exact Or.inl hq
    · exact Or.inr ((neg_mem_hemisphere i true p).mp (h ▸ hq))
  · rintro (hp | hp)
    · exact ⟨p, hp, rfl⟩
    · exact ⟨-p, (neg_mem_hemisphere i true p).mpr hp, projection_neg p⟩

private theorem sheet_target_cover (z : SphereSignQuotient n) :
    ∃ i, z ∈ (sheet i true).target := by
  obtain ⟨p, rfl⟩ := projection_surjective z
  obtain ⟨i, b, hp⟩ := hemisphere_cover p
  refine ⟨i, ?_⟩
  rw [sheet_target, ← hemisphere_images i b]
  exact mem_image_of_mem _ hp

private theorem sheet_opposite (i : Fin (n+1)) {z : SphereSignQuotient n}
    (hz : z ∈ (sheet i true).target) : (sheet i false).symm z = -((sheet i true).symm z) := by
  have hz' : z ∈ (sheet i false).target := by rwa [sheet_target, ← sheet_target i true]
  apply hemisphere_injective i false ((sheet i false).symm.map_source hz')
    ((neg_mem_hemisphere i false _).mpr ((sheet i true).symm.map_source hz))
  rw [projection_neg]
  exact ((sheet i false).right_inv hz').trans ((sheet i true).right_inv hz).symm

private theorem continuous_antipode : Continuous (fun p : Sphere n => -p) :=
  continuous_subtype_val.neg.subtype_mk _

private theorem section_germs (i j : Fin (n+1)) (b c : Bool) :
    SectionsAgreeUpToSign (sheet i b) (sheet j c) := by
  intro z hz
  let e := sheet i b
  let f := sheet j c
  have hpf : π (f.symm z) = z := f.right_inv hz.2
  have hpe : π (e.symm z) = z := e.right_inv hz.1
  rcases (projection_eq _ _).mp (hpf.trans hpe.symm) with h | h
  · left
    have hm : e.symm z ∈ f.source := h ▸ f.symm.map_source hz.2
    filter_upwards [e.open_target.mem_nhds hz.1, f.open_target.mem_nhds hz.2,
      (e.symm.continuousAt hz.1).eventually (f.open_source.mem_nhds hm)] with y hy hy' hm'
    exact hemisphere_injective j c (f.symm.map_source hy') hm'
      ((f.right_inv hy').trans (e.right_inv hy).symm)
  · right
    have hm : -(e.symm z) ∈ f.source := h ▸ f.symm.map_source hz.2
    have hc := continuous_antipode.continuousAt.comp (e.symm.continuousAt hz.1)
    filter_upwards [e.open_target.mem_nhds hz.1, f.open_target.mem_nhds hz.2,
      hc.eventually (f.open_source.mem_nhds hm)] with y hy hy' hm'
    exact hemisphere_injective j c (f.symm.map_source hy') hm'
      ((f.right_inv hy').trans ((projection_neg (e.symm y)).trans (e.right_inv hy)).symm)


open P202.Geometry.EuclideanSphericalModels
open SmoothManifolds (manifoldContDiffAt_iff_oneChart manifoldContDiffAt_comp
  manifoldContDiffAt_congr)

private theorem ambient_chart_mem {m : ℕ} (A : EuclideanModel m) :
    euclideanChart m ∈ A.manifold.smoothStructure.val := by
  rw [A.standard]
  exact SmoothManifolds.subset_maximalExtension (euclideanAtlas_smooth m) ⟨_, rfl, rfl⟩

private theorem ambient_neg_smooth {m : ℕ} (A : EuclideanModel m) :
    IsSmoothMap A.manifold A.manifold (fun p => -p) := by
  intro p
  have hd := ambient_chart_mem A
  have hp : p ∈ (euclideanChart m).source := by simp
  have hnp : -p ∈ (euclideanChart m).source := by simp
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ A.manifold.smoothStructure.property.1
    A.manifold.smoothStructure.property.1 _ p).mpr
  refine ⟨continuous_neg.continuousAt, _, hd, _, hd, hp, hnp, univ, isOpen_univ,
    mem_univ _, Neg.neg, contDiff_neg.contDiffOn, Eventually.of_forall ?_⟩
  intro q
  rfl

private theorem antipode_smooth {A : EuclideanModel (n+1)} (B : SphericalModel n 1 A) :
    IsSmoothMap B.manifold B.manifold (fun p => -p) := by
  apply SmoothManifolds.TransversePreimage.smooth_factor_of_immersion B.manifold B.manifold
    A.manifold Subtype.val B.inclusion.smooth _ _ continuous_antipode
  · change IsSmoothMap B.manifold A.manifold ((fun z : E (n+1) => -z) ∘ Subtype.val)
    exact fun p => manifoldContDiffAt_comp A.manifold.smoothStructure.property.1.1
      (B.inclusion.smooth p) (ambient_neg_smooth A p.val)
  · intro p
    exact (SmoothManifolds.MapClasses.smooth_tangent_invariants B.manifold A.manifold
      Subtype.val B.inclusion.smooth p (B.inclusion.differential p)
      (B.inclusion.isDifferential p)).2.1.mpr (B.inclusion.injective p)

private def quotientChart (e : OpenPartialHomeomorph (Sphere n) (SphereSignQuotient n))
    (c : ModelChart n .euclidean (Sphere n)) : ModelChart n .euclidean (SphereSignQuotient n) :=
  e.symm.trans c

private def quotientAtlas (S : SmoothManifold n .euclidean (Sphere n)) :
    Set (ModelChart n .euclidean (SphereSignQuotient n)) :=
  {d | ∃ i b c, c ∈ S.smoothStructure.val ∧ d = quotientChart (sheet i b) c}

private theorem quotientAtlas_germ {S : SmoothManifold n .euclidean (Sphere n)}
    (ha : IsSmoothMap S S (fun p => -p)) (i j : Fin (n+1)) (b k : Bool)
    (c d : ModelChart n .euclidean (Sphere n))
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (z : SphereSignQuotient n)
    (hz : z ∈ (quotientChart (sheet i b) c).source)
    (hz' : z ∈ (quotientChart (sheet j k) d).source) :
    ChartContDiffAt ⊤ (quotientChart (sheet i b) c) (quotientChart (sheet j k) d) id z := by
  change z ∈ (sheet i b).target ∧ (sheet i b).symm z ∈ c.source at hz
  change z ∈ (sheet j k).target ∧ (sheet j k).symm z ∈ d.source at hz'
  rcases section_germs i j b k z ⟨hz.1, hz'.1⟩ with h | h
  · have hmem : (sheet i b).symm z ∈ d.source := h.eq_of_nhds ▸ hz'.2
    have hcd := SmoothManifolds.chartContDiffAt_of_compatible
      (S.smoothStructure.property.1.2 c hc d hd) hz.2 hmem
    apply SmoothManifolds.LocalCoordinateExtension.congr
      (SmoothManifolds.LocalCoordinateExtension.precomp hcd ((sheet i b).symm.continuousAt hz.1) rfl)
    exact (h.fun_comp (fun x => (d x).val)).symm
  · have hmem : -((sheet i b).symm z) ∈ d.source := h.eq_of_nhds ▸ hz'.2
    have hcd := (ha ((sheet i b).symm z)).2 c hc d hd hz.2 hmem
    apply SmoothManifolds.LocalCoordinateExtension.congr
      (SmoothManifolds.LocalCoordinateExtension.precomp hcd ((sheet i b).symm.continuousAt hz.1) rfl)
    exact (h.fun_comp (fun x => (d x).val)).symm

private theorem quotientAtlas_smooth (S : SmoothManifold n .euclidean (Sphere n))
    (ha : IsSmoothMap S S (fun p => -p)) : IsContDiffAtlas ⊤ (quotientAtlas S) := by
  constructor
  · intro z
    obtain ⟨i, hi⟩ := sheet_target_cover z
    obtain ⟨c, hc, hcz⟩ := S.smoothStructure.property.1.1 ((sheet i true).symm z)
    exact ⟨_, ⟨i, true, c, hc, rfl⟩, hi, hcz⟩
  · rintro _ ⟨i, b, c, hc, rfl⟩ _ ⟨j, k, d, hd, rfl⟩
    exact SmoothManifolds.contDiffCompatible_of_germs
      (quotientAtlas_germ ha i j b k c d hc hd)
      (quotientAtlas_germ ha j i k b d c hd hc)

private theorem projection_openQuotient : IsOpenQuotientMap (@sphereSignProjection n) :=
  ⟨projection_surjective, projection_continuous, projection_covering.isOpenMap⟩

private theorem quotient_hausdorff : T2Space (SphereSignQuotient n) := by
  apply (t2Space_iff_of_isOpenQuotientMap projection_openQuotient).mpr
  have h : {q : Sphere n × Sphere n | π q.1 = π q.2} =
      {q | q.1 = q.2} ∪ {q | q.1 = -q.2} := by
    ext q
    exact projection_eq q.1 q.2
  rw [h]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (continuous_antipode.comp continuous_snd))

private def quotientManifold (S : SmoothManifold n .euclidean (Sphere n))
    (ha : IsSmoothMap S S (fun p => -p)) : SmoothManifold n .euclidean (SphereSignQuotient n) where
  topologicalManifold := ⟨quotient_hausdorff,
    Topology.IsOpenQuotientMap.secondCountableTopology (projection_openQuotient (n := n)), _, (quotientAtlas_smooth S ha).1⟩
  smoothStructure := ⟨_, SmoothManifolds.maximalExtension_isMaximal (quotientAtlas_smooth S ha)⟩

private theorem quotientChart_mem {S : SmoothManifold n .euclidean (Sphere n)}
    (ha : IsSmoothMap S S (fun p => -p)) (i : Fin (n+1)) (b : Bool)
    {c : ModelChart n .euclidean (Sphere n)} (hc : c ∈ S.smoothStructure.val) :
    quotientChart (sheet i b) c ∈ (quotientManifold S ha).smoothStructure.val :=
  SmoothManifolds.subset_maximalExtension (quotientAtlas_smooth S ha) ⟨i, b, c, hc, rfl⟩

private theorem projection_smooth {S : SmoothManifold n .euclidean (Sphere n)}
    (ha : IsSmoothMap S S (fun p => -p)) :
    IsSmoothMap S (quotientManifold S ha) π := by
  intro p
  obtain ⟨i, b, hi⟩ := hemisphere_cover p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  let e := sheet i b
  let Q := quotientManifold S ha
  have hπ : π p ∈ e.target := e.map_source hi
  have hp' : π p ∈ (quotientChart e c).source :=
    ⟨hπ, by change e.symm (e p) ∈ c.source; rwa [e.left_inv hi]⟩
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
    Q.smoothStructure.property.1 π p).mpr
  refine ⟨projection_continuous.continuousAt, c, hc, quotientChart e c,
    quotientChart_mem ha i b hc, hp, hp', univ, isOpen_univ, mem_univ _, id,
    contDiffOn_id, ?_⟩
  filter_upwards [e.open_source.mem_nhds hi] with q hq
  change (c q).val = (c (e.symm (e q))).val
  rw [e.left_inv hq]

private theorem section_smooth {S : SmoothManifold n .euclidean (Sphere n)}
    (ha : IsSmoothMap S S (fun p => -p)) (i : Fin (n+1)) (b : Bool) :
    ManifoldSmoothOn (quotientManifold S ha).smoothStructure.val S.smoothStructure.val
      (sheet i b).symm (sheet i b).target := by
  intro z hz
  let e := sheet i b
  let Q := quotientManifold S ha
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 (e.symm z)
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ Q.smoothStructure.property.1
    S.smoothStructure.property.1 e.symm z).mpr
  exact ⟨e.symm.continuousAt hz, quotientChart e c, quotientChart_mem ha i b hc,
    c, hc, ⟨hz, hp⟩, hp, univ, isOpen_univ, mem_univ _, id, contDiffOn_id, EventuallyEq.rfl⟩

private theorem projection_localDiffeomorphism {S : SmoothManifold n .euclidean (Sphere n)}
    (ha : IsSmoothMap S S (fun p => -p)) :
    SmoothManifolds.TensorData.IsLocalDiffeomorphism S (quotientManifold S ha) π := by
  refine ⟨projection_smooth ha, fun p => ?_⟩
  obtain ⟨i, b, hp⟩ := hemisphere_cover p
  let e := sheet i b
  have hp' : π p ∈ e.target := e.map_source hp
  refine ⟨e.symm, section_smooth ha i b _ hp', e.left_inv hp, ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact e.left_inv hq
  · filter_upwards [e.open_target.mem_nhds hp'] with z hz
    exact e.right_inv hz

open SmoothManifolds (differential differential_spec differential_exists differential_comp)
open SmoothManifolds.Tensors (localDiffeomorphismDifferential
  localDiffeomorphismDifferential_spec isLocalDiffeomorphism_comp)
open SmoothManifolds.TensorData (IsLocalDiffeomorphism)

private theorem antipode_localDiffeomorphism {S : SmoothManifold n .euclidean (Sphere n)}
    (ha : IsSmoothMap S S (fun p => -p)) : IsLocalDiffeomorphism S S (fun p => -p) := by
  refine ⟨ha, fun p => ⟨fun q => -q, ha (-p), neg_neg p, ?_, ?_⟩⟩ <;>
    exact Eventually.of_forall neg_neg

private theorem antipode_tangent {A : EuclideanModel (n+1)} (B : SphericalModel n 1 A)
    (p : Sphere n) (v : TangentSpace B.manifold p) :
    B.ambientVector (-p) (differential B.manifold B.manifold (fun q => -q)
      (antipode_smooth B) p v) = -(B.ambientVector p v) := by
  obtain ⟨q, hq, hv, hd⟩ := spherical_phase_exists_with_velocity zero_lt_one B p v
  let c : ℝ → Sphere n := fun t => (q t).1
  let f : Sphere n → Sphere n := fun x => -x
  let dv := differential B.manifold B.manifold f (antipode_smooth B) (c 0) (q 0).2
  have hv' := P202.Geometry.GaussLemma.velocity_smooth_postcomposition f
    (antipode_smooth B) (mem_univ 0) (hv 0)
  have hD := P202.Geometry.GaussLemma.velocity_smooth_postcomposition
    (R := B.manifold) (Q := A.manifold) Subtype.val B.inclusion.smooth (mem_univ 0) hv'
  have hI : differential B.manifold A.manifold Subtype.val B.inclusion.smooth (f (c 0)) =
      B.inclusion.differential (f (c 0)) :=
    (differential_exists B.manifold A.manifold Subtype.val B.inclusion.smooth (f (c 0))).unique
      (differential_spec B.manifold A.manifold Subtype.val B.inclusion.smooth (f (c 0)))
      (B.inclusion.isDifferential (f (c 0)))
  change P202.CurveConnectionData.HasVelocityWithinAt A.manifold
    (fun t => (f (c t)).val) univ 0
      (differential B.manifold A.manifold Subtype.val B.inclusion.smooth (f (c 0)) dv) at hD
  rw [hI] at hD
  have h1 := (A.velocity (fun t => (f (c t)).val) 0
    (B.inclusion.differential (f (c 0)) dv)).mp hD
  have h2 := (hd 0).2.2.2.1.neg
  have hh : B.ambientVector (f (c 0)) dv = -(B.ambientVector (c 0) (q 0).2) :=
    h1.unique h2
  have hh' : (fun z : P202.GeodesicData.Phase B.manifold =>
      B.ambientVector (-z.1) (differential B.manifold B.manifold f
        (antipode_smooth B) z.1 z.2) = -(B.ambientVector z.1 z.2)) (q 0) := hh
  rw [hq] at hh'
  exact hh'

private theorem antipode_preserves {A : EuclideanModel (n+1)} (B : SphericalModel n 1 A) :
    IsMetricPreserving B.metric B.metric (fun p => -p)
      (differential B.manifold B.manifold (fun p => -p) (antipode_smooth B)) := by
  intro p v w
  rw [spherical_model_pairing, spherical_model_pairing, antipode_tangent, antipode_tangent]
  exact inner_neg_neg _ _

private def pushForm {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    (g : RiemannianMetric S) (f : M → N) (hf : IsLocalDiffeomorphism S T f) (p : M) :
    LinearMap.BilinForm ℝ (TangentSpace T (f p)) :=
  let D := (localDiffeomorphismDifferential S T f hf p).symm.toLinearMap
  (g.form p).compl₁₂ D D

private theorem pushForm_congr {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    (g : RiemannianMetric S) {f f' : M → N} (hf : IsLocalDiffeomorphism S T f)
    (hf' : IsLocalDiffeomorphism S T f') (h : f = f') (p : M) :
    HEq (pushForm g f hf p) (pushForm g f' hf' p) := by
  subst f'
  rfl

private theorem pushForm_apply {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    (g : RiemannianMetric S) (f : M → N) (hf : IsLocalDiffeomorphism S T f) (p : M)
    (v w : TangentSpace S p) :
    pushForm g f hf p (localDiffeomorphismDifferential S T f hf p v)
      (localDiffeomorphismDifferential S T f hf p w) = g.form p v w := by
  change g.form p ((localDiffeomorphismDifferential S T f hf p).symm
    (localDiffeomorphismDifferential S T f hf p v))
    ((localDiffeomorphismDifferential S T f hf p).symm
      (localDiffeomorphismDifferential S T f hf p w)) = _
  simp only [LinearEquiv.symm_apply_apply]

private theorem pushForm_comp_of_isometry {M N P : Type}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    {U : SmoothManifold n .euclidean P} (g : RiemannianMetric S) (g' : RiemannianMetric T)
    (f : M → N) (k : N → P) (hf : IsLocalDiffeomorphism S T f)
    (hk : IsLocalDiffeomorphism T U k)
    (hi : IsMetricPreserving g g' f (fun x => (localDiffeomorphismDifferential S T f hf x).toLinearMap))
    (p : M) :
    pushForm g (k ∘ f) (isLocalDiffeomorphism_comp S T U f k hf hk) p =
      pushForm g' k hk (f p) := by
  let h := isLocalDiffeomorphism_comp S T U f k hf hk
  let F := localDiffeomorphismDifferential S T f hf p
  let K := localDiffeomorphismDifferential T U k hk (f p)
  let D := localDiffeomorphismDifferential S U (k ∘ f) h p
  have heq : D.toLinearMap = K.toLinearMap.comp F.toLinearMap :=
    (differential_exists S U (k ∘ f) h.1 p).unique
      (localDiffeomorphismDifferential_spec S U (k ∘ f) h p)
      (differential_comp S T U f k hf.1 hk.1 p F.toLinearMap K.toLinearMap
        (localDiffeomorphismDifferential_spec S T f hf p)
        (localDiffeomorphismDifferential_spec T U k hk (f p)))
  have heq' (v : TangentSpace S p) : D v = K (F v) := LinearMap.congr_fun heq v
  ext v w
  obtain ⟨v, rfl⟩ := D.surjective v
  obtain ⟨w, rfl⟩ := D.surjective w
  rw [pushForm_apply, heq' v, heq' w, pushForm_apply]
  exact (hi p v w).symm

private theorem pushForm_neg {A : EuclideanModel (n+1)} (B : SphericalModel n 1 A)
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)}
    (hp : IsLocalDiffeomorphism B.manifold Q π) (p : Sphere n) :
    HEq (pushForm B.metric π hp (-p)) (pushForm B.metric π hp p) := by
  let f : Sphere n → Sphere n := fun x => -x
  have hf := antipode_localDiffeomorphism (antipode_smooth B)
  have h := pushForm_comp_of_isometry B.metric B.metric f π hf hp (antipode_preserves B) p
  exact h.symm.heq.trans (pushForm_congr B.metric _ hp (funext projection_neg) p)

private def quotientForm {A : EuclideanModel (n+1)} (B : SphericalModel n 1 A)
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)}
    (hp : IsLocalDiffeomorphism B.manifold Q π) (z : SphereSignQuotient n) :
    LinearMap.BilinForm ℝ (TangentSpace Q z) :=
  (projection_surjective z).choose_spec ▸
    pushForm B.metric π hp (projection_surjective z).choose

private theorem quotientForm_projection {A : EuclideanModel (n+1)} (B : SphericalModel n 1 A)
    {Q : SmoothManifold n .euclidean (SphereSignQuotient n)}
    (hp : IsLocalDiffeomorphism B.manifold Q π) (p : Sphere n) :
    quotientForm B hp (π p) = pushForm B.metric π hp p := by
  let x := (projection_surjective (π p)).choose
  have hx : π x = π p := (projection_surjective (π p)).choose_spec
  have hcast : HEq (quotientForm B hp (π p)) (pushForm B.metric π hp x) :=
    eqRec_heq (φ := fun z => LinearMap.BilinForm ℝ (TangentSpace Q z)) hx
      (pushForm B.metric π hp x)
  apply eq_of_heq
  apply hcast.trans
  have haux : ∀ (x y : Sphere n), x = y → HEq (pushForm B.metric π hp x)
      (pushForm B.metric π hp y) := fun _ _ h => by cases h; rfl
  rcases (projection_eq x p).mp hx with he | he
  · exact haux x p he
  · exact (haux x (-p) he).trans (pushForm_neg B hp p)

open SmoothManifolds.BundleOperationsData (TangentIndex)
open SmoothManifolds.FrameData (VectorSmoothAt)

private theorem liftedChart_mem {S : SmoothManifold n .euclidean (Sphere n)}
    (ha : IsSmoothMap S S (fun p => -p)) (i : Fin (n+1)) (b : Bool)
    {d : ModelChart n .euclidean (SphereSignQuotient n)}
    (hd : d ∈ (quotientManifold S ha).smoothStructure.val) :
    (sheet i b).trans d ∈ S.smoothStructure.val := by
  let A := S.smoothStructure.val
  let e := sheet i b
  have hA := S.smoothStructure.property
  have hmax := hA.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas hA.1)
    (SmoothManifolds.subset_maximalExtension hA.1)
  rw [← hmax]
  intro c hc
  apply SmoothManifolds.contDiffCompatible_of_germs
  · intro p hp hpc
    change p ∈ e.source ∧ π p ∈ d.source at hp
    have hpt : π p ∈ e.target := e.map_source hp.1
    have hce : e.symm (π p) ∈ c.source := by
      change e.symm (e p) ∈ c.source
      rwa [e.left_inv hp.1]
    have hh := (section_smooth ha i b _ hpt).2 d hd c hc hp.2 hce
    apply SmoothManifolds.LocalCoordinateExtension.congr
      (SmoothManifolds.LocalCoordinateExtension.precomp hh projection_continuous.continuousAt rfl)
    filter_upwards [e.open_source.mem_nhds hp.1] with x hx
    change (c (e.symm (e x))).val = (c x).val
    rw [e.left_inv hx]
  · intro p hpc hp
    exact (projection_smooth ha p).2 c hc d hd hpc hp.2

private theorem tangentFrame_coordinates {M : Type} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (e : TangentIndex S)
    (p : M) (hp : p ∈ e.val.source) (v : Euclidean n) :
    ((tangentRealization S).space.bundle.trivialization e).symm p v =
      ((tangentStructure S).fiberCoordinates.equiv e.val e.property p hp).symm v := by
  let R := tangentRealization S
  let B := R.space.bundle
  have hb : p ∈ B.baseSet e := by
    change p ∈ R.space.bundle.baseSet e
    rw [R.baseSet]
    exact hp
  have he : B.fiberCoordinates e p hb =
      (tangentStructure S).fiberCoordinates.equiv e.val e.property p hp := by
    apply LinearEquiv.ext
    intro w
    exact R.coordinates e p hp w
  change (B.fiberCoordinates e p hb).symm v = _
  rw [he]

private theorem projection_frame {S : SmoothManifold n .euclidean (Sphere n)}
    (ha : IsSmoothMap S S (fun p => -p)) (i : Fin (n+1)) (b : Bool)
    (d : TangentIndex (quotientManifold S ha)) (p : Sphere n)
    (hp : p ∈ ((sheet i b).trans d.val).source) (v : Euclidean n) :
    localDiffeomorphismDifferential S (quotientManifold S ha) π
      (projection_localDiffeomorphism ha) p
      (((tangentRealization S).space.bundle.trivialization
        ⟨_, liftedChart_mem ha i b d.property⟩).symm p v) =
    ((tangentRealization (quotientManifold S ha)).space.bundle.trivialization d).symm (π p) v := by
  let Q := quotientManifold S ha
  let e := (sheet i b).trans d.val
  have he : e ∈ S.smoothStructure.val := liftedChart_mem ha i b d.property
  let F := (tangentStructure S).fiberCoordinates.equiv e he p hp
  let G := (tangentStructure Q).fiberCoordinates.equiv d.val d.property (π p) hp.2
  let D := localDiffeomorphismDifferential S Q π (projection_localDiffeomorphism ha) p
  change D (((tangentRealization S).space.bundle.trivialization ⟨e,he⟩).symm p v) = _
  rw [tangentFrame_coordinates S ⟨e,he⟩ p hp, tangentFrame_coordinates Q d (π p) hp.2]
  change D (F.symm v) = G.symm v
  apply G.injective
  rw [G.apply_symm_apply]
  have hj := SmoothManifolds.differential_jacobian S Q π (projection_smooth ha) p
    (localDiffeomorphismDifferential S Q π (projection_localDiffeomorphism ha) p).toLinearMap
    (localDiffeomorphismDifferential_spec S Q π (projection_localDiffeomorphism ha) p)
    e d.val he d.property hp hp.2 F G
    ((tangentStructure S).fiberCoordinates.isCoordinates e he p hp)
    ((tangentStructure Q).fiberCoordinates.isCoordinates d.val d.property (π p) hp.2)
    univ id isOpen_univ (mem_univ _) contDiffOn_id (EventuallyEq.rfl) (F.symm v)
  change G (D (F.symm v)) = _ at hj
  rw [hj, fderiv_id, F.apply_symm_apply]
  rfl

private theorem quotientForm_smooth {A : EuclideanModel (n+1)} (B : SphericalModel n 1 A) :
    let Q := quotientManifold B.manifold (antipode_smooth B)
    let H := (tangentRealization Q).space.bundle
    ∀ (d : TangentIndex Q) (j k : Fin n), SmoothManifolds.BundleData.SmoothOnBase Q
      (fun z => quotientForm B (projection_localDiffeomorphism (antipode_smooth B)) z
        ((H.trivialization d).symm z (Pi.single j 1))
        ((H.trivialization d).symm z (Pi.single k 1))) (H.baseSet d) := by
  dsimp only
  intro d j k z hz
  let S := B.manifold
  let ha := antipode_smooth B
  let Q := quotientManifold S ha
  let H := (tangentRealization Q).space.bundle
  obtain ⟨i, hi⟩ := sheet_target_cover z
  let e := sheet i true
  let c : TangentIndex S := ⟨e.trans d.val, liftedChart_mem ha i true d.property⟩
  let K := (tangentRealization S).space.bundle
  have hzd : z ∈ d.val.source := by
    rw [← (tangentRealization Q).baseSet d]
    exact hz
  have hzc : e.symm z ∈ c.val.source := by
    refine ⟨e.symm.map_source hi, ?_⟩
    change e (e.symm z) ∈ d.val.source
    rwa [e.right_inv hi]
  have hzc' : e.symm z ∈ K.baseSet c := by
    change e.symm z ∈ (tangentRealization S).space.bundle.baseSet c
    rw [(tangentRealization S).baseSet]
    exact hzc
  let f : Sphere n → ℝ := fun p => B.metric.form p
    ((K.trivialization c).symm p (Pi.single j 1)) ((K.trivialization c).symm p (Pi.single k 1))
  have hf : VectorSmoothAt S.smoothStructure.val f (e.symm z) :=
    B.metric.smooth c j k _ hzc'
  have hcomp := hf.comp S.smoothStructure.property.1.1 (section_smooth ha i true z hi)
  apply hcomp.congr
  filter_upwards [e.open_target.mem_nhds hi, d.val.open_source.mem_nhds hzd] with y hy hyd
  have hpy : π (e.symm y) = y := e.right_inv hy
  have hpc : e.symm y ∈ c.val.source := by
    refine ⟨e.symm.map_source hy, ?_⟩
    change π (e.symm y) ∈ d.val.source
    rwa [hpy]
  have hgram : ∀ (p : Sphere n), p ∈ c.val.source →
      quotientForm B (projection_localDiffeomorphism ha) (π p)
        ((H.trivialization d).symm (π p) (Pi.single j 1))
        ((H.trivialization d).symm (π p) (Pi.single k 1)) = f p := by
    intro p hp
    rw [quotientForm_projection, ← projection_frame ha i true d p hp (Pi.single j 1),
      ← projection_frame ha i true d p hp (Pi.single k 1), pushForm_apply]
  have hval := hgram (e.symm y) hpc
  rw [hpy] at hval
  exact hval.symm

private def quotientMetric {A : EuclideanModel (n+1)} (B : SphericalModel n 1 A) :
    RiemannianMetric (quotientManifold B.manifold (antipode_smooth B)) where
  form := quotientForm B (projection_localDiffeomorphism (antipode_smooth B))
  symmetric := by
    intro z v w
    obtain ⟨p, rfl⟩ := projection_surjective z
    rw [quotientForm_projection]
    exact B.metric.symmetric p _ _
  positive := by
    intro z v hv
    obtain ⟨p, rfl⟩ := projection_surjective z
    rw [quotientForm_projection]
    apply B.metric.positive
    intro hzero
    apply hv
    apply (localDiffeomorphismDifferential B.manifold _
      π (projection_localDiffeomorphism (antipode_smooth B)) p).symm.injective
    simpa using hzero
  smooth := quotientForm_smooth B

theorem exists_signCover (n : ℕ) (hn : 2 ≤ n) :
    ∃ (A : EuclideanModel (n+1)) (B : SphericalModel n 1 A)
      (Q : SmoothManifold n .euclidean (SphereSignQuotient n)) (g : RiemannianMetric Q),
      IsRound B ∧ IsSignCover B Q g := by
  obtain ⟨A, B, hB⟩ := RoundModel.exists_round n hn
  let S := B.manifold
  let ha := antipode_smooth B
  let Q := quotientManifold S ha
  let g := quotientMetric B
  have hp := projection_localDiffeomorphism ha
  have ht : P202Specs.Topology.Covering (@sphereSignProjection n) :=
    (P202.Topology.coveringBridge (Sphere n) (SphereSignQuotient n) π).mpr
      ⟨projection_covering, projection_surjective⟩
  have hpair : IsMetricPreserving B.metric g π
      (fun p => (localDiffeomorphismDifferential S Q π hp p).toLinearMap) := by
    intro p v w
    change quotientForm B hp (π p) (localDiffeomorphismDifferential S Q π hp p v)
      (localDiffeomorphismDifferential S Q π hp p w) = _
    rw [quotientForm_projection, pushForm_apply]
    rfl
  refine ⟨A, B, Q, g, hB, ⟨ht, hp⟩, ⟨hp, _, localDiffeomorphismDifferential_spec S Q π hp, hpair⟩,
    ?_, ?_, ?_⟩
  · intro p
    refine ⟨SmoothManifolds.Tensors.differential_bijective_of_localDiffeomorphism S Q π hp p,
      fun v w => (hpair p v w).trans (spherical_model_pairing B p v w)⟩
  · refine ⟨ha, ⟨antipode_localDiffeomorphism ha, _, differential_spec S S (fun p => -p) ha,
      antipode_preserves B⟩, antipode_tangent B⟩
  · exact ⟨sheet, fun i b => ⟨sheet_source i b, sheet_target i b, fun p _ => sheet_apply i b p,
      section_smooth ha i b⟩,
      fun i => ⟨hemisphere_disjoint i, sheet_fiber i, fun _ hz => sheet_opposite i hz⟩,
      sheet_target_cover, section_germs, rfl, fun i b d =>
        ⟨liftedChart_mem ha i b d.property, fun p hp' v => projection_frame ha i b d p hp' v⟩⟩

end JointGeometry.SignCover
