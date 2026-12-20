import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.ModelGeometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Models
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SectionalRecovery
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.ModelGeometry

open Specs.Geo0702.Core.ModelGeometry
open Specs.Geo0702.Core.Models (SpaceForm)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.ConstantCurvaturePolarData P202.CompletenessData P202.KillingHopfData
  P202.SpaceFormData
open P202.Geometry.KillingHopf P202.Geometry.KillingHopf.Transport

universe u v w

theorem curvature_formula : CurvatureFormula.{u} := by
  intro n M _ S g C R c hC hR hc p x y z
  apply P202.Geometry.LeviCivita.pairing_ext g p
  intro Z
  have h := P202.Geometry.SectionalRecovery.curvature_constant g C hC R hR p c
    (hc p) x y z (Z.val p)
  change pairing g p (R.val p x y z) (Z.val p) = _ at h
  rw [h]
  rw [LinearMap.BilinForm.smul_left, P202.Geometry.LeviCivita.tangent_sub_as_add,
    LinearMap.BilinForm.add_left]
  simp only [LinearMap.BilinForm.smul_left]
  ring

theorem model_exists : ModelExists.{u} := by
  intro d hd c
  obtain ⟨Q⟩ := Geo0702.Models.spaceForm_exists.{u} d hd c
  letI := Q.topology
  exact ⟨Q, curvature_formula Q.curvature c Q.leviCivita Q.represents Q.constant_sectional⟩

private def inverseIsometry {n : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold n .euclidean Y}
    {g : RiemannianMetric S} {h : RiemannianMetric T} (e : CrossIsometry S T g h) :
    CrossIsometry T S h g where
  homeomorph := e.homeomorph.symm
  smooth := e.smooth_inverse
  smooth_inverse := e.smooth
  linear := tangentPush T S e.homeomorph.symm e.smooth_inverse
  differential := tangentPush_spec T S e.homeomorph.symm e.smooth_inverse
  preserves := cross_inverse_metric_preserving g h e.homeomorph e.smooth e.smooth_inverse
    e.linear e.differential e.preserves
  distance x y := by simpa using (e.distance (e.homeomorph.symm x) (e.homeomorph.symm y)).symm

private def crossOfIsometry {n : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold n .euclidean Y}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    (e : X ≃ₜ Y) (he : P202.KillingHopfData.IsRiemannianIsometry g h e) :
    CrossIsometry S T g h := by
  let L := Classical.choose he.1.2
  have hL := Classical.choose_spec he.1.2
  exact ⟨e, he.1.1.1, he.2.1, L, hL.1, hL.2, he.2.2⟩

open P202Specs.Geometry.GlobalSpaceFormDevelopment (developmentFromType)
private theorem developingModel (d : ℕ) (hd : 2 ≤ d) (c : ℝ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : SmoothManifold d .euclidean X)
      (g : RiemannianMetric S), SimplyConnectedSpace X ∧ LengthMetricComplete g ∧
        developmentFromType S g c := by
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · let a := 1 / Real.sqrt (-c)
    have ha : 0 < a := one_div_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hneg))
    obtain ⟨m, rfl, _, _, _, _, _, _, S, ⟨chart, hc, hs, ht, hp, _⟩, g, hg, _, _,
      hsc, hcomplete, _⟩ := Geo0701.C0204.three_models d hd a ha
    exact ⟨_, inferInstance, S, g, hsc, hcomplete,
      P202.Geometry.GlobalSpaceFormDevelopment.hyperbolic_development _ hd c hneg S g
        ⟨chart, hc, hs, ht, hp⟩ hg⟩
  · obtain ⟨m, rfl, G, _, _, hG, _⟩ := Geo0701.C0204.three_models d hd 1 zero_lt_one
    exact ⟨_, inferInstance, G.manifold, G.metric, hG.2.1, hG.2.2.1,
      P202.Geometry.GlobalSpaceFormDevelopment.euclidean_development _ hd G hG⟩
  · let a := 1 / Real.sqrt c
    have ha : 0 < a := one_div_pos.mpr (Real.sqrt_pos.mpr hpos)
    obtain ⟨m, rfl, _, A, B, _, hB, _⟩ := Geo0701.C0204.three_models d hd a ha
    exact ⟨_, inferInstance, B.manifold, B.metric, hB.2.1, hB.2.2.1,
      P202.Geometry.GlobalSpaceFormDevelopment.spherical_development _ hd c hpos A B hB⟩

open private manifold_small from MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf
open private transportManifold from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles

/-- Apply the simply connected case of the covering classification with a
fixed source. Developing from the same literal model gives the comparison
even when the two presentations use different underlying carrier types. -/
private theorem isometryOfDevelopment {d : ℕ} {c : ℝ} {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] {S : SmoothManifold d .euclidean X} {g : RiemannianMetric S}
    (dev : developmentFromType S g c) (hg : LengthMetricComplete g)
    {N : Type u} [TopologicalSpace N] [SimplyConnectedSpace N]
    {T : SmoothManifold d .euclidean N} {h : RiemannianMetric T}
    {D : Connection (tangentBundle T)} {R : CurvatureTensor T}
    (hD : IsLeviCivita h D) (hR : RepresentsCurvature D R)
    (hcurv : ConstantSectional h R c) (hh : LengthMetricComplete h) :
    Nonempty (CrossIsometry S T g h) := by
  letI := manifold_small T
  let e : Shrink.{0} N ≃ₜ N := (Shrink.homeomorph N).symm
  let T₀ := transportManifold T e.symm
  letI : SimplyConnectedSpace (Shrink.{0} N) := e.toHomotopyEquiv.simplyConnectedSpace
  have hm := SmoothManifolds.transportAtlas_maps (⊤ : ℕ∞)
    T.smoothStructure.val e.symm T.smoothStructure.property.1
  have he : IsSmoothMap T₀ T e := by
    simpa only [T₀, transportManifold, IsSmoothMap, Homeomorph.symm_symm] using hm.2
  have hei : IsSmoothMap T T₀ e.symm := hm.1
  obtain ⟨h₀, D₀, R₀, hD₀, hR₀, hcurv₀, hh₀, ⟨J⟩⟩ :=
    complete_curvature_geometry_of_diffeomorph T₀ T h D hD R hR c hcurv hh e he hei
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨y⟩ := (inferInstance : Nonempty (Shrink.{0} N))
  obtain ⟨A, hA⟩ := tangent_metric_isometry g h₀ x y
  obtain ⟨f, hf, _⟩ := dev T₀ h₀ D₀ hD₀ R₀ hR₀ hcurv₀ hh₀ x y A hA
  have hi := (localIsometryOn_univ_iff g h₀ f).mp hf
  have hcover := (P202.Geometry.CompleteLocalIsometry.complete_local_isometry S T₀ g h₀ f hi hg).1
  obtain ⟨j, _, hj⟩ := (classification_of_covering S T₀ g h₀ f hi hcover hh₀).simplyConnected inferInstance
  exact ⟨crossIsometry_trans (crossOfIsometry j hj) J⟩

theorem model_isometry : ModelIsometry.{u} := by
  intro d c hd Q N _ _ T h D R hD hR hcurv hh
  letI := Q.topology
  letI := Q.simply_connected
  obtain ⟨X, tX, S, g, hX, hg, dev⟩ := developingModel d hd c
  letI := tX
  letI := hX
  obtain ⟨F⟩ := isometryOfDevelopment dev hg Q.leviCivita Q.represents Q.constant_sectional Q.complete
  obtain ⟨G⟩ := isometryOfDevelopment dev hg hD hR hcurv hh
  exact ⟨crossIsometry_trans (inverseIsometry F) G⟩

section ImmersionTransport

open SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.FrameData SmoothManifolds.ConstantRankData SmoothManifolds.MetricSplittingData
open Specs.Geo0702.Immersion.ImmersionData
open P202.GaussWeingartenData
open scoped Topology

variable {n d : ℕ} {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace P]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold d .euclidean N}
  {U : SmoothManifold d .euclidean P}
  {g : RiemannianMetric S} {h : RiemannianMetric T} {j : RiemannianMetric U}
  (e : CrossIsometry T U h j) {F : M → N} (i : SmoothImmersion S T F)

private theorem tangentEquiv_linear (q : N) :
    (tangentEquiv T U e.homeomorph e.smooth e.smooth_inverse q).toLinearMap = e.linear q :=
  crossDifferential_unique T U e.homeomorph e.smooth q _ _
    (tangentPush_spec T U e.homeomorph e.smooth q) (e.differential q)

private def postcomposeImmersion : SmoothImmersion S U (e.homeomorph ∘ F) where
  smooth := SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    T.smoothStructure.property.1.1 _ _ i.smooth e.smooth
  differential p := (e.linear (F p)).comp (i.differential p)
  isDifferential p := crossDifferential_comp S T U F e.homeomorph i.smooth e.smooth p
    (i.differential p) (e.linear (F p)) (i.isDifferential p) (e.differential (F p))
  injective p := by
    rw [← tangentEquiv_linear e]
    exact (tangentEquiv T U e.homeomorph e.smooth e.smooth_inverse (F p)).injective.comp
      (i.injective p)

private def ambientMorphism :
    letI := (ambientBundle i).space.topology
    letI := (ambientBundle (postcomposeImmersion e i)).space.topology
    SmoothBundleMorphism (ambientBundle i).space.bundle
      (ambientBundle (postcomposeImmersion e i)).space.bundle := by
  let A := ambientBundle i
  let A' := ambientBundle (postcomposeImmersion e i)
  letI := A.space.topology
  letI := A'.space.topology
  refine ⟨fun p => e.linear (F p), ?_⟩
  apply SmoothManifolds.BundleOperations.pullback_smooth_lift (tangentBundle U) A'
    A.space.bundle.totalManifold (fun q => q.proj)
    (fun q => e.linear (F q.proj) q.snd) A.space.bundle.projection_smooth
  exact SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    (tangentBundle T).totalManifold.smoothStructure.property.1.1 _ _ A.canonical_smooth
    (cross_differential_totalMap_smooth e.homeomorph e.smooth e.linear e.differential)

open P202.Geometry.KillingHopf.CurvatureTransport in
private def pushFields : FieldTransport T U where
  homeomorph := e.homeomorph
  smooth := e.smooth
  linear := tangentEquiv T U e.homeomorph e.smooth e.smooth_inverse
  differential p := tangentPush_spec T U e.homeomorph e.smooth p
  fields := cross_pushField e.homeomorph e.smooth e.smooth_inverse
    (tangentPush T U e.homeomorph e.smooth) (tangentPush_spec T U e.homeomorph e.smooth)
  fields_apply := cross_pushField_apply e.homeomorph e.smooth e.smooth_inverse
    (tangentPush T U e.homeomorph e.smooth) (tangentPush_spec T U e.homeomorph e.smooth)

open P202.Geometry.PullbackConnections (pullSection section_germ_expansion)
open P202.Geometry.ConnectionForms (section_evaluation_surjective pointDerivative_global
  locality_section finite_expansion section_add_apply mulSection_apply section_ext)
open P202.Geometry.GaussWeingarten (mapSections mapSections_apply)
open P202.Geometry.KillingHopf.CurvatureTransport (connection_related)

variable {e i} (G : Geometry i g h)
  (K : Geometry (postcomposeImmersion e i) g j)

local notation "A₀" => (ambientBundle i)
local notation "A₁" => (ambientBundle (postcomposeImmersion e i))
set_option quotPrecheck false in
local notation "Lₛ" => (mapSections (A₀).space.bundle (A₁).space.bundle (ambientMorphism e i))

private theorem ambientConnection_transport :
    letI := (A₀).space.topology
    letI := (A₁).space.topology
    ∀ (X : Field S) (s : Section (A₀).space.bundle) (p : M),
      e.linear (F p) ((G.ambientConnection.cov X s).val p) =
        (K.ambientConnection.cov X (Lₛ s)).val p := by
  letI := (A₀).space.topology
  letI := (A₁).space.topology
  intro X s p
  have hd₀ : SmoothManifolds.differential S T F i.smooth p = i.differential p :=
    crossDifferential_unique S T F i.smooth p _ _
      (SmoothManifolds.differential_spec S T F i.smooth p) (i.isDifferential p)
  have hd₁ : SmoothManifolds.differential S U (e.homeomorph ∘ F)
      (postcomposeImmersion e i).smooth p = (postcomposeImmersion e i).differential p :=
    crossDifferential_unique S U _ (postcomposeImmersion e i).smooth p _ _
      (SmoothManifolds.differential_spec S U _ (postcomposeImmersion e i).smooth p)
      ((postcomposeImmersion e i).isDifferential p)
  let t := pushFields e
  have hlinear (q : N) : (t.linear q).toLinearMap = e.linear q := tangentEquiv_linear e q
  have hb (Y : Field T) :
      e.linear (F p) ((G.ambientConnection.cov X
        (pullSection (tangentBundle T) F i.smooth A₀ Y)).val p) =
      (K.ambientConnection.cov X (Lₛ (pullSection (tangentBundle T) F i.smooth A₀ Y))).val p := by
    rw [G.isPullback X Y _ (fun _ => rfl) p]
    have hpull : ∀ q, (Lₛ (pullSection (tangentBundle T) F i.smooth A₀ Y)).val q =
        (t.fields Y).val ((e.homeomorph ∘ F) q) := by
      intro q
      exact (congrArg (fun f => f (Y.val (F q))) (hlinear (F q))).symm.trans
        (t.fields_apply Y (F q))
    rw [K.isPullback X (t.fields Y) _ hpull p, hd₀, hd₁]
    obtain ⟨Z, hZ⟩ := section_evaluation_surjective (tangentBundle T) (F p)
      (i.differential p (X.val p))
    have hZ₁ : (t.fields Z).val ((e.homeomorph ∘ F) p) =
        (postcomposeImmersion e i).differential p (X.val p) := by
      change (t.fields Z).val (t.homeomorph (F p)) = e.linear (F p) (i.differential p (X.val p))
      rw [← t.fields_apply, ← hZ]
      exact congrArg (fun f => f (Z.val (F p))) (hlinear (F p))
    rw [← hZ, ← hZ₁, pointDerivative_global, pointDerivative_global]
    have hh := connection_related t h j
      (fun q v w => by
        change pairing j (e.homeomorph q) (t.linear q v) (t.linear q w) = _
        rw [← LinearEquiv.coe_coe, hlinear]
        exact e.preserves q v w)
      G.ambientLeviCivita K.ambientLeviCivita G.isAmbientLeviCivita K.isAmbientLeviCivita Z Y (F p)
    exact (congrArg (fun f => f ((G.ambientLeviCivita.cov Z Y).val (F p)))
      (hlinear (F p))).symm.trans hh
  obtain ⟨f, Y, hY⟩ := section_germ_expansion (tangentBundle T) F i.smooth A₀ s p
  let z := fun a => pullSection (tangentBundle T) F i.smooth A₀ (Y a)
  have hY' : ∀ᶠ q in 𝓝 p, (Lₛ s).val q =
      (∑ a, mulSection (f a) (Lₛ (z a))).val q := by
    filter_upwards [hY] with q hq
    simp only [mapSections_apply, ambientMorphism] at *
    rw [hq]
    simp only [z, Submodule.coe_sum, Finset.sum_apply, mulSection_apply, map_sum, map_smul]
    rfl
  rw [locality_section (A₀).space.bundle G.ambientConnection X s _ p hY,
    locality_section (A₁).space.bundle K.ambientConnection X (Lₛ s) _ p hY',
    finite_expansion (A₀).space.bundle G.ambientConnection X,
    finite_expansion (A₁).space.bundle K.ambientConnection X]
  simp only [Submodule.coe_sum, Finset.sum_apply, section_add_apply, mulSection_apply,
    map_sum, map_add, map_smul]
  apply Finset.sum_congr rfl
  intro a _
  rw [hb (Y a)]
  rfl


local notation "N₀" => (normalSpace i G.ambientMetric G.splitting)
local notation "N₁" => (normalSpace (postcomposeImmersion e i) K.ambientMetric K.splitting)

private theorem normal_mem (p : M) (v : TangentSpace T (F p)) :
    v ∈ NormalFiber i G.ambientMetric p ↔
      e.linear (F p) v ∈ NormalFiber (postcomposeImmersion e i) K.ambientMetric p := by
  letI := (A₀).space.topology
  letI := (A₁).space.topology
  have h₀ : v ∈ NormalFiber i G.ambientMetric p ↔
      ∀ x, pairing h (F p) (i.differential p x) v = 0 := by
    change (∀ z ∈ LinearMap.range (i.differential p), G.ambientMetric.form p z v = 0) ↔ _
    rw [G.ambientForm]
    constructor
    · intro h x
      exact h _ ⟨x, rfl⟩
    · rintro h _ ⟨x, rfl⟩
      exact h x
  have h₁ : e.linear (F p) v ∈ NormalFiber (postcomposeImmersion e i) K.ambientMetric p ↔
      ∀ x, pairing h (F p) (i.differential p x) v = 0 := by
    let I := postcomposeImmersion e i
    change (∀ z ∈ LinearMap.range (I.differential p), K.ambientMetric.form p z
      (e.linear (F p) v) = 0) ↔ _
    rw [K.ambientForm]
    have hv (x : TangentSpace S p) :
        j.form ((e.homeomorph ∘ F) p) (I.differential p x) (e.linear (F p) v) =
        pairing h (F p) (i.differential p x) v :=
      e.preserves (F p) _ _
    constructor
    · intro h x
      rw [← hv]
      exact h _ ⟨x, rfl⟩
    · rintro h _ ⟨x, rfl⟩
      rw [hv]
      exact h x
  exact h₀.trans h₁.symm

private def normalLinearEquiv (p : M) :
    NormalFiber i G.ambientMetric p ≃ₗ[ℝ]
      NormalFiber (postcomposeImmersion e i) K.ambientMetric p := by
  let L := tangentEquiv T U e.homeomorph e.smooth e.smooth_inverse (F p)
  have hL (v : TangentSpace T (F p)) : L v = e.linear (F p) v :=
    congrArg (fun f => f v) (tangentEquiv_linear e (F p))
  let f : NormalFiber i G.ambientMetric p →ₗ[ℝ]
      NormalFiber (postcomposeImmersion e i) K.ambientMetric p :=
    ((e.linear (F p)).comp (NormalFiber i G.ambientMetric p).subtype).codRestrict _
      (fun v => (normal_mem G K p v.val).mp v.property)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro v w hvw
    apply Subtype.ext
    apply L.injective
    rw [hL, hL]
    exact congrArg Subtype.val hvw
  · intro w
    obtain ⟨v, hv⟩ := L.surjective w.val
    rw [hL] at hv
    refine ⟨⟨v, (normal_mem G K p v).mpr (hv.symm ▸ w.property)⟩, ?_⟩
    exact Subtype.ext hv

private theorem normalLinearEquiv_apply (p : M) (v : NormalFiber i G.ambientMetric p) :
    (normalLinearEquiv G K p v).val = e.linear (F p) v.val := rfl

private theorem normalProjection_transport (p : M) (v : TangentSpace T (F p)) :
    normalProjection (postcomposeImmersion e i) K.ambientMetric K.splitting p (e.linear (F p) v) =
      normalLinearEquiv G K p (normalProjection i G.ambientMetric G.splitting p v) := by
  letI := (A₀).space.topology
  letI := (A₁).space.topology
  letI := G.splitting.orthogonal.right.topology
  letI := K.splitting.orthogonal.right.topology
  letI := G.splitting.sum.space.topology
  letI := K.splitting.sum.space.topology
  let z := (G.splitting.iso.equiv p).symm v
  have hv : v = i.differential p z.1 + z.2.val :=
    ((G.splitting.iso.equiv p).apply_symm_apply v).symm.trans (G.splitting.canonical p z)
  have hv' : e.linear (F p) v =
      K.splitting.iso.equiv p (z.1, normalLinearEquiv G K p z.2) := by
    rw [K.splitting.canonical, hv, map_add, normalLinearEquiv_apply]
    rfl
  change ((K.splitting.iso.equiv p).symm (e.linear (F p) v)).2 =
    normalLinearEquiv G K p z.2
  rw [hv', LinearEquiv.symm_apply_apply]

private def normalProjectionMorphism :
    letI := (A₁).space.topology
    letI := (N₁).topology
    SmoothBundleMorphism (A₁).space.bundle (N₁).bundle := by
  letI := (A₁).space.topology
  letI := (N₁).topology
  letI := K.splitting.orthogonal.right.topology
  letI := K.splitting.sum.space.topology
  exact ⟨normalProjection _ _ K.splitting,
    SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      K.splitting.sum.space.bundle.totalManifold.smoothStructure.property.1.1 _ _
      K.splitting.iso.inverse_smooth
      (P202.Geometry.GaussWeingarten.sumSecond _ _ K.splitting.sum).smooth⟩

private def transportedNormalIso :
    letI := (A₀).space.topology
    letI := (A₁).space.topology
    letI := (N₀).topology
    letI := (N₁).topology
    SmoothBundleIso (N₀).bundle (N₁).bundle := by
  letI := (A₀).space.topology
  letI := (A₁).space.topology
  letI := (N₀).topology
  letI := (N₁).topology
  letI := G.splitting.orthogonal.right.topology
  letI := G.splitting.sum.space.topology
  let L := normalLinearEquiv G K
  have hs := SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    (A₀).space.bundle.totalManifold.smoothStructure.property.1.1 _ _
    G.splitting.orthogonal.right_inclusion (ambientMorphism e i).smooth
  have ht := SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    (A₁).space.bundle.totalManifold.smoothStructure.property.1.1 _ _
    hs (normalProjectionMorphism K).smooth
  have he (p : M) (v : NormalFiber i G.ambientMetric p) :
      normalProjection (postcomposeImmersion e i) K.ambientMetric K.splitting p
        (e.linear (F p) v.val) = L p v := by
    rw [normalProjection_transport G K]
    change L p ((G.splitting.iso.equiv p).symm v.val).2 = L p v
    have hv : G.splitting.iso.equiv p (0, v) = v.val := by
      rw [G.splitting.canonical]
      simp only [map_zero, zero_add]
    rw [← hv, LinearEquiv.symm_apply_apply]
  let mkTarget := @Bundle.TotalSpace.mk M (Euclidean (d - n))
    (fun p => ↥(NormalFiber (postcomposeImmersion e i) K.ambientMetric p))
  let forward := fun q : Bundle.TotalSpace (Euclidean (d - n)) (fun p => ↥(NormalFiber i G.ambientMetric p)) =>
    let v : NormalFiber i G.ambientMetric q.proj := q.snd
    mkTarget q.proj (normalProjection (postcomposeImmersion e i) K.ambientMetric K.splitting q.proj
      (e.linear (F q.proj) v.val))
  have hEq : (fun q : Bundle.TotalSpace (Euclidean (d - n)) (fun p => ↥(NormalFiber i G.ambientMetric p)) =>
      mkTarget q.proj (L q.proj q.snd)) = forward := by
    funext q
    exact congrArg (mkTarget q.proj) (he q.proj q.snd).symm
  have hsmooth : IsSmoothMap (N₀).bundle.totalManifold (N₁).bundle.totalManifold
      (fun q => ⟨q.proj, L q.proj q.snd⟩) := by
    rw [hEq]
    exact ht
  exact ⟨L, hsmooth, SmoothManifolds.MetricSplittings.inverse_smooth _ _ L hsmooth⟩


private theorem normalConnection_transport :
    letI := (A₀).space.topology
    letI := (A₁).space.topology
    letI := (N₀).topology
    letI := (N₁).topology
    ∀ (X : Field S) (v : Section (N₀).bundle) (w : Section (N₁).bundle),
      (∀ p, w.val p = normalLinearEquiv G K p (v.val p)) →
      ∀ p, (K.normalConnection.cov X w).val p =
        normalLinearEquiv G K p ((G.normalConnection.cov X v).val p) := by
  letI := (A₀).space.topology
  letI := (A₁).space.topology
  letI := (N₀).topology
  letI := (N₁).topology
  intro X v w he p
  obtain ⟨s, hs, hG⟩ := G.normalConnection_eq_projection X v
  obtain ⟨t, ht, hK⟩ := K.normalConnection_eq_projection X w
  have hts : t = Lₛ s := by
    apply section_ext
    intro q
    rw [ht, he, normalLinearEquiv_apply, mapSections_apply]
    change e.linear (F q) (v.val q).val = e.linear (F q) (s.val q)
    rw [hs]
  rw [hK, hG, hts, ← ambientConnection_transport G K, normalProjection_transport G K]

private theorem secondFundamental_transport (p : M) (v w : TangentSpace S p) :
    K.secondFundamental p v w = normalLinearEquiv G K p (G.secondFundamental p v w) := by
  letI := (A₀).space.topology
  letI := (A₁).space.topology
  obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle S) p v
  obtain ⟨Y, hY⟩ := section_evaluation_surjective (tangentBundle S) p w
  obtain ⟨s, hs, hG⟩ := G.secondFundamental_eq_projection X Y
  obtain ⟨t, ht, hK⟩ := K.secondFundamental_eq_projection X Y
  have hts : t = Lₛ s := by
    apply section_ext
    intro q
    rw [ht, mapSections_apply]
    change e.linear (F q) (i.differential q (Y.val q)) = e.linear (F q) (s.val q)
    rw [hs]
  rw [← hX, ← hY, hG, hK, hts, ← ambientConnection_transport G K, normalProjection_transport G K]

end ImmersionTransport

open SmoothManifolds.BundleData SmoothManifolds.FrameData SmoothManifolds.MetricSplittingData
open Specs.Geo0702.Immersion.ImmersionData
open P202.Geometry.ConnectionForms (section_ext)

theorem transport_realization : TransportRealization.{u,v,w} := by
  intro n d k M N P _ _ _ S T U g h j ι E _ _ _ B D e R
  let i := postcomposeImmersion e R.immersion
  have hi : IsMetricPreserving g j (e.homeomorph ∘ R.map) i.differential :=
    fun p x y => (e.preserves (R.map p) _ _).trans (R.geometry.isometric p x y)
  obtain ⟨K⟩ := Geo0702.Immersion.ImmersionData.geometry_exists i g j hi
  let G := R.geometry
  letI := (ambientBundle R.immersion).space.topology
  letI := (ambientBundle i).space.topology
  letI := (normalSpace R.immersion G.ambientMetric G.splitting).topology
  letI := (normalSpace i K.ambientMetric K.splitting).topology
  let L := transportedNormalIso G K
  let Φ : SmoothBundleIso B (normalSpace i K.ambientMetric K.splitting).bundle :=
    { equiv := fun p => (R.normalIso.equiv p).trans (L.equiv p)
      smooth := SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
        (normalSpace R.immersion G.ambientMetric G.splitting).bundle.totalManifold.smoothStructure.property.1.1
        _ _ R.normalIso.smooth L.smooth
      inverse_smooth := SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
        (normalSpace R.immersion G.ambientMetric G.splitting).bundle.totalManifold.smoothStructure.property.1.1
        _ _ L.inverse_smooth R.normalIso.inverse_smooth }
  refine ⟨⟨e.homeomorph ∘ R.map, i, K, Φ, ?_, ?_, ?_⟩, fun _ => rfl, ?_⟩
  · intro p v w
    rw [K.normalForm, ← R.isometricNormal p v w, G.normalForm]
    change pairing j (e.homeomorph (R.map p))
      (e.linear (R.map p) (R.normalIso.equiv p v).val)
      (e.linear (R.map p) (R.normalIso.equiv p w).val) = _
    exact e.preserves (R.map p) _ _
  · intro X s
    apply section_ext
    intro p
    let v := Geo0702.BundleData.mapBundleSection (isoMorphism (G := G) R.normalIso) s
    let w := Geo0702.BundleData.mapBundleSection (isoMorphism (G := K) Φ) s
    change (K.normalConnection.cov X w).val p = Φ.equiv p ((D.connection.cov X s).val p)
    rw [normalConnection_transport G K X v w (fun _ => rfl)]
    have hcov := congrArg (fun z : Section (normalSpace R.immersion G.ambientMetric G.splitting).bundle =>
      z.val p) (R.intertwines X s)
    change (G.normalConnection.cov X v).val p = R.normalIso.equiv p ((D.connection.cov X s).val p)
      at hcov
    rw [hcov]
    rfl
  · intro p x y
    change normalLinearEquiv G K p (R.normalIso.equiv p (D.form p x y)) =
      K.secondFundamental p x y
    rw [R.preservesForm, secondFundamental_transport G K]
  · intro p ξ
    rfl

end Geo0702.ModelGeometry
