import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundarySubmersionFibers
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle
import Batteries.Tactic.OpenPrivate

/-! The local fiber geometry in the ordinary-boundary submersion theorem. -/
namespace Geo06.BoundarySubmersionFibers

open SmoothManifolds (ModelKind manifoldContDiffAt_comp)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData SmoothManifolds.BundleData
  SmoothManifolds.BoundaryData SmoothManifolds.MapClassData
  SmoothManifolds.FiniteRegularityData SmoothManifolds.BoundaryRegularLevelData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ConstantRankData
open Specs.Geo06.BoundarySubmersionFibers
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.VerticalBundle
open Specs.Geo06.TangentDifferential (differentialValue)
open Bundle Set Filter
open scoped Topology ContDiff

set_option autoImplicit false
set_option linter.style.haveILetI false

universe u v w

open private interior_of_not_boundary from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds

theorem interior_submersion_form : interior_submersion_formType.{u,v} := by
  intro m n a b M N _ _ S T p hT hp x hx hsub
  have hx' : x ∉ Specs.Geo06.RegularLevelSubmanifolds.atlasBoundary S.smoothStructure.val := by
    rwa [Geo06.RegularLevelSubmanifolds.atlasBoundary_eq_intrinsicBoundary]
  have hp' : p x ∉ Specs.Geo06.RegularLevelSubmanifolds.atlasBoundary T.smoothStructure.val := by
    rw [Geo06.RegularLevelSubmanifolds.atlasBoundary_eq_intrinsicBoundary, hT]
    exact notMem_empty _
  obtain ⟨hdim, hform, _⟩ := Geo06.InteriorConstantRank.interior_submersion
    ⊤ le_top S.smoothStructure.property.1 T.smoothStructure.property.1 p hp x
    (interior_of_not_boundary S.smoothStructure.property.1.1 hx')
    (interior_of_not_boundary T.smoothStructure.property.1.1 hp') hsub
  exact ⟨hdim, hform⟩

theorem boundary_submersion_form : boundary_submersion_formType.{u,v} := by
  intro n k b M N _ _ S T D hD p hp x hx e he d hd hxe hxd
  have hsur := SmoothManifolds.BoundaryRegularLevels.boundary_chartDerivative_surjective
    S T D hD p hp x hx e d he hd hxe hxd
  obtain ⟨U, hU, hxU, G, hG, heq⟩ := (hp x.val).2 e he d hd hxe hxd
  have hDG : HasFDerivAt G (fderiv ℝ G (e x.val).val) (e x.val).val :=
    ((hG.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
  have hder : chartDerivative e d p x.val = fderiv ℝ G (e x.val).val :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ x.val hxe _ ⟨G, hDG, heq⟩
  obtain ⟨j, hxj, _, hj, hji, hjlast, hjfirst⟩ :=
    Geo06.RegularLevelSubmanifolds.euclidean_boundary_coordinates ⊤ le_top
      G U hU hG (e x.val).val hxU _ hDG (hder ▸ hsur)
  have hsame : j.IsImage (halfSpaceSet ((n + k) + 1)) (halfSpaceSet ((n + k) + 1)) := by
    intro z hz
    change 0 ≤ j z (Fin.last (n + k)) ↔ 0 ≤ z (Fin.last (n + k))
    rw [hjlast z hz]
  let jH := SmoothManifolds.BoundaryInverse.restrictInvariant j _ hsame (e x.val)
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp
    (heq.and ((hp x.val).1.preimage_mem_nhds (d.open_source.mem_nhds hxd)))
  let c : ModelChart ((n + k) + 1) .halfSpace M := (e.restrOpen W hW).trans jH
  have hcsub : c.source ⊆ e.source := fun _ hz => hz.1.1
  have hcform (z : M) (hz : z ∈ c.source) : (e z).val ∈ j.source ∧ (c z).val = j (e z).val :=
    ⟨hz.2, SmoothManifolds.BoundaryInverse.restrictInvariant_val j _ hsame (e x.val) (e z) hz.2⟩
  have hc := SmoothManifolds.BoundaryRegularLevels.compatibleChart_of_model_change
    S e he c j hj hji hcsub hcform
  have hmap : MapsTo p c.source d.source := fun _ hz => (hWsub hz.1.2).2
  refine ⟨hsur, c, ?_, ⟨⟨hxe, hxW⟩, hxj⟩, hcsub, hmap, ?_⟩
  · intro f hf z hzf hzc
    exact ⟨(hc f hf z hzc hzf).2, (hc f hf z hzc hzf).1⟩
  intro z hz
  have hlast : (c z).val (Fin.last (n + k)) = (e z).val (Fin.last (n + k)) := by
    rw [(hcform z hz).2, hjlast _ (hcform z hz).1]
  have hfirst (i : Fin n) : (c z).val (Fin.castSucc (Fin.castAdd k i)) =
      ((d (p z)).val - (d (p x.val)).val) i := by
    have hzG : G (e z).val = (d (p z)).val := (hWsub hz.1.2).1
    have hxG : G (e x.val).val = (d (p x.val)).val := heq.eq_of_nhds
    rw [(hcform z hz).2, hjfirst _ (hcform z hz).1, hzG, hxG]
  refine ⟨hlast, hfirst, ?_⟩
  change p z = p x.val ↔ _
  constructor
  · intro h i
    rw [hfirst, h, sub_self]
    rfl
  · intro h
    apply d.injOn (hmap hz) hxd
    apply Subtype.ext
    funext i
    exact sub_eq_zero.mp ((hfirst i).symm.trans (h i))

/-- Project the ambient Euclidean immersion normal form onto the original
source coordinates. The ambient extension allows this even at a face. -/
private theorem smooth_into_immersed_subset
    {k m l : ℕ} {a b c : ModelKind} {M : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace P] {s : Set M}
    (R : SmoothManifold k a s) (S : SmoothManifold m b M)
    (hi : IsSmoothMap R S Subtype.val) (himm : IsImmersion R S Subtype.val)
    (Q : SmoothManifold l c P) (g : P → s)
    (hg : IsSmoothMap Q S (fun z => (g z).val)) :
    IsSmoothMap Q R g := by
  intro t
  have hgt : ContinuousAt g t := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hg t).1
  obtain ⟨e, he, hte⟩ := Q.smoothStructure.property.1.1 t
  obtain ⟨d, hd, htd⟩ := R.smoothStructure.property.1.1 (g t)
  obtain ⟨j, hj, htj⟩ := S.smoothStructure.property.1.1 (g t).val
  obtain ⟨U, hU, hxU, F, hF, heq⟩ := (hi (g t)).2 d hd j hj htd htj
  have hDF : HasFDerivAt F (fderiv ℝ F (d (g t)).val) (d (g t)).val :=
    ((hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
  have hder : chartDerivative d j Subtype.val (g t) = fderiv ℝ F (d (g t)).val :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq d _ (g t) htd _ ⟨F, hDF, heq⟩
  have hi1 := SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ Subtype.val le_top hi
  have hF_inj : Function.Injective (fderiv ℝ F (d (g t)).val) := by
    rw [← hder]
    exact (SmoothManifolds.MapClasses.chart_invariants R S Subtype.val hi1
      (g t) d j hd hj htd htj).2.1.mp (himm (g t))
  obtain ⟨_, H, hH, _, O, hO, hxO, hform⟩ :=
    SmoothManifolds.BoundaryImmersion.euclidean_immersion ⊤ le_top F U hU hF
      (d (g t)).val hxU _ hDF hF_inj
  have hret : LocalCoordinateExtension ⊤ (fun z : s => (j z.val).val)
      (fun z => (d z).val) (g t) := by
    refine ⟨H.source, H.open_source, ?_, fun y => (H y).1, hH.fst, ?_⟩
    · change (j (g t).val).val ∈ H.source
      have heq₀ : F (d (g t)).val = (j (g t).val).val := heq.eq_of_nhds
      rw [← heq₀]
      exact (hform _ hxO).1
    · have hdcont : ContinuousAt (fun z : s => (d z).val) (g t) :=
        continuous_subtype_val.continuousAt.comp (d.continuousAt htd)
      filter_upwards [heq, hdcont.preimage_mem_nhds (hO.mem_nhds hxO)] with z hz hzO
      exact congrArg Prod.fst (hz ▸ (hform _ hzO).2)
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    Q.smoothStructure.property.1 R.smoothStructure.property.1 g t).mpr
  exact ⟨hgt, e, he, d, hd, hte, htd, SmoothManifolds.LocalCoordinateExtension.comp
    (SmoothManifolds.LocalCoordinateExtension.precomp (h := g) hret hgt rfl)
    ((hg t).2 e he j hj hte htj)⟩

open private tangent_map_smooth smooth_factor_through_inclusion from MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle

set_option maxHeartbeats 900000 in
/-- The inclusion differential factors smoothly through the restricted
vertical bundle. Exactness makes this factor a smooth isomorphism. -/
private theorem identify_fiber_tangent
    {m n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (p : M → N)
    (hp : IsSmoothMap S T p) (V : VerticalTangentBundle S T p hp) (y : N)
    (R : SmoothManifold (m - n) a (fiber p y)) (hi : IsSmoothMap R S Subtype.val)
    (hL : ∀ x : fiber p y, Function.Injective (differentialValue R S Subtype.val hi x) ∧
      LinearMap.range (differentialValue R S Subtype.val hi x) = verticalSpace S T p hp x.val) :
    Nonempty (FiberTangentIdentification S T p hp V y R) := by
  letI := V.space.topology
  letI := V.source.realization.space.topology
  obtain ⟨RT⟩ := Geo06.TangentBundleStructure.exists_bundle R
  obtain ⟨A⟩ := Geo06.TangentBundleRealization.exists_tangentRealization R RT
  letI := A.space.topology
  let E := V.source.realization.space.bundle
  obtain ⟨K⟩ := Geo06.SmoothBundleOperations.exists_pullback V.space.bundle R Subtype.val hi
  obtain ⟨F⟩ := Geo06.SmoothBundleOperations.exists_pullback E R Subtype.val hi
  letI := K.space.topology
  letI := F.space.topology
  let L := differentialValue R S Subtype.val hi
  let e (x : fiber p y) : TangentSpace R x ≃ₗ[ℝ] verticalSpace S T p hp x.val :=
    (LinearEquiv.ofInjective (L x) (hL x).1).trans (LinearEquiv.ofEq _ _ (hL x).2)
  have he (x : fiber p y) (v : TangentSpace R x) : (e x v).val = L x v := by
    simp [e, LinearEquiv.coe_ofEq_apply]
  have hJ := SmoothManifolds.BundleOperations.pullback_smooth_lift E F
    A.space.bundle.totalManifold TotalSpace.proj (fun q => L q.proj q.snd)
    A.space.bundle.projection_smooth (tangent_map_smooth A V.source.realization Subtype.val hi)
  let J : SmoothBundleMorphism A.space.bundle F.space.bundle := ⟨L, hJ⟩
  have hI : IsSmoothMap K.space.bundle.totalManifold F.space.bundle.totalManifold
      (fun q => ⟨q.proj, V.inclusion.linearMap q.proj.val q.snd⟩) := by
    apply SmoothManifolds.BundleOperations.pullback_smooth_lift E F _ TotalSpace.proj
      (fun q => V.inclusion.linearMap q.proj.val q.snd) K.space.bundle.projection_smooth
    intro q
    exact manifoldContDiffAt_comp V.space.bundle.totalManifold.smoothStructure.property.1.1
      (K.canonical_smooth q) (V.inclusion.smooth ⟨q.proj.val, q.snd⟩)
  let I : SmoothBundleMorphism K.space.bundle F.space.bundle :=
    ⟨fun x => V.inclusion.linearMap x.val, hI⟩
  -- Solve for the inverse by factoring the vertical inclusion through the
  -- injective differential of the fiber inclusion.
  let eInv (x : fiber p y) := (e x).symm
  have hInv : IsSmoothMap K.space.bundle.totalManifold A.space.bundle.totalManifold
      (fun q => ⟨q.proj, eInv q.proj q.snd⟩) := by
    apply smooth_factor_through_inclusion K.space.bundle A.space.bundle F.space.bundle J I
      (fun x => (hL x).1) (fun x => (eInv x).toLinearMap)
    intro x v
    change L x (eInv x v) = V.inclusion.linearMap x.val v
    rw [V.inclusion_eq, ← he]
    exact congrArg Subtype.val ((e x).apply_symm_apply v)
  have hForward := SmoothManifolds.MetricSplittings.inverse_smooth
    K.space.bundle A.space.bundle eInv hInv
  exact ⟨⟨RT, A, K, hi, e, he, hForward, hInv⟩⟩

theorem boundary_fibers : boundary_fibersType.{u,w} := by
  intro m n a b M N _ _ S T p hT hp hsub D hD hsubD V y
  have hy : IsRegularValue S T p y := fun x _ => hsub x
  have hyD : IsRegularValue D T (fun x => p x.val) y := fun x _ => hsubD x
  have hclosed := SmoothManifolds.BoundaryRegularLevels.fiber_closed S T p hp y
  obtain ⟨R, hR, hface, hdim⟩ :=
    SmoothManifolds.BoundaryRegularLevels.regular_fiber_structure S T p D hD hT hp y hy hyD
  have htangent := SmoothManifolds.BoundaryRegularLevels.regular_fiber_tangent S T p hp y hy R hR
  refine ⟨hclosed, fun h => h {y} isCompact_singleton, hdim, R, hR, hface, ?_, ?_, ?_⟩
  · intro h
    have zero_boundary {d : ℕ} (Q : SmoothManifold d a (fiber p y)) (hd : d = 0) :
        intrinsicBoundary Q = ∅ := by
      subst d
      exact SmoothManifolds.intrinsicBoundary_zero Q
    exact zero_boundary R (by omega)
  · intro l c P _ Q g
    refine ⟨fun hg z => ?_, smooth_into_immersed_subset R S hR.1 hR.2.2.1 Q g⟩
    exact manifoldContDiffAt_comp R.smoothStructure.property.1.1 (hg z) (hR.1 (g z))
  · refine identify_fiber_tangent S T p hp V y R hR.1 fun x => ?_
    exact htangent x (differentialValue S T p hp x.val)
      (differentialValue R S Subtype.val hR.1 x)
      (Geo06.TangentDifferential.differential_spec S T p hp x.val)
      (Geo06.TangentDifferential.differential_spec R S Subtype.val hR.1 x)

end Geo06.BoundarySubmersionFibers
