import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ImmersedGroup
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.HolonomyGroups
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitPlaques
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Accessible
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section

namespace Geo0702.Holonomy.ImmersedGroup


open Set Bundle
open SmoothManifolds (differential transportAtlas_isContDiffAtlas maximalExtension_isMaximal
  maximalExtension_isContDiffAtlas subset_maximalExtension transportAtlas_maps
  manifoldContDiff_maximalExtension_iff)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
  SmoothManifolds.MapClassData SmoothManifolds.BoundaryData
open P202.ConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.Horizontal
  Specs.Geo0702.Holonomy.OrbitData Specs.Geo0702.Holonomy.ImmersedGroup
open Specs.Geo0702.Holonomy.LoopSets (fiberOrthogonalGroupValue fullHolonomyValue)
open Specs.Geo0702.Holonomy.HolonomyGroups (fullHolonomyGroupValue)
open scoped Matrix

universe u v

variable {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}

local notation "P" => {p : FrameTotal g // True}

variable (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)

private theorem one_mem_matrixHolonomy (u₀ : P) : (1 : ULift.{u} (O r)) ∈ matrixHolonomy hC u₀ := by
  refine ⟨1, ?_, ?_⟩
  · rw [← fullHolonomyGroup_carrier C g hC u₀.val.1]
    exact (fullHolonomyGroupValue C g hC u₀.val.1).one_mem
  · intro z
    change u₀.val.2.val z = u₀.val.2.val ((1 : Mat r) *ᵥ z)
    rw [Matrix.one_mulVec]

private theorem mul_mem_matrixHolonomy (u₀ : P) {a b : ULift.{u} (O r)}
    (ha : a ∈ matrixHolonomy hC u₀) (hb : b ∈ matrixHolonomy hC u₀) :
    a * b ∈ matrixHolonomy hC u₀ := by
  obtain ⟨A, hA, hAz⟩ := ha
  obtain ⟨D, hD, hDz⟩ := hb
  refine ⟨A * D, ?_, ?_⟩
  · rw [← fullHolonomyGroup_carrier C g hC u₀.val.1] at hA hD ⊢
    exact (fullHolonomyGroupValue C g hC u₀.val.1).mul_mem hA hD
  · intro z
    change (A : E u₀.val.1 ≃ₗ[ℝ] E u₀.val.1)
      ((D : E u₀.val.1 ≃ₗ[ℝ] E u₀.val.1) (u₀.val.2.val z)) =
        u₀.val.2.val (((a.down : Mat r) * (b.down : Mat r)) *ᵥ z)
    rw [hDz, hAz, Matrix.mulVec_mulVec]

private theorem inv_mem_matrixHolonomy (u₀ : P) {a : ULift.{u} (O r)}
    (ha : a ∈ matrixHolonomy hC u₀) : a⁻¹ ∈ matrixHolonomy hC u₀ := by
  obtain ⟨A, hA, hAz⟩ := ha
  refine ⟨A⁻¹, ?_, ?_⟩
  · rw [← fullHolonomyGroup_carrier C g hC u₀.val.1] at hA ⊢
    exact (fullHolonomyGroupValue C g hC u₀.val.1).inv_mem hA
  · intro z
    change (A : E u₀.val.1 ≃ₗ[ℝ] E u₀.val.1).symm (u₀.val.2.val z) =
      u₀.val.2.val (((a⁻¹).down : Mat r) *ᵥ z)
    apply (A : E u₀.val.1 ≃ₗ[ℝ] E u₀.val.1).injective
    rw [LinearEquiv.apply_symm_apply, hAz, Matrix.mulVec_mulVec]
    have hprod : (a.down : Mat r) * ((a⁻¹).down : Mat r) = 1 :=
      congrArg (fun k : ULift.{u} (O r) => (k.down : Mat r)) (mul_inv_cancel a)
    rw [hprod, Matrix.one_mulVec]

private def matrixHolonomySubgroup (u₀ : P) : Subgroup (ULift.{u} (O r)) where
  carrier := matrixHolonomy hC u₀
  one_mem' := one_mem_matrixHolonomy hC u₀
  mul_mem' := mul_mem_matrixHolonomy hC u₀
  inv_mem' := inv_mem_matrixHolonomy hC u₀

variable [TopologicalSpace (ULift.{u} (O r))] {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}
  {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r)) g (fun _ => True) L H}
  {ω : FrameConnection F C}

private theorem frameAction_injective (u₀ : P) :
    letI := F.topology
    Function.Injective (F.bundle.action.act u₀) := by
  letI := F.topology
  obtain ⟨c, _, hu⟩ := F.bundle.covers (F.bundle.proj u₀)
  let p : F.bundle.proj ⁻¹' c.baseSet := ⟨u₀, hu⟩
  intro a b hab
  have ha : F.bundle.proj (F.bundle.action.act u₀ a) ∈ c.baseSet := by
    rwa [F.bundle.proj_act]
  have hb : F.bundle.proj (F.bundle.action.act u₀ b) ∈ c.baseSet := by
    rwa [F.bundle.proj_act]
  have he : (⟨F.bundle.action.act u₀ a, ha⟩ : F.bundle.proj ⁻¹' c.baseSet) =
      ⟨F.bundle.action.act u₀ b, hb⟩ := Subtype.ext hab
  apply mul_left_cancel (a := (c.trivialization p).2)
  rw [← c.equivariant p a ha, ← c.equivariant p b hb, he]

private def frameFiberMap (X : CoordinateLiftFamily F ω) (u₀ : P)
    (h : HolonomyFiber X u₀ hC) :
    matrixHolonomySubgroup hC u₀ → VerticalFiber X u₀ := by
  letI := F.topology
  intro a
  let q := F.bundle.action.act u₀ a.val
  have hq : q ∈ orbit X.field u₀ ∧ F.bundle.proj q = u₀.val.1 := by
    change {q : P | q ∈ orbit X.field u₀ ∧ F.bundle.proj q = u₀.val.1} =
      {q : P | ∃ k : ULift.{u} (O r), F.bundle.action.act u₀ k = q ∧ k ∈ matrixHolonomy hC u₀} at h
    apply Set.ext_iff.mp h q |>.mpr
    exact ⟨a.val, rfl, a.property⟩
  exact ⟨⟨q, hq.1⟩, hq.2⟩

private def frameFiberEquiv (X : CoordinateLiftFamily F ω) (u₀ : P)
    (h : HolonomyFiber X u₀ hC) :
    matrixHolonomySubgroup hC u₀ ≃ VerticalFiber X u₀ := by
  letI := F.topology
  refine Equiv.ofBijective (frameFiberMap hC X u₀ h) ⟨?_, ?_⟩
  · intro a b hab
    exact Subtype.ext (frameAction_injective (F := F) u₀
      (congrArg (fun q : VerticalFiber X u₀ => q.val.val) hab))
  · intro q
    change {q : P | q ∈ orbit X.field u₀ ∧ F.bundle.proj q = u₀.val.1} =
      {q : P | ∃ k : ULift.{u} (O r), F.bundle.action.act u₀ k = q ∧ k ∈ matrixHolonomy hC u₀} at h
    obtain ⟨k, hk, hm⟩ := (Set.ext_iff.mp h q.val.val).mp ⟨q.val.property, q.property⟩
    exact ⟨⟨k, hm⟩, Subtype.ext (Subtype.ext hk)⟩

private theorem exists_verticalFiberManifold (X : CoordinateLiftFamily F ω) (u₀ : P)
    (D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ P F.topology _ _ X.field u₀) (hp : Projection X u₀ D) :
    letI := F.topology
    letI : TopologicalSpace (OrbitPoints X u₀) := D.topology
    ∃ R : SmoothManifold (orbitDimension X u₀ - n) .euclidean (VerticalFiber X u₀),
      IsSmoothEmbedding R D.manifold Subtype.val := by
  letI := F.topology
  letI : TopologicalSpace (OrbitPoints X u₀) := D.topology
  obtain ⟨hs, _, hsurj⟩ := hp
  let proj : OrbitPoints X u₀ → M := fun q => F.bundle.proj q.val
  have hreg : IsRegularValue D.manifold S proj u₀.val.1 := by
    intro q _
    exact (SmoothManifolds.MapClasses.smooth_tangent_invariants D.manifold S proj hs q _
      (SmoothManifolds.differential_spec D.manifold S proj hs q)).2.2.mpr (hsurj q)
  obtain ⟨R, he, _⟩ := SmoothManifolds.RegularLevels.regular_fiber_structure
    D.manifold S proj (SmoothManifolds.intrinsicBoundary_euclidean D.manifold) (SmoothManifolds.intrinsicBoundary_euclidean S)
    hs u₀.val.1 hreg
  exact ⟨R, he⟩


private theorem exists_transferredManifold {k : ℕ} {A B' : Type u} [TopologicalSpace B']
    (R : SmoothManifold k .euclidean B') (e : A ≃ B') :
    letI : TopologicalSpace A := TopologicalSpace.induced e inferInstance
    ∃ R' : SmoothManifold k .euclidean A,
      IsSmoothMap R' R e ∧ IsSmoothMap R R' e.symm := by
  letI : TopologicalSpace A := TopologicalSpace.induced e inferInstance
  letI := R.topologicalManifold.hausdorff
  letI := R.topologicalManifold.secondCountable
  let h : A ≃ₜ B' := e.toHomeomorphOfIsInducing ⟨rfl⟩
  let atlas := transportAtlas h.symm R.smoothStructure.val
  have hAtlas : IsContDiffAtlas (⊤ : ℕ∞) atlas :=
    transportAtlas_isContDiffAtlas _ _ h.symm R.smoothStructure.property.1
  let R' : SmoothManifold k .euclidean A :=
    ⟨⟨h.isEmbedding.t2Space, h.secondCountableTopology, atlas, hAtlas.1⟩,
      ⟨maximalExtension (⊤ : ℕ∞) atlas, maximalExtension_isMaximal hAtlas⟩⟩
  have hR : maximalExtension (⊤ : ℕ∞) R.smoothStructure.val = R.smoothStructure.val :=
    R.smoothStructure.property.2 _ (maximalExtension_isContDiffAtlas R.smoothStructure.property.1)
      (subset_maximalExtension R.smoothStructure.property.1)
  obtain ⟨hi, hf⟩ := transportAtlas_maps (⊤ : ℕ∞) R.smoothStructure.val
    h.symm R.smoothStructure.property.1
  refine ⟨R', ?_, ?_⟩
  · change ManifoldContDiff (⊤ : ℕ∞) (maximalExtension (⊤ : ℕ∞) atlas) R.smoothStructure.val h
    rw [← hR]
    exact (manifoldContDiff_maximalExtension_iff _ _ _ hAtlas R.smoothStructure.property.1 h).mpr hf
  · change ManifoldContDiff (⊤ : ℕ∞) R.smoothStructure.val (maximalExtension (⊤ : ℕ∞) atlas) h.symm
    rw [← hR]
    exact (manifoldContDiff_maximalExtension_iff _ _ _ R.smoothStructure.property.1 hAtlas h.symm).mpr hi


open Specs.Geo0702.Core.Principal (openManifold)
open SmoothManifolds (differential_spec differential_comp differential_product differential_diffeomorph differential_exists)
open SmoothManifolds.LieBrackets (left_translation_smooth)
open private smooth_comp smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private smooth_orbit from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

private theorem ambientFrameImmersion (X : CoordinateLiftFamily F ω) (u₀ : P)
    (D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ P F.topology _ _ X.field u₀)
    (p : HolonomyFiber X u₀ hC) :
    letI := F.topology
    letI : TopologicalSpace (OrbitPoints X u₀) := D.topology
    let e := frameFiberEquiv hC X u₀ p
    letI : TopologicalSpace (matrixHolonomySubgroup hC u₀) :=
      TopologicalSpace.induced e inferInstance
    ∀ (T : SmoothManifold (orbitDimension X u₀ - n) .euclidean (matrixHolonomySubgroup hC u₀))
      (R : SmoothManifold (orbitDimension X u₀ - n) .euclidean (VerticalFiber X u₀)),
      IsSmoothMap T R e → IsSmoothMap R T e.symm →
      IsSmoothEmbedding R D.manifold Subtype.val →
      IsSmoothMap T L Subtype.val ∧ IsImmersion T L Subtype.val := by
  letI := F.topology
  letI : TopologicalSpace (OrbitPoints X u₀) := D.topology
  let e := frameFiberEquiv hC X u₀ p
  letI : TopologicalSpace (matrixHolonomySubgroup hC u₀) := TopologicalSpace.induced e inferInstance
  dsimp only
  intro T R he heInv hR
  let j (a : matrixHolonomySubgroup hC u₀) : P := (e a).val.val
  have hj : IsSmoothMap T F.bundle.totalManifold j :=
    smooth_comp (smooth_comp he hR.1) D.inclusion_smooth
  obtain ⟨c, hc, hu⟩ := F.bundle.covers (F.bundle.proj u₀)
  let W := F.bundle.proj ⁻¹' c.baseSet
  let hW : IsOpen W := c.isOpen_baseSet.preimage F.bundle.continuous_proj
  let hmem (a : matrixHolonomySubgroup hC u₀) : j a ∈ W := by
    change F.bundle.proj (F.bundle.action.act u₀ a.val) ∈ c.baseSet
    rwa [F.bundle.proj_act]
  let p₀ : W := ⟨u₀, hu⟩
  obtain ⟨Z, hZ, _⟩ := F.bundle.smooth_charts c hc
  have hsnd : IsSmoothMap Z.manifold L Prod.snd :=
    (differential_product (openManifold S c.baseSet c.isOpen_baseSet) L Z.coordinates
      Z.manifold Z.atlas_eq).2.1
  have hi : IsSmoothMap T L (Subtype.val : matrixHolonomySubgroup hC u₀ → ULift.{u} (O r)) := by
    have hloc := smooth_comp (smooth_comp (smooth_to_open (T := T) hW j hj hmem) hZ) hsnd
    have h := smooth_comp hloc (left_translation_smooth H (c.trivialization p₀).2⁻¹)
    convert h using 1
    funext a
    change a.val = (c.trivialization p₀).2⁻¹ *
      (c.trivialization ⟨F.bundle.action.act u₀ a.val, hmem a⟩).2
    rw [c.equivariant p₀ a.val (hmem a), inv_mul_cancel_left]
  refine ⟨hi, ?_⟩
  intro a
  let i : matrixHolonomySubgroup hC u₀ → ULift.{u} (O r) := Subtype.val
  let iR : VerticalFiber X u₀ → OrbitPoints X u₀ := Subtype.val
  let iQ : OrbitPoints X u₀ → P := Subtype.val
  let act := F.bundle.action.act u₀
  have hact : IsSmoothMap L F.bundle.totalManifold act := smooth_orbit F.bundle u₀
  have hcomp : IsSmoothMap T D.manifold (iR ∘ e) := smooth_comp (f := e) (g := iR) he hR.1
  have hRe : Function.Injective (differential R D.manifold iR hR.1 (e a)) :=
    (SmoothManifolds.MapClasses.smooth_tangent_invariants R D.manifold iR hR.1 (e a) _
      (differential_spec R D.manifold iR hR.1 (e a))).2.1.mp (hR.2.2.1 (e a))
  let d : Diffeomorph T.smoothStructure.val R.smoothStructure.val := ⟨e, he, heInv⟩
  obtain ⟨de, hde⟩ := differential_diffeomorph T R d a
  have hdeEq := (differential_exists T R e he a).unique hde (differential_spec T R e he a)
  have heInj : Function.Injective (differential T R e he a) :=
    hdeEq ▸ de.injective
  have hch₁ := differential_comp T R D.manifold e iR he hR.1 a _ _
    (differential_spec T R e he a) (differential_spec R D.manifold iR hR.1 (e a))
  have hch₂ := differential_comp T D.manifold F.bundle.totalManifold (iR ∘ e) iQ
    hcomp D.inclusion_smooth a _ _ hch₁ (differential_spec D.manifold F.bundle.totalManifold
      iQ D.inclusion_smooth (iR (e a)))
  have hch₃ := differential_comp T L F.bundle.totalManifold i act hi hact a _ _
    (differential_spec T L i hi a) (differential_spec L F.bundle.totalManifold act hact (i a))
  have hEq := (differential_exists T F.bundle.totalManifold j hj a).unique hch₂ hch₃
  apply (SmoothManifolds.MapClasses.smooth_tangent_invariants T L i hi a _
    (differential_spec T L i hi a)).2.1.mpr
  intro x y hxy
  have hxy' := congrArg (fun f => f x) hEq
  have hxy'' := congrArg (fun f => f y) hEq
  simp only [LinearMap.comp_apply] at hxy' hxy''
  exact heInj (hRe ((D.inclusion_tangent (iR (e a))).1
    (hxy'.trans ((congrArg (differential L F.bundle.totalManifold act hact (i a)) hxy).trans hxy''.symm))))


/-- Continuity in the fibre topology promotes the group operations to
smoothness by local recovery of source coordinates through the immersion. -/
private def immersedLieGroupOfContinuousOperations
    {G : Type u} [Group G] [TopologicalSpace G] {d k : ℕ}
    {L : SmoothManifold d .euclidean G} (H : LieGroupStructure L) (K : Subgroup G)
    (t : TopologicalSpace K)
    (T : @SmoothManifold k .euclidean K t)
    (hi : @IsSmoothMap k d .euclidean .euclidean K G t _ T L Subtype.val)
    (himm : @IsImmersion k d .euclidean .euclidean K G t _ T L Subtype.val)
    (hmul : letI := t; Continuous (fun z : K × K => z.1 * z.2))
    (hinv : letI := t; Continuous (fun a : K => a⁻¹)) :
    @LieGroupStructure k K t _ T := by
  letI := t
  let coords : SmoothManifolds.ProductData.ProductCoordinates k .euclidean k .euclidean .euclidean :=
    (SmoothManifolds.exists_productCoordinates (Or.inr (Or.inl rfl))).some
  let Z := Specs.Geo0702.Core.Principal.principalProduct T T coords
  have hi₁ : IsSmoothMap Z.manifold T Prod.fst :=
    (differential_product T T Z.coordinates Z.manifold Z.atlas_eq).1
  have hi₂ : IsSmoothMap Z.manifold T Prod.snd :=
    (differential_product T T Z.coordinates Z.manifold Z.atlas_eq).2.1
  have hpair : IsSmoothMap Z.manifold H.productManifold
      (fun z : K × K => (z.1.val, z.2.val)) :=
    (SmoothManifolds.differential_pair L L Z.manifold H.productCoordinates
      H.productManifold H.productAtlas _ _ (smooth_comp hi₁ hi) (smooth_comp hi₂ hi)).1
  refine ⟨coords, Z.manifold, Z.atlas_eq, ?_, ?_⟩
  · exact SmoothManifolds.SubmanifoldRestrictions.lift_through_immersion Z.manifold L T
      Subtype.val (fun z : K × K => z.1 * z.2) hi himm hmul
      (smooth_comp (f := fun z : K × K => (z.1.val, z.2.val))
        (g := fun z : G × G => z.1 * z.2) hpair H.multiplication_smooth)
  · exact SmoothManifolds.SubmanifoldRestrictions.lift_through_immersion T L T
      Subtype.val (fun a : K => a⁻¹) hi himm hinv (smooth_comp (f := Subtype.val) (g := fun a : G => a⁻¹) hi H.inversion_smooth)


private theorem fiberGroup_of_continuousOperations (X : CoordinateLiftFamily F ω) (u₀ : P)
    (D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ P F.topology _ _ X.field u₀)
    (hp : Projection X u₀ D) (hf : HolonomyFiber X u₀ hC)
    (hops : letI := F.topology
      letI : TopologicalSpace (OrbitPoints X u₀) := D.topology
      letI : TopologicalSpace (matrixHolonomySubgroup hC u₀) :=
        TopologicalSpace.induced (frameFiberEquiv hC X u₀ hf) inferInstance
      Continuous (fun z : matrixHolonomySubgroup hC u₀ × matrixHolonomySubgroup hC u₀ =>
          z.1 * z.2) ∧ Continuous (fun a : matrixHolonomySubgroup hC u₀ => a⁻¹)) :
    Nonempty (FiberGroup hC X u₀ D) := by
  letI := F.topology
  letI : TopologicalSpace (OrbitPoints X u₀) := D.topology
  let K := matrixHolonomySubgroup hC u₀
  let e := frameFiberEquiv hC X u₀ hf
  let t : TopologicalSpace K := TopologicalSpace.induced e inferInstance
  obtain ⟨R, hR⟩ := exists_verticalFiberManifold X u₀ D hp
  obtain ⟨T, he, heInv⟩ := exists_transferredManifold R e
  have hi := ambientFrameImmersion hC X u₀ D hf T R he heInv hR
  exact ⟨{
    subgroup := K
    carrier_eq := rfl
    topology := t
    manifold := T
    lieGroup := immersedLieGroupOfContinuousOperations H K t T hi.1 hi.2 hops.1 hops.2
    immersion := hi
    fiberEquiv := e
    frame_eq := fun _ => rfl
    fiberManifold := R
    fiber_embedding := hR
    fiber_diffeomorphism := ⟨he, heInv⟩ }⟩


open Filter Topology
open scoped Topology
open Specs.Geo0702.Holonomy.OrbitAtlas (Atlas)

section ContinuousWords

variable {N : Type u} [TopologicalSpace N] {m : ℕ} {S₀ : SmoothManifold m .euclidean N}
  {J : Type v} {Y : J → LocalField S₀} {p₀ : N}

private theorem continuousAt_wordEndpoint
    {A : Type*} [TopologicalSpace A] (D : Atlas Y p₀) (indices : List J)
    (times : A → Fin indices.length → ℝ) (x y : A → orbit Y p₀) (a : A)
    (ht : ContinuousAt times a) (hx : @ContinuousAt A _ inferInstance D.topology x a)
    (he : ∀ᶠ z in 𝓝 a, admissible Y (timedWord indices (times z)) (x z).val ∧
      endpoint Y (timedWord indices (times z)) (x z).val = (y z).val) :
    @ContinuousAt A _ inferInstance D.topology y a := by
  classical
  letI := D.topology
  let U := {w : (Fin indices.length → ℝ) × orbit Y p₀ |
    admissible Y (timedWord indices w.1) w.2.val}
  let q (z : A) := (times z, x z)
  have hq : ContinuousAt q a := ht.prodMk hx
  let q₀ : U := ⟨q a, (Eventually.self_of_nhds he).1⟩
  let q' (z : A) : U := if h : q z ∈ U then ⟨q z, h⟩ else q₀
  have hqq : (fun z => (q' z).val) =ᶠ[𝓝 a] q := by
    filter_upwards [he] with z hz
    exact congrArg Subtype.val (dite_eq_left (show q z ∈ U from hz.1))
  have hq' : ContinuousAt q' a :=
    IsInducing.subtypeVal.continuousAt_iff.mpr (hq.congr_of_eventuallyEq hqq)
  obtain ⟨f, hf, hfc, _⟩ := D.word_smooth indices
  apply (hfc.continuousAt.comp hq').congr_of_eventuallyEq
  filter_upwards [he, hqq] with z hz hz'
  apply Subtype.ext
  change (y z).val = (f (q' z)).val
  rw [hf, hz']
  exact hz.2.symm

private theorem timedWordOfFunctions {A : Type*} (w : List (J × (A → ℝ))) (a : A) :
    timedWord (w.map Prod.fst)
      (fun i => (w.get (Fin.cast (List.length_map Prod.fst) i)).2 a) =
        w.map (fun z => (z.1, z.2 a)) := by
  apply List.ext_getElem
  · simp [timedWord]
  · intro i hi hi'
    simp [timedWord, List.getElem_ofFn, List.get_eq_getElem]

private theorem continuousAt_functionWord
    {A : Type*} [TopologicalSpace A] (D : Atlas Y p₀)
    (w : List (J × (A → ℝ))) (x y : A → orbit Y p₀) (a : A)
    (ht : ∀ j ∈ w, ContinuousAt j.2 a) (hx : @ContinuousAt A _ inferInstance D.topology x a)
    (he : ∀ᶠ z in 𝓝 a, admissible Y (w.map (fun j => (j.1, j.2 z))) (x z).val ∧
      endpoint Y (w.map (fun j => (j.1, j.2 z))) (x z).val = (y z).val) :
    @ContinuousAt A _ inferInstance D.topology y a := by
  let times (z : A) (i : Fin (w.map Prod.fst).length) :=
    (w.get (Fin.cast (List.length_map Prod.fst) i)).2 z
  have ht' : ContinuousAt times a :=
    continuousAt_pi.mpr (fun i => ht _ (List.get_mem _ _))
  exact continuousAt_wordEndpoint D (w.map Prod.fst) times x y a ht' hx
    (by simpa only [times, timedWordOfFunctions] using he)


/-- Represent the points near an orbit point by words based at the original
orbit base, with times that vary continuously in the intrinsic topology. -/
private theorem local_words_from_base (D : Atlas Y p₀) (q : orbit Y p₀) :
    letI := D.topology
    ∃ w : List (J × (orbit Y p₀ → ℝ)),
      (∀ j ∈ w, ContinuousAt j.2 q) ∧
      ∀ᶠ z in 𝓝 q, admissible Y (w.map (fun j => (j.1, j.2 z))) p₀ ∧
        endpoint Y (w.map (fun j => (j.1, j.2 z))) p₀ = z.val := by
  letI := D.topology
  obtain ⟨fixed, hfixed, hq⟩ := q.property
  obtain ⟨B, hB⟩ := D.centered_chart q
  obtain ⟨c, _, htarget, hchart⟩ := D.plaque_chart q B
  have hzero : (⟨0, Set.mem_univ _⟩ :
      ModelSpace (Module.finrank ℝ (distribution Y p₀)) .euclidean) ∈ c.target := by
    rw [htarget]
    exact B.zero_mem
  have hqsource : q ∈ c.source := by
    have hEq : c.symm _ = q := Subtype.ext ((hchart _ hzero).trans hB)
    rw [← hEq]
    exact c.map_target hzero
  let w := fixed.map (fun j => (j.1, fun _ : orbit Y p₀ => j.2)) ++
    List.ofFn (fun j => (B.indexWord.get j, fun z => B.times (c z).val j))
  have hct : ContinuousAt (fun z => (c z).val) q :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hqsource)
  have hqdom : (c q).val ∈ B.domain := by
    have h := c.map_source hqsource
    rwa [htarget] at h
  have htimes₀ : ContinuousAt B.times ((c q).val) :=
    (B.smooth_times.contDiffAt (B.isOpen_domain.mem_nhds hqdom)).continuousAt
  have htimes : ContinuousAt (fun z => B.times (c z).val) q :=
    ContinuousAt.comp' (f := fun z : orbit Y p₀ => (c z).val) htimes₀ hct
  refine ⟨w, ?_, ?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with hfixed | hvar
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hfixed
      exact continuousAt_const
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hvar
      exact (continuousAt_pi.mp htimes) i
  · filter_upwards [c.open_source.mem_nhds hqsource] with z hz
    have hz' := c.map_source hz
    have hdom : (c z).val ∈ B.domain := by rwa [htarget] at hz'
    have hword_eval :
        w.map (fun j => (j.1, j.2 z)) = fixed ++ timedWord B.indexWord (B.times (c z).val) := by
      simp [w, List.map_map, List.map_ofFn, timedWord, Function.comp_def]
    rw [hword_eval]
    have hstep := B.isAdmissible (c z).val hdom
    have hstep' : admissible Y (timedWord B.indexWord (B.times (c z).val))
        (endpoint Y fixed p₀) := hq.symm ▸ hstep
    refine ⟨(Geo0702.Holonomy.OrbitData.admissible_append Y fixed _ p₀).mpr ⟨hfixed, hstep'⟩, ?_⟩
    refine (Geo0702.Holonomy.OrbitData.endpoint_append Y fixed _ p₀).trans ?_
    change endpoint Y (timedWord B.indexWord (B.times (c z).val)) (endpoint Y fixed p₀) = z.val
    rw [hq]
    exact (hchart (c z) (c.map_source hz)).symm.trans
      (congrArg Subtype.val (c.left_inv hz))

end ContinuousWords


private def WordsRightEquivariant (X : CoordinateLiftFamily F ω) : Prop :=
  letI := F.topology
  ∀ (w : Word (ℕ × Fin n)) (p : P) (a : ULift.{u} (O r)),
    admissible X.field w p →
      admissible X.field w (F.bundle.action.act p a) ∧
      endpoint X.field w (F.bundle.action.act p a) =
        F.bundle.action.act (endpoint X.field w p) a

private theorem continuousOperations_of_wordEquivariance (X : CoordinateLiftFamily F ω) (u₀ : P)
    (D : @Atlas _ P F.topology _ _ X.field u₀) (hf : HolonomyFiber X u₀ hC)
    (hwords : WordsRightEquivariant X) :
    letI := F.topology
    letI : TopologicalSpace (OrbitPoints X u₀) := D.topology
    letI : TopologicalSpace (matrixHolonomySubgroup hC u₀) :=
      TopologicalSpace.induced (frameFiberEquiv hC X u₀ hf) inferInstance
    Continuous (fun z : matrixHolonomySubgroup hC u₀ × matrixHolonomySubgroup hC u₀ =>
        z.1 * z.2) ∧ Continuous (fun a : matrixHolonomySubgroup hC u₀ => a⁻¹) := by
  letI := F.topology
  letI : TopologicalSpace (OrbitPoints X u₀) := D.topology
  let K := matrixHolonomySubgroup hC u₀
  let e := frameFiberEquiv hC X u₀ hf
  letI : TopologicalSpace K := TopologicalSpace.induced e inferInstance
  let q (a : K) : OrbitPoints X u₀ := (e a).val
  have hq : IsInducing q :=
    IsInducing.subtypeVal.comp (show IsInducing e from ⟨rfl⟩)
  have hqa (a : K) : (q a).val = F.bundle.action.act u₀ a.val := rfl
  refine ⟨continuous_iff_continuousAt.mpr ?_, continuous_iff_continuousAt.mpr ?_⟩
  · intro a
    apply hq.continuousAt_iff.mpr
    obtain ⟨w, hwc, hw⟩ := local_words_from_base D (q a.1)
    let w' := w.map (fun j => (j.1, fun z : K × K => j.2 (q z.1)))
    have hqc : ContinuousAt (fun z : K × K => q z.1) a :=
      hq.continuous.continuousAt.comp continuousAt_fst
    apply continuousAt_functionWord D w' (fun z : K × K => q z.2) (fun z => q (z.1 * z.2)) a
    · intro j hj
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hj
      exact ContinuousAt.comp' (f := fun z : K × K => q z.1) (hwc j' hj') hqc
    · exact hq.continuous.continuousAt.comp continuousAt_snd
    · filter_upwards [hqc.eventually hw] with z hz
      change admissible X.field (w'.map _) (q z.2).val ∧
        endpoint X.field (w'.map _) (q z.2).val = (q (z.1 * z.2)).val
      simp only [w', List.map_map, Function.comp_def]
      rw [hqa z.2]
      obtain ⟨ha, heq⟩ := hwords _ u₀ z.2.val hz.1
      refine ⟨ha, ?_⟩
      rw [heq, hz.2, hqa, F.bundle.action.act_mul]
      exact (hqa (z.1 * z.2)).symm
  · intro a
    apply hq.continuousAt_iff.mpr
    obtain ⟨w, hwc, hw⟩ := local_words_from_base D (q a)
    let w' := w.reverse.map (fun j => (j.1, fun z : K => -(j.2 (q z))))
    let q₀ : OrbitPoints X u₀ := ⟨u₀, ⟨[], trivial, rfl⟩⟩
    apply continuousAt_functionWord D w' (fun _ : K => q₀) (fun z => q z⁻¹) a
    · intro j hj
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hj
      exact ((hwc j' (List.mem_reverse.mp hj')).comp hq.continuous.continuousAt).neg
    · exact continuousAt_const
    · filter_upwards [hq.continuous.continuousAt.eventually hw] with z hz
      have hEval : w'.map (fun j => (j.1, j.2 z)) =
          inverseWord (w.map (fun j => (j.1, j.2 (q z)))) := by
        simp [w', inverseWord, List.map_reverse, List.map_map, Function.comp_def]
      obtain ⟨hback, hend⟩ := Geo0702.Holonomy.OrbitData.reverse_endpoint X.field _ hz.1
      let ev := w.map (fun j => (j.1, j.2 (q z)))
      change admissible X.field (inverseWord ev) (endpoint X.field ev u₀) at hback
      change endpoint X.field (inverseWord ev) (endpoint X.field ev u₀) = u₀ at hend
      have hEv : endpoint X.field ev u₀ = (q z).val := hz.2
      rw [hEv] at hback hend
      obtain ⟨ha, heq⟩ := hwords _ (q z).val (z⁻¹).val hback
      change admissible X.field (w'.map _) u₀ ∧ endpoint X.field (w'.map _) u₀ = (q z⁻¹).val
      rw [hEval]
      have hStart : F.bundle.action.act (q z).val (z⁻¹).val = u₀ := by
        rw [hqa, F.bundle.action.act_mul]
        change F.bundle.action.act u₀ (z.val * z.val⁻¹) = u₀
        rw [mul_inv_cancel, F.bundle.action.act_one]
      rw [hStart] at ha
      rw [hStart, hend] at heq
      exact ⟨ha, heq.trans (hqa z⁻¹).symm⟩


open SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.IntegralCurveData SmoothManifolds.TangentBundleData
  SmoothManifolds.VectorFieldData
open private local_jacobian from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitPlaques
open private smooth_rightAction from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

private theorem integralCurve_map {k : ℕ} {A : Type u} [TopologicalSpace A]
    {R : SmoothManifold k .euclidean A} {B' : TangentBundleStructure R} (Y : SmoothField B')
    (f : A → A) (hf : IsSmoothMap R R f)
    (hfield : ∀ p, differential R R f hf p (Y.val p) = Y.val (f p))
    {I : Set ℝ} (hI : IsOpen I) {γ : ℝ → A} (hγ : IsIntegralCurveOn Y I γ) :
    IsIntegralCurveOn Y I (f ∘ γ) := by
  refine ⟨(continuous_iff_continuousAt.mpr (fun p => (hf p).1)).comp_continuousOn hγ.1, ?_⟩
  intro t ht d hd hdt
  obtain ⟨c, hc, hct⟩ := R.smoothStructure.property.1.1 (γ t)
  obtain ⟨U, hU, htU, G, hG, hEq⟩ := (hf (γ t)).2 c hc d hd hct hdt
  have hγc : ContinuousAt γ t := (hγ.1 t ht).continuousAt (hI.mem_nhds ht)
  obtain ⟨hs, hv⟩ := hγ.2 t ht c hc hct
  have hGat := hG.contDiffAt (hU.mem_nhds htU)
  let E := B'.fiberCoordinates.equiv c hc (γ t) hct
  let F := B'.fiberCoordinates.equiv d hd (f (γ t)) hdt
  have hJ := local_jacobian (hf (γ t)) (differential_spec R R f hf (γ t))
    c d hc hct E (B'.fiberCoordinates.isCoordinates c hc (γ t) hct)
    F (B'.fiberCoordinates.isCoordinates d hd (f (γ t)) hdt)
    hU htU hG hEq (Y.val (γ t))
  have hpush := hEq.comp_tendsto hγc
  refine ⟨(hGat.comp t hs).congr_of_eventuallyEq hpush.symm, ?_⟩
  have hder := ((hGat.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv)
    |>.congr_of_eventuallyEq hpush.symm
  rwa [← hJ, hfield] at hder

private theorem maximalFlow_map {m : ℕ} {A : Type u} [TopologicalSpace A]
    {R : SmoothManifold m .euclidean A} (Y : LocalField R)
    (f : Y.domain → Y.domain) (hf : IsSmoothMap (Specs.Geo0702.Holonomy.OrbitData.openManifold R Y.domain)
      (Specs.Geo0702.Holonomy.OrbitData.openManifold R Y.domain) f)
    (hfield : ∀ p,
      differential _ _ f hf p (Y.field.val p) = Y.field.val (f p))
    (p : Y.domain) {t : ℝ} (ht : t ∈ ((maximalFlow Y).interval p).carrier) :
    t ∈ ((maximalFlow Y).interval (f p)).carrier ∧
      (maximalFlow Y).curve (f p) t = f ((maximalFlow Y).curve p t) := by
  have h₁ := maximalFlow_isMaximal Y p
  have h₂ := maximalFlow_isMaximal Y (f p)
  have hcurve := integralCurve_map Y.field f hf hfield ((maximalFlow Y).interval p).isOpen h₁.2.2.1
  obtain ⟨hsub, heq⟩ := h₂.2.2.2 ((maximalFlow Y).interval p)
    (f ∘ (maximalFlow Y).curve p) h₁.1 (congrArg f h₁.2.1) hcurve
  exact ⟨hsub ht, heq ht⟩


open private restrictedChart_mem from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitData
open SmoothManifolds (coordinate_tangent_model)
open Specs.Geo0702.Core.Principal (principalRightDifferential)

private theorem openInclusion_injective {m : ℕ} {A : Type u} [TopologicalSpace A]
    (R : SmoothManifold m .euclidean A) (U : TopologicalSpace.Opens A) (p : U) :
    Function.Injective (differential (OrbitData.openManifold R U) R Subtype.val
      (openManifold_inclusion R U) p) := by
  let R' := OrbitData.openManifold R U
  obtain ⟨c, hc, hp⟩ := R.smoothStructure.property.1.1 p.val
  let d := c.subtypeRestr (s := U) ⟨p⟩
  have hd := restrictedChart_mem U p hc
  have hpd : p ∈ d.source := by
    simpa only [d, OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hp
  obtain ⟨x, _, E, hx, hE, _, _⟩ := coordinate_tangent_model R' p d hd hpd
  obtain ⟨y, _, _, hy, _, _, _⟩ := coordinate_tangent_model R p.val c hc hp
  let L := differential R' R Subtype.val (openManifold_inclusion R U) p
  have hL := differential_spec R' R Subtype.val (openManifold_inclusion R U) p
  intro v w hvw
  apply E.injective
  ext j
  have h₁ (w : TangentSpace R' p) :
      (L w).val (y j) = w.val (x j) :=
    hL w (y j) (x j) (fun a => (c a).val j) (hy j).symm (hx j).symm
  rw [hE, hE, ← h₁, ← h₁, hvw]

private theorem liftCoordinates_cast {k : ℕ} {A : Type u} [TopologicalSpace A]
    {R : SmoothManifold k .euclidean A} {p q : A} (h : p = q)
    {c : ModelChart k .euclidean A} {E : TangentSpace R p ≃ₗ[ℝ] Euclidean k}
    (hE : IsChartCoordinates R p c E) :
    IsChartCoordinates R q c (h ▸ E) := by
  subst q
  exact hE

private theorem liftCoordinates_symm_cast {k : ℕ} {A : Type u} [TopologicalSpace A]
    {R : SmoothManifold k .euclidean A} {p q : A} (h : p = q)
    (E : TangentSpace R p ≃ₗ[ℝ] Euclidean k) (z : Euclidean k) :
    (h ▸ E : TangentSpace R q ≃ₗ[ℝ] Euclidean k).symm z =
      (h ▸ E.symm z : TangentSpace R q) := by
  subst q
  rfl

private theorem liftDomain_right_mem (X : CoordinateLiftFamily F ω) (i : ℕ × Fin n)
    (a : ULift.{u} (O r)) :
    letI := F.topology
    ∀ p : (X.field i).domain, F.bundle.action.act p.val a ∈ (X.field i).domain := by
  letI := F.topology
  intro p
  have hp := p.property
  have hdom := X.domain i.1 i.2
  change p.val ∈ ((X.field i).domain : Set P) at hp
  change F.bundle.action.act p.val a ∈ ((X.field i).domain : Set P)
  rw [hdom] at hp ⊢
  change F.bundle.proj (F.bundle.action.act p.val a) ∈ (X.charts i.1).source
  rwa [F.bundle.proj_act]

set_option maxHeartbeats 800000 in
private theorem flow_right_equivariant (X : CoordinateLiftFamily F ω) (i : ℕ × Fin n)
    (a : ULift.{u} (O r)) :
    letI := F.topology
    ∀ {t : ℝ} {p : P}, (t, p) ∈ flowDomain (X.field i) →
      (t, F.bundle.action.act p a) ∈ flowDomain (X.field i) ∧
      flowValue (X.field i) t (F.bundle.action.act p a) =
        F.bundle.action.act (flowValue (X.field i) t p) a := by
  letI := F.topology
  let Y := X.field i
  let R := OrbitData.openManifold F.bundle.totalManifold Y.domain
  let f (p : Y.domain) : Y.domain := ⟨F.bundle.action.act p.val a, liftDomain_right_mem X i a p⟩
  let act := fun p : P => F.bundle.action.act p a
  have hact : IsSmoothMap F.bundle.totalManifold F.bundle.totalManifold act :=
    smooth_rightAction F.bundle a
  have hinc : IsSmoothMap R F.bundle.totalManifold Subtype.val :=
    openManifold_inclusion F.bundle.totalManifold Y.domain
  have hclose : IsSmoothMap R R f :=
    smooth_to_open (S := F.bundle.totalManifold) (T := R) Y.domain.isOpen
      (fun p : Y.domain => act p.val) (smooth_comp hinc hact) (liftDomain_right_mem X i a)
  have hfield (p : Y.domain) : differential R R f hclose p (Y.field.val p) = Y.field.val (f p) := by
    let incl : Y.domain → P := Subtype.val
    let v := Y.field.val p
    let v' := Y.field.val (f p)
    let d₁ := differential R F.bundle.totalManifold incl hinc p
    let d₂ := differential R F.bundle.totalManifold incl hinc (f p)
    let dact := differential F.bundle.totalManifold F.bundle.totalManifold act hact p.val
    have hleft := differential_comp R R F.bundle.totalManifold f incl hclose hinc p _ _
      (differential_spec R R f hclose p) (differential_spec R F.bundle.totalManifold incl hinc (f p))
    have hright := differential_comp R F.bundle.totalManifold F.bundle.totalManifold incl act
      hinc hact p _ _ (differential_spec R F.bundle.totalManifold incl hinc p)
      (differential_spec F.bundle.totalManifold F.bundle.totalManifold act hact p.val)
    have hcomp := (differential_exists R F.bundle.totalManifold (act ∘ incl)
      (smooth_comp (f := incl) (g := act) hinc hact) p).unique hleft hright
    have hcompv := LinearMap.congr_fun hcomp v
    change d₂ (differential R R f hclose p v) = dact (d₁ v) at hcompv
    have hp := p.property
    have hdom := X.domain i.1 i.2
    change p.val ∈ ((X.field i).domain : Set P) at hp
    rw [hdom] at hp
    have hchart : F.bundle.proj p.val ∈ (X.charts i.1).source := hp
    obtain ⟨_, _, E, h₁, h₂, _, _⟩ := coordinate_tangent_model S (F.bundle.proj p.val)
      (X.charts i.1) (X.charts_mem i.1) hchart
    have hE : IsChartCoordinates S (F.bundle.proj p.val) (X.charts i.1) E := ⟨_, h₁, h₂⟩
    have hbase : F.bundle.proj p.val = F.bundle.proj (f p).val :=
      (F.bundle.proj_act p.val a).symm
    have h₁ : d₁ v = (ω.horizontalLift p.val (E.symm (Pi.single i.2 1))).val :=
      X.lifts i.1 i.2 p E hE
    have h₂ : d₂ v' = (ω.horizontalLift (f p).val ((hbase ▸ E).symm (Pi.single i.2 1))).val :=
      X.lifts i.1 i.2 (f p) (hbase ▸ E) (liftCoordinates_cast hbase hE)
    apply openInclusion_injective F.bundle.totalManifold Y.domain (f p)
    change d₂ (differential R R f hclose p v) = d₂ v'
    have hhor := ω.horizontalLift_equivariant p.val a (E.symm (Pi.single i.2 1))
    have hcast := liftCoordinates_symm_cast hbase E (Pi.single i.2 1)
    exact hcompv.trans ((congrArg dact h₁).trans (hhor.trans
      ((congrArg (fun x => (ω.horizontalLift (f p).val x).val) hcast.symm).trans h₂.symm)))
  intro t p hp
  obtain ⟨⟨s, z⟩, hz, hsz⟩ := hp
  change (s, z.val) = (t, p) at hsz
  cases hsz
  obtain ⟨ht, he⟩ := maximalFlow_map Y f hclose hfield z hz
  refine ⟨⟨(t, f z), ht, rfl⟩, ?_⟩
  calc
    flowValue Y t (f z).val = ((maximalFlow Y).curve (f z) t).val :=
      OrbitData.flowValue_coe Y t (f z)
    _ = (f ((maximalFlow Y).curve z t)).val := congrArg Subtype.val he
    _ = F.bundle.action.act (flowValue Y t z.val) a :=
      congrArg (fun q => F.bundle.action.act q a) (OrbitData.flowValue_coe Y t z).symm


private theorem wordsRightEquivariant (X : CoordinateLiftFamily F ω) :
    WordsRightEquivariant X := by
  letI := F.topology
  intro w p a hp
  induction w generalizing p with
  | nil => exact ⟨trivial, rfl⟩
  | cons j w ih =>
    obtain ⟨i, t⟩ := j
    change (t, p) ∈ flowDomain (X.field i) ∧
      admissible X.field w (flowValue (X.field i) t p) at hp
    obtain ⟨hd, hq⟩ := flow_right_equivariant X i a hp.1
    obtain ⟨hdom, he⟩ := ih (flowValue (X.field i) t p) hp.2
    change ((t, F.bundle.action.act p a) ∈ flowDomain (X.field i) ∧
      admissible X.field w (flowValue (X.field i) t (F.bundle.action.act p a))) ∧
      endpoint X.field w (flowValue (X.field i) t (F.bundle.action.act p a)) =
        F.bundle.action.act (endpoint X.field w (flowValue (X.field i) t p)) a
    rw [hq]
    exact ⟨⟨hd, hdom⟩, he⟩

theorem immersedGroupExists_conditional
    (accessible : AccessibleLeafExists.{u,v}) : ImmersedGroupExists.{u,v} := by
  intro n r M _ _ S ι E _ _ _ B g C hC
  obtain ⟨L, H, F, ω, X, hX⟩ := accessible g C hC
  refine ⟨L, H, F, ω, X, ?_⟩
  letI := F.topology
  intro u₀
  obtain ⟨D, hlift, hreach, hproj, hfiber⟩ := hX u₀
  exact ⟨D, hlift, hreach, hproj, hfiber,
    fiberGroup_of_continuousOperations hC X u₀ D hproj hfiber
      (continuousOperations_of_wordEquivariance hC X u₀ D hfiber (wordsRightEquivariant X))⟩

end Geo0702.Holonomy.ImmersedGroup

universe v8_closure_d33e9055b46b6d73_u0 v8_closure_d33e9055b46b6d73_u1
theorem _root_.«Geo0702».«Holonomy».«ImmersedGroup».«immersedGroupExists» : _root_.«Specs».«Geo0702».«Holonomy».«ImmersedGroup».«ImmersedGroupExists».{v8_closure_d33e9055b46b6d73_u0, v8_closure_d33e9055b46b6d73_u1} :=
  @_root_.«Geo0702».«Holonomy».«ImmersedGroup».«immersedGroupExists_conditional».{v8_closure_d33e9055b46b6d73_u0, v8_closure_d33e9055b46b6d73_u1} (@_root_.«Geo0702».«Holonomy».«Accessible».«accessibleLeafExists».{v8_closure_d33e9055b46b6d73_u0, v8_closure_d33e9055b46b6d73_u1})
