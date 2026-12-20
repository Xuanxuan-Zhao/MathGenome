import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.Cohomology
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.Equivalences
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularChains
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.ComplexProjectiveRing

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Geo0702.ThomData.Spec

open CategoryTheory HomologicalComplex
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.TangentData SmoothManifolds.OrientationData
open P202Specs.RelativeSingularChains
open Bundle (TotalSpace)
open P202Specs.SpheresDisks (simplexPair)
open P202Specs.ComplexProjectiveRing (positiveSimplexCoordinates)
open Geo0702.Cohomology.Spec
open scoped Topology

universe u v r
variable {n d : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]

/-- A rank-d real vector bundle on its given total-space topology, presented by
a covering family of continuous fibrewise-linear trivializations. This permits
the same definition over a smooth base and over a topological cover model. -/
structure RealBundleAtlas (d : ℕ) (ι : Type v) (E : M → Type u)
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean d) E)] where
  trivialization : ι → Bundle.Trivialization (Euclidean d)
    (TotalSpace.proj (F := Euclidean d) (E := E))
  covers : ∀ p : M, ∃ i, p ∈ (trivialization i).baseSet
  linear : ∀ i, (trivialization i).IsLinear ℝ
  zero_continuous : Continuous (fun p : M => (⟨p, 0⟩ : TotalSpace (Euclidean d) E))

abbrev RealBundleAtlas.baseSet (B : RealBundleAtlas d ι E) (i : ι) : Set M :=
  (B.trivialization i).baseSet

def RealBundleAtlas.fiberCoordinates (B : RealBundleAtlas d ι E)
    (i : ι) (p : M) (hp : p ∈ B.baseSet i) : E p ≃ₗ[ℝ] Euclidean d :=
  letI := B.linear i
  (B.trivialization i).linearEquivAt ℝ p hp

private theorem RealBundleAtlas.fiberCoordinates_symm_apply (B : RealBundleAtlas d ι E)
    (i : ι) (p : M) (hp : p ∈ B.baseSet i) (z : Euclidean d) :
    (B.fiberCoordinates i p hp).symm z = (B.trivialization i).symm p z := rfl

/-- Retain the given total-space topology, charts and zero section of a smooth bundle. -/
def ofSmoothBundle (B : SmoothVectorBundle S d ι E) : RealBundleAtlas d ι E where
  trivialization := B.trivialization
  covers := fun p => by simpa only [B.trivialization_baseSet] using B.covers p
  linear := B.linear
  zero_continuous := continuous_iff_continuousAt.mpr (fun p => (B.zero_smooth p).1)

/-- The total space of the given bundle, relative to the complement of the zero section. -/
def bundlePair (_B : RealBundleAtlas d ι E) : Pair.{u} :=
  pair (Bundle.TotalSpace (Euclidean d) E) (Set.range (fun p : M =>
    (⟨p, 0⟩ : Bundle.TotalSpace (Euclidean d) E)))ᶜ

/-- The actual zero section, considered as a continuous map. -/
def zeroSection (B : RealBundleAtlas d ι E) : TopCat.of M ⟶ (bundlePair B).space :=
  TopCat.ofHom ⟨fun p => ⟨p, 0⟩, B.zero_continuous⟩

/-- The ordered simplex with its boundary. The lift allows pair maps into the total bundle. -/
def liftedSimplex (d : ℕ) : Pair.{u} :=
  pair (ULift.{u} (simplexPair d).space) {x | x.down ∈ (simplexPair d).subspace}

private def simplexBoundaryLift (d : ℕ) :
    (simplexPair d).sub ≃ₜ (liftedSimplex.{u} d).sub where
  toFun x := ⟨ULift.up x.val, x.property⟩
  invFun x := ⟨x.val.down, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    change Continuous (fun x : {x : ULift.{u} (simplexPair d).space //
      x.down ∈ (simplexPair d).subspace} => (⟨x.val.down, x.property⟩ : (simplexPair d).sub))
    exact (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _

/-- The identity singular simplex, with coefficient +1 and vertex order 0,...,d. -/
def simplexClass (R : Type r) [CommRing R] (d : ℕ) : relativeHomology R R (liftedSimplex.{u} d) (d : ℤ) :=
  let e := P202.Homology.DiskBridge.relativeTransport R R
    (Q := liftedSimplex.{u} d) Homeomorph.ulift.symm (simplexBoundaryLift d) (fun _ => rfl)
  (homologyMap e.hom (d : ℤ)) (P202.SpheresDisks.affineClassLinear R (ULift.{u} R) d ⟨1⟩)

private lemma positiveCoordinates_continuous (d : ℕ) :
    Continuous (positiveSimplexCoordinates d) :=
  continuous_pi fun j =>
    (Convexity.StdSimplex.continuous_weights_apply ℝ j.succ).sub
      (Convexity.StdSimplex.continuous_weights_apply ℝ 0)

private lemma positiveCoordinates_ne_zero {d : ℕ} (x : (simplexPair d).sub) :
    positiveSimplexCoordinates d x.val ≠ 0 := by
  intro h
  have hall : ∀ j, x.val.weights j = x.val.weights 0 := by
    intro j
    refine Fin.cases rfl (fun k => ?_) j
    exact sub_eq_zero.mp (congrFun h k)
  obtain ⟨j, hj⟩ := x.property
  have hz : x.val.weights 0 = 0 := (hall j).symm.trans hj
  have hw : x.val.weights = 0 := by ext k; exact (hall k).trans hz
  have ht := x.val.total
  simp [hw] at ht

private lemma continuous_fiberBasis (B : RealBundleAtlas d ι E) (p : M)
    (b : Module.Basis (Fin d) ℝ (E p)) :
    Continuous (fun z : Euclidean d => (⟨p, b.equivFun.symm z⟩ :
      Bundle.TotalSpace (Euclidean d) E)) := by
  obtain ⟨i, hi⟩ := B.covers p
  let e := B.trivialization i
  have hp : p ∈ e.baseSet := hi
  let L := b.equivFun.symm.trans (B.fiberCoordinates i p hi)
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L.toLinearMap
  convert continuous_subtype_val.comp ((e.preimageSingletonHomeomorph hp).symm.continuous.comp hL)
    using 1
  funext z
  rw [Function.comp_apply, Function.comp_apply, Bundle.Trivialization.preimageSingletonHomeomorph_symm_apply]
  refine Eq.trans ?_ (e.mk_symm hp (L z))
  rw [← B.fiberCoordinates_symm_apply i p hi, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-- Send the barycentre to zero and the ordered affine simplex into the specified fibre.
Its boundary misses zero. The linear coordinates are in the ordered basis b. -/
def fiberSimplex (B : RealBundleAtlas d ι E) (p : M)
    (b : Module.Basis (Fin d) ℝ (E p)) : liftedSimplex.{u} d ⟶ bundlePair B where
  map := TopCat.ofHom ⟨fun x => ⟨p, b.equivFun.symm (positiveSimplexCoordinates d x.down)⟩,
    (continuous_fiberBasis B p b).comp ((positiveCoordinates_continuous d).comp
      continuous_uliftDown)⟩
  mapsTo := by
    intro x hx h
    obtain ⟨q, hq⟩ := h
    have hqp : q = p := congrArg Bundle.TotalSpace.proj hq
    subst q
    have he : (0 : E p) = b.equivFun.symm (positiveSimplexCoordinates d x.down) := by
      change (⟨p, 0⟩ : Bundle.TotalSpace (Euclidean d) E) =
        ⟨p, b.equivFun.symm (positiveSimplexCoordinates d x.down)⟩ at hq
      exact Bundle.TotalSpace.mk_injective p hq
    apply positiveCoordinates_ne_zero ⟨x.down, hx⟩
    exact b.equivFun.symm.injective (he.symm.trans (map_zero _).symm)

/-- The determinant-ray orientation of a real bundle, locally constant in each
original linear trivialization. -/
def BundleOrientation (B : RealBundleAtlas d ι E) :=
  {o : (p : M) → Module.Ray ℝ (⋀[ℝ]^d (E p)) //
    ∀ i : ι, IsLocallyConstant fun p : B.baseSet i =>
      let e := B.fiberCoordinates i p.val p.property
      let D : (⋀[ℝ]^d (E p.val)) ≃ₗ[ℝ] (⋀[ℝ]^d (Euclidean d)) :=
        LinearEquiv.ofBijective (exteriorPower.map d e.toLinearMap)
          ⟨exteriorPower.map_injective_field e.injective, exteriorPower.map_surjective e.surjective⟩
      Module.Ray.map D (o p.val)}

variable (R : Type r) [CommRing R]

/-- Evaluate the degree-d class on the ordered relative simplex in each
positive basis of each fibre. -/
def HasFiberValues (B : RealBundleAtlas d ι E)
    (positive : ∀ p : M, Module.Basis (Fin d) ℝ (E p) → Prop)
    (t : Relative R (bundlePair B) (d : ℤ)) : Prop :=
  ∀ p b, positive p b →
    relativeEval R (bundlePair B) (d : ℤ) t
      (((relativeHomologyFunctor R R (d : ℤ)).map (fiberSimplex B p b)) (simplexClass R d)) = 1

/-- The Thom class is normalized by the positive generator in every fibre. -/
def IsThomClass (B : RealBundleAtlas d ι E) (_hd : 0 < d)
    (o : BundleOrientation B) (t : Relative R (bundlePair B) (d : ℤ)) : Prop :=
  HasFiberValues R B (fun p b => IsPositive (o.val p) (exteriorPower.ιMulti ℝ d b)) t

/-- Forget relative support and pull back by the zero section. -/
def eulerClass (B : RealBundleAtlas d ι E)
    (t : Relative R (bundlePair B) (d : ℤ)) : Absolute R (TopCat.of M) (d : ℤ) :=
  pullback R (zeroSection B) (d : ℤ) (forgetRelative R (bundlePair B) (d : ℤ) t)

/-- The smooth orientation is a ray in the actual intrinsic tangent determinant line. -/
def IsTangentThomClass (S : SmoothManifold n a M) (_hn : 0 < n)
    (o : Orientation S)
    (t : Relative R (bundlePair (ofSmoothBundle (P202.ConnectionData.tangentBundle S))) (n : ℤ)) : Prop :=
  HasFiberValues R (ofSmoothBundle (P202.ConnectionData.tangentBundle S))
    (fun p b => IsPositive (o.val p) (exteriorPower.ιMulti ℝ n b)) t

/-- Relative fibre normalization on the underlying real plane of a complex line.
The second coordinate of i b₀ in the basis (b₀,b₁) is the determinant
of the complex-positive frame (b₀,i b₀) in that basis. -/
def IsComplexLineThomClass [TopologicalSpace (Bundle.TotalSpace (Euclidean (1 + 1)) E)]
    {B : SmoothVectorBundle S (1 + 1) ι E} (J : Geo0702.BundleData.ComplexStructure B)
    (t : Relative R (bundlePair (ofSmoothBundle B)) 2) : Prop :=
  HasFiberValues R (ofSmoothBundle B) (fun p b => 0 < b.equivFun (J.mulI p (b 0)) 1) t

set_option linter.checkUnivs false

abbrev RealBundleAtlasType := type_of% (@RealBundleAtlas)
abbrev RealBundleAtlasValue := @RealBundleAtlas

abbrev ofSmoothBundleType := type_of% (@ofSmoothBundle)

abbrev bundlePairType := type_of% (@bundlePair)

abbrev zeroSectionType := type_of% (@zeroSection)

abbrev liftedSimplexType := type_of% (@liftedSimplex)

abbrev simplexClassType := type_of% (@simplexClass)
def simplexClassValue := @simplexClass

abbrev fiberSimplexType := type_of% (@fiberSimplex)

abbrev BundleOrientationType := type_of% (@BundleOrientation)

abbrev HasFiberValuesType := type_of% (@HasFiberValues)

abbrev IsThomClassType := type_of% (@IsThomClass)

abbrev eulerClassType := type_of% (@eulerClass)

abbrev IsTangentThomClassType := type_of% (@IsTangentThomClass)

abbrev IsComplexLineThomClassType := type_of% (@IsComplexLineThomClass)

end Geo0702.ThomData.Spec
