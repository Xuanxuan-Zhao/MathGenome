import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ZeroLocus
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CohomologyRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.TransverseThomProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactSupportDualityMap

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JointGeometry.ZeroLocus.RelativeCap.Specs

open CategoryTheory HomologicalComplex
open JointGeometry.ZeroLocus.Specs (graph zeros zeroPair sectionPairMap forgetSectionPullbackType)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair zeroSection eulerClass)
open Geo0702.Cohomology.Spec (Absolute Relative pullback relativePullback forgetRelative)
open JointGeometry.ThomIso.Specs (F₂)
open SmoothManifolds.ModelData (Euclidean)
open P202Specs.CohomologyPairs
open Bundle (TotalSpace)

universe u v w


def forgetSectionPullback_type : Prop := forgetSectionPullbackType.{u,v}
section Fiber

open Geo0702.Cohomology.Spec (relativeEval)
open Geo0702.ThomData.Spec (liftedSimplex fiberSimplex simplexClass)
open JointGeometry.ThomIso.Specs (Normalized)
open P202Specs.RelativeSingularChains (relativeHomologyFunctor)
/-- A normal relative simplex whose section image is pair-homotopic to the
fiber simplex inherits its normalized mod-two Thom evaluation. -/
def sectionPullback_evaluates_one_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (A : RealBundleAtlas r ι E) (s : ∀ p, E p) (hs : Continuous (graph (r := r) s))
    (t : Relative F₂ (bundlePair A) (r : ℤ)) (_ht : Normalized A t)
    (p : zeros s) (basis : Module.Basis (Fin r) ℝ (E p.val))
    (d : liftedSimplex.{u} r ⟶ zeroPair s)
    (_h : P202Specs.PrismHomotopy.PairHomotopy (d ≫ sectionPairMap A s hs)
      (fiberSimplex A p.val basis)),
    relativeEval F₂ (zeroPair s) (r : ℤ)
      (relativePullback F₂ (sectionPairMap A s hs) (r : ℤ) t)
      (((relativeHomologyFunctor F₂ F₂ (r : ℤ)).map d) (simplexClass F₂ r)) = 1
end Fiber

section Cap

open JointGeometry.CompactDuality.Specs (RepresentsCap)
open JointGeometry.Homology.Specs (H)
open P202Specs.RelativeSingularChains (Pair projection ordinary)
open P202Specs.SingularChains (ordinaryComplex ordinaryFunctor)
open P202Specs.CupProduct (cocycleValue)
open P202.CapProducts (pairProductsData relativeSystem)
open scoped TensorProduct

/-- Cap with a forgotten supported class is computed by the relative
cap operation on the image of the absolute fundamental class. -/
def representsCap_forgetRelative_type : Prop :=
  ∀ (P : Pair.{u}) (n p : ℕ)
    (μ : H F₂ P.space (n : ℤ))
    (D : ∀ q : ℤ, Absolute F₂ P.space q ≃ₗ[F₂] H F₂ P.space ((n : ℤ) - q))
    (_hD : RepresentsCap P.space n μ D) (t : Relative F₂ P (p : ℤ)),
    D (p : ℤ) (forgetRelative F₂ P (p : ℤ) t) =
      (relativeSystem F₂ P).homologyOp p (n : ℤ) t
        (homologyMap (projection (ordinaryFunctor F₂ F₂) P) (n : ℤ) μ)
/-- The Euler cap class can be computed using the relative section pullback
and the image of the absolute fundamental class in the zero-set pair. -/
def eulerCap_as_relative_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] (A : RealBundleAtlas r ι E) (s : ∀ p, E p)
    (hs : Continuous (graph (r := r) s)) (n : ℕ) (μ : H F₂ (TopCat.of M) (n : ℤ))
    (D : ∀ q : ℤ, Absolute F₂ (TopCat.of M) q ≃ₗ[F₂] H F₂ (TopCat.of M) ((n : ℤ) - q))
    (_hD : RepresentsCap (TopCat.of M) n μ D) (t : Relative F₂ (bundlePair A) (r : ℤ)),
    D (r : ℤ) (eulerClass F₂ A t) =
      (relativeSystem F₂ (zeroPair s)).homologyOp r (n : ℤ)
        (relativePullback F₂ (sectionPairMap A s hs) (r : ℤ) t)
        (homologyMap (projection (ordinaryFunctor F₂ F₂) (zeroPair s)) (n : ℤ) μ)
open P202Specs.LocalOrientation (supportedPair)
open P202.LocalOrientation (openSupportInclusion openSupportInclusion_isIso)
open P202Specs.RelativeSingularChains (relativeHomologyFunctor)
open P202.CompactSupport (ordinaryMap)

/-- Excision expresses the Euler cap class as a pushforward from any open
neighborhood of the zero set. The relative homology input is characterized
by its image under the excision isomorphism. -/
def eulerCap_in_neighborhood_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] (A : RealBundleAtlas r ι E) (s : ∀ p, E p)
    (hs : Continuous (graph (r := r) s)) (U : Set M) (hU : IsOpen U)
    (hZ : IsClosed (zeros s)) (hZU : zeros s ⊆ U)
    (n : ℕ) (μ : H F₂ (TopCat.of M) (n : ℤ))
    (D : ∀ q : ℤ, Absolute F₂ (TopCat.of M) q ≃ₗ[F₂] H F₂ (TopCat.of M) ((n : ℤ) - q))
    (_hD : RepresentsCap (TopCat.of M) n μ D) (t : Relative F₂ (bundlePair A) (r : ℤ)),
    let f := openSupportInclusion U (zeros s)
    ∃ z : P202Specs.RelativeSingularChains.relativeHomology F₂ F₂
        (supportedPair U (Subtype.val ⁻¹' zeros s)) (n : ℤ),
      ((relativeHomologyFunctor F₂ F₂ (n : ℤ)).map f) z =
        homologyMap (projection (ordinaryFunctor F₂ F₂) (zeroPair s)) (n : ℤ) μ ∧
      D (r : ℤ) (eulerClass F₂ A t) =
        (homologyMap (ordinaryMap F₂ f.map) ((n : ℤ) - r))
          ((relativeSystem F₂ _).homologyOp r (n : ℤ)
            (relativePullback F₂ (f ≫ sectionPairMap A s hs) (r : ℤ) t) z)
open P202Specs.LocalOrientation (IsGenerator pointMap restrictPoint SupportedGroup openLocalInclusion)
open P202Specs.CompactOrientation (absoluteToSupported)
open P202Specs.RelativeFundamentalClass (absoluteLocalValues)

/-- Excision transports the local fundamental values on the zero set to
the corresponding local values in its neighborhood. -/
def openZeroClass_isGenerator_type : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [T2Space M]
    (s : ∀ p, E p) (U : Set M) (hU : IsOpen U) (n : ℕ)
    (μ : H F₂ (TopCat.of M) (n : ℤ))
    (hμ : ∀ x : M, IsGenerator F₂ (absoluteLocalValues F₂ n μ x))
    (z : SupportedGroup F₂ U (Subtype.val ⁻¹' zeros s) n)
    (hz : ((relativeHomologyFunctor F₂ F₂ (n : ℤ)).map
      (openSupportInclusion U (zeros s))) z =
        homologyMap (projection (ordinaryFunctor F₂ F₂) (zeroPair s)) (n : ℤ) μ)
    (p : U) (hp : p.val ∈ zeros s),
    IsGenerator F₂ (restrictPoint F₂ (show p ∈ Subtype.val ⁻¹' zeros s from hp) n z)
end Cap

section RelativeCupCap

open P202Specs.RelativeCupProduct (TwoSubspaces NaturalRelativeCupProduct relativeCocycleValue
  sumCocycleValue sumCochains unionComparison)
open P202Specs.SingularChains (Chains ordinaryNonnegativeIso ordinaryFunctor ordinaryComplex)
open P202Specs.CapProducts (cap capAt castOrdinary)
open P202Specs.TransverseThomProduct (IsRelativeCycle IsSumRelativeCycle)
open P202.TransverseThomProduct (sumCocycleValue_eq_of_homologyπ_eq
  sumCocycleValue_unionComparison relativeChainProjection relativeCocycleValue_projection)
open P202Specs.RelativeSingularChains (Pair ordinary projection)
open scoped TensorProduct

/-- The chain-level pairing with a cap by the first supported cocycle is
the cup-product evaluation on a chain relative to the first subspace.
The chain also represents a cycle modulo the sum of the two subspace complexes. -/
def relative_cap_cup_value_type : Prop :=
  ∀ (P : TwoSubspaces.{u}) (μ : NaturalRelativeCupProduct.{0,u} F₂)
    (hP : P.IsOpen) (p q : ℕ)
    (a : (relativeCochains F₂ F₂ P.leftPair).cycles (p : ℤ))
    (b : (relativeCochains F₂ F₂ P.rightPair).cycles (q : ℤ))
    (v : (relativeCochains F₂ F₂ P.unionPair).cycles ((p + q : ℕ) : ℤ))
    (_hv : (relativeCochains F₂ F₂ P.unionPair).homologyπ ((p + q : ℕ) : ℤ) v =
      μ.product P hP p q
        ((relativeCochains F₂ F₂ P.leftPair).homologyπ (p : ℤ) a ⊗ₜ[F₂]
          (relativeCochains F₂ F₂ P.rightPair).homologyπ (q : ℤ) b))
    (c : Chains F₂ P.space (p + q)) (_hc : IsRelativeCycle F₂ P.space P.left (p + q) c),
    relativeCocycleValue F₂ P.rightPair q b
      (capAt F₂ P.space p (p + q) q rfl (relativeCocycleValue F₂ P.leftPair p a) c) =
      relativeCocycleValue F₂ P.unionPair (p + q) v c
end RelativeCupCap

open P202Specs.RelativeCupProduct (TwoSubspaces)
open P202Specs.RelativeSingularChains (ordinary projection)
open P202Specs.SingularChains (ordinaryComplex ordinaryFunctor)
open scoped TensorProduct
open JointGeometry.CohomologyRing.Specs (naturalRelativeProduct)
open Geo0702.Cohomology.Spec (relativeEval)
open P202.CapProducts (relativeSystem)

/-- Evaluation by a test class on the projected relative cap agrees with
evaluation by the ordered relative cup on the class projected to the union pair. -/
def relativeCapCupEvaluation_type : Prop :=
  ∀ (P : TwoSubspaces.{u}) (hP : P.IsOpen) (p q : ℕ)
    (a : Relative F₂ P.leftPair (p : ℤ)) (b : Relative F₂ P.rightPair (q : ℤ))
    (z : (ordinary F₂ F₂ P.leftPair).homology ((p + q : ℕ) : ℤ)),
    let j : P.leftPair ⟶ P.unionPair := ⟨𝟙 P.space, Set.subset_union_left⟩
    let v := (relativeSystem F₂ P.leftPair).homologyOp p ((p + q : ℕ) : ℤ) a z
    relativeEval F₂ P.rightPair (q : ℤ) b
      (homologyMap (projection (ordinaryFunctor F₂ F₂) P.rightPair) (q : ℤ)
        (cast (congrArg (fun i : ℤ => ↥((ordinaryComplex F₂ F₂ P.space).homology i))
          (by omega : ((p + q : ℕ) : ℤ) - (p : ℤ) = (q : ℤ))) v)) =
    relativeEval F₂ P.unionPair ((p + q : ℕ) : ℤ)
      (naturalRelativeProduct.product P hP p q (a ⊗ₜ[F₂] b))
      ((P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂
        ((p + q : ℕ) : ℤ)).map j z)

end JointGeometry.ZeroLocus.RelativeCap.Specs
