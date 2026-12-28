import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCount
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.BoundaryClass

noncomputable section
namespace JointTopology.Endpoint
open SmoothManifolds ModelData AtlasData ProductData TransverseHomotopyData
  TangentData DifferentialData OrientationData BoundaryOrientationData DetData CountData
open scoped SmoothManifolds.BoundaryConeData
open P202Specs.SingularChains P202Specs.RelativeSingularChains
  P202Specs.RelativeFundamentalClass P202Specs.LocalOrientation
open Filter
universe u
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {r n k : ℕ} {a b c : ModelKind} {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] {s : Set Y}

def Cylinder (A : JointTopology.Manifold r a X)
    (Q : JointTopology.Manifold (1+r) .halfSpace (unitInterval × X)) : Prop :=
  (∃ (E : JointTopology.Manifold r .euclidean X)
    (I : JointTopology.Manifold 1 .halfSpace unitInterval)
    (C : ProductCoordinates 1 .halfSpace r .euclidean .halfSpace),
    IsSmooth A E id ∧ IsSmooth E A id ∧
    I.smoothStructure.val = maximalExtension (⊤ : ℕ∞) intervalAtlas ∧
    Q.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C I.smoothStructure.val E.smoothStructure.val)) ∧
  JointTopology.boundary Q = {p | p.1 = 0 ∨ p.1 = 1}

def TimeFirst {A : JointTopology.Manifold r a X}
    {Q : JointTopology.Manifold (1+r) .halfSpace (unitInterval × X)}
    (o : SmoothOrientation A) (O : SmoothOrientation Q) : Prop :=
  ∀ p : unitInterval × X, ∃ (t : SmoothGerm Q p) (v : TangentSpace Q p)
    (j : TangentSpace A p.2 →ₗ[ℝ] TangentSpace Q p),
    Germ.ofFun (fun z : unitInterval × X => z.1.val) = t.val ∧ v.val t = 1 ∧
    IsDifferential A Q (fun x => (p.1,x)) p.2 j ∧
    ∀ ξ, IsPositive (o.val p.2) ξ → IsPositive (O.val p)
      (exteriorPower.wedge ℝ _ 1 r (exteriorPower.ιMulti ℝ 1 (fun _ => v))
        (exteriorPower.map r j ξ))

def vertex (W : Type u) [TopologicalSpace W] (w : W) : Simplex (TopCat.of W) 0 :=
  (simplexEquiv _ 0).symm (ContinuousMap.const _ w)

/-- Relative fundamental cycle with its actual boundary in the ambient chains. -/
def Bounds (K : Type) [CommRing K] {W : Type u} [TopologicalSpace W]
    (B : Set W) [Fintype B] (w : B → K) : Prop :=
  ∃ (A : P202Specs.LocalOrientation.Manifold 1 (Interior B))
    (o : P202Specs.LocalOrientation.Orientation K A)
    (z : P202Specs.SingularChains.Chains K (TopCat.of W) 1),
    P202Specs.SingularChains.boundary K K (TopCat.of W) 0 z =
      ∑ p : B, Finsupp.single (vertex W p.val) (w p) ∧
    let P := boundaryPair W B
    let x := (projection (ordinaryFunctor K K) P).f _ ((ordinaryNonnegativeIso K K P.space 1).inv z)
    ∃ h : (ordinary K K P).d (1 : ℤ) (1-1) x = 0,
      HasInteriorValues K B 1 o.val (P202Specs.SpheresDisks.classOf K _ _ x h)

def geometryType : Prop :=
  ∀ {r n k : ℕ} {b c : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (Q : JointTopology.Manifold (1+r) .halfSpace (unitInterval × X))
    (T : JointTopology.Manifold n b Y) {s : Set Y} (R : JointTopology.Manifold k c s)
    (F : unitInterval × X → Y),
    CompactSpace X → k + r = n → IsClosed s → IsBoundaryless T → IsBoundaryless R →
    IsSmoothEmbedding R T Subtype.val → IsSmooth Q T F → IsTransverse Q T R F →
    IsBoundaryTransverse Q T R F →
    IsCompact (F ⁻¹' s) ∧ ∃ P : JointTopology.Manifold 1 .halfSpace (F ⁻¹' s),
      IsSmoothEmbedding P Q Subtype.val ∧
      JointTopology.boundary P = Subtype.val ⁻¹' JointTopology.boundary Q

def endpointType : Prop :=
  ∀ {r n k : ℕ} {a b c : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (A : JointTopology.Manifold r a X)
    (Q : JointTopology.Manifold (1+r) .halfSpace (unitInterval × X))
    (T : JointTopology.Manifold n b Y) {s : Set Y} (R : JointTopology.Manifold k c s)
    (F : unitInterval × X → Y) (f g : X → Y)
    (h : HasFiniteTransversePreimageValue A T R f)
    (l : HasFiniteTransversePreimageValue A T R g),
    IsClosedManifold A → Cylinder A Q → IsClosed s → IsBoundaryless T → IsBoundaryless R →
    IsSmooth Q T F → IsTransverse Q T R F → IsBoundaryTransverse Q T R F →
    (∃ δ : ℝ, 0 < δ ∧ ∀ t : unitInterval, ∀ x,
      (t.val < δ → F (t,x) = f x) ∧ (1-δ < t.val → F (t,x) = g x)) →
    IsCompact (F ⁻¹' s) ∧ ∃ P : JointTopology.Manifold 1 .halfSpace (F ⁻¹' s),
      IsSmoothEmbedding P Q Subtype.val ∧
      JointTopology.boundary P = Subtype.val ⁻¹' JointTopology.boundary Q ∧
      ∃ _fin : Fintype (JointTopology.boundary P),
      let B := JointTopology.boundary P
      Bounds (ZMod 2) B (fun _ => 1) ∧
      (Fintype.card B : ZMod 2) = modTwoCountValue A T R g l + modTwoCountValue A T R f h ∧
      (Fintype.card B : ZMod 2) = 0 ∧
      ∀ (o : SmoothOrientation A)
        (D : ∀ y : s, TangentSpace R y →ₗ[ℝ] TangentSpace T y.val)
        (ν : Coorientation R T Subtype.val D),
      ∃ (O : SmoothOrientation Q) (z : SmoothOrientation P)
        (U : JointTopology.Manifold 0 .euclidean B) (d : SmoothOrientation U) (w : B → ℤ),
        TimeFirst o O ∧
        (∀ p : F ⁻¹' s, ∃ (L : TangentSpace Q p.val →ₗ[ℝ] TangentSpace T (F p.val))
          (J : TangentSpace P p →ₗ[ℝ] TangentSpace Q p.val),
          IsDifferential Q T F p.val L ∧ IsDifferential P Q Subtype.val p J ∧
          let y : s := ⟨F p.val,p.property⟩
          NormalFirst J ((LinearMap.range (D y)).mkQ.comp L) (ν.val y) (z.val p) (O.val p.val)) ∧
        IsBoundaryOrientation z d ∧
        (∀ p, (w p = 1 ∨ w p = -1) ∧ IsPositive (d.val p)
          ((exteriorPower.zeroEquiv ℝ (TangentSpace U p)).symm (w p : ℝ))) ∧
        Bounds ℤ B w ∧
        (∑ p, w p) = (-1 : ℤ)^r * (signedCountValue A T R o ν g l -
          signedCountValue A T R o ν f h) ∧ (∑ p, w p) = 0

end JointTopology.Endpoint
