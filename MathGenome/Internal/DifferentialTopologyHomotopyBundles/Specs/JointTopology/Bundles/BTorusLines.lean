import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFlagTower
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveProducts

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JointTopology.Bundles.TorusLines
open Frames Specs.Geo0702.Core.Principal P202Specs.CupProduct
open LineSpaces ProjectiveProducts
abbrev T (K : Type) [RCLike K] (r : ℕ) := Fin r → isometryGroup K 1
abbrev E (K : Type) [RCLike K] (r : ℕ) := Grass.Stiefel K r ⊤
abbrev B (K : Type) [RCLike K] (r : ℕ) := Grass.Plane K r ⊤
abbrev Base (K : Type) [RCLike K] (r : ℕ) := Fin r → LineSpaces.Infinite K
abbrev Total (K : Type) [RCLike K] (r : ℕ) := Fin r → E K 1
variable {K : Type} [RCLike K] {r : ℕ}

def character (K : Type) [RCLike K] (i : Fin r) : T K r →* isometryGroup K 1 :=
  Pi.evalMonoidHom _ i

def Standard (P : PrincipalBundle (isometryGroup K r) (B K r) (E K r)) : Prop :=
  P.proj = Grass.spanMap ∧ P.action.act = Grass.right ∧ NumerablePrincipal P ∧
  Grass.Models.Universal.{0} P

def Factors (P : PrincipalBundle (isometryGroup K 1) (B K 1) (E K 1))
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (Q : PrincipalBundle (T K r) X Y) (f : C(X,Base K r)) : Prop :=
  ∀ i : Fin r, ∃ A : Change.Extension Q (character K i),
    Nonempty (PrincipalIso A.bundle (pullback P (fun x => f x i)
      ((continuous_apply i).comp f.continuous)))

def ProductModel (P : PrincipalBundle (isometryGroup K 1) (B K 1) (E K 1))
    (Q : PrincipalBundle (T K r) (Base K r) (Total K r)) : Prop :=
  Q.proj = (fun a i => P.proj (a i)) ∧
  Q.action.act = (fun a g i => P.action.act (a i) (g i)) ∧
  NumerablePrincipal Q ∧ BFibration.weak (Total K r) ∧
  Grass.Models.Universal.{0} Q ∧ Factors P Q (ContinuousMap.id _)

def productType : Prop := ∀ (K : Type) [RCLike K] (r : ℕ),
  ∃ (P : PrincipalBundle (isometryGroup K 1) (B K 1) (E K 1))
    (Q : PrincipalBundle (T K r) (Base K r) (Total K r)), Standard P ∧ ProductModel P Q

/-- The quotient projection has fibers exactly the diagonal orbits.
The i-th orthogonal difference is the span of column i in the associated bundle. -/
def Geometry (U : PrincipalBundle (isometryGroup K r) (B K r) (E K r))
    (V : VBundle K (B K r)) (m : V.Metric)
    (L : FrameEquivalence.Link (isometryGroup K r).subtype U V (some m))
    (D : PrincipalBundle (T K r) (Flag V) (E K r)) : Prop :=
  (∃ δ : ContinuousMonoidHom (T K r) (isometryGroup K r),
    Function.Injective δ ∧
    (∀ g v i, (δ g).val v i = (g i).val (fun _ => v i) 0) ∧
    ∀ p g, D.action.act p g = U.action.act p (δ g)) ∧
  Topology.IsQuotientMap D.proj ∧
  (∀ p q, D.proj p = D.proj q ↔ ∃ g, D.action.act p g = q) ∧
  ∀ p, (D.proj p).base = U.proj p ∧
    ∃ a : Std K r ≃ₗ[K] V.E (D.proj p).base,
      (∀ v, L.ev p v = ⟨(D.proj p).base,a v⟩) ∧
      ∀ i : Fin r, let j := Fin.cast L.rank.symm i
                   (D.proj p).flag.spaces j.succ ⊓
                     FlagTower.perp m _ ((D.proj p).flag.spaces j.castSucc) =
                     Submodule.span K {a (Pi.single i 1)}

def flagType : Prop := ∀ (K : Type) [RCLike K] (r : ℕ), 1 ≤ r →
  ∃ (P : PrincipalBundle (isometryGroup K 1) (B K 1) (E K 1))
    (Q : PrincipalBundle (T K r) (Base K r) (Total K r))
    (U : PrincipalBundle (isometryGroup K r) (B K r) (E K r))
    (V : VBundle K (B K r)) (m : V.Metric)
    (L : FrameEquivalence.Link (isometryGroup K r).subtype U V (some m))
    (D : PrincipalBundle (T K r) (Flag V) (E K r))
    (f : C(Flag V,Base K r)) (a : PrincipalMap D Q f),
    Standard P ∧ ProductModel P Q ∧ Standard U ∧ Geometry U V m L D ∧
    NumerablePrincipal D ∧ Factors P D f ∧
    (∀ p i, (a.toFun p i).eval (fun _ => 1) = Grass.columns p i) ∧
    Homotopy.HPi.Spec.weakEquivalence f ∧
    ∀ (R : Type) [CommRing R] (μ : NaturalCohomologyRing.{0,0} R),
      Function.Bijective (μ.pullback (TopCat.ofHom f))

/-- The product presentations use the actual classifying classes. For scalar
extension the complex generator restricts to minus the dual Euler class. -/
def realType : Prop := ∀ μ : NaturalCohomologyRing.{0,0} (ZMod 2),
  ∃ (w : H (ZMod 2) (infinite ℝ) 1) (c : LineClass.Classifier ℝ (ZMod 2) 1),
    res ℝ (ZMod 2) 1 w ≠ 0 ∧ LineClass.Classifies w c ∧ Products μ w

def complexType : Prop := (∀ μ : NaturalCohomologyRing.{0,0} ℤ,
  ∃ (w : H ℤ (infinite ℂ) 2) (c : LineClass.Classifier ℂ ℤ 2),
    (∃ g, fundamental g ∧ eval (res ℂ ℤ 2 w) g = -1) ∧
    LineClass.Classifies w c ∧ Products μ w) ∧ ProjectiveProducts.complexType
end JointTopology.Bundles.TorusLines
