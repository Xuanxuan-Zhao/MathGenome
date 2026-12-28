import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFlagTower
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.CupProduct

noncomputable section
namespace JointTopology.FlagSplitting
open Bundles Bundles.Frames Bundles.FlagTower P202Specs.CupProduct
universe u w
variable {K : Type} [RCLike K] {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

def Injects (R : Type u) [CommRing R] (p : C(Y,X)) : Prop :=
  ∀ n : ℕ, Function.Injective (hPullback R (TopCat.ofHom p) n)

/-- Internal orthogonal sum of line subbundles, in the order of the flag. -/
def Split {V : VBundle K X} (m : V.Metric) (p : C(Y,X)) : Prop :=
  ∃ L : ∀ y, Fin V.rank → Line K (V.E (p y)),
    (∀ i, Projection.Subbundle (V.pullback p) (fun y => (L y i).val)) ∧
    (∀ y i, (L y i).val ≤ perp m (p y) (initial (L y) i.val)) ∧
    ∀ y, initial (L y) V.rank = ⊤

def Single (K : Type) [RCLike K] (R : Type u) [CommRing R] : Prop :=
  ∀ (B : Type w) [TopologicalSpace B] (V : VBundle K B) (m : V.Metric),
    ∃ p : C(Flag V,B), (∀ a, p a = a.base) ∧ Injects R p ∧ Split m p

def Pair (K J : Type) [RCLike K] [RCLike J] (R : Type u) [CommRing R] : Prop :=
  ∀ (B : Type w) [TopologicalSpace B] (V : VBundle K B) (W : VBundle J B)
    (m : V.Metric) (g : W.Metric),
    ∃ (Z : Type w) (t : TopologicalSpace Z) (p : C(Z,B)),
      Injects R p ∧ Split m p ∧ Split g p

def realType : Prop :=
  Single.{0,w} ℝ (ZMod 2) ∧ Pair.{0,w} ℝ ℝ (ZMod 2)

def complexType : Prop :=
  ∀ (R : Type u) [CommRing R], Single.{u,w} ℂ R ∧ Pair.{u,w} ℂ ℂ R

def mixedType : Prop := Pair.{0,w} ℝ ℂ (ZMod 2)
end JointTopology.FlagSplitting
