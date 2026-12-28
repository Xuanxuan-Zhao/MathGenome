import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLineSpaces
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_11

noncomputable section
namespace JointTopology.Bundles.LineClass
open Grass LineSpaces Frames FrameEquivalence P202.Cellular P202Specs.CohomologyPairs
open Specs.Geo0702.Core.Principal
variable {K R : Type} [RCLike K] [CommRing R]

abbrev H (R : Type) [CommRing R] (q : ℤ) (X : Type) [TopologicalSpace X] :=
  (ordinaryCohomologyFunctor R R q).obj (Opposite.op (TopCat.of X))

abbrev pull {q : ℤ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (a : H R q Y) : H R q X :=
  ((ordinaryCohomologyFunctor R R q).map (TopCat.ofHom f).op).hom a

/-- The associated standard line of the span bundle. -/
def Taut (V : VBundle K (Infinite K)) : Prop :=
  ∃ P : PrincipalBundle (isometryGroup K 1) (Infinite K) (Stiefel K 1 ⊤),
    P.proj = spanMap ∧ P.action.act = Grass.right ∧
    ∃ m : V.Metric, Nonempty (Link (isometryGroup K 1).subtype P V (some m))

abbrev Classifier (K R : Type) [RCLike K] [CommRing R] (q : ℤ) :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X], (V : VBundle K X) → V.rank = 1 → H R q X

/-- Surjectivity and exact fibers on representatives, with pullback naturality. -/
def Classifies {q : ℤ} (a : H R q (Infinite K)) (c : Classifier K R q) : Prop :=
  (∃ V : VBundle K (Infinite K), Taut V ∧ V.rank = 1) ∧
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X],
    (∀ b : H R q X, ∃ (V : VBundle K X) (h : V.rank = 1), c V h = b) ∧
    ∀ (V : VBundle K X) (h : V.rank = 1),
      (∀ (W : VBundle K X) (k : W.rank = 1), c V h = c W k ↔ Nonempty (V.Iso W)) ∧
      (∀ {Y : Type} [TopologicalSpace Y] [CWStructure Y] (f : C(Y,X)),
        c (V.pullback f) h = pull f (c V h)) ∧
      ∀ (T : VBundle K (Infinite K)), Taut T → ∀ f : C(X,Infinite K),
        Nonempty (V.Iso (T.pullback f)) → c V h = pull f a

def realType : Prop :=
  ∃ (w : H (ZMod 2) 1 (Infinite ℝ)) (w₁ : Classifier ℝ (ZMod 2) 1),
    res ℝ (ZMod 2) 1 w ≠ 0 ∧ Classifies w w₁

def complexType : Prop :=
  ∃ (a : H ℤ 2 (Infinite ℂ)) (c₁ : Classifier ℂ ℤ 2),
    (∃ g, fundamental g ∧ eval (res ℂ ℤ 2 a) g = -1) ∧ Classifies a c₁

end JointTopology.Bundles.LineClass
