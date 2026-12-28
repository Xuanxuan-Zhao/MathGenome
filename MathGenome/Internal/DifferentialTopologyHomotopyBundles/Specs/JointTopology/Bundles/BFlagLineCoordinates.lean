import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTorusLines
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_14

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JointTopology.Bundles.TorusLines
open Frames Specs.Geo0702.Core.Principal

def lineCoordinatesType : Prop := ∀ (K : Type) [RCLike K] (r : ℕ), 1 ≤ r →
  ∀ (P : PrincipalBundle (isometryGroup K 1) (B K 1) (E K 1))
    (Q : PrincipalBundle (T K r) (Base K r) (Total K r))
    (U : PrincipalBundle (isometryGroup K r) (B K r) (E K r))
    (V : VBundle K (B K r)) (m : V.Metric)
    (L : FrameEquivalence.Link (isometryGroup K r).subtype U V (some m))
    (D : PrincipalBundle (T K r) (Flag V) (E K r))
    (f : C(Flag V,Base K r)) (a : PrincipalMap D Q f),
    Standard P → ProductModel P Q → Standard U → Geometry U V m L D →
    NumerablePrincipal D → Factors P D f →
    (∀ p i, (a.toFun p i).eval (fun _ => 1) = Grass.columns p i) →
    ∀ (p : C(Flag V,B K r)), (∀ y, p y = y.base) →
    ∀ (W : VBundle K (LineSpaces.Infinite K)), LineClass.Taut W → W.rank = 1 →
    Nonempty (Characteristic.LineSplitting (V.pullback p) (fun i =>
      W.pullback (⟨fun y => f y (Fin.cast L.rank i),
        (continuous_apply _).comp f.continuous⟩ : C(Flag V, LineSpaces.Infinite K))))
end JointTopology.Bundles.TorusLines
