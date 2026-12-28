import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTorusLines
noncomputable section
namespace JointTopology.Bundles.TorusLines
open Frames Specs.Geo0702.Core.Principal
def permutationsType : Prop := ∀ (K : Type) [RCLike K] (r : ℕ), 1 ≤ r →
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
    ∀ p : C(Flag V, B K r), (∀ y, p y = y.base) →
      ∀ σ : Equiv.Perm (Fin r), ∃ a' : C(Flag V, Flag V),
        p.comp a' = p ∧ ∀ y i, f (a' y) i = f y (σ i)
end JointTopology.Bundles.TorusLines
