import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FramedCollapse

open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.FramedSlabTransportSpec
open BordismSpec FramedCollapseSpec

def transport : Prop :=
  ∀ (n d k : ℕ) (A B : F n) (hD : A.d = d) (hR : A.r = k)
    (kD : B.d = d) (kR : B.r = k) (a₀ a : Tube A) (b₀ b : Tube B)
    (H : C(I × S d, S k)),
    (∀ t, H (t,∞) = ∞) →
    (∀ p, H (0,p) = OnePoint.map (resize hR)
      (project a₀.e (OnePoint.map (resize hD.symm) p))) →
    (∀ p, H (1,p) = OnePoint.map (resize kR)
      (project b₀.e (OnePoint.map (resize kD.symm) p))) →
    (∃ f g : C(S A.d, S A.r), (∀ p, f p = project a.e p) ∧
      (∀ p, g p = project a₀.e p) ∧ f.HomotopicRel g {∞}) →
    (∃ f g : C(S B.d, S B.r), (∀ p, f p = project b₀.e p) ∧
      (∀ p, g p = project b.e p) ∧ f.HomotopicRel g {∞}) →
    ∀ (hd : A.d = B.d) (hr : A.r = B.r),
      ∃ K : C(I × S A.d, S A.r), (∀ t, K (t,∞) = ∞) ∧
        (∀ x, K (0,x) = project a.e x) ∧
        ∀ x, K (1,x) = OnePoint.map (resize hr.symm)
          (project b.e (OnePoint.map (resize hd) x))

end IndexGeometry.TOP05.FramedSlabTransportSpec
