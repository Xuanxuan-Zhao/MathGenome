import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FramedCollapse

open Topology
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.FramedSlabSlicesSpec
open BordismSpec FramedCollapseSpec

def Endpoint {n : ℕ} (T : Trace .framed n Unit) (A : F n)
    (D : A.d = T.d) (R : A.r = T.r) (a : Tube A)
    (c : ℝ) (f : T.W × V T.r → I × V T.d) (t : I) : Prop :=
  ∃ g : A.M × V A.r → V A.d,
    (∀ x v, a.e (x,v) = g (x,(1 + c * ‖v‖)⁻¹ • v)) ∧
    (∀ w (v : V T.r), (f (w,(1 + c * ‖v‖)⁻¹ • v)).1 = t → T.height w = t.val) ∧
    (∀ w, T.height w = t.val → ∃ x, ∀ v : V T.r,
      f (w,v) = (t,resize D (g (x,resize R.symm v)))) ∧
    ∀ x, ∃ w, T.height w = t.val ∧ ∀ v : V T.r,
      f (w,v) = (t,resize D (g (x,resize R.symm v)))

def slices : Prop :=
  ∀ n (T : Trace .framed n Unit) (A B : F n)
    (hD : A.d = T.d) (hR : A.r = T.r) (kD : B.d = T.d) (kR : B.r = T.r)
    (a : Tube A) (b : Tube B) (c : ℝ) (f : T.W × V T.r → I × V T.d),
    IsOpenEmbedding (fun z : T.W × V T.r => f (z.1,(1 + c * ‖z.2‖)⁻¹ • z.2)) →
    Endpoint T A hD hR a c f 0 → Endpoint T B kD kR b c f 1 →
    ∃ H : C(I × S T.d,S T.r), (∀ t, H (t,∞) = ∞) ∧
      (∀ p, H (0,p) = OnePoint.map (resize hR) (project a.e (OnePoint.map (resize hD.symm) p))) ∧
      ∀ p, H (1,p) = OnePoint.map (resize kR) (project b.e (OnePoint.map (resize kD.symm) p))

end IndexGeometry.TOP05.FramedSlabSlicesSpec
