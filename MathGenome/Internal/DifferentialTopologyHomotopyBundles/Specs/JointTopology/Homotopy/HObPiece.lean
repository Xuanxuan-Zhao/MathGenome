import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObReturn

noncomputable section
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.HObPiece.Spec
open P202.Cellular P202Specs.Topology SubgroupCover HCG HCG.Spec HTransport.Spec C1_5.Spec
open HObCo.Spec HObChange.Spec
set_option backward.isDefEq.respectTransparency false
open HObReturn.Spec HDiffDisk.Spec

def pieceTransport : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (f : C(X,B)) (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
    ∀ r : ℕ, (∀ y, ConnectedThrough (HTransport.Spec.Fiber p y) (r+2)) →
    ∀ (L : System f p r) (A : Subcomplex X) (b : X) (a : HTransport.Spec.Fiber p (f b))
      (Q : Orientation (r+2)) (c : RelCell A (r+3)) (l : Sheet b c.val)
      (g : PathClass b (characteristic X _ c.val (HObCo.Spec.center _))),
      l.val (HObCo.Spec.center _) = mkClass ⊥ g →
    ∀ (G : C(↥(Sphere (r+3)) × I,HCover.Spec.Total b)),
      (∀ z, G (z,0) = l.val (boundaryInclusion _ z)) →
    ∀ hs : ∀ z, endpoint ⊥ (G z) ∈ stage A (r+3),
    ∀ (R : Return f p g G) (t s : LiftOn f p (stage A (r+3)))
      (v : Values A b a r (r+2)), Difference L Q t s v →
    ∀ (e : RelCell A (r+2)) (h : Sheet b e.val)
      (j : C(Disk (r+2),↥(Sphere (r+3)))), (∀ z, G (j z,1) = h.val z) →
      let J := j.comp ⟨diskId (r+2),(diskId _).continuous⟩
      let k := (eval R hs t).comp J
      let q := (eval R hs s).comp J
      Same k q ∧ ∀ H : Same k q,
        L.T g a (q (P202.Topology.DiskCollar.center _)) (v e h) =
          Additive.ofMul (cubeClass (glued Q.frame k q H))

end JointTopology.Homotopy.HObPiece.Spec
