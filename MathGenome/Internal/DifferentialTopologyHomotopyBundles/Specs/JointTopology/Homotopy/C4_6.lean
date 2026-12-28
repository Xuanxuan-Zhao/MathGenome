import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreH

open CategoryTheory HomologicalComplex P202.Cellular
universe u v
namespace JointTopology.Homotopy.C4_6
open HCG HCG.Spec HFiberWeak.Spec HFiberSystem.Spec HSerreH

/-- The maps G are the restrictions of e to ordinary fibers, with their
compactly generated subspace topologies. -/
def result : Prop :=
  ∀ (E T B : TopCat.{u}) [Generated E] [Generated T] [Generated B]
    [CWStructure B] [ConnectedSpace B] (d : ℕ), skeletonLT B (d+1) = Set.univ →
    ∀ (s : C(E,B)) (t : C(T,B)), C1_5.Spec.IsSerreFibration s →
    C1_5.Spec.IsSerreFibration t →
    ∀ e : C(E,T), (∀ x, t (e x) = s x) →
    ∀ (M : Type v) [AddCommGroup M] (G : ∀ b, C(Fiber s b,Fiber t b)),
      (∀ b x, (forgetK (G b x)).val = e (forgetK x).val) →
      (∀ b (q : ℕ), IsIso ((H M q).map (TopCat.ofHom (G b)))) →
      ∀ n : ℤ, IsIso (homologyMap ((K M).map (TopCat.ofHom e)) n)
end JointTopology.Homotopy.C4_6
