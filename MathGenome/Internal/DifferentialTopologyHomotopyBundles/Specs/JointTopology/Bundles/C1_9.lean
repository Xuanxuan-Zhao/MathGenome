import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CWParacompact
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCup

namespace JointTopology.Bundles.Expected
open Specs.Geo0702.Core.Principal P202.Cellular P202Specs.CupProduct
universe u v

/-- TOP06-1.9. The classification is expressed by its fibers and surjectivity
on representatives. The ring map is the natural graded algebra pullback. -/
def comparison : Prop :=
  ∀ {d : ℕ} (G : Type u) [Group G] [TopologicalSpace G]
    (S : JointTopology.Manifold d .euclidean G), LieStructure S →
    ∀ {B T : Type u} [TopologicalSpace B] [T2Space B] [TopologicalSpace T]
      (P : PrincipalBundle G B T), NumerablePrincipal P → BFibration.weak T →
    (∀ (X : Type u) [TopologicalSpace X] [CWStructure X],
      (∀ f g : C(X,B), f.Homotopic g ↔
        Nonempty (PrincipalIso (pullback P f f.continuous) (pullback P g g.continuous))) ∧
      ∀ {E : Type u} [TopologicalSpace E] (Q : PrincipalBundle G X E),
        ∃ f : C(X,B), Nonempty (PrincipalIso Q (pullback P f f.continuous))) ∧
    ∀ (U : PrincipalBundle G (BG G) (EG G)),
      U.proj = EG.proj → U.action = EG.action G → NumerablePrincipal U →
      ∀ f : C(B,BG G), Nonempty (PrincipalIso P (pullback U f f.continuous)) →
        Homotopy.HPi.Spec.weakEquivalence f ∧
        ∀ (R : Type v) [CommRing R], ∃ A : NaturalCohomologyRing.{v,u} R,
          Function.Bijective (A.pullback (TopCat.ofHom f))
end JointTopology.Bundles.Expected
