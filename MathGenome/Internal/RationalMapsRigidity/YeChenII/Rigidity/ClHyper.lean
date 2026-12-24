import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClHyper
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Cycles

namespace YeChenII

@[inherit_doc ClHyperSpec.Hyperbolic]
def Hyperbolic {d : ℕ} (f : Rat d) : Prop :=
  ∀ c ∈ criticalSet Set.univ f.val,
    ∃ C : Cycle f, IsAttractingCycle C ∧ TendsToCycle c C

@[inherit_doc ClHyperSpec.NoCriticalOrbitRelations]
def NoCriticalOrbitRelations {d : ℕ} (f : Rat d) : Prop :=
  Function.Injective
    (fun p : (↥(criticalSet (Set.univ : Set S) f.val)) × ℕ =>
      ratIterate f p.2 p.1.val)

@[inherit_doc ClHyperSpec.Generic]
def Generic {d : ℕ} (f : Rat d) : Prop :=
  (∀ c ∈ criticalSet Set.univ f.val, localDegree f.val c = 2) ∧
    NoCriticalOrbitRelations f

end YeChenII
