import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPadic
import Batteries.Tactic.OpenPrivate

open P202.Cellular P202Specs.Topology
universe u
namespace JointTopology.Homotopy.C5_7
open HPi.Spec HLocalData.Spec HStageData.Spec
open private transport from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_5

/-- Transfer coefficient comparison across the finite-rank decomposition. -/
private lemma completionComparison (p : Nat.Primes) (A : Type u) [AddCommGroup A]
    (h : Module.Finite ℤ A ∨ ∃ _ : Module (atPrime p) A, Module.Finite (atPrime p) A) :
    comparison (primeField p) (completion p A) := by
  obtain ⟨hT, ⟨m, ⟨e⟩⟩, _⟩ := HPadic.completionStructure p A h
  apply transport e
  intro U V _ _ _ _ a b _ _ f hf q
  refine C5_3.complete p (TopCat.ofHom f.map) hf m
    (AddCommGroup.primaryComponent A p.val) ?_ q
  intro t
  obtain ⟨k,hk⟩ := AddCommGroup.mem_primaryComponent.mp t.property
  exact ⟨k, Subtype.ext hk⟩

theorem completionExists : Spec.completionExists.{u} := by
  intro p X _ _ _ x h
  let A := fun r : ℕ => additivePi (r+1) X x.val
  let D := fun r => completion p (A r)
  let φ := fun r => (completionMap p (A r)).toAddMonoidHom
  have stages : stageHypotheses (primeField p) x.val x.property D φ := by
    intro r
    refine ⟨?_, completionComparison p (A r) (h r)⟩
    intro U V _ _ _ _ K L f hf
    exact (C5_4.completionChange p (A r) (h r) r U V K L).2 f hf
  obtain ⟨Y,t,c,y,f,hy,sc,hf,labels,loc⟩ :=
    C5_5.change (primeField p) x.val x.property D φ stages
  refine ⟨Y,t,c,⟨y,hy⟩,f,sc,⟨hf,?_⟩,labels⟩
  intro U V _ _ _ _ _ _ a b g hg
  obtain ⟨F,hF,hrep⟩ := loc a.property b.property g hg
  have eq : F = C5_1.Spec.precompose g y := by
    funext z
    exact Quotient.inductionOn z hrep
  exact eq ▸ hF

end JointTopology.Homotopy.C5_7
