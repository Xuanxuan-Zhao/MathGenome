import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDeckAction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Chains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover

noncomputable section
namespace JointTopology.Surgery.SDeckAction
open P202Specs.Topology JointTopology.Homotopy.HCover
open JointTopology.Homotopy.HCover.Spec (Total)
universe u v

abbrev deckGroup := @Spec.deckGroup.{u,v}
abbrev leftAction := @Spec.leftAction.{u,v}
abbrev regularCover := @Spec.regularCover.{u,v}
abbrev fullLift := @Spec.fullLift.{u,v}
abbrev liftedPair := @Spec.liftedPair.{u,v}
abbrev stageAction := @Spec.stageAction.{u,v}
abbrev pairAction := @Spec.pairAction.{u,v}
abbrev chainAction := @Spec.chainAction.{u,v}
abbrev relativeChainAction := @Spec.relativeChainAction.{u,v}

variable {B : Type u} [TopologicalSpace B] {b : B}

/-- The left loop action bundled as deck transformations. -/
def loopDeck (b : B) : Pi1 B b →*
    deckGroup (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 B b))) where
  toFun g := ⟨deck g, fun _ => rfl⟩
  map_one' := Subtype.ext (Homeomorph.ext prepend_one)
  map_mul' g h := Subtype.ext (Homeomorph.ext (prepend_mul g h))

theorem universalDeck : Spec.universalDeckType.{u} := by
  intro B _ _ _ hs b
  let p : Total b → B := SubgroupCover.endpoint ⊥
  obtain ⟨hc, hsc, _⟩ := universalCover.{u,u} B hs b
  let : SimplyConnectedSpace (Total b) := hsc
  have transitive : ∀ x y : Total b, p x = p y → ∃ g : deckGroup p, g.val x = y := by
    intro x y h
    obtain ⟨g, hg, _⟩ := simplyTransitive x y h
    exact ⟨loopDeck b g, hg⟩
  refine ⟨⟨hc, transitive⟩, ?_⟩
  let x : Total b := SubgroupCover.basepoint ⊥
  have hinj : Function.Injective (loopDeck b) := by
    intro g h e
    have he : prepend g x = prepend h x :=
      congrArg (fun d : deckGroup p => d.val x) e
    exact (simplyTransitive x (prepend h x) rfl).unique he rfl
  have hsurj : Function.Surjective (loopDeck b) := by
    intro d
    obtain ⟨g, hg, _⟩ := simplyTransitive x (d.val x) (d.property x).symm
    refine ⟨g, Subtype.ext (Homeomorph.ext ?_)⟩
    have he : (deck g : Total b → Total b) = d.val :=
      (P202.Topology.covering_to_library hc).eq_of_comp_eq
        (deck g).continuous d.val.continuous
        (funext fun q => (d.property q).symm) x hg
    exact congrFun he
  exact ⟨MulEquiv.ofBijective (loopDeck b) ⟨hinj, hsurj⟩, fun _ _ => rfl⟩

end JointTopology.Surgery.SDeckAction
