import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Chains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCover
import Mathlib.CategoryTheory.Endomorphism

noncomputable section
set_option linter.checkUnivs false
namespace JointTopology.Surgery.SDeckAction.Spec
open CategoryTheory P202Specs.Topology P202Specs.RelativeSingularChains
open JointTopology.Homotopy.HCover.Spec
universe u v

variable {B : Type u} {E : Type v} [TopologicalSpace E] (p : E → B)

def deckGroupType := ∀ {B : Type u} {E : Type v} [TopologicalSpace E],
  (E → B) → Subgroup (E ≃ₜ E)

def deckGroup : Subgroup (E ≃ₜ E) where
  carrier := {g | ∀ x, p (g x) = p x}
  one_mem' := fun _ => rfl
  mul_mem' := fun {_g h} hg hh x => (hg (h x)).trans (hh x)
  inv_mem' := fun {g} hg x => (hg (g.symm x)).symm.trans
    (congrArg p (g.apply_symm_apply x))

def leftActionType := ∀ {B : Type u} {E : Type v} [TopologicalSpace E]
  (p : E → B), MulAction (deckGroup p) E

@[instance_reducible] def leftAction : MulAction (deckGroup p) E where
  smul g x := g.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def regularCoverType := ∀ {B : Type u} {E : Type v} [TopologicalSpace E]
  [TopologicalSpace B], (E → B) → Prop

def regularCover [TopologicalSpace B] (f : E → B) : Prop :=
  Covering f ∧ ∀ x y, f x = f y → ∃ g : deckGroup f, g.val x = y

def fullLiftType := ∀ {B : Type u} {E : Type v}, (E → B) → Set B → Set E
def fullLift (V : Set B) := p ⁻¹' V

def liftedPairType := ∀ {B : Type u} {E : Type v} [TopologicalSpace E],
  (E → B) → Set B → Set B → Pair.{v}

/-- For A ⊆ V this presents the pair of full lifts via the subspace of the upper lift. -/
def liftedPair (V A : Set B) : Pair.{v} where
  space := TopCat.of (fullLift p V)
  subspace := {x : fullLift p V | x.val ∈ fullLift p A}

def stageActionType := ∀ {B : Type u} {E : Type v} [TopologicalSpace E]
  (p : E → B) (V : Set B), deckGroup p →* End (TopCat.of (fullLift p V))

def stageAction (V : Set B) : deckGroup p →* End (TopCat.of (fullLift p V)) where
  toFun g := .of (TopCat.ofHom ⟨fun x => ⟨g.val x.val,
    show p (g.val x.val) ∈ V from (g.property x.val).symm ▸
      (show p x.val ∈ V from x.property)⟩,
    (g.val.continuous.comp continuous_subtype_val).subtype_mk _⟩)
  map_one' := rfl
  map_mul' _ _ := rfl

def pairActionType := ∀ {B : Type u} {E : Type v} [TopologicalSpace E]
  (p : E → B) (V A : Set B), deckGroup p →* End (liftedPair p V A)

def pairAction (V A : Set B) : deckGroup p →* End (liftedPair p V A) where
  toFun g := .of ⟨(stageAction p V g).asHom, fun x hx =>
    show p (g.val x.val) ∈ A from (g.property x.val).symm ▸ (show p x.val ∈ A from hx)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def chainActionType := ∀ {B : Type u} {E : Type v} [TopologicalSpace E]
  (p : E → B) (V : Set B), deckGroup p →*
    End ((Chains.ordinarySingularChainFunctor_value ℤ ℤ).obj (TopCat.of (fullLift p V)))

def chainAction (V : Set B) :=
  ((Chains.ordinarySingularChainFunctor_value ℤ ℤ).mapEnd _).comp (stageAction p V)

def relativeChainActionType := ∀ {B : Type u} {E : Type v} [TopologicalSpace E]
  (p : E → B) (V A : Set B), deckGroup p →*
    End ((Chains.relativeChainFunctor_value ℤ ℤ).obj (liftedPair p V A))

def relativeChainAction (V A : Set B) :=
  ((Chains.relativeChainFunctor_value ℤ ℤ).mapEnd _).comp (pairAction p V A)

def universalDeckType : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] [PathConnectedSpace B] [LocallyPathConnectedSpace B],
    SemilocallySimplyConnected B → ∀ b : B,
    let proj : Total b → B := SubgroupCover.endpoint ⊥
    regularCover proj ∧ ∃ e : Pi1 B b ≃* deckGroup proj,
      ∀ g q, (e g).val q = prepend g q

end JointTopology.Surgery.SDeckAction.Spec
