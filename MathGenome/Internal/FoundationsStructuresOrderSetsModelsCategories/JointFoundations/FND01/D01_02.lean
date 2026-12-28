import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.ConstructorInitial
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.Primitive

namespace JointFoundations.FND01.NatAlgebra

open Constructor
universe u v w

theorem mapId (U : Type u) : map (id : U → U) = id := by
  funext x
  cases x <;> rfl

theorem mapComp {U : Type u} {V : Type v} {W : Type w} (f : U → V) (g : V → W) :
    map (g ∘ f) = map g ∘ map f := by
  funext x
  cases x <;> rfl

def action : Action.{u,u} := ⟨Obj, map, mapId, mapComp⟩

theorem branchesBijective (U : Type u) : Function.Bijective (branches (U := U)) := by
  constructor
  · intro a b h
    funext x
    cases x with
    | inl t => cases t; exact congrArg Prod.fst h
    | inr y => exact congrFun (congrArg Prod.snd h) y
  · rintro ⟨z, s⟩
    exact ⟨Sum.elim (fun _ => z) s, rfl⟩

theorem equations {V : Type u} (b : Algebra V) (f : Nat → V) :
    Intertwines map standard b f ↔
      f 0 = (branches b).1 ∧ ∀ n, f (Nat.succ n) = (branches b).2 (f n) := by
  constructor
  · intro h
    exact ⟨congrFun h (.inl ()), fun n => congrFun h (.inr n)⟩
  · intro h
    funext x
    cases x with
    | inl t => cases t; exact h.1
    | inr n => exact h.2 n

theorem initial (V : Type u) (b : Algebra V) :
    ∃! f : Nat → V, Intertwines map standard b f := by
  obtain ⟨f, hf, hu⟩ := fixedPrimitiveRecursion V (branches b).1 (fun _ => (branches b).2)
  exact ⟨f, (equations b f).mpr hf, fun g hg => hu g ((equations b g).mp hg)⟩

-- Transport the target Nat into the universe quantified over by initiality.
private theorem toStandard {V : Type u} (b : Algebra V) (hb : IsInitial b) :
    ∃! g : V → Nat, Intertwines map b standard g := by
  let c : Algebra (ULift.{u} Nat) := ULift.up ∘ standard ∘ map ULift.down
  obtain ⟨g, hg, hu⟩ := hb _ c
  refine ⟨ULift.down ∘ g, ?_, ?_⟩
  · unfold Intertwines at *
    change (ULift.down ∘ g) ∘ b = standard ∘ map (ULift.down ∘ g)
    rw [Function.comp_assoc, hg, mapComp]
    rfl
  · intro f hf
    have h : Intertwines map b c (ULift.up ∘ f) := by
      unfold Intertwines at *
      rw [Function.comp_assoc, hf]
      unfold c
      rw [Function.comp_assoc, Function.comp_assoc, ← mapComp]
      rfl
    exact congrArg (fun k : V → ULift.{u} Nat => ULift.down ∘ k) (hu _ h)

theorem uniqueIso {V : Type u} (b : Algebra V) (hb : IsInitial b) :
    ∃! e : Nat ≃ V, Intertwines map standard b e ∧ Intertwines map b standard e.symm :=
  comparison standard b map map map map (mapId Nat) (mapId V) mapComp mapComp
    (initial Nat standard) (initial V b) (toStandard b hb) (hb V b)

end JointFoundations.FND01.NatAlgebra
