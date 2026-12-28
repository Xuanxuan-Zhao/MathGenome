import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.Peano
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.Primitive
import Mathlib.Logic.Equiv.Defs

namespace JointFoundations.FND01

universe u

/-- A map preserving the Peano constructors is bijective by induction on both carriers. -/
theorem peanoMapBijective {P : Type u} {z : P} {s : P → P} (hp : Peano P z s)
    (g : Nat → P) (hz : g 0 = z) (hs : ∀ n, g (n + 1) = s (g n)) :
    Function.Bijective g := by
  obtain ⟨hinj, homit, hind⟩ := hp
  have hr : Set.range g = Set.univ := by
    apply hind (Set.range g) ⟨0, hz⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, hs n⟩
  refine ⟨?_, fun x => show x ∈ Set.range g from hr.symm ▸ Set.mem_univ x⟩
  intro n
  induction n with
  | zero =>
    intro m h
    cases m with
    | zero => rfl
    | succ k => exact (homit (g k) ((hs k).symm.trans (h.symm.trans hz))).elim
  | succ n ih =>
    intro m h
    cases m with
    | zero => exact (homit (g n) ((hs n).symm.trans (h.trans hz))).elim
    | succ k =>
      exact congrArg Nat.succ (ih (hinj ((hs n).symm.trans (h.trans (hs k)))))

/-- The unique comparison of natural numbers with a Peano model. -/
theorem peanoComparison (P : Type u) (z : P) (s : P → P) (hp : Peano P z s) :
    ∃! e : Nat ≃ P, e 0 = z ∧ ∀ n, e (n + 1) = s (e n) := by
  obtain ⟨g, ⟨hz, hs⟩, hu⟩ := fixedPrimitiveRecursion P z (fun _ => s)
  refine ⟨Equiv.ofBijective g (peanoMapBijective hp g hz hs), ⟨hz, hs⟩, ?_⟩
  intro e he
  exact Equiv.ext (congrFun (hu e he))

/-- Both constructors are preserved in the reverse direction as well. -/
theorem peanoComparisonInverse (P : Type u) (z : P) (s : P → P) (e : Nat ≃ P)
    (hz : e 0 = z) (hs : ∀ n, e (n + 1) = s (e n)) :
    e.symm z = 0 ∧ ∀ x, e.symm (s x) = e.symm x + 1 := by
  refine ⟨e.symm_apply_eq.mpr hz.symm, fun x => e.symm_apply_eq.mpr ?_⟩
  rw [hs, e.apply_symm_apply]

end JointFoundations.FND01
