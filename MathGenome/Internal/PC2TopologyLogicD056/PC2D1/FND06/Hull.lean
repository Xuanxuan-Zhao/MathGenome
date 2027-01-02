import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Hull
import Mathlib.Logic.Equiv.List

namespace PC2D1.FND06

open Set

private theorem followBranch (P : List ℕ → Prop) (root : P [])
    (step : ∀ s, P s → ∃ i, P (s ++ [i])) :
    ∃ a : ℕ → ℕ, ∀ n, P ((List.range n).map a) := by
  let digit (s : Subtype P) := Classical.choose (step s.val s.property)
  let child (s : Subtype P) : Subtype P :=
    ⟨s.val ++ [digit s], Classical.choose_spec (step s.val s.property)⟩
  let path : ℕ → Subtype P := Nat.rec ⟨[], root⟩ (fun _ s => child s)
  let a := fun n => digit (path n)
  have eqn (n : ℕ) : (List.range n).map a = (path n).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ih]
      rfl
  exact ⟨a, fun n => (eqn n).symm ▸ (path n).property⟩

/-- Measurable hulls with small measurable excess subsets imply closure
under the Suslin operation. -/
theorem measurableSet_suslin_of_hulls {X : Type*} [MeasurableSpace X]
    (Small : Set X → Prop)
    (hunion : ∀ f : ℕ → Set X, (∀ n, Small (f n)) → Small (⋃ n, f n))
    (hsub : ∀ S T : Set X, Small S → T ⊆ S → MeasurableSet T)
    (hull : ∀ E : Set X, ∃ H : Set X, MeasurableSet H ∧ E ⊆ H ∧
      ∀ B : Set X, MeasurableSet B → B ⊆ H \ E → Small B)
    (A : List ℕ → Set X) (hA : ∀ s, MeasurableSet (A s)) :
    MeasurableSet (⋃ a : ℕ → ℕ, ⋂ n : ℕ, A ((List.range n).map a)) := by
  classical
  let S := ⋃ a : ℕ → ℕ, ⋂ n : ℕ, A ((List.range n).map a)
  let E := fun s : List ℕ => {x : X | ∃ (a : ℕ → ℕ) (n : ℕ),
    (List.range n).map a = s ∧ ∀ k, x ∈ A ((List.range k).map a)}
  let H := fun s => Classical.choose (hull (E s))
  have hH (s) : MeasurableSet (H s) ∧ E s ⊆ H s ∧
      ∀ B : Set X, MeasurableSet B → B ⊆ H s \ E s → Small B :=
    Classical.choose_spec (hull (E s))
  let K := fun s => H s ∩ A s
  have hK (s) : MeasurableSet (K s) := (hH s).1.inter (hA s)
  have cover (s) : E s ⊆ K s := by
    intro x hx
    refine ⟨(hH s).2.1 hx, ?_⟩
    obtain ⟨a, n, rfl, ha⟩ := hx
    exact ha n
  let D := fun s => K s \ ⋃ i : ℕ, K (s ++ [i])
  have error (s) : Small (D s) := by
    apply (hH s).2.2 _ ((hK s).diff (MeasurableSet.iUnion fun i => hK (s ++ [i])))
    intro x hx
    refine ⟨hx.1.1, ?_⟩
    rintro ⟨a, n, rfl, ha⟩
    apply hx.2
    exact mem_iUnion.mpr ⟨a n, cover _ ⟨a, n+1, by simp [List.range_succ], ha⟩⟩
  have allErrors : Small (⋃ s, D s) := by
    obtain ⟨e, he⟩ := exists_surjective_nat (List ℕ)
    rw [← iUnion_congr_of_surjective _ he (fun _ => rfl)]
    exact hunion _ fun i => error (e i)
  have excess : MeasurableSet (K [] \ S) := by
    apply hsub _ _ allErrors
    intro x hx
    by_contra bad
    apply hx.2
    have step (s) (hs : x ∈ K s) : ∃ i, x ∈ K (s ++ [i]) := by
      apply mem_iUnion.mp
      exact Classical.byContradiction fun h => bad (mem_iUnion.mpr ⟨s, hs, h⟩)
    obtain ⟨a, ha⟩ := followBranch (fun s => x ∈ K s) hx.1 step
    exact mem_iUnion.mpr ⟨a, mem_iInter.mpr fun n => (ha n).2⟩
  have root : S ⊆ K [] := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    exact cover _ ⟨a, 0, rfl, mem_iInter.mp ha⟩
  have eqn : K [] \ (K [] \ S) = S := by
    ext x
    exact ⟨fun h => Classical.byContradiction fun hn => h.2 ⟨h.1, hn⟩,
      fun h => ⟨root h, fun hn => hn.2 h⟩⟩
  change MeasurableSet S
  rw [← eqn]
  exact (hK []).diff excess

end PC2D1.FND06
