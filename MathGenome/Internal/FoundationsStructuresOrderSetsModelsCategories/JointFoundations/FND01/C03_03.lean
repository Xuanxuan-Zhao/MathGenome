import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C03_03

namespace JointFoundations.FND01.C03_03

universe u

theorem noSurjection (A : Type u) (f : A → Set A) : ¬ Function.Surjective f := by
  intro hf
  obtain ⟨a, ha⟩ := hf {x | x ∉ f x}
  have h : a ∈ f a ↔ a ∉ f a := Set.ext_iff.mp ha a
  exact iff_not_self h

theorem singletonInjection (A : Type u) :
    Function.Injective (fun a : A => ({a} : Set A)) :=
  Set.singleton_injective

theorem noReverseInjection (A : Type u) (g : Set A → A) : ¬ Function.Injective g := by
  intro hg
  -- Off the image there are no witnesses, so the inverse returns the empty set.
  let f : A → Set A := fun a => {x | ∃ S, g S = a ∧ x ∈ S}
  apply noSurjection A f
  intro S
  refine ⟨g S, Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨T, hT, hx⟩
    exact hg hT ▸ hx
  · exact fun hx => ⟨S, rfl, hx⟩

theorem characteristicEquiv :
    ∃ e : Set ℕ ≃ (ℕ → Fin 2),
      (∀ S n, e S n = 1 ↔ n ∈ S) ∧
      (∀ b, e.symm b = {n | b n = 1}) := by
  classical
  let encode : Set ℕ → ℕ → Fin 2 := fun S n => if n ∈ S then 1 else 0
  let decode : (ℕ → Fin 2) → Set ℕ := fun b => {n | b n = 1}
  have one : ∀ S n, encode S n = 1 ↔ n ∈ S := by
    intro S n
    by_cases h : n ∈ S <;> simp [encode, h]
  have left : Function.LeftInverse decode encode :=
    fun S => Set.ext fun n => one S n
  have right : Function.RightInverse decode encode := by
    intro b
    funext n
    have cases : b n = 0 ∨ b n = 1 := by omega
    rcases cases with h | h <;> simp [encode, decode, h]
  exact ⟨⟨encode, decode, left, right⟩, one, fun _ => rfl⟩

theorem binaryUncountable : Uncountable (ℕ → Fin 2) := by
  constructor
  rintro ⟨⟨g, hg⟩⟩
  obtain ⟨e, _⟩ := characteristicEquiv
  exact noReverseInjection ℕ (g ∘ e) (hg.comp e.injective)

end JointFoundations.FND01.C03_03
