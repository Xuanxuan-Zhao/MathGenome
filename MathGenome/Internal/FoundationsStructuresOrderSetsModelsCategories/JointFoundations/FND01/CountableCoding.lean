import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Embedding.Basic

namespace JointFoundations.FND01.CountableCoding

universe u v
variable {I : Type u} {X : Type v}

theorem sigmaCoding {A : I → Type v} (e : I ↪ ℕ) (f : ∀ i, A i ↪ ℕ) :
    ∃ c : (Σ i, A i) ↪ ℕ, ∀ i a, c ⟨i, a⟩ = Nat.pair (e i) (f i a) := by
  refine ⟨⟨fun x => Nat.pair (e x.1) (f x.1 x.2), ?_⟩, fun _ _ => rfl⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp h
  have hij : i = j := e.injective h₁
  subst j
  exact congrArg (Sigma.mk i) ((f i).injective h₂)

theorem unionCoding (A : I → Set X) (e : I ↪ ℕ) (f : ∀ i, ↥(A i) ↪ ℕ) :
    ∃ c : ↥(⋃ i, A i) ↪ ℕ, ∀ x,
      (∃ i, ∃ h : x.val ∈ A i, Nat.pair (e i) (f i ⟨x.val, h⟩) = c x) ∧
      (∀ i (h : x.val ∈ A i), c x ≤ Nat.pair (e i) (f i ⟨x.val, h⟩)) := by
  classical
  let P (x : ↥(⋃ i, A i)) (n : ℕ) :=
    ∃ i, ∃ h : x.val ∈ A i, Nat.pair (e i) (f i ⟨x.val, h⟩) = n
  have rep (x : ↥(⋃ i, A i)) : ∃ n, P x n := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp x.property
    exact ⟨_, i, hi, rfl⟩
  refine ⟨⟨fun x => Nat.find (rep x), ?_⟩, fun x =>
    ⟨Nat.find_spec (rep x), fun i hi => Nat.find_min' (rep x) ⟨i, hi, rfl⟩⟩⟩
  intro x y h
  obtain ⟨i, hi, hx⟩ := Nat.find_spec (rep x)
  obtain ⟨j, hj, hy⟩ := Nat.find_spec (rep y)
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp (hx.trans (h.trans hy.symm))
  have hij := e.injective h₁
  subst j
  exact Subtype.ext (congrArg (fun z : ↥(A i) => z.val) ((f i).injective h₂))

private theorem countableChoice {B : ℕ → Type v} (h : ∀ n, Nonempty (B n)) :
    Nonempty (∀ n, B n) :=
  ⟨fun n => Classical.choice (h n)⟩

-- Off the image of e the function at n has no inputs. On the image,
-- injectivity reduces its construction to a single witness.
private theorem chooseAlong {B : I → Type v} (e : I ↪ ℕ) (h : ∀ i, Nonempty (B i)) :
    Nonempty (∀ i, B i) := by
  let C (n : ℕ) := ∀ i, e i = n → B i
  have hc (n : ℕ) : Nonempty (C n) := by
    by_cases hn : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := hn
      obtain ⟨b⟩ := h i
      exact ⟨fun j hj => (e.injective hj).symm ▸ b⟩
    · exact ⟨fun j hj => False.elim (hn ⟨j, hj⟩)⟩
  obtain ⟨g⟩ := countableChoice hc
  exact ⟨fun i => g (e i) i rfl⟩

theorem sigmaCountable {A : I → Type v} (he : Nonempty (I ↪ ℕ))
    (hf : ∀ i, Nonempty (A i ↪ ℕ)) : Nonempty ((Σ i, A i) ↪ ℕ) := by
  obtain ⟨e⟩ := he
  obtain ⟨f⟩ := chooseAlong e hf
  obtain ⟨c, _⟩ := sigmaCoding e f
  exact ⟨c⟩

theorem unionCountable (A : I → Set X) (he : Nonempty (I ↪ ℕ))
    (hf : ∀ i, Nonempty (↥(A i) ↪ ℕ)) : Nonempty (↥(⋃ i, A i) ↪ ℕ) := by
  obtain ⟨e⟩ := he
  obtain ⟨f⟩ := chooseAlong e hf
  obtain ⟨c, _⟩ := unionCoding A e f
  exact ⟨c⟩

end JointFoundations.FND01.CountableCoding
