import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DenseClass
import Mathlib.Logic.Equiv.Fintype

namespace PC2D1.FND05.DenseClass
open Presentation
universe u v

theorem extendPrefix {M : Type u} (e : ℕ ≃ M) {k : ℕ} (p : Fin k ↪ M) :
    (cylinder p).Nonempty := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin k => e i.val) p
    (e.injective.comp Fin.val_injective) p.injective
  exact ⟨e.trans σ, hσ⟩

-- A stage stores a total enumeration and the length of its committed prefix.
private abbrev Stage (M : Type u) := (ℕ ≃ M) × ℕ

private def agrees {M : Type u} (s : Stage M) (g : ℕ ≃ M) : Prop :=
  ∀ j, j < s.2 → g j = s.1 j

theorem denseClass {M : Type u} (e : ℕ ≃ M) {ι : Type v} [Countable ι]
    (C : ι → Set (ℕ ≃ M)) (cover : ∀ g, ∃ i, g ∈ C i) :
    ∃ (i : ι) (k : ℕ) (p : Fin k ↪ M),
      ∀ (l : ℕ) (q : Fin l ↪ M) (h : k ≤ l),
        (∀ a : Fin k, q (Fin.castLE h a) = p a) →
        ∃ g, g ∈ C i ∧ g ∈ cylinder q := by
  classical
  obtain ⟨i₀, _⟩ := cover e
  let : Nonempty ι := ⟨i₀⟩
  obtain ⟨idx, onto⟩ := exists_surjective_nat ι
  by_contra bad
  have step : ∀ (n : ℕ) (s : Stage M), ∃ t : Stage M,
      s.2 ≤ t.2 ∧ n < t.2 ∧ agrees s t.1 ∧
      t.1.symm (e n) < t.2 ∧ ∀ g, agrees t g → g ∉ C (idx n) := by
    intro n s
    let p : Fin s.2 ↪ M := ⟨fun a => s.1 a.val, s.1.injective.comp Fin.val_injective⟩
    have miss : ∃ (l : ℕ) (q : Fin l ↪ M) (h : s.2 ≤ l),
        (∀ a : Fin s.2, q (Fin.castLE h a) = p a) ∧
        ¬ ∃ g, g ∈ C (idx n) ∧ g ∈ cylinder q := by
      by_contra no
      apply bad
      refine ⟨idx n, s.2, p, ?_⟩
      intro l q h he
      exact Classical.byContradiction fun hn => no ⟨l, q, h, he, hn⟩
    obtain ⟨l, q, h, he, hn⟩ := miss
    obtain ⟨f, hf⟩ := extendPrefix e q
    let b := l + n + f.symm (e n) + 1
    have hl : l ≤ b := by unfold b; omega
    refine ⟨(f, b), h.trans hl, ?_, ?_, ?_, ?_⟩
    · change n < b
      unfold b
      omega
    · intro j hj
      exact (hf (Fin.castLE h ⟨j, hj⟩)).trans (he ⟨j, hj⟩)
    · change f.symm (e n) < b
      unfold b
      omega
    · intro g hg hc
      exact hn ⟨g, hc, fun a => (hg a.val (lt_of_lt_of_le a.isLt hl)).trans (hf a)⟩
  choose next hnext using step
  let S : ℕ → Stage M := Nat.rec (motive := fun _ => Stage M) (e, 0) next
  have hs (n : ℕ) : (S n).2 ≤ (S (n+1)).2 ∧ n < (S (n+1)).2 ∧
      agrees (S n) (S (n+1)).1 ∧ (S (n+1)).1.symm (e n) < (S (n+1)).2 ∧
      ∀ g, agrees (S (n+1)) g → g ∉ C (idx n) := hnext n (S n)
  have mono : Monotone (fun n => (S n).2) := monotone_nat_of_le_succ fun n => (hs n).1
  have stable (n m : ℕ) (h : n ≤ m) : agrees (S n) (S m).1 := by
    induction m, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hm ih =>
      intro j hj
      exact ((hs m).2.2.1 j (lt_of_lt_of_le hj (mono hm))).trans (ih j hj)
  let f : ℕ → M := fun j => (S (j+1)).1 j
  have fixed (n j : ℕ) (hj : j < (S n).2) : f j = (S n).1 j := by
    rcases le_total n (j+1) with h | h
    · exact stable n (j+1) h j hj
    · exact (stable (j+1) n h j (hs j).2.1).symm
  have inj : Function.Injective f := by
    intro a b hab
    have h := (hs (a+b)).2.1
    rw [fixed (a+b+1) a (by omega), fixed (a+b+1) b (by omega)] at hab
    exact (S (a+b+1)).1.injective hab
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨n, rfl⟩ := e.surjective x
    exact ⟨_, (fixed (n+1) _ (hs n).2.2.2.1).trans ((S (n+1)).1.apply_symm_apply _)⟩
  let g := Equiv.ofBijective f ⟨inj, surj⟩
  obtain ⟨i, hi⟩ := cover g
  obtain ⟨n, rfl⟩ := onto i
  exact (hs n).2.2.2.2 g (fixed (n+1)) hi

end PC2D1.FND05.DenseClass
