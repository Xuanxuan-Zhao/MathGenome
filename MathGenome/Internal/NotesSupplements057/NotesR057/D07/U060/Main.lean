import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D07.U060.Main

/-! R057-D07-060. Infinitely many nontrivial factors suffice. -/
namespace NotesR057.D07.U060

open Specs.NotesR057.D07.U060
open _root_.D07.Ch04.DirectProducts
universe u v

theorem infinite_support : InfiniteSupport.{u, v} := by
  classical
  intro I G _ h
  let S := {i | Nontrivial (G i)}
  have choices : ∀ i : S, ∃ g : G i.val, g ≠ 1 := by
    intro i
    let _ : Nontrivial (G i.val) := i.property
    exact exists_ne 1
  choose y hy using choices
  let x : ∀ i, G i := fun i => if hi : i ∈ S then y ⟨i, hi⟩ else 1
  have hs : {i | x i ≠ 1} = S := by
    ext i
    change x i ≠ 1 ↔ i ∈ S
    by_cases hi : i ∈ S
    · exact iff_of_true (by simpa only [x, dite_eq_left hi] using hy ⟨i, hi⟩) hi
    · simp [x, hi]
  exact ⟨x, hs, hs.symm ▸ (show S.Infinite from h)⟩

theorem finite_support_restriction : Restriction.{u, v} := by
  intro I G _ S x hx
  exact hx.preimage (Subtype.val_injective (p := fun i => i ∈ S)).injOn

theorem additive_proper : AdditiveProper.{u, v} := by
  intro I A _ h
  obtain ⟨x, heq, hinf⟩ := infinite_support I (fun i => Multiplicative (A i)) h
  let y : ∀ i, A i := fun i => (x i).toAdd
  refine ⟨⟨y, heq, hinf⟩, fun surj => ?_⟩
  exact hinf (((direct_sum_identification I A).2 y).mp (surj y))

theorem even_example : EvenExample := by
  have hs : {n | Nontrivial (evenFactor n)} = {n : ℕ | Even n} := by
    ext n
    change Nontrivial (evenFactor n) ↔ Even n
    unfold evenFactor
    split
    · exact iff_of_true inferInstance (by assumption)
    · exact iff_of_false (not_nontrivial_iff_subsingleton.mpr inferInstance) (by assumption)
  have hi : Set.Infinite {n : ℕ | Even n} := by
    have inj : Function.Injective (fun n : ℕ => 2 * n) := by
      intro a b hab
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hab
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n, rfl⟩
    exact even_two_mul n
  obtain ⟨⟨x, hx, hx'⟩, hproper⟩ := additive_proper ℕ evenFactor (by rw [hs]; exact hi)
  refine ⟨hs, hi, ?_, ⟨x, hx.trans hs, hx'⟩, hproper⟩
  intro hall
  have h1 : 1 ∈ {n | Nontrivial (evenFactor n)} := hall 1
  rw [hs] at h1
  exact Nat.not_even_one h1

end NotesR057.D07.U060
