import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SubsetTerms
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace ArithmeticShiftLaws

-- Keeping a finset of active summands lets the induction step erase a term
-- while leaving the summand index type fixed.
private theorem le_card_of_subset_expansion {J : Type*} [DecidableEq J]
    (s : ℕ) (T : Finset J) (F : Finset (Fin s) → ℂ) (c : J → ℂ)
    (z : J → Fin s → ℂ)
    (hsingle : ∀ i, F {i} ≠ 0)
    (hlarge : ∀ S, 2 ≤ S.card → F S = 0)
    (hexp : ∀ S, F S = ∑ j ∈ T, c j * ∏ i ∈ S, z j i) :
    s ≤ T.card := by
  induction s generalizing T c with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    have hpivot : ∃ j ∈ T, c j * z j (Fin.last s) ≠ 0 := by
      by_contra! h
      apply hsingle (Fin.last s)
      rw [hexp]
      exact Finset.sum_eq_zero fun j hj => by simpa using h j hj
    obtain ⟨k, hk, hnonzero⟩ := hpivot
    have hz : z k (Fin.last s) ≠ 0 := by
      intro hz
      exact hnonzero (by rw [hz, mul_zero])
    have hlast (S : Finset (Fin s)) : Fin.last s ∉ S.map Fin.castSuccEmb := by
      rintro h
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact Fin.castSucc_ne_last i hi
    let G (S : Finset (Fin s)) : ℂ :=
      F (insert (Fin.last s) (S.map Fin.castSuccEmb)) -
        z k (Fin.last s) * F (S.map Fin.castSuccEmb)
    have hGsingle (i : Fin s) : G {i} ≠ 0 := by
      have hcard : 2 ≤ (insert (Fin.last s) (({i} : Finset (Fin s)).map Fin.castSuccEmb)).card := by
        rw [Finset.card_insert_of_notMem (hlast {i}), Finset.card_map, Finset.card_singleton]
      unfold G
      rw [hlarge _ hcard]
      simpa using
        mul_ne_zero hz (hsingle (Fin.castSucc i))
    have hGlarge (S : Finset (Fin s)) (hS : 2 ≤ S.card) : G S = 0 := by
      have hcard : 2 ≤ (insert (Fin.last s) (S.map Fin.castSuccEmb)).card := by
        rw [Finset.card_insert_of_notMem (hlast S), Finset.card_map]
        exact Nat.le_trans hS (Nat.le_succ _)
      have hmap : 2 ≤ (S.map Fin.castSuccEmb).card := by simpa using hS
      simp [G, hlarge _ hcard, hlarge _ hmap]
    let d (j : J) : ℂ := c j * (z j (Fin.last s) - z k (Fin.last s))
    have hGexp (S : Finset (Fin s)) :
        G S = ∑ j ∈ T.erase k, d j * ∏ i ∈ S, z j (Fin.castSucc i) := by
      have herase :
          (∑ j ∈ T.erase k, d j * ∏ i ∈ S, z j (Fin.castSucc i)) =
            ∑ j ∈ T, d j * ∏ i ∈ S, z j (Fin.castSucc i) := by
        simpa [d] using
          (Finset.sum_erase_add T (fun j => d j * ∏ i ∈ S, z j (Fin.castSucc i)) hk)
      rw [herase]
      simp only [G, hexp, Finset.prod_insert (hlast S), Finset.prod_map,
        Fin.castSuccEmb_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [d]
      rw [mul_sub, sub_mul, mul_left_comm (z k (Fin.last s)) (c j)]
      simp only [mul_assoc]
    have hbound := ih (T.erase k) G d (fun j i => z j (Fin.castSucc i))
      hGsingle hGlarge hGexp
    rw [← Finset.card_erase_add_one hk]
    exact Nat.succ_le_succ hbound

/-- A product expansion of the singleton pattern needs at least one term
per index, regardless of its value at the empty subset. -/
theorem subsetTerms (s t : ℕ) (F : Finset (Fin s) → ℂ) (c : Fin t → ℂ)
    (z : Fin t → Fin s → ℂ)
    (hsingle : ∀ i, F {i} ≠ 0)
    (hlarge : ∀ S, 2 ≤ S.card → F S = 0)
    (hexp : ∀ S, F S = ∑ j : Fin t, c j * ∏ i ∈ S, z j i) :
    s ≤ t := by
  simpa using le_card_of_subset_expansion s Finset.univ F c z hsingle hlarge hexp

end ArithmeticShiftLaws
