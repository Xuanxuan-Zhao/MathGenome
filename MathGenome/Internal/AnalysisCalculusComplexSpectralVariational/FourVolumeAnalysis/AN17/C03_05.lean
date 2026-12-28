import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D02_01

open VariationalNotes.Existence

universe u

namespace FourVolumeAnalysis.AN17

theorem polarDecomposition :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : Set H) (_ : IsClosed K) (_ : Convex ℝ K) (_ : (0 : H) ∈ K)
    (_ : ∀ t : ℝ, 0 ≤ t → ∀ k ∈ K, t • k ∈ K),
    let polar := fun S : Set H => {q : H | ∀ k ∈ S, inner ℝ q k ≤ 0}
    let decomposes := fun z p q : H =>
      z = p + q ∧ p ∈ K ∧ q ∈ polar K ∧ inner ℝ p q = 0
    let nearest := fun (S : Set H) (z p : H) =>
      p ∈ S ∧ ∀ v ∈ S, ‖z - p‖ ≤ ‖z - v‖
    (∀ z : H, ∃! w : H × H, decomposes z w.1 w.2) ∧
    (∀ z p q : H, decomposes z p q → nearest K z p ∧ nearest (polar K) z q) ∧
    polar (polar K) = K := by

  intro H _ _ _ K hc hv h0 hs polar decomposes nearest
  have hn : K.Nonempty := ⟨0, h0⟩
  let P := realProjection K hn hc hv
  obtain ⟨_, hnear, hvar, _⟩ := projectionClosedConvex K hn hc hv
  have build (z : H) : decomposes z (P z) (z - P z) := by
    obtain ⟨hp, hi⟩ := (hvar z (P z)).mp rfl
    have hlo := hi 0 h0
    rw [zero_sub, inner_neg_right, neg_nonpos] at hlo
    have hhi := hi _ (hs 2 (by norm_num) _ hp)
    rw [two_smul, add_sub_cancel_right] at hhi
    have he := le_antisymm hhi hlo
    refine ⟨(add_sub_cancel _ _).symm, hp, ?_, (real_inner_comm _ _).trans he⟩
    intro k hk
    have h := hi k hk
    rw [inner_sub_right, he, sub_zero] at h
    exact h
  have first (z p q : H) (h : decomposes z p q) : p = P z := by
    obtain ⟨hz, hp, hq, ho⟩ := h
    refine (hvar z p).mpr ⟨hp, ?_⟩
    intro k hk
    rw [hz, add_sub_cancel_left, inner_sub_right, real_inner_comm p q, ho, sub_zero]
    exact hq k hk
  refine ⟨?_, ?_, ?_⟩
  · intro z
    refine ⟨(P z, z - P z), build z, ?_⟩
    rintro ⟨p, q⟩ h
    have he := first z p q h
    apply Prod.ext he
    change q = z - P z
    rw [← he, h.1, add_sub_cancel_left]
  · intro z p q h
    refine ⟨(first z p q h).symm ▸ hnear z, h.2.2.1, ?_⟩
    obtain ⟨hz, hp, _, ho⟩ := h
    intro r hr
    have hi : inner ℝ (z - q) (r - q) ≤ 0 := by
      rw [hz, add_sub_cancel_right, inner_sub_right, ho, sub_zero, real_inner_comm]
      exact hr p hp
    have he := norm_sub_sq_real (z - q) (r - q)
    rw [sub_sub_sub_cancel_right] at he
    nlinarith [sq_nonneg ‖r - q‖, norm_nonneg (z - r)]
  · apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨_, hp, hq, ho⟩ := build z
      have hi := hz (z - P z) hq
      have hsq : ‖z - P z‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, ho, sub_zero]
        exact hi
      have he := sub_eq_zero.mp (norm_eq_zero.mp (show ‖z - P z‖ = 0 by nlinarith))
      exact he.symm ▸ hp
    · intro z hz q hq
      rw [real_inner_comm]
      exact hq z hz

end FourVolumeAnalysis.AN17
