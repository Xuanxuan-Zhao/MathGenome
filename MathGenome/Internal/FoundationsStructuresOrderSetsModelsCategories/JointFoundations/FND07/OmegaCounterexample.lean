import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OmegaCounterexample

namespace JointFoundations.FND07.OmegaCounterexample

theorem finite_lt_omega (n : ℕ) : finite n < omegaPoint :=
  WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n)

theorem omega_lt_top : omegaPoint < ⊤ := WithTop.coe_lt_top _

theorem finite_lt_next (n : ℕ) : finite n < finite (n + 1) :=
  WithTop.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))

theorem chain_cases (x : Chain) : x = ⊤ ∨ x = omegaPoint ∨ ∃ n, x = finite n := by
  induction x using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe x =>
    induction x using WithTop.recTopCoe with
    | top => exact Or.inr (Or.inl rfl)
    | coe n => exact Or.inr (Or.inr ⟨n, rfl⟩)

theorem step_mono : Monotone step := by
  intro x y h
  rcases chain_cases y with rfl | rfl | ⟨m, rfl⟩
  · exact le_top
  · exact le_top
  rcases chain_cases x with rfl | rfl | ⟨n, rfl⟩
  · exact ((finite_lt_omega m |>.trans omega_lt_top).not_ge h).elim
  · exact ((finite_lt_omega m).not_ge h).elim
  have hnm : n ≤ m := WithTop.coe_le_coe.mp (WithTop.coe_le_coe.mp h)
  exact WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (Nat.succ_le_succ hnm))

theorem fixed_iff (x : Chain) : step x = x ↔ x = ⊤ := by
  rcases chain_cases x with rfl | rfl | ⟨n, rfl⟩
  · exact iff_of_true rfl rfl
  · exact iff_of_false omega_lt_top.ne' omega_lt_top.ne
  · exact iff_of_false (finite_lt_next n).ne' ((finite_lt_omega n).trans omega_lt_top).ne

theorem iterates (n : ℕ) : step^[n] ⊥ = finite n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

theorem sup_iterates : (⨆ n : ℕ, step^[n] ⊥) = omegaPoint := by
  simp only [iterates]
  apply le_antisymm (iSup_le fun n => (finite_lt_omega n).le)
  generalize he : (⨆ n, finite n) = x
  rcases chain_cases x with rfl | rfl | ⟨n, rfl⟩
  · exact le_top
  · exact le_rfl
  · exact ((finite_lt_next n).not_ge (he ▸ le_iSup finite (n + 1) : finite (n + 1) ≤ finite n)).elim

theorem counterexample : expected := by
  refine ⟨sInf_empty, sSup_empty, finite_lt_omega, omega_lt_top, step_mono,
    fixed_iff, iterates, sup_iterates, rfl, ?_⟩
  rw [sup_iterates]
  exact omega_lt_top.ne'

end JointFoundations.FND07.OmegaCounterexample
