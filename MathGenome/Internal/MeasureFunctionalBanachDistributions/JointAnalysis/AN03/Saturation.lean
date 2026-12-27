import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Saturation
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Basic

open Filter
namespace JointAnalysis.Loeb
universe u

theorem countableSaturation :
  ∀ (U : Ultrafilter ℕ), IsFree U → ∀ (X : Type u) [Nonempty X]
    (S₀ : InternalSet U X) (B : ℕ → InternalSet U X),
    (∀ j, realize (B j) ⊆ realize S₀) →
    (∀ F : Finset ℕ, ∃ x : Star U X, ∀ j ∈ F, x ∈ realize (B j)) →
    ∃ x : Star U X, x ∈ realize S₀ ∧ ∀ j, x ∈ realize (B j) := by
  classical
  intro U hU X _ S₀ B hsub hfip
  choose A hA using fun j => representative U (Set X) (B j)
  let feasible (i n : ℕ) := ∃ x : X, ∀ j < n, x ∈ A j i
  have large (n : ℕ) : ∀ᶠ i in (U : Filter ℕ), feasible i n := by
    obtain ⟨z, hz⟩ := hfip (Finset.range n)
    obtain ⟨y, rfl⟩ := representative U X z
    have hall : ∀ᶠ i in (U : Filter ℕ), ∀ j : Fin n, y i ∈ A j.val i := by
      apply eventually_all.mpr
      intro j
      apply (membership U X y (A j.val)).mp
      rw [hA]
      exact hz j.val (Finset.mem_range.mpr j.isLt)
    exact hall.mono fun i hi => ⟨y i, fun j hj => hi ⟨j, hj⟩⟩
  let length (i : ℕ) := Nat.findGreatest (feasible i) i
  have possible (i : ℕ) : feasible i (length i) := by
    apply Nat.findGreatest_spec (Nat.zero_le i)
    exact ⟨Classical.arbitrary X, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  choose b hb using possible
  have holds (n : ℕ) : ∀ᶠ i in (U : Filter ℕ), ∀ j < n, b i ∈ A j i := by
    have tail : ∀ᶠ i in (U : Filter ℕ), n ≤ i := by
      have h : (↑(Finset.range n) : Set ℕ)ᶜ ∈ (U : Filter ℕ) :=
        hU (Finset.range n).finite_toSet.compl_mem_cofinite
      exact mem_of_superset h fun i hi => le_of_not_gt fun hlt => hi (Finset.mem_range.mpr hlt)
    exact (tail.and (large n)).mono fun i hi j hj =>
      hb i j (lt_of_lt_of_le hj (Nat.le_findGreatest hi.1 hi.2))
  have mem (j : ℕ) : starMk U b ∈ realize (B j) := by
    rw [← hA j]
    exact (holds (j + 1)).mono fun i hi => hi j (Nat.lt_succ_self j)
  exact ⟨starMk U b, hsub 0 (mem 0), mem⟩

end JointAnalysis.Loeb
