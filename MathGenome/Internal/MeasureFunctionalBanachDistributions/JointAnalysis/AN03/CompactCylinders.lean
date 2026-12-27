import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.CompactCylinders
import Mathlib.Order.Interval.Finset.Nat

namespace JointAnalysis.AN03

open PiNat Set

theorem boundedSequencesCompact (b : ℕ → ℕ) :
    IsCompact {u : ℕ → ℕ | ∀ i, u i ≤ b i} :=
  isCompact_pi_infinite (s := fun i => Iic (b i))
    (fun i => (finite_Iic (b i)).isCompact)

theorem prefixBoundsOfOpen (b : ℕ → ℕ) (V : Set (ℕ → ℕ)) (hV : IsOpen V)
    (hB : {u : ℕ → ℕ | ∀ i, u i ≤ b i} ⊆ V) :
    ∃ m : ℕ, {u : ℕ → ℕ | ∀ i < m, u i ≤ b i} ⊆ V := by
  let J := {p : (ℕ → ℕ) × ℕ // cylinder p.1 p.2 ⊆ V}
  let U : J → Set (ℕ → ℕ) := fun p => cylinder p.val.1 p.val.2
  have cover : {u : ℕ → ℕ | ∀ i, u i ≤ b i} ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨_, ⟨y, n, rfl⟩, hy, hs⟩ :=
      (isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open (hB hx) hV
    exact mem_iUnion.mpr ⟨⟨(y, n), hs⟩, hy⟩
  obtain ⟨t, ht⟩ := (boundedSequencesCompact b).elim_finite_subcover U
    (fun p => isOpen_cylinder (fun _ => ℕ) p.val.1 p.val.2) cover
  let m := t.sup fun p => p.val.2
  refine ⟨m, ?_⟩
  intro u hu
  -- Extend the admissible prefix to a globally bounded sequence.
  let v := fun i => if i < m then u i else 0
  have hv : ∀ i, v i ≤ b i := by
    intro i
    dsimp [v]
    split
    · exact hu i ‹_›
    · exact Nat.zero_le _
  obtain ⟨p, hp, hvp⟩ := mem_iUnion₂.mp (ht hv)
  have hn : p.val.2 ≤ m := Finset.le_sup (f := fun q : J => q.val.2) hp
  apply p.property
  apply mem_cylinder_iff.mpr
  intro i hi
  exact (ite_eq_left (hi.trans_le hn) : v i = u i).symm.trans (mem_cylinder_iff.mp hvp i hi)

end JointAnalysis.AN03
