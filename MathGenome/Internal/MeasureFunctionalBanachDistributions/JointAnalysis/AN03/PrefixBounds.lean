import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.PrefixBounds

open scoped ENNReal

namespace JointAnalysis.AN03

universe u

/-- Successively bound the coordinates while keeping each image above the threshold. -/
theorem exists_prefix_bounds {X : Type u} [TopologicalSpace X]
    (f : (ℕ → ℕ) → X) (c : Set X → ℝ≥0∞) (t : ℝ≥0∞)
    (_hf : Continuous f) (hc : Monotone c) (hbelow : ContinuousFromBelow c)
    (_ht : 0 < t) (_hfin : t < ⊤) (h : t < c (Set.range f)) :
    ∃ b : ℕ → ℕ, ∀ n : ℕ, t < c (f '' {v | ∀ i < n, v i ≤ b i}) := by
  let E (n : ℕ) (a : ℕ → ℕ) : Set (ℕ → ℕ) := {v | ∀ i < n, v i ≤ a i}
  let Good (n : ℕ) := {a : ℕ → ℕ // t < c (f '' E n a)}
  have start : t < c (f '' E 0 (fun _ => 0)) := by
    simpa [E] using h
  have extend (n : ℕ) (a : Good n) :
      ∃ d : Good (n+1), ∀ i < n, d.val i = a.val i := by
    let F (k : ℕ) := f '' {v ∈ E n a.val | v n ≤ k}
    have hm : Monotone F := by
      intro j k hjk
      rintro x ⟨v, ⟨hv, hj⟩, rfl⟩
      exact ⟨v, ⟨hv, hj.trans hjk⟩, rfl⟩
    have hu : (⋃ k, F k) = f '' E n a.val := by
      apply Set.Subset.antisymm
      · apply Set.iUnion_subset
        intro k
        rintro x ⟨v, ⟨hv, _⟩, rfl⟩
        exact ⟨v, hv, rfl⟩
      · rintro x ⟨v, hv, rfl⟩
        exact Set.mem_iUnion.mpr ⟨v n, v, ⟨hv, le_rfl⟩, rfl⟩
    have hs := hbelow F hm
    rw [hu] at hs
    have ht := a.property
    rw [hs] at ht
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := lt_sSup_iff.mp ht
    let d := Function.update a.val n k
    have hd (i : ℕ) (hi : i < n) : d i = a.val i :=
      Function.update_of_ne hi.ne _ _
    refine ⟨⟨d, hk.trans_le (hc (Set.image_mono ?_))⟩, hd⟩
    rintro v ⟨hv, hvn⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | rfl
    · rw [hd i hil]
      exact hv i hil
    · simpa [d] using hvn
  let step (n : ℕ) (a : Good n) := Classical.choose (extend n a)
  let seq : (n : ℕ) → Good n := Nat.rec (motive := Good) ⟨_, start⟩ step
  let b (i : ℕ) := (seq (i+1)).val i
  have stable (n : ℕ) : ∀ i < n, (seq n).val i = b i := by
    induction n with
    | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
    | succ n ih =>
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | rfl
      · exact (Classical.choose_spec (extend n (seq n)) i hil).trans (ih i hil)
      · rfl
  refine ⟨b, fun n => (seq n).property.trans_le (hc (Set.image_mono ?_))⟩
  intro v hv i hi
  exact (hv i hi).trans_eq (stable n i hi)

end JointAnalysis.AN03
