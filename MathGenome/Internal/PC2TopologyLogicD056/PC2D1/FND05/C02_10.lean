import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_10
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BinomialDigits

namespace PC2D1.FND05

/-- Removing a subset of the bits needs no borrows. -/
theorem BitIncluded.testBit_sub {w u : ℕ} (h : BitIncluded w u) (i : ℕ) :
    (u - w).testBit i = (u.testBit i && !w.testBit i) := by
  induction i generalizing w u with
  | zero =>
    have hw : w ≤ u := by
      by_contra! hl
      have he := (bitIncluded_iff w u).mp h
      rw [chooseAbove u w hl] at he
      contradiction
    have h0 := h 0
    rw [Bool.eq_iff_iff]
    simp only [Nat.testBit_zero, decide_eq_true_eq,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h0 ⊢
    omega
  | succ i ih =>
    have h0 := h 0
    simp only [Nat.testBit_zero, decide_eq_true_eq] at h0
    have hd : BitIncluded (w / 2) (u / 2) := by
      intro j
      simpa only [Nat.testBit_add_one] using h (j + 1)
    simp only [Nat.testBit_add_one]
    rw [show (u - w) / 2 = u / 2 - w / 2 by omega, ih hd]

/-- The residual bits of u must lie in the complement of v within u+v bits. -/
theorem bitAnd_eq_iff (u v w : ℕ) :
    u &&& v = w ↔ BitIncluded w u ∧ BitIncluded w v ∧
      BitIncluded (u - w) (2 ^ (u + v) - (v + 1)) := by
  have hv : v < 2 ^ (u + v) := (Nat.le_add_left v u).trans_lt Nat.lt_two_pow_self
  constructor
  · rintro rfl
    have hu : BitIncluded (u &&& v) u := by
      intro i hi
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      exact hi.1
    refine ⟨hu, ?_, ?_⟩
    · intro i hi
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      exact hi.2
    · intro i hi
      rw [hu.testBit_sub, Nat.testBit_and, Bool.and_eq_true] at hi
      have hlt : i < u + v := by
        by_contra! hge
        have hpow : u < 2 ^ i := (show u ≤ i by omega).trans_lt Nat.lt_two_pow_self
        exact Bool.false_ne_true ((Nat.testBit_lt_two_pow hpow).symm.trans hi.1)
      rw [Nat.testBit_two_pow_sub_succ hv]
      simpa [hlt, hi.1] using hi.2
  · rintro ⟨hu, hv', hr⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Bool.eq_iff_iff, Bool.and_eq_true]
    refine ⟨?_, fun hi => ⟨hu i hi, hv' i hi⟩⟩
    rintro ⟨hi, hj⟩
    by_contra hn
    have he := hr i (by simp [hu.testBit_sub, hi, hn])
    simp [Nat.testBit_two_pow_sub_succ hv, hj] at he

variable {α : Type} [Finite α]

theorem bitAndGraph {f g : (α → ℕ) → ℕ} (hf : FiniteGraph f) (hg : FiniteGraph g) :
    FiniteGraph (fun x => f x &&& g x) := by
  have u := Dioph.reindex_diophFn some (finiteGraph_iff.mp hf)
  have v := Dioph.reindex_diophFn some (finiteGraph_iff.mp hg)
  have w := Dioph.proj_dioph (α := Option α) none
  have mask := Dioph.sub_dioph (Dioph.pow_dioph (Dioph.const_dioph 2) (Dioph.add_dioph u v))
    (Dioph.add_dioph v (Dioph.const_dioph 1))
  have inc {a b : (Option α → ℕ) → ℕ} (ha : Dioph.DiophFn a) (hb : Dioph.DiophFn b) :
      Dioph {x | BitIncluded (a x) (b x)} :=
    finiteDioph_iff.mp (bitIncludedDioph (finiteGraph_iff.mpr ha) (finiteGraph_iff.mpr hb))
  unfold FiniteGraph
  simp_rw [bitAnd_eq_iff]
  exact finiteDioph_iff.mpr ((inc w u).inter ((inc w v).inter (inc (Dioph.sub_dioph u w) mask)))

theorem digitTests (i j : α) :
    FiniteGraph (fun x => x i ^ x j) ∧
    FiniteGraph (fun x => (x i).choose (x j)) ∧
    FiniteDioph {x | BitIncluded (x i) (x j)} ∧
    FiniteGraph (fun x => x i &&& x j) := by
  have proj (k : α) := finiteGraph_iff.mpr (Dioph.proj_dioph k)
  exact ⟨powerGraph i j, chooseGraph (proj i) (proj j),
    bitIncludedDioph (proj i) (proj j), bitAndGraph (proj i) (proj j)⟩

end PC2D1.FND05
