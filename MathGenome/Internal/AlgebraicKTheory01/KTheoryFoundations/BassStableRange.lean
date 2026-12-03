import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic

/-! Right unimodular rows and the Bass stable range of a unital ring. -/

namespace KTheoryFoundations

/-- A row is right unimodular if a right linear combination of its entries is one. -/
def RightUnimodular {R : Type*} [Ring R] {m : ℕ} (a : Fin m → R) : Prop :=
  ∃ b : Fin m → R, ∑ i, a i * b i = 1

/-- Bass's condition Sₘ for shortening a right unimodular row by its last entry. -/
def BassStableRange (R : Type*) [Ring R] (m : ℕ) : Prop :=
  ∀ (a : Fin m → R) (c : R), RightUnimodular (Fin.snoc a c) →
    ∃ t : Fin m → R, RightUnimodular (fun i => a i + c * t i)

/-- The least shortening index, with value ∞ if there is no such index. -/
noncomputable def bassStableRank (R : Type*) [Ring R] : ℕ∞ :=
  ⨅ m : {m : ℕ // BassStableRange R m}, (m.val : ℕ∞)

variable {R : Type*} [Ring R]

theorem rightUnimodular_snoc_iff {m : ℕ} {a : Fin m → R} {c : R} :
    RightUnimodular (Fin.snoc a c) ↔
      ∃ (b : Fin m → R) (d : R), (∑ i, a i * b i) + c * d = 1 := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨Fin.init b, b (Fin.last m), ?_⟩
    simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init] using hb
  · rintro ⟨b, d, hb⟩
    refine ⟨Fin.snoc b d, ?_⟩
    simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hb

private theorem bassStableRange_succ {m : ℕ} (hm : BassStableRange R m) :
    BassStableRange R (m + 1) := by
  intro a c ha
  obtain ⟨b, d, hb⟩ := rightUnimodular_snoc_iff.mp ha
  rw [Fin.sum_univ_castSucc, add_assoc] at hb
  -- Combine the last two terms of the original unimodularity witness.
  let tail := a (Fin.last m) * b (Fin.last m) + c * d
  have htail : RightUnimodular (Fin.snoc (Fin.init a) tail) :=
    rightUnimodular_snoc_iff.mpr ⟨Fin.init b, 1, by simpa only [tail, mul_one, Fin.init] using hb⟩
  obtain ⟨t, u, hu⟩ := hm _ _ htail
  -- The term involving the retained entry goes into its witness coefficient.
  let v : R := ∑ i : Fin m, (b (Fin.last m) * t i) * u i
  refine ⟨Fin.snoc (fun i => d * t i) 0, Fin.snoc u v, ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
  calc
    _ = ∑ i : Fin m, (Fin.init a i + tail * t i) * u i := by
      simp only [v, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.init, tail, add_mul, mul_assoc, add_assoc, add_left_comm, add_comm]
    _ = 1 := hu

theorem bassStableRange_mono {m n : ℕ} (hmn : m ≤ n) (hm : BassStableRange R m) :
    BassStableRange R n := by
  induction hmn with
  | refl => exact hm
  | step _ ih => exact bassStableRange_succ ih

theorem bassStableRank_eq_natCast_iff {s : ℕ} :
    bassStableRank R = (s : ℕ∞) ↔
      BassStableRange R s ∧ ∀ m : ℕ, BassStableRange R m → s ≤ m := by
  rw [bassStableRank, ENat.iInf_eq_natCast_iff]
  simp only [ENat.natCast_inj, ENat.natCast_le_natCast]
  constructor
  · rintro ⟨⟨⟨m, hm⟩, rfl⟩, hmin⟩
    exact ⟨hm, fun n hn => hmin ⟨n, hn⟩⟩
  · rintro ⟨hs, hmin⟩
    exact ⟨⟨⟨s, hs⟩, rfl⟩, fun n => hmin n.val n.property⟩

theorem bassStableRank_eq_top_iff :
    bassStableRank R = ⊤ ↔ ∀ m : ℕ, ¬ BassStableRange R m := by
  rw [bassStableRank, ENat.iInf_natCast_eq_top]
  exact ⟨fun h m hm => h.false ⟨m, hm⟩, fun h => ⟨fun m => h m.val m.property⟩⟩

theorem bassStableRank_le_iff {s : ℕ} :
    bassStableRank R ≤ (s : ℕ∞) ↔ BassStableRange R s := by
  constructor
  · intro hs
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top s) hs)
    exact bassStableRange_mono (ENat.natCast_le_natCast.mp (hm.le.trans hs))
      (bassStableRank_eq_natCast_iff.mp hm.symm).1
  · intro hs
    exact iInf_le (fun m : {m : ℕ // BassStableRange R m} => (m.val : ℕ∞)) ⟨s, hs⟩

end KTheoryFoundations
