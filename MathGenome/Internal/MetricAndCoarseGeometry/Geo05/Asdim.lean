import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Asdim

open scoped ENNReal

namespace Geo05

universe u

/-- The extended distance between two sets, with value infinity for an empty set. -/
noncomputable abbrev setEDist (X : Type u) [MetricSpace X] (s t : Set X) : ℝ≥0∞ :=
  Specs.Geo05.setEDist X s t

/-- The asymptotic dimension of a metric space is at most `n`. -/
abbrev AsdimLE (X : Type u) [MetricSpace X] (n : ℕ) : Prop :=
  Specs.Geo05.AsdimLE X n

/-- The asymptotic dimension as an extended natural number. -/
noncomputable abbrev asdim (X : Type u) [MetricSpace X] : ℕ∞ :=
  Specs.Geo05.asdim X

variable {X : Type u} [MetricSpace X]

theorem setEDist_gt_iff {s t : Set X} {R : ℝ} (hR : 0 ≤ R) :
    ENNReal.ofReal R < setEDist X s t ↔
      ∃ S : ℝ, R < S ∧ ∀ x ∈ s, ∀ y ∈ t, S ≤ dist x y := by
  constructor
  · intro h
    obtain ⟨q, hRq, hq⟩ := exists_between h
    have hqReal : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal (ne_top_of_lt hq)
    refine ⟨q.toReal, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR).mp ?_, ?_⟩
    · rwa [hqReal]
    · intro x hx y hy
      have hd : setEDist X s t ≤ edist x y :=
        iInf_le_of_le (⟨x, hx⟩ : s) (iInf_le (fun z : t => edist x (z : X)) ⟨y, hy⟩)
      apply (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp
      rw [hqReal, ← edist_dist]
      exact hq.le.trans hd
  · rintro ⟨S, hRS, hS⟩
    have hbound : ENNReal.ofReal S ≤ setEDist X s t := by
      refine le_iInf fun x => le_iInf fun y => ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hS x x.property y y.property)
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR).mpr hRS).trans_le hbound

theorem asdimLE_mono : Monotone (AsdimLE X) := by
  intro n m hnm hn R hR
  obtain ⟨families, B, hcover, hdiam, hsep⟩ := hn R hR
  let padded (i : Fin (m + 1)) : Set (Set X) :=
    if hi : i.val < n + 1 then families ⟨i.val, hi⟩ else ∅
  refine ⟨padded, B, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, s, hs, hx⟩ := hcover x
    refine ⟨Fin.castLE (Nat.succ_le_succ hnm) i, s, ?_, hx⟩
    simpa [padded, Fin.castLE, i.isLt] using hs
  · intro i s hs
    by_cases hi : i.val < n + 1
    · exact hdiam ⟨i.val, hi⟩ s (by simpa [padded, hi] using hs)
    · simp [padded, hi] at hs
  · intro i s hs t ht hst
    by_cases hi : i.val < n + 1
    · exact hsep ⟨i.val, hi⟩ s (by simpa [padded, hi] using hs)
        t (by simpa [padded, hi] using ht) hst
    · simp [padded, hi] at hs

theorem asdim_le_iff {n : ℕ} : asdim X ≤ (n : ℕ∞) ↔ AsdimLE X n := by
  classical
  by_cases h : ∃ k, AsdimLE X k
  · change (if h' : ∃ k, AsdimLE X k then (Nat.find h' : ℕ∞) else ⊤) ≤
      (n : ℕ∞) ↔ AsdimLE X n
    rw [dite_eq_left h, ENat.natCast_le_natCast]
    exact ⟨fun hle => asdimLE_mono hle (Nat.find_spec h), Nat.find_min' h⟩
  · have h' : ¬ AsdimLE X n := fun hn => h ⟨n, hn⟩
    simp [Specs.Geo05.asdim, h, h']

theorem asdim_eq_top_iff : asdim X = ⊤ ↔ ∀ n, ¬ AsdimLE X n := by
  classical
  by_cases h : ∃ n, AsdimLE X n
  · obtain ⟨n, hn⟩ := h
    refine ⟨fun htop => ?_, fun hnone => (hnone n hn).elim⟩
    have hle := (asdim_le_iff (X := X)).2 hn
    simp [htop] at hle
  · have hnone (n : ℕ) : ¬ AsdimLE X n := fun hn => h ⟨n, hn⟩
    simp [Specs.Geo05.asdim, hnone]

theorem asdim_eq_one_iff : asdim X = 1 ↔ AsdimLE X 1 ∧ ¬ AsdimLE X 0 := by
  have hleOne : asdim X ≤ 1 ↔ AsdimLE X 1 := asdim_le_iff
  have hleZero : asdim X ≤ 0 ↔ AsdimLE X 0 := asdim_le_iff
  constructor
  · intro h
    have h01 : (0 : ℕ∞) < 1 := ENat.natCast_lt_natCast.mpr Nat.zero_lt_one
    simpa [h, ← hleOne, ← hleZero] using h01
  · rintro ⟨hOne, hZero⟩
    refine le_antisymm (hleOne.mpr hOne) (le_of_not_gt fun hlt => hZero (hleZero.mp ?_))
    classical
    have h : ∃ n, AsdimLE X n := ⟨1, hOne⟩
    change (if h' : ∃ n, AsdimLE X n then (Nat.find h' : ℕ∞) else ⊤) < 1 at hlt
    rw [dite_eq_left h] at hlt
    have hfind : Nat.find h < 1 := ENat.natCast_lt_natCast.mp hlt
    apply hleZero.mpr
    exact asdimLE_mono (Nat.le_of_lt_succ hfind) (Nat.find_spec h)

end Geo05
