import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.CutRecursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FourVolumes.AN01

theorem cutRecursion : Specs.FourVolumes.AN01.CutRecursion := by
  classical
  intro L a b down ha hb
  let step (p : ℚ × ℚ) :=
    let m := (p.1 + p.2) / 2
    if m ∈ L then (m, p.2) else (p.1, m)
  let p : ℕ → ℚ × ℚ := Nat.rec (a, b) (fun _ prev => step prev)
  let l (n : ℕ) := (p n).1
  let u (n : ℕ) := (p n).2
  let m (n : ℕ) := (l n + u n) / 2
  have rule (n : ℕ) :
      (m n ∈ L → l (n+1) = m n ∧ u (n+1) = u n) ∧
      (m n ∉ L → l (n+1) = l n ∧ u (n+1) = m n) := by
    have e : p (n+1) = if m n ∈ L then (m n, u n) else (l n, m n) := rfl
    constructor <;> intro h <;> simp [l, u, e, h]
  have inv (n : ℕ) : l n ∈ L ∧ u n ∉ L ∧
      u n - l n = (1/2 : ℚ)^n * (b - a) := by
    induction n with
    | zero =>
      exact ⟨ha, hb, by rw [pow_zero, one_mul]; rfl⟩
    | succ n ih =>
      obtain ⟨hl, hu, len⟩ := ih
      have len' : (1/2 : ℚ)^(n+1) * (b - a) = (u n - l n) / 2 := by
        rw [len, pow_succ]
        ring
      rw [len']
      by_cases h : m n ∈ L
      · rw [(rule n).1 h |>.1, (rule n).1 h |>.2]
        exact ⟨h, hu, by unfold m; ring⟩
      · rw [(rule n).2 h |>.1, (rule n).2 h |>.2]
        exact ⟨hl, h, by unfold m; ring⟩
  refine ⟨l, u, rfl, rfl, fun n => ?_⟩
  obtain ⟨hl, hu, len⟩ := inv n
  have lt : l n < u n := by
    rcases lt_trichotomy (l n) (u n) with h | h | h
    · exact h
    · exact (hu (h ▸ hl)).elim
    · exact (hu (down hl h)).elim
  refine ⟨hl, hu, lt, ?_, ?_, len, rule n⟩
  · by_cases h : m n ∈ L
    · rw [(rule n).1 h |>.1]
      unfold m
      linarith
    · exact ((rule n).2 h).1.ge
  · by_cases h : m n ∈ L
    · exact ((rule n).1 h).2.le
    · rw [(rule n).2 h |>.2]
      unfold m
      linarith

end FourVolumes.AN01
