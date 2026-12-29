import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D07.U156.Main
import MathGenome.Internal.D07.Ch10.IrreducibleNonprime

namespace NotesR057.D07.U156

open Specs.D07.Ch10.IrreducibleNonprime D07.Ch10.IrreducibleNonprime
open Zsqrtd (norm)

/-- R057-D07-156. Multiplicativity sends divisors to divisors. -/
private theorem normDvd {a b : R} (h : a ∣ b) : norm a ∣ norm b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨norm c, normMultiplicative a c⟩

/-- R057-D07-156. The coordinate bounds leave only squares 7 and 12 to test. -/
private theorem normNeTwelve (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 12 := by
  intro h
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
  have ha : -3 ≤ a ∧ a ≤ 3 := by constructor <;> nlinarith [sq_nonneg b]
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨hb₁, hb₂⟩ := hb
  interval_cases b <;> interval_cases a <;> norm_num at h

/-- R057-D07-156. The universal property would force an impossible norm. -/
theorem noGcd : Specs.NotesR057.D07.U156.NoGcd := by
  let w : R := Zsqrtd.sqrtd
  rintro ⟨g, hx, hy, greatest⟩
  have htwo : (2 : R) ∣ g :=
    greatest 2 ⟨3, by norm_num⟩ (dvd_mul_right _ _)
  have hsum : 1 + w ∣ g :=
    greatest (1 + w) ⟨1 - w, by rfl⟩ (dvd_mul_left _ _)
  have h4 : (4 : ℤ) ∣ norm g := normDvd htwo
  have h6 : (6 : ℤ) ∣ norm g := normDvd hsum
  have h36 : norm g ∣ 36 := normDvd hx
  have h24 : norm g ∣ 24 := normDvd hy
  have h12 : norm g ∣ 12 := dvd_sub h36 h24
  have upper := Int.le_of_dvd (by decide : (0 : ℤ) < 12) h12
  have lower := normNonnegativeAndZero.1 g
  have hn : norm g ≠ 0 := by
    intro hz
    rw [hz] at h12
    norm_num at h12
  have heq : norm g = 12 := by omega
  exact normNeTwelve g.re g.im ((normFormula g.re g.im).symm.trans heq)

end NotesR057.D07.U156
