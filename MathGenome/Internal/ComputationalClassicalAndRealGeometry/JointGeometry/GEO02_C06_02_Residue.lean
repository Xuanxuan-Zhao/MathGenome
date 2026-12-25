import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_01_Sides
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_02_Residue
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO02_C06_02_Residue

open Filter Polynomial SignType
open scoped Topology
open JointGeometry.GEO02_IndexDefs
open JointGeometry.GEO02_C06_01_Sides

open private sign_eventually_of_tendsto endpointFilter_real_le_nhds endpointFilter_real_neBot
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_01_Sides

private theorem localIndex_eq_zero_of_no_pole {A B : ℝ[X]} {r : ℝ} (hB : B ≠ 0)
    (h : ¬ (A ≠ 0 ∧ A.rootMultiplicity r < B.rootMultiplicity r)) :
    localIndex A B r = 0 := by
  have hr : infinitySign A B (𝓝[>] r) = 0 :=
    not_ne_iff.mp (mt (quotient_pole_iff A B r true hB).mp h)
  simp [Specs.JointGeometry.GEO02_IndexDefs.localIndex, hr]

/-- Compute the local index after the repeated linear factor has been canceled. -/
private theorem localIndex_simple_pole {N U : ℝ[X]} {r q : ℝ}
    (hU : U.eval r ≠ 0) (hN : sign (N.eval r) = sign q * sign (U.eval r)) :
    localIndex N ((X - C r) * U) r = (sign q : ℤ) := by
  let B := (X - C r) * U
  have hB : B ≠ 0 := mul_ne_zero (X_sub_C_ne_zero r) (fun h => hU (by simp [h]))
  have hBmul : B.rootMultiplicity r = 1 := by
    rw [rootMultiplicity_mul hB, rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero hU,
      add_zero]
  have hUsq : sign (U.eval r) * sign (U.eval r) = 1 := by
    rcases lt_or_gt_of_ne hU with hn | hp
    · rw [sign_neg hn]
      decide
    · rw [sign_pos hp, one_mul]
  by_cases hq : q = 0
  · have hn : N.IsRoot r := sign_eq_zero_iff.mp (by simpa [hq] using hN)
    rw [hq, sign_zero, coe_zero]
    apply localIndex_eq_zero_of_no_pole hB
    intro ⟨hn0, hlt⟩
    exact (not_lt_of_ge ((rootMultiplicity_pos hn0).mpr hn)) (hBmul ▸ hlt)
  · have hNr : N.eval r ≠ 0 := by
      intro hz
      have he := congrArg (· * sign (U.eval r)) hN
      rw [hz, sign_zero, zero_mul, mul_assoc, hUsq, mul_one] at he
      exact hq (sign_eq_zero_iff.mp he.symm)
    have hpole : N ≠ 0 ∧ N.rootMultiplicity r < B.rootMultiplicity r :=
      ⟨fun h => hNr (by simp [h]), by rw [rootMultiplicity_eq_zero hNr, hBmul]; exact Nat.zero_lt_one⟩
    have hinf (right : Bool) :
        infinitySign N B (endpointFilter right (r : EReal)) =
          ((if right then 1 else -1 : SignType) * sign q : SignType) := by
      let l := endpointFilter right (r : EReal)
      let s : SignType := if right then 1 else -1
      have : l.NeBot := endpointFilter_real_neBot right r
      have hl : l ≤ 𝓝 r := endpointFilter_real_le_nhds right r
      have hne := sign_eventually_of_tendsto (N.continuous.continuousAt.mono_left hl) hNr
      have hue := sign_eventually_of_tendsto (U.continuous.continuousAt.mono_left hl) hU
      have hlin : ∀ᶠ x in l, sign (x - r) = s := by
        cases right
        · exact Eventually.mono (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] r, x < r)
            fun _ hx => sign_neg (sub_neg.mpr hx)
        · exact Eventually.mono (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] r, r < x)
            fun _ hx => sign_pos (sub_pos.mpr hx)
      have hbe : ∀ᶠ x in l, sign (B.eval x) = s * sign (U.eval r) := by
        filter_upwards [hlin, hue] with x hx hu
        simp only [B, eval_mul, eval_sub, eval_X, eval_C, sign_mul, hx, hu]
      have hsignN := eventualSign_of_eventually_sign N l (sign (N.eval r)) hne
      have hsignB := eventualSign_of_eventually_sign B l (s * sign (U.eval r)) hbe
      change eventualSign N l = sign (N.eval r) at hsignN
      change eventualSign B l = s * sign (U.eval r) at hsignB
      have hform := quotient_infinitySign N B r right hB
      change infinitySign N B l = ↑(s * sign q)
      change infinitySign N B l =
        if _ then ((eventualSign N l * eventualSign B l : SignType) : ℤ) else 0 at hform
      rw [hform, ite_eq_left hpole, hsignN, hsignB, hN]
      congr 1
      calc
        (sign q * sign (U.eval r)) * (s * sign (U.eval r)) =
            (s * sign q) * (sign (U.eval r) * sign (U.eval r)) := by ac_rfl
        _ = s * sign q := by rw [hUsq, mul_one]
    have hr : infinitySign N B (𝓝[>] r) = (sign q : ℤ) := by
      have h := hinf true
      change infinitySign N B (𝓝[>] r) = _ at h
      simpa using h
    have hl : infinitySign N B (𝓝[<] r) = ((-sign q : SignType) : ℤ) := by
      have h := hinf false
      change infinitySign N B (𝓝[<] r) = _ at h
      simpa using h
    change localIndex N B r = _
    delta JointGeometry.GEO02_IndexDefs.localIndex Specs.JointGeometry.GEO02_IndexDefs.localIndex
    dsimp only
    change (if infinitySign N B (𝓝[>] r) ≠ 0 ∧ infinitySign N B (𝓝[<] r) ≠ 0 then
      (infinitySign N B (𝓝[>] r) - infinitySign N B (𝓝[<] r)) / 2 else 0) = _
    rw [hr, hl]
    have hqs : sign q ≠ 0 := fun h => hq (sign_eq_zero_iff.mp h)
    cases hs : sign q <;> simp_all

theorem localIndex_mul_derivative :
    Specs.JointGeometry.GEO02_C06_02_Residue.LocalIndexMulDerivative := by
  intro P Q r hP
  by_cases hr : P.eval r = 0
  · rw [ite_eq_left hr]
    let L := X - C r
    let U := P /ₘ L ^ P.rootMultiplicity r
    have hU : U.eval r ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero r hP
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hP).mpr hr).ne'
    have hfac : L ^ (k + 1) * U = P := by
      change P.rootMultiplicity r = k + 1 at hk
      rw [← hk]
      exact P.pow_mul_divByMonic_rootMultiplicity_eq r
    -- Cancel L^k in the weighted derivative quotient. The term with U.derivative
    -- has a factor L in the remaining numerator and vanishes at r.
    let N := Q * (C ((k + 1 : ℕ) : ℝ) * U + L * U.derivative)
    have hnum : Q * P.derivative = L ^ k * N := by
      rw [← hfac, derivative_mul]
      change Q * (derivative (L ^ (k + 1)) * U + L ^ (k + 1) * U.derivative) = _
      rw [derivative_X_sub_C_pow, Nat.add_sub_cancel, pow_succ]
      dsimp only [N]
      ring
    have hden : P = L ^ k * (L * U) := by
      calc
        P = L ^ (k + 1) * U := hfac.symm
        _ = _ := by rw [pow_succ, mul_assoc]
    have hLU : L * U ≠ 0 := mul_ne_zero (X_sub_C_ne_zero r) (fun h => hU (by simp [h]))
    rw [hnum, hden, localIndex_cancel N (L * U) (L ^ k) r hLU
      (pow_ne_zero _ (X_sub_C_ne_zero r))]
    apply localIndex_simple_pole hU
    have hm : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have he : N.eval r = Q.eval r * (((k + 1 : ℕ) : ℝ) * U.eval r) := by simp [N, L]
    rw [he, sign_mul, sign_mul, sign_pos hm, one_mul]
  · rw [ite_eq_right hr]
    apply localIndex_eq_zero_of_no_pole hP
    rw [rootMultiplicity_eq_zero hr]
    exact fun h => Nat.not_lt_zero _ h.2

end JointGeometry.GEO02_C06_02_Residue
