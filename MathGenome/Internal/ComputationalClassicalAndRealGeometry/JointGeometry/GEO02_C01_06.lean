import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_06_Stop
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Abs

namespace JointGeometry.RationalReconstruction

/-- Bounded rational reconstruction by extended Euclidean division. -/
def reconstruct : ReconstructType := fun M A B u =>
  let p := stopRows M A (u % M)
  let q := Rat.divInt p.2.1 p.2.2
  if IsReconstruction M A B u q then some q else none

private theorem cross_eq {M A B u a b r t : ℤ} (hM : 2 * A * B < M)
    (ha : |a| ≤ A) (hr : |r| ≤ A) (hb : |b| ≤ B) (ht : |t| ≤ B)
    (hab : a ≡ u * b [ZMOD M]) (hrt : r ≡ u * t [ZMOD M]) :
    a * t = r * b := by
  have hd : M ∣ a * t - r * b := by
    apply Int.modEq_zero_iff_dvd.mp
    have hcancel : u * b * t - u * t * b = 0 := by ring
    simpa only [hcancel] using (hab.mul_right t).sub (hrt.mul_right b)
  have hat : |a * t| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul ha ht (abs_nonneg _) ((abs_nonneg a).trans ha)
  have hrb : |r * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul hr hb (abs_nonneg _) ((abs_nonneg r).trans hr)
  have hbound : |a * t - r * b| ≤ 2 * A * B := by
    have htriangle := abs_sub_le (a * t) 0 (r * b)
    simp only [sub_zero, zero_sub, abs_neg] at htriangle
    nlinarith only [htriangle, hat, hrb]
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (hbound.trans_lt hM))

theorem reconstructionUnique : ReconstructionUniqueSpec := by
  intro M A B u _ _ hM q q' hq hq'
  obtain ⟨ha, _, hb, _, hcongr⟩ := hq
  obtain ⟨ha', _, hb', _, hcongr'⟩ := hq'
  apply Rat.eq_iff_mul_eq_mul.mpr
  exact cross_eq hM ha ha'
    (by simpa only [abs_of_nonneg (Int.natCast_nonneg q.den)] using hb)
    (by simpa only [abs_of_nonneg (Int.natCast_nonneg q'.den)] using hb')
    hcongr hcongr'

theorem reconstructionCorrect :
    ∀ M A B u : ℤ, 0 < A → 0 < B → 2 * A * B < M →
      (∀ q : ℚ, reconstruct M A B u = some q ↔ IsReconstruction M A B u q) ∧
      (reconstruct M A B u = none ↔ ¬ ∃ q : ℚ, IsReconstruction M A B u q) := by
  intro M A B u hA hB hM
  have hAM : A < M := by
    have hAB : A ≤ A * B := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show 1 ≤ B by omega) hA.le
    have hABpos := mul_pos hA hB
    nlinarith only [hAB, hABpos, hM]
  have hMpos := hA.trans hAM
  let v := u % M
  have hv : 0 ≤ v := Int.emod_nonneg _ hMpos.ne'
  have hvM : v < M := Int.emod_lt_of_pos _ hMpos
  have hvu : v ≡ u [ZMOD M] := Int.mod_modEq u M
  obtain ⟨n, _, _, hstop, hr0, hrA, _, ht0, hden⟩ := firstStop M A v hA hAM hv hvM
  let p := stopRowsSpec M A v
  let q₀ := Rat.divInt p.2.1 p.2.2
  have hp : p = rowsAt M A v n := hstop
  obtain ⟨_, _, _, hspan, _, _, _, _⟩ := adjacentRows M A v hA hAM hv hvM n
  have hrow : p.2.1 ≡ v * p.2.2 [ZMOD M] := by
    rw [hp]
    exact (hspan _ _).mpr ⟨0, 1, by simp, by simp⟩
  have candidate_eq (q : ℚ) (hq : IsReconstruction M A B u q) : q = q₀ := by
    obtain ⟨ha, hbpos, hb, _, hcongr⟩ := hq
    have hb0 : 0 < (q.den : ℤ) := lt_of_lt_of_le Int.zero_lt_one hbpos
    have hqv := hcongr.trans ((hvu.mul_right (q.den : ℤ)).symm)
    have htB : |p.2.2| ≤ B := by
      rw [hp]
      exact (hden _ _ hqv ha hb0).trans hb
    have hr : |p.2.1| ≤ A := by
      rw [hp, abs_of_nonneg hr0]
      exact hrA
    have hc := cross_eq hM ha hr (by simpa only [abs_of_pos hb0] using hb) htB hqv hrow
    rw [← Rat.num_divInt_den q]
    exact (Rat.divInt_eq_divInt_iff hb0.ne' (hp ▸ ht0)).mpr hc
  have hsuccess (q : ℚ) : reconstruct M A B u = some q ↔ IsReconstruction M A B u q := by
    change (if IsReconstruction M A B u q₀ then some q₀ else none) = some q ↔ _
    constructor
    · intro h
      split at h
      · cases h
        assumption
      · contradiction
    · intro h
      rw [← candidate_eq q h, ite_eq_left h]
  refine ⟨hsuccess, ?_⟩
  constructor
  · intro hnone
    rintro ⟨q, hq⟩
    have hs := (hsuccess q).mpr hq
    rw [hnone] at hs
    contradiction
  · intro hn
    cases h : reconstruct M A B u with
    | none => rfl
    | some q => exact (hn ⟨q, (hsuccess q).mp h⟩).elim

end JointGeometry.RationalReconstruction
