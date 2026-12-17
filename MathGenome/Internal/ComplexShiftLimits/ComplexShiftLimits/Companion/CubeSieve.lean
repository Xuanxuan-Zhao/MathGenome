import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeSieve
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeSieveWeights
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeWindows
import Mathlib.RingTheory.Int.Basic
import Batteries.Tactic.OpenPrivate

open scoped BigOperators Classical
open Finset
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (intervalCubes position)
open LocalUniformity.SieveWeightSpec (primeProduct sieveDivisors)

namespace ComplexShiftLimits.Companion.CubeSieve

open CubeSieveDensitySpec CubeSieveSpec

open private primeProduct_squarefree
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SieveWeights

noncomputable section

def primeCubeCount : primeCubeCountType := primeCubeCountValue

/-- The same box coordinates used for the divisibility counts. -/
private abbrev BoxIndex (s P : ℕ) := Fin P × (Fin s → Fin (2 * P + 1))

private def base {s P : ℕ} (c : BoxIndex s P) : ℤ := (P : ℤ) + 1 + c.1.val

private def step {s P : ℕ} (c : BoxIndex s P) (j : Fin s) : ℤ := (c.2 j).val - (P : ℤ)

private def IsPrimeCube {s P : ℕ} (c : BoxIndex s P) : Prop :=
  ∀ ω : CubeVertex s,
    let v := position (base c) (step c) ω
    (P : ℤ) < v ∧ v ≤ 2 * (P : ℤ) ∧ v.natAbs.Prime

private theorem prime_count_eq_box (s P : ℕ) :
    primeCubeCountValue s P =
      (Finset.univ.filter (IsPrimeCube (s := s) (P := P))).card := by
  classical
  have hmem (z : ℤ × (Fin s → ℤ)) :
      z ∈ (intervalCubes s ⟨(P : ℝ), (P : ℝ)⟩).filter
        (fun c => ∀ ω : CubeVertex s, (position c.1 c.2 ω).natAbs.Prime) ↔
      ∀ ω : CubeVertex s,
        (P : ℤ) < position z.1 z.2 ω ∧ position z.1 z.2 ω ≤ 2 * (P : ℤ) ∧
          (position z.1 z.2 ω).natAbs.Prime := by
    rw [Finset.mem_filter, CubeWindows.mem_realWindowCubes, ← forall_and]
    refine forall_congr' fun ω => ?_
    rw [two_mul]
    norm_cast
    tauto
  unfold primeCubeCountValue
  symm
  refine Finset.card_bij (fun c _ => (base c, step c)) ?_ ?_ ?_
  · intro c hc
    exact (hmem _).mpr (Finset.mem_filter.mp hc).2
  · intro c _ d _ heq
    apply Prod.ext
    · apply Fin.ext
      have hx := congrArg Prod.fst heq
      dsimp [base] at hx
      omega
    · funext j
      apply Fin.ext
      have hj := congrFun (congrArg Prod.snd heq) j
      dsimp [step] at hj
      omega
  · rintro ⟨x, h⟩ hz
    have hz' := (hmem (x, h)).mp hz
    have hx := hz' ∅
    simp only [position, Finset.sum_empty, add_zero] at hx
    have hh (j : Fin s) : (P : ℤ) < x + h j ∧ x + h j ≤ 2 * (P : ℤ) := by
      have hj := hz' {j}
      simp only [position, Finset.sum_singleton] at hj
      exact ⟨hj.1, hj.2.1⟩
    let c : BoxIndex s P :=
      (⟨(x - (P : ℤ) - 1).toNat, by omega⟩,
        fun j => ⟨(h j + (P : ℤ)).toNat, by have := hh j; omega⟩)
    have hbase : base c = x := by dsimp [base, c]; omega
    have hstep : step c = h := by
      funext j
      have := hh j
      dsimp [step, c]
      omega
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hbase hstep⟩
    simpa only [IsPrimeCube, hbase, hstep] using hz'

private theorem cutoff_le {P : ℕ} (hP : 0 < P) : cutoffValue P ≤ P := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (P : ℝ) ^ (1 / 10 : ℝ))).trans
    (Real.rpow_le_self_of_one_le hP' (by norm_num))

private theorem no_small_prime {s P p : ℕ} {c : BoxIndex s P}
    (hc : IsPrimeCube c) (hp : p.Prime) (hpP : p ≤ P) :
    ¬ (p : ℤ) ∣ productValue s (base c) (step c) := by
  classical
  intro hd
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  unfold productValue at hd
  obtain ⟨ω, _, hω⟩ := (hpZ.dvd_finsetProd_iff _).mp hd
  obtain ⟨hv, _, hprime⟩ := hc ω
  have hm := Int.natAbs_dvd_natAbs.mpr hω
  rw [Int.natAbs_natCast] at hm
  have he := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hm
  have hpos : 0 ≤ position (base c) (step c) ω :=
    (Int.natCast_nonneg P).trans hv.le
  rw [← Int.natAbs_of_nonneg hpos, ← he] at hv
  exact (not_lt_of_ge (by exact_mod_cast hpP : (p : ℤ) ≤ P)) hv

private theorem sieve_majorant {s P : ℕ} (hP : 0 < P)
    (α : ℕ → ℝ) (hone : α 1 = 1) (c : BoxIndex s P) :
    (if IsPrimeCube c then (1 : ℝ) else 0) ≤
      (∑ a ∈ moduliValue s P,
        if (a : ℤ) ∣ productValue s (base c) (step c) then α a else 0)^2 := by
  classical
  by_cases hc : IsPrimeCube c
  · rw [ite_eq_left hc]
    have h1 : 1 ∈ moduliValue s P := by
      rw [CubeSieveDensity.mem_moduli]
      refine ⟨squarefree_one, ?_, by simp⟩
      change 0 < ⌊(P : ℝ) ^ (1 / 10 : ℝ)⌋₊
      rw [Nat.floor_pos]
      exact Real.one_le_rpow (by exact_mod_cast hP) (by norm_num)
    rw [Finset.sum_eq_single_of_mem 1 h1, Nat.cast_one, ite_eq_left (one_dvd _), hone, one_pow]
    intro a ha ha1
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
    have ha' := (CubeSieveDensity.mem_moduli s P a).mp ha
    have hpP := (Nat.le_of_dvd (Nat.pos_of_ne_zero ha'.1.ne_zero) hpa).trans
      (ha'.2.1.trans (cutoff_le hP))
    exact ite_eq_right (fun hd => no_small_prime hc hp hpP ((Int.natCast_dvd_natCast.mpr hpa).trans hd))
  · rw [ite_eq_right hc]
    exact sq_nonneg _

private theorem sum_sieve_squares (s P : ℕ) (α : ℕ → ℝ) :
    (∑ c : BoxIndex s P, (∑ a ∈ moduliValue s P,
        if (a : ℤ) ∣ productValue s (base c) (step c) then α a else 0)^2) =
      ∑ a ∈ moduliValue s P, ∑ b ∈ moduliValue s P,
        α a * α b * (boxCountValue s P (a.lcm b) : ℝ) := by
  classical
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [boxCountValue, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  change (if (a : ℤ) ∣ productValue s (base c) (step c) then α a else 0) *
      (if (b : ℤ) ∣ productValue s (base c) (step c) then α b else 0) =
    (if (a.lcm b : ℤ) ∣ productValue s (base c) (step c) then α a * α b * (↑(1 : ℕ) : ℝ) else 0)
  simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Nat.lcm_dvd_iff]
  split_ifs <;> simp_all

theorem prime_cube_bound : primeCubeBoundStatement := by
  classical
  intro s hs
  obtain ⟨C, hC, hbox⟩ := CubeSieveDensity.box_estimate s
  refine ⟨C, hC, ?_⟩
  intro P hP
  obtain ⟨_, α, h_one, _, hα, hform⟩ := CubeSieveWeights.weights s P hs hP
  let D := moduliValue s P
  let R := cutoffValue P
  let V : ℝ := (P : ℝ) * (2 * (P : ℝ) + 1)^s
  have hcount : (primeCubeCountValue s P : ℝ) ≤
      ∑ a ∈ D, ∑ b ∈ D, α a * α b * (boxCountValue s P (a.lcm b) : ℝ) := by
    rw [← sum_sieve_squares]
    rw [prime_count_eq_box, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_le_sum fun c _ => by
      simpa only [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] using sieve_majorant hP α h_one c
  have hmem {a : ℕ} (ha : a ∈ D) :
      a ∣ primeProduct (2 * 2 ^ s) R ∧ a ≤ R :=
    LocalUniformity.SieveWeights.mem_sieveDivisors.mp (show a ∈ sieveDivisors _ _ from ha)
  have hsf := primeProduct_squarefree (2 * 2 ^ s) R
  have hcard : D.card ≤ R :=
    (Finset.card_le_card (t := Finset.Icc 1 R) (fun a ha =>
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hsf.ne_zero (hmem ha).1),
        (hmem ha).2⟩)).trans (by simp [Nat.card_Icc])
  have hpair (a b : ℕ) (ha : a ∈ D) (hb : b ∈ D) :
      α a * α b * ((boxCountValue s P (a.lcm b) : ℝ) - V * densityValue s (a.lcm b)) ≤
        C * (P : ℝ)^s * (R : ℝ)^4 := by
    have hab := hsf.squarefree_of_dvd (Nat.lcm_dvd (hmem ha).1 (hmem hb).1)
    have herr := hbox P (a.lcm b) hP hab
    have haR : (a : ℝ) ≤ R := by exact_mod_cast (hmem ha).2
    have hbR : (b : ℝ) ≤ R := by exact_mod_cast (hmem hb).2
    have habR : (a.lcm b : ℝ) ≤ (R : ℝ)^2 := by
      calc
        (a.lcm b : ℝ) ≤ (a : ℝ) * b := by
          exact_mod_cast Nat.lcm_le_mul
            (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hsf.ne_zero (hmem ha).1))
            (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hsf.ne_zero (hmem hb).1))
        _ ≤ (R : ℝ)^2 := by rw [sq]; gcongr
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (R : ℝ) * R * (C * (P : ℝ)^s * (R : ℝ)^2) := by
        gcongr
        · exact (hα a).trans haR
        · exact (hα b).trans hbR
        · exact herr.trans (by gcongr)
      _ = _ := by ring
  have hmain :
      (∑ a ∈ D, ∑ b ∈ D, α a * α b * (V * densityValue s (a.lcm b))) =
        V / truncatedValue s P := by
    rw [div_eq_mul_inv, ← hform, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  apply hcount.trans
  rw [← sub_le_iff_le_add', ← hmain, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ _a ∈ D, ∑ _b ∈ D, C * (P : ℝ)^s * (R : ℝ)^4 :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpair a b ha hb
    _ ≤ C * (P : ℝ)^s * ((P : ℝ) ^ (1 / 10 : ℝ))^6 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hR : (R : ℝ) ≤ (P : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
      have hcard' : (D.card : ℝ) ≤ R := by exact_mod_cast hcard
      calc
        _ ≤ (R : ℝ) * ((R : ℝ) * (C * (P : ℝ)^s * (R : ℝ)^4)) := by gcongr
        _ = C * (P : ℝ)^s * (R : ℝ)^6 := by ring
        _ ≤ _ := by gcongr

end

end ComplexShiftLimits.Companion.CubeSieve
