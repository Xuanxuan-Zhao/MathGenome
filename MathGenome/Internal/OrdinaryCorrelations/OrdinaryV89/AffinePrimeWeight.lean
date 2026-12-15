import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePrimeWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeWeight

open scoped BigOperators
open LocalUniformity

namespace OrdinaryV89.AffinePrimeWeight

open private primeCubeProportion primeCubeProportion_le cutoff_le from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeWeight

private theorem primeBand_eq (P : ℕ) :
    GramSpec.primeBand (P : ℝ) false true = primeBand P := by
  ext p
  have hmem : p ∈ primesUpTo (2 * (P : ℝ)) ↔ p.Prime ∧ (p : ℝ) ≤ 2 * (P : ℝ) :=
    mem_primesUpTo _ _
  simp only [GramSpec.primeBand, Finset.mem_filter, hmem, Bool.false_eq_true,
    ↓reduceIte, primeBand, Finset.mem_Ioc]
  norm_cast
  tauto

private theorem primeBand_ratio {c : ℝ} (hc : 0 < c) {P M : ℕ} (hP : 3 ≤ P)
    (hPM : P ≤ M) (hcount : c * ((P : ℝ) / Real.log (P : ℝ)) ≤ primeBandCount P) :
    (P : ℝ) / (primeBandCount P : ℝ) ≤ c⁻¹ * Real.log (M : ℝ) := by
  have hP' : (1 : ℝ) < P := by exact_mod_cast (by omega : 1 < P)
  have hPpos : 0 < (P : ℝ) := by linarith
  have hlog := Real.log_pos hP'
  have hmass : 0 < c * ((P : ℝ) / Real.log (P : ℝ)) := by positivity
  calc
    _ ≤ (P : ℝ) / (c * ((P : ℝ) / Real.log (P : ℝ))) :=
      div_le_div_of_nonneg_left hPpos.le hmass hcount
    _ = c⁻¹ * Real.log (P : ℝ) := by field_simp
    _ ≤ c⁻¹ * Real.log (M : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.log_le_log hPpos (by exact_mod_cast hPM)) (by positivity)

private theorem cubeMean_le {s M P : ℕ} [NeZero M] {A : ℝ}
    (w : ZMod M → ℂ) (hsupp : ∀ q, q.val ∉ primeBand P → w q = 0)
    (hw : ∀ q, ‖w q‖ ≤ A) :
    (CubeSpec.groupCubeMean (j := s) (fun _ => w)).re ≤
      A ^ Fintype.card (CubeVertex s) * primeCubeProportion s M P := by
  classical
  let g (z : ZMod M × (Fin s → ZMod M)) : ℝ :=
    if ∀ ω : CubeVertex s, (CubeSpec.position z.1 z.2 ω).val ∈ primeBand P then 1 else 0
  have hnorm (ω : CubeVertex s) (t : ℂ) : ‖CubeSpec.conjugateAt ω t‖ = ‖t‖ := by
    simp [CubeSpec.conjugateAt, conjugate, apply_ite]
  have hterm (z : ZMod M × (Fin s → ZMod M)) :
      ‖CubeSpec.cornerProduct (fun _ => w) z.1 z.2‖ ≤
        A ^ Fintype.card (CubeVertex s) * g z := by
    rw [CubeSpec.cornerProduct, norm_prod]
    simp_rw [hnorm]
    by_cases hall : ∀ ω : CubeVertex s, (CubeSpec.position z.1 z.2 ω).val ∈ primeBand P
    · simp only [g, ite_eq_left hall, mul_one]
      calc
        _ ≤ ∏ _ω : CubeVertex s, A :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hw _)
        _ = _ := by simp
    · obtain ⟨ω, hω⟩ := not_forall.mp hall
      have hzero : (∏ ν : CubeVertex s, ‖w (CubeSpec.position z.1 z.2 ν)‖) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ω) (by rw [hsupp _ hω, norm_zero])
      simp [g, hall, hzero]
  have hre (z : ℂ) : z.re ≤ ‖z‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  unfold primeCubeProportion
  change (𝔼 z : ZMod M × (Fin s → ZMod M),
    CubeSpec.cornerProduct (fun _ => w) z.1 z.2).re ≤
      A ^ Fintype.card (CubeVertex s) * (𝔼 z, g z)
  rw [Finset.mul_expect]
  exact (hre _).trans ((RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le_expect fun z _ => hterm z))

theorem uniformBound : AffinePrimeWeightSpec.uniformBoundStatement := by
  intro l hl
  let s := l + 1
  let m := Fintype.card (CubeVertex s)
  obtain ⟨E, hE, hsieve⟩ := primeCubeProportion_le s
  obtain ⟨c, _, hc, _, hprimes⟩ := PrimeCounts.dyadicPrimesHalfOpen
  refine ⟨(c⁻¹ ^ m * (E + 1)) ^ ((2 ^ s : ℝ)⁻¹), by positivity, ?_⟩
  intro d _
  let D := Finset.univ.sup (fun j => (d j).natAbs)
  let a := 20 * (s + 1).factorial * (1 + D).factorial
  refine ⟨max 3 (a + 1), ?_⟩
  intro P hP
  dsimp only
  let M := a * P + 1
  let _ : NeZero M := Nat.instNeZeroSucc
  intro w hsupp hw
  change CubeSpec.groupGowers s (G := ZMod M) w ≤ _
  have hP3 : 3 ≤ P := (le_max_left _ _).trans hP
  have haP : a + 1 ≤ P := (le_max_right _ _).trans hP
  have ha : 1 ≤ a := Nat.succ_le_of_lt (by dsimp [a]; positivity)
  have hPM : P ≤ M := calc
    P = 1 * P := (one_mul P).symm
    _ ≤ a * P := Nat.mul_le_mul_right P ha
    _ ≤ M := Nat.le_succ _
  have hM2 : 2 ≤ M := by omega
  have hMupper : M ≤ (a + 1) * P := by rw [Nat.add_mul, one_mul]; dsimp [M]; omega
  have hcut := cutoff_le (by omega : 1 ≤ M) (by omega : 1 ≤ P) hMupper haP
  have hcount : c * ((P : ℝ) / Real.log (P : ℝ)) ≤ (primeBandCount P : ℝ) := by
    have hp := (hprimes (P : ℝ) (by exact_mod_cast hP3)).1
    simpa only [primeBand_eq, primeBandCount] using hp
  have hlogM : 0 < Real.log (M : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hA : 0 ≤ c⁻¹ * Real.log (M : ℝ) := by positivity
  have hw' : ∀ q : ZMod M, ‖w q‖ ≤ c⁻¹ * Real.log (M : ℝ) :=
    fun q => (hw q).trans (primeBand_ratio hc hP3 hPM hcount)
  have hmean : (CubeSpec.groupCubeMean (j := s) (fun _ => w)).re ≤ c⁻¹ ^ m * E := by
    calc
      _ ≤ (c⁻¹ * Real.log (M : ℝ)) ^ m * primeCubeProportion s M P :=
        cubeMean_le w hsupp hw'
      _ ≤ (c⁻¹ * Real.log (M : ℝ)) ^ m * (E / Real.log (M : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (hsieve M P hM2 hcut) (pow_nonneg hA _)
      _ = _ := by rw [mul_pow]; field_simp
  have hmean' := hmean.trans (show c⁻¹ ^ m * E ≤ c⁻¹ ^ m * (E + 1) from
    mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  unfold CubeSpec.groupGowers
  exact Real.rpow_le_rpow (Box.groupCube_nonneg w (by dsimp [s]; omega)).2 hmean'
    (by positivity)

end OrdinaryV89.AffinePrimeWeight
