import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RestrictedApprox
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ExpPoly
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTight
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RestrictedPhases
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ExpPoly
open Filter MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace ArithmeticShiftLaws.RestrictedApprox

open CoreSpec PhaseClassSpec RestrictedApproxSpec ExpPolySpec
open MaxDetScaleSpec (Row)
open WideAnnulusSpec (Polynomial evaluate)
open TestStabilitySpec (expPolyValue)

noncomputable section

open private meanError phaseSum phaseSum_bound phaseSum_one error_limsup_le
  error_eventually_lt error_le_const error_triangle error_nonneg error_le_two
  meanError_le_tail joint_tail_le from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure

private abbrev TestRow := ℕ → ℕ → ℂ

private theorem restricted_one (N : ℕ → ℕ) :
    IsRestrictedPhaseRow N (fun _ _ => 1) := by
  simpa using IsRestrictedPhaseRow.prod (N := N) (∅ : Finset Unit)
    (fun _ _ _ => 1) (by simp)

private theorem restricted_of_eventual (N : ℕ → ℕ) (T : TestRow)
    (hT : IsUniformlyBounded T)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (ι : Type) (inst : Fintype ι) (c : ℕ → ι → ℂ) (w : ℕ → ι → Phase) (B : ℝ),
        (∀ j i, ‖c j i‖ ≤ B) ∧
        (∀ i, IsRestrictedPhaseRow N (fun j => w j i)) ∧
        (∀ᶠ j in atTop, meanError N T (@phaseSum ι inst c w) j ≤ ε)) :
    IsRestrictedPhaseApproximable N T := by
  classical
  refine ⟨hT, fun ε hε => ?_⟩
  obtain ⟨ι, inst, c, w, B, hc, hw, herr⟩ := h (ε / 2) (by positivity)
  let _ := inst
  obtain ⟨L, hL⟩ := exists_nat_gt B
  let k := Fintype.card ι
  let e := Fintype.equivFin ι
  let d : ℕ → Fin (k + L) → ℂ := fun j => Fin.addCases (c j ∘ e.symm) (fun _ => 0)
  let v : ℕ → Fin (k + L) → Phase := fun j =>
    Fin.addCases (w j ∘ e.symm) (fun _ _ => 1)
  have hcv : ∀ j a, ‖d j a‖ ≤ ((k + L : ℕ) : ℝ) := by
    intro j a
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · simpa [d] using (hc j (e.symm i)).trans
        (hL.le.trans (by exact_mod_cast Nat.le_add_left L k))
    · simp [d]; positivity
  have hv : ∀ a, IsRestrictedPhaseRow N (fun j => v j a) := by
    intro a
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · simpa [v] using hw (e.symm i)
    · simpa [v] using restricted_one N
  choose hmul hres using hv
  choose K t ht using hres
  refine ⟨k + L, d, v, ∑ i, |K i|, fun j i => t i j, hcv, fun j i => hmul i j,
    fun j i => ?_, ?_⟩
  · have hKi : K i ≤ ∑ a, |K a| := (le_abs_self _).trans
      (Finset.single_le_sum (fun a _ => abs_nonneg (K a)) (Finset.mem_univ i))
    exact ⟨(ht i j).1.trans hKi, (ht i j).2.trans hKi⟩
  · have heq : phaseSum d v = phaseSum c w := by
      funext j n
      simp only [phaseSum, Fin.sum_univ_add, d, v, Fin.addCases_left, Fin.addCases_right,
        Function.comp_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact e.symm.sum_comp (fun i => c j i * (w j i n : ℂ))
    change limsup (meanError N T (phaseSum d v)) atTop < ε
    rw [heq]
    exact (error_limsup_le N _ _ herr).trans_lt (by linarith)

private theorem restricted_eventual {N : ℕ → ℕ} (hN : IsCutoffSequence N) {T : TestRow}
    (hT : IsRestrictedPhaseApproximable N T) (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (c : ℕ → Fin M → ℂ) (v : ℕ → Fin M → Phase),
      (∀ j i, ‖c j i‖ ≤ (M : ℝ)) ∧
      (∀ i, IsRestrictedPhaseRow N (fun j => v j i)) ∧
      (∀ᶠ j in atTop, meanError N T (phaseSum c v) j < ε) := by
  obtain ⟨M, c, v, C, t, hc, hv, ht, herr⟩ := hT.2 ε hε
  obtain ⟨B, hB⟩ := hT.1
  refine ⟨M, c, v, hc, fun i => ⟨fun j => hv j i, C, fun j => t j i, fun j => ht j i⟩,
    error_eventually_lt N _ _ ?_ herr⟩
  exact ⟨B + (M : ℝ) * M, eventually_map.mpr (Eventually.of_forall fun j =>
    error_le_const N hN _ _ _ j fun n hn =>
      (norm_sub_le _ _).trans (add_le_add (hB j n hn) (by simpa using phaseSum_bound c v M hc j n)))⟩

private theorem restricted_const (N : ℕ → ℕ) (z : ℂ) :
    IsRestrictedPhaseApproximable N (fun _ _ => z) := by
  refine restricted_of_eventual N _ ⟨‖z‖, fun _ _ _ => le_rfl⟩ fun ε hε => ?_
  refine ⟨Fin 1, inferInstance, fun _ _ => z, fun _ _ _ => 1, ‖z‖,
    fun _ _ => le_rfl, fun _ => restricted_one N, Eventually.of_forall fun j => ?_⟩
  simpa [meanError, phaseSum, prefixAverage, CoreSpec.prefixAverage] using hε.le

private theorem restricted_add (N : ℕ → ℕ) (hN : IsCutoffSequence N) (S T : TestRow)
    (hS : IsRestrictedPhaseApproximable N S) (hT : IsRestrictedPhaseApproximable N T) :
    IsRestrictedPhaseApproximable N (fun j n => S j n + T j n) := by
  obtain ⟨B, hB⟩ := hS.1
  obtain ⟨C, hC⟩ := hT.1
  refine restricted_of_eventual N _ ⟨B + C, fun j n hn =>
    (norm_add_le _ _).trans (add_le_add (hB j n hn) (hC j n hn))⟩ fun ε hε => ?_
  obtain ⟨k, c, v, hc, hv, he⟩ := restricted_eventual hN hS (ε / 2) (by positivity)
  obtain ⟨l, d, w, hd, hw, hf⟩ := restricted_eventual hN hT (ε / 2) (by positivity)
  refine ⟨Fin k ⊕ Fin l, inferInstance, fun j => Sum.elim (c j) (d j),
    fun j => Sum.elim (v j) (w j), max (k : ℝ) l, ?_, ?_, ?_⟩
  · rintro j (i | i)
    · exact (hc j i).trans (le_max_left _ _)
    · exact (hd j i).trans (le_max_right _ _)
  · rintro (i | i)
    · exact hv i
    · exact hw i
  · filter_upwards [he, hf] with j hej hfj
    have h := error_le_two N (fun j n => S j n + T j n)
      (fun j n => phaseSum c v j n + phaseSum d w j n)
      S (phaseSum c v) T (phaseSum d w) 1 1 j (fun n _ => by
        rw [add_sub_add_comm]
        simpa using norm_add_le (S j n - phaseSum c v j n) (T j n - phaseSum d w j n))
    have hsum : phaseSum (fun j => Sum.elim (c j) (d j)) (fun j => Sum.elim (v j) (w j)) =
        (fun j n => phaseSum c v j n + phaseSum d w j n) := by
      funext j n
      simp [phaseSum, Fintype.sum_sum_type]
    rw [hsum]
    linarith

private theorem restricted_mul (N : ℕ → ℕ) (hN : IsCutoffSequence N) (S T : TestRow)
    (hS : IsRestrictedPhaseApproximable N S) (hT : IsRestrictedPhaseApproximable N T) :
    IsRestrictedPhaseApproximable N (fun j n => S j n * T j n) := by
  obtain ⟨B, hB⟩ := hS.1
  obtain ⟨C, hC⟩ := hT.1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 1 Nat.one_pos)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 1 Nat.one_pos)
  refine restricted_of_eventual N _ ⟨B * C, fun j n hn => by
    rw [norm_mul]
    exact mul_le_mul (hB j n hn) (hC j n hn) (norm_nonneg _) hB0⟩ fun ε hε => ?_
  obtain ⟨k, c, v, hc, hv, he⟩ := restricted_eventual hN hS (ε / 2 / (C + 1)) (by positivity)
  let D := (k : ℝ) * k
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨l, d, w, hd, hw, hf⟩ := restricted_eventual hN hT (ε / 2 / (D + 1)) (by positivity)
  refine ⟨Fin k × Fin l, inferInstance, fun j i => c j i.1 * d j i.2,
    fun j i n => v j i.1 n * w j i.2 n, (k : ℝ) * l, ?_,
    fun i => (hv i.1).mul (hw i.2), ?_⟩
  · intro j i
    rw [norm_mul]
    exact mul_le_mul (hc j i.1) (hd j i.2) (norm_nonneg _) (Nat.cast_nonneg _)
  · have hs : phaseSum (fun j (i : Fin k × Fin l) => c j i.1 * d j i.2)
        (fun j i n => v j i.1 n * w j i.2 n) =
          (fun j n => phaseSum c v j n * phaseSum d w j n) := by
      funext j n
      simp only [phaseSum, Fintype.sum_prod_type, Circle.coe_mul, Fintype.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
    rw [hs]
    filter_upwards [he, hf] with j hej hfj
    have h := error_le_two N (fun j n => S j n * T j n)
      (fun j n => phaseSum c v j n * phaseSum d w j n)
      S (phaseSum c v) T (phaseSum d w) C D j (fun n hn => by
        calc
          ‖S j n * T j n - phaseSum c v j n * phaseSum d w j n‖ =
            ‖(S j n - phaseSum c v j n) * T j n +
              phaseSum c v j n * (T j n - phaseSum d w j n)‖ := by congr 1; ring
          _ ≤ _ := (norm_add_le _ _).trans (by
            rw [norm_mul, norm_mul]
            exact add_le_add (by
              rw [mul_comm C]
              exact mul_le_mul_of_nonneg_left (hC j n hn) (norm_nonneg _)) (by
              exact mul_le_mul_of_nonneg_right (by simpa [D] using phaseSum_bound c v k hc j n) (norm_nonneg _))))
    have ha := (lt_div_iff₀ (show 0 < C + 1 by positivity)).mp hej
    have hb := (lt_div_iff₀ (show 0 < D + 1 by positivity)).mp hfj
    nlinarith [error_nonneg N S (phaseSum c v) j, error_nonneg N T (phaseSum d w) j]

private theorem restricted_conj (N : ℕ → ℕ) (hN : IsCutoffSequence N) (T : TestRow)
    (hT : IsRestrictedPhaseApproximable N T) :
    IsRestrictedPhaseApproximable N (fun j n => conj (T j n)) := by
  obtain ⟨B, hB⟩ := hT.1
  refine restricted_of_eventual N _ ⟨B, fun j n hn => by simpa using hB j n hn⟩ fun ε hε => ?_
  obtain ⟨M, c, v, hc, hv, he⟩ := restricted_eventual hN hT ε hε
  refine ⟨Fin M, inferInstance, fun j i => conj (c j i), fun j i n => (v j i n)⁻¹,
    (M : ℝ), fun j i => by simpa using hc j i, fun i => (hv i).conj, ?_⟩
  have hs : phaseSum (fun j i => conj (c j i)) (fun j i n => (v j i n)⁻¹) =
      (fun j n => conj (phaseSum c v j n)) := by
    funext j n
    simp only [phaseSum, Circle.coe_inv_eq_conj, map_sum, map_mul]
  rw [hs]
  filter_upwards [he] with j hj
  simpa only [meanError, ← map_sub, Complex.norm_conj] using hj.le

private theorem restricted_of_mean (N : ℕ → ℕ) (hN : IsCutoffSequence N) (T : TestRow)
    (hT : IsUniformlyBounded T)
    (h : ∀ ε : ℝ, 0 < ε → ∃ S : TestRow, IsRestrictedPhaseApproximable N S ∧
      (∀ᶠ j in atTop, meanError N T S j ≤ ε)) :
    IsRestrictedPhaseApproximable N T := by
  refine restricted_of_eventual N T hT fun ε hε => ?_
  obtain ⟨S, hS, hTS⟩ := h (ε / 2) (by positivity)
  obtain ⟨M, c, v, hc, hv, he⟩ := restricted_eventual hN hS (ε / 2) (by positivity)
  refine ⟨Fin M, inferInstance, c, v, M, hc, hv, ?_⟩
  filter_upwards [hTS, he] with j hj hk
  linarith [error_triangle N T S (phaseSum c v) j]

private theorem expPolyPhase_restricted {N B : ℕ} {Q : Finset ℕ} {v w : Phase}
    (hQ : Q ⊆ N.primesLE) (hmass : (∑ q ∈ Q, (q : ℝ)⁻¹) ≤ B)
    (hv : ∀ p, p.Prime → v p = 1) (hw : IsExpPolyPhase N B Q v w) :
    ∃ t : ℝ, |t| ≤ (5 : ℝ) * B ∧
      CharacterPhaseSpec.primeDistance N w (fun n => CharacterPhaseSpec.twist t n) ≤ 5 * B := by
  classical
  obtain ⟨_, t, e, u, k, ht, _, _, hu, _, hw⟩ := hw
  have hen : 0 ≤ ∑ p ∈ N.primesLE, (e p)^2 / (p : ℝ) :=
    Finset.sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  refine ⟨t, by linarith, ?_⟩
  rw [CharacterPhaseSpec.primeDistance, ← Nat.primesLE_eq_filter_Icc_one]
  calc
    _ ≤ ∑ p ∈ N.primesLE, ((e p)^2 / (p : ℝ) +
        if p ∈ Q then 4 * (p : ℝ)⁻¹ else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpp := Nat.prime_of_mem_primesLE hp
      have hnon : 0 ≤ (e p)^2 / (p : ℝ) := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      by_cases hpm : p ∈ Q
      · simp only [hpm, ite_true]
        have hbnd : ‖(w p : ℂ) - (CharacterPhaseSpec.twist t p : ℂ)‖ ≤ 2 := by
          simpa [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (w p : ℂ)
            (CharacterPhaseSpec.twist t p : ℂ)
        have hs := pow_le_pow_left₀ (norm_nonneg _) hbnd 2
        have hdiv := div_le_div_of_nonneg_right hs (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
        exact hdiv.trans (by rw [div_eq_mul_inv]; linarith)
      · have ha : Avoids p Q := by
          intro q hq hqp
          have heq : q = p := ((Nat.dvd_prime hpp).mp hqp).resolve_left
            (Nat.prime_of_mem_primesLE (hQ hq)).ne_one
          exact hpm (heq ▸ hq)
        have hsum : ∑ q ∈ N.primesLE, e q * (primeExponent q p : ℝ) = e p := by
          rw [Finset.sum_eq_single_of_mem p hp]
          · simp [CoreSpec.primeExponent, hpp.factorization_self]
          · intro q hq hqp
            have hd : ¬ q ∣ p := fun h => hqp (((Nat.dvd_prime hpp).mp h).resolve_left
              (Nat.prime_of_mem_primesLE hq).ne_one)
            simp [CoreSpec.primeExponent, Nat.factorization_eq_zero_of_not_dvd hd]
        have htw : (CharacterPhaseSpec.twist t p : ℂ) =
            (Circle.exp (t * Real.log (p : ℝ)) : ℂ) := by
          rw [show (CharacterPhaseSpec.twist t p : ℂ) = (twist t p : ℂ) from rfl,
            twist_apply t p hpp.pos, Circle.coe_exp, Complex.ofReal_mul]
          congr 1
          ring
        have hdif : ‖(w p : ℂ) - (CharacterPhaseSpec.twist t p : ℂ)‖ ≤ ‖e p‖ := by
          rw [hw p hpp.pos, hsum, hv p hpp, one_zpow, hu p ha, mul_one, mul_one,
            Circle.exp_add, Circle.coe_mul, htw, ← mul_sub_one, norm_mul, Circle.norm_coe,
            one_mul, Circle.coe_exp, mul_comm (↑(e p) : ℂ)]
          exact Real.norm_exp_I_mul_ofReal_sub_one_le
        simp only [hpm, ite_false, add_zero]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        simpa [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) hdif 2
    _ = (∑ p ∈ N.primesLE, (e p)^2 / (p : ℝ)) + 4 * ∑ p ∈ Q, (p : ℝ)⁻¹ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      congr 1
      ext p
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h => hQ h
    _ ≤ 5 * B := by linarith [abs_nonneg t]

private theorem expPoly_test (expPoly : expPolyStatement) (N : ℕ → ℕ)
    (hN : IsCutoffSequence N) (d D : ℕ) (A : ℕ → Row d) (p : ℕ → Polynomial d)
    (t : Row d) (v : Phase) (hA : IsAdditive A) (hp : ∀ j, (p j).totalDegree ≤ D)
    (hv : IsMultiplicative v) (hvp : ∀ p, p.Prime → v p = 1)
    (φ : C(OnePoint ℂ, ℂ)) :
    IsRestrictedPhaseApproximable N
      (fun j n => φ ((((v n : ℂ) * expPolyValue t (p j) (A n))) : OnePoint ℂ)) := by
  classical
  obtain ⟨C, _, hC, happ⟩ := expPoly d D φ
  refine ⟨⟨C, fun j n _ => hC _⟩, fun ε hε => ?_⟩
  obtain ⟨B, N₀, _, h⟩ := happ ε hε
  have hex (j : ℕ) : ∃ (c : Fin B → ℂ) (w : Fin B → Phase) (s : Fin B → ℝ),
      (∀ i, ‖c i‖ ≤ (B : ℝ)) ∧ (∀ i, IsMultiplicative (w i)) ∧
      (∀ i, |s i| ≤ 5 * B ∧ CharacterPhaseSpec.primeDistance (N j) (w i)
        (fun n => CharacterPhaseSpec.twist (s i) n) ≤ 5 * B) ∧
      (N₀ ≤ N j → prefixAverage (N j) (fun n =>
        ‖φ (((v n : ℂ) * expPolyValue t (p j) (A n)) : OnePoint ℂ) -
          ∑ i, c i * (w i n : ℂ)‖) ≤ ε / 2) := by
    by_cases hj : N₀ ≤ N j
    · obtain ⟨Q, c, w, hQ, hm, hw, herr⟩ :=
        h (N j) hj A (p j) t v hA (hp j) hv
      choose s hs using fun i => expPolyPhase_restricted hQ hm hvp (hw i).2
      exact ⟨c, w, s, fun i => (hw i).1, fun i => (hw i).2.1, hs, fun _ => herr⟩
    · refine ⟨fun _ => 0, fun _ _ => 1, fun _ => 0, by simp, fun _ => phaseSum_one,
        fun _ => ?_, fun h => (hj h).elim⟩
      have hz : ∀ n : ℕ, (CharacterPhaseSpec.twist 0 n : ℂ) = 1 := by
        intro n
        change (Circle.exp (0 * Real.log (n : ℝ)) : ℂ) = 1
        simp
      simp [CharacterPhaseSpec.primeDistance, hz]
  choose c w s hc hw hs he using hex
  refine ⟨B, c, w, 5 * B, s, hc, hw, hs, ?_⟩
  exact (error_limsup_le N _ (phaseSum c w)
    ((hN.2.eventually_ge_atTop N₀).mono fun j hj => he j hj)).trans_lt (by linarith)

private theorem restricted_compact {ι : Type} [Fintype ι] (N : ℕ → ℕ)
    (hN : IsCutoffSequence N) (X : ι → TestRow)
    (hX : ∀ i (g : C(OnePoint ℂ, ℂ)),
      IsRestrictedPhaseApproximable N (fun j n => g (X i j n : OnePoint ℂ)))
    (f : C(ι → OnePoint ℂ, ℂ)) :
    IsRestrictedPhaseApproximable N (fun j n => f (fun i => (X i j n : OnePoint ℂ))) := by
  let Y (j n : ℕ) (i : ι) : OnePoint ℂ := X i j n
  let A : StarSubalgebra ℂ C(ι → OnePoint ℂ, ℂ) :=
    { carrier := {g | IsRestrictedPhaseApproximable N (fun j n => g (Y j n))}
      zero_mem' := restricted_const N 0
      one_mem' := restricted_const N 1
      add_mem' := fun h₁ h₂ => restricted_add N hN _ _ h₁ h₂
      mul_mem' := fun h₁ h₂ => restricted_mul N hN _ _ h₁ h₂
      algebraMap_mem' := fun a => by
        change IsRestrictedPhaseApproximable N (fun j n => algebraMap ℂ C(ι → OnePoint ℂ, ℂ)
          a (Y j n))
        simpa [algebraMap_apply] using restricted_const N a
      star_mem' := fun {g} hg => restricted_conj N hN (fun j n => g (Y j n)) hg }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    obtain ⟨u, hu, hv, _⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x i)) (isClosed_singleton (x := y i))
      (Set.disjoint_singleton.mpr hi)
    let g : C(OnePoint ℂ, ℂ) := ⟨fun z => u z, Complex.continuous_ofReal.comp u.continuous⟩
    let gi : C(ι → OnePoint ℂ, ℂ) := g.comp ⟨fun z => z i, continuous_apply i⟩
    refine ⟨gi, ⟨gi, hX i g, rfl⟩, ?_⟩
    have hx : u (x i) = 0 := hu (Set.mem_singleton _)
    have hy : u (y i) = 1 := hv (Set.mem_singleton _)
    change (u (x i) : ℂ) ≠ (u (y i) : ℂ)
    simp [hx, hy]
  have hf : f ∈ closure (A : Set C(ι → OnePoint ℂ, ℂ)) := by
    change f ∈ A.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
    trivial
  refine restricted_of_mean N hN _ ⟨‖f‖, fun j n _ => ?_⟩ fun ε hε => ?_
  · simpa using (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm (Y j n)
  · obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hf ε hε
    refine ⟨fun j n => g (Y j n), hg, Eventually.of_forall fun j =>
      error_le_const N hN _ _ _ j fun n _ => ?_⟩
    have hp : ‖(f - g) (Y j n)‖ ≤ ‖f - g‖ := by
      simpa only [BoundedContinuousFunction.mkOfCompact_apply,
        BoundedContinuousFunction.norm_mkOfCompact] using
        (BoundedContinuousFunction.mkOfCompact (f - g)).norm_coe_le_norm (Y j n)
    exact hp.trans (by simpa [dist_eq_norm] using hdist.le)

private theorem continuous_cutoff (K : ℝ) :
    ∃ q : C(OnePoint ℂ, ℂ), ∀ z : ℂ, ‖z‖ ≤ K → q z = z := by
  obtain ⟨g, hg, _, hgs, _⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : ℂ) K) isClosed_empty (Set.disjoint_empty _)
  let q : C(ℂ, ℂ) :=
    ⟨fun z => (g z : ℂ) * z, (Complex.continuous_ofReal.comp g.continuous).mul continuous_id⟩
  have hs : HasCompactSupport q :=
    (hgs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
  have hz : ∀ᶠ z in coclosedCompact ℂ, q z = 0 :=
    Filter.Eventually.mono
      (hs.isCompact.compl_mem_coclosedCompact_of_isClosed isClosed_closure)
      (fun _ hz => image_eq_zero_of_notMem_tsupport hz)
  refine ⟨OnePoint.continuousMapMk q 0 ((tendsto_congr' hz).2 tendsto_const_nhds), ?_⟩
  intro z hz
  change (g z : ℂ) * z = z
  rw [hg (by simpa [Metric.mem_closedBall] using hz)]
  simp

private theorem restricted_joint {ι : Type} [Fintype ι] {E : Type*} [TopologicalSpace E]
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) (X : ι → TestRow)
    (hT : ∀ i, IsTight N hN (X i))
    (hX : ∀ i (g : C(OnePoint ℂ, ℂ)),
      IsRestrictedPhaseApproximable N (fun j n => g (X i j n : OnePoint ℂ)))
    (F : (ι → ℂ) → E) (hF : Continuous F) (ψ : BoundedContinuousFunction E ℂ) :
    IsRestrictedPhaseApproximable N (fun j n => ψ (F (fun i => X i j n))) := by
  classical
  refine restricted_of_mean N hN _ ⟨‖ψ‖, fun j n _ => ψ.norm_coe_le_norm _⟩ fun ε hε => ?_
  let B := 2 * ‖ψ‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let e := Fintype.equivFin ι
  obtain ⟨K, _, htail⟩ := joint_tail_le N hN (Fintype.card ι) (X ∘ e.symm)
    (fun i => hT _) (ε / (B + 1)) (by positivity)
  obtain ⟨q, hq⟩ := continuous_cutoff K
  let f : C(ι → OnePoint ℂ, ℂ) := ⟨fun x => ψ (F (fun i => q (x i))),
    ψ.continuous.comp (hF.comp (continuous_pi fun i => q.continuous.comp (continuous_apply i)))⟩
  refine ⟨fun j n => f (fun i => (X i j n : OnePoint ℂ)), restricted_compact N hN X hX f,
    Eventually.of_forall fun j => ?_⟩
  let S : Set ℕ := ⋃ i : Fin (Fintype.card ι), {n | K < ‖X (e.symm i) j n‖}
  calc
    _ ≤ B * (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real S :=
      meanError_le_tail N hN _ _ j S B (fun n => (norm_sub_le _ _).trans (by
        dsimp [f, B]
        linarith [ψ.norm_coe_le_norm (F (fun i => X i j n)),
          ψ.norm_coe_le_norm (F (fun i => q (X i j n : OnePoint ℂ)))])) (fun n hn => by
        change ψ (F (fun i => X i j n)) = ψ (F (fun i => q (X i j n : OnePoint ℂ)))
        congr 2
        funext i
        refine (hq _ (le_of_not_gt fun hi => hn (Set.mem_iUnion.mpr ⟨e i, ?_⟩))).symm
        simpa using hi)
    _ ≤ B * (ε / (B + 1)) := mul_le_mul_of_nonneg_left (htail j) hB
    _ ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (show 0 < B + 1 by positivity)]
      nlinarith


open RetainedModuleSpec StableSpanSpec
open private mul_mem character_ker from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RetainedModule
open private scalar_exp from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitLog

private theorem component_test (expPoly : expPolyStatement) {A : Type*}
    [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (b : ℕ) (hb : 0 < b) (hI : (RingHom.ker χ.toRingHom) ^ b = ⊥)
    (G : ℕ → A) (v : Phase) (hv : IsMultiplicative v)
    (hvp : ∀ p, p.Prime →
      (v p : ℂ) = χ (LocalLabelsSpec.unitPart χ G p) / (‖χ (LocalLabelsSpec.unitPart χ G p)‖ : ℂ))
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] ℂ)
    (φ : C(OnePoint ℂ, ℂ)) :
    IsRestrictedPhaseApproximable N (fun j n =>
      φ (((((v n)⁻¹ : Circle) : ℂ) * L j (LocalLabelsSpec.unitPart χ G n)) : OnePoint ℂ)) := by
  classical
  obtain ⟨w, σ, a, hw, hσ, ha, hrepr⟩ := LocalLabels.coordinates χ b hb hI G
  obtain ⟨d, B, hpoly⟩ := LocalLabels.observations χ b hb
  obtain ⟨P, hP, hval⟩ := hpoly 1 L
  let v' : Phase := fun n => (v n)⁻¹ * w n
  have hv'm : IsMultiplicative v' := by
    refine ⟨by simp [v', hv.1, hw.1], fun m n hm hn hc => ?_⟩
    simp only [v', hv.2 m n hm hn hc, hw.2 m n hm hn hc, mul_inv]
    ac_rfl
  have hv'p (p : ℕ) (hp : p.Prime) : v' p = 1 := by
    have hs := congrArg χ (hrepr p hp.pos)
    change χ (LocalLabelsSpec.unitPart χ G p) = χ (_ • _) at hs
    rw [map_smul, scalar_exp χ hb (a p).property, smul_eq_mul, mul_one] at hs
    apply Subtype.ext
    have hnorm : ‖χ (LocalLabelsSpec.unitPart χ G p)‖ = Real.exp (σ p) := by
      rw [hs, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hwv : (v p : ℂ) = (w p : ℂ) := by
      rw [hvp p hp, hnorm, hs, mul_div_cancel_right₀]
      exact_mod_cast (Real.exp_pos (σ p)).ne'
    have hwv' : v p = w p := Subtype.ext hwv
    simp [v', hwv']
  let U (n : ℕ) : Row (d + 1) := WithLp.toLp 2
    (Fin.cons (σ n) (fun i => B.repr (a n) i))
  have hU : IsAdditive U := by
    intro m n hm hn hc
    apply WithLp.ofLp_injective 2
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [U] using hσ m n hm hn hc
    · change B.repr (a (m * n)) k = B.repr (a m) k + B.repr (a n) k
      rw [ha m n hm hn hc, B.repr.map_add]
      rfl
  let t : Row (d + 1) := EuclideanSpace.single 0 1
  let p (j : ℕ) := MvPolynomial.rename Fin.succ (P j)
  have hp j : (p j).totalDegree ≤ b - 1 :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hP j)
  have heq (j n : ℕ) (hn : 0 < n) :
      (((v n)⁻¹ : Circle) : ℂ) * L j (LocalLabelsSpec.unitPart χ G n) =
        (v' n : ℂ) * expPolyValue t (p j) (U n) := by
    rw [hrepr n hn, map_smul, smul_eq_mul, expPolyValue,
      EuclideanSpace.inner_single_left, evaluate, MvPolynomial.eval_rename]
    have ht : (U n) 0 = σ n := rfl
    have he : (fun i => ((U n) (Fin.succ i) : ℂ)) =
      (fun i => ((B.repr (a n) i : ℝ) : ℂ)) := rfl
    simp only [map_one, one_mul, ht, Function.comp_def, he, v', Circle.coe_mul]
    rw [← hval j (a n), one_mul]
    ring
  have h := expPoly_test expPoly N hN (d + 1) (b - 1) U p t v' hU hp hv'm hv'p φ
  refine ⟨⟨‖BoundedContinuousFunction.mkOfCompact φ‖, fun _ _ _ =>
    (BoundedContinuousFunction.mkOfCompact φ).norm_coe_le_norm _⟩, fun ε hε => ?_⟩
  obtain ⟨M, c, v₀, C, s, hc, hv₀, hs, herr⟩ := h.2 ε hε
  refine ⟨M, c, v₀, C, s, hc, hv₀, hs, ?_⟩
  convert herr using 2
  funext j
  apply congrArg (fun z : ℝ => z / (N j : ℝ))
  apply Finset.sum_congr rfl
  intro n hn
  simp only
  rw [heq j n (Finset.mem_Icc.mp hn).1]

private noncomputable def factorInclude {W : Type*} [CommRing W] [Algebra ℂ W]
    (D : LocalFactorDecomposition W) (j : Fin D.count) : (D.factor j).Carrier →ₗ[ℂ] W :=
  D.equiv.symm.toLinearMap.comp (LinearMap.single ℂ (fun i => (D.factor i).Carrier) j)

private theorem factorInclude_apply {W : Type*} [CommRing W] [Algebra ℂ W]
    (D : LocalFactorDecomposition W) (j : Fin D.count) (z : (D.factor j).Carrier) :
    factorInclude D j z = D.embed j z := rfl

private theorem factor_finite {W : Type*} [CommRing W] [Algebra ℂ W] [FiniteDimensional ℂ W]
    (D : LocalFactorDecomposition W) (j : Fin D.count) :
    FiniteDimensional ℂ (D.factor j).Carrier := by
  apply FiniteDimensional.of_injective (factorInclude D j)
  intro a b h
  have h' := congrArg (fun z => D.equiv z j) h
  simpa [factorInclude_apply, LocalFactorDecomposition.embed] using h'

set_option backward.isDefEq.respectTransparency false in
private theorem embed_sum {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W) (a : B D G) :
    embed D G a = ∑ j : Retained D G, D.embed j.val (a j) := by
  classical
  apply D.equiv.injective
  funext k
  rw [map_sum, Finset.sum_apply]
  simp only [embed, LocalFactorDecomposition.embed, AlgEquiv.apply_symm_apply]
  let f (j : Retained D G) := (Pi.single j.val (a j) : ∀ i, (D.factor i).Carrier) k
  change RetainedModuleSpec.extend D G a k = ∑ j, f j
  by_cases h : Summable (LocalLabelsSpec.zeroPrimeWeight (D.character k) G)
  · let j₀ : Retained D G := ⟨k, h⟩
    calc
      _ = f j₀ := by simp [RetainedModuleSpec.extend, h, f, j₀]
      _ = _ := (Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _) (fun j _ hj => by
        have hne : k ≠ j.val := fun hkj => hj (Subtype.ext hkj.symm)
        exact Pi.single_eq_of_ne hne _)).symm
  · calc
      RetainedModuleSpec.extend D G a k = 0 := by simp [RetainedModuleSpec.extend, h]
      _ = ∑ j, f j := (Finset.sum_eq_zero (f := f) (fun j _ => by
        have hne : k ≠ j.val := fun hkj => h (hkj ▸ j.property)
        exact Pi.single_eq_of_ne hne _)).symm

private theorem tight_eval_scalar {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W) (V : ℕ → A) {m r : ℕ}
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (b : Module.Basis (Fin m) ℂ (M D G V))
    (hT : IsTight N hN (fun j n k => xi D G V L j n (b k)))
    (x : M D G V) (l : Fin r) :
    IsTight N hN (fun j n => xi D G V L j n x l) := by
  classical
  intro ε hε
  obtain ⟨K, hK⟩ := hT ε hε
  let R := ∑ k : Fin m, ‖b.repr x k‖
  refine ⟨R * K, fun j => lt_of_le_of_lt (measure_mono ?_) (hK j)⟩
  intro n hn₀
  simp only [Set.mem_ofPred_eq] at hn₀ ⊢
  by_contra! hn
  apply (not_lt_of_ge _ hn₀)
  have heq : xi D G V L j n x l =
      ∑ k : Fin m, b.repr x k * xi D G V L j n (b k) l := by
    let g : M D G V →ₗ[ℂ] ℂ := (LinearMap.proj l).comp (xi D G V L j n)
    change g x = ∑ k, b.repr x k * g (b k)
    calc
      g x = g (∑ k, b.repr x k • b k) := congrArg g (b.sum_repr x).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm (xi D G V L j n (b k)) l).trans
      ((norm_le_pi_norm (fun k => xi D G V L j n (b k)) k).trans hn))
    (norm_nonneg _)

/-- Conditional derivation of the restricted approximation lemma from the frozen
uniform exponential-polynomial approximation statement. -/
theorem restrictedApprox_conditional (expPoly : expPolyStatement) : restrictedApproxStatement := by
  classical
  intro A _ _ _ V hV Q hQ W hW D G hG _ r N hN L m b hT ψ
  let J := Retained D G × Fin m × Fin r
  let f (j : Retained D G) (k : Fin m) (l : Fin r) (i : ℕ) :
      (D.factor j.val).Carrier →ₗ[ℂ] ℂ :=
    (LinearMap.proj l).comp ((L i).comp ((LinearMap.mulLeft ℂ (b k : A)).comp
      (W.val.toLinearMap.comp (factorInclude D j.val))))
  let X (a : J) (i n : ℕ) : ℂ :=
    (((phase D G a.1 n)⁻¹ : Circle) : ℂ) * f a.1 a.2.1 a.2.2 i (H D G n a.1)
  let F (z : J → ℂ) (k : Fin m) (l : Fin r) := ∑ j : Retained D G, z (j, k, l)
  have hF : Continuous F :=
    continuous_pi fun k => continuous_pi fun l => continuous_finsetSum _ fun j _ =>
      continuous_apply (j, k, l)
  have hX (a : J) (φ : C(OnePoint ℂ, ℂ)) :
      IsRestrictedPhaseApproximable N (fun i n => φ (X a i n : OnePoint ℂ)) := by
    have := factor_finite D a.1.val
    have hh := (RetainedModule.phases W D G).1 a.1
    exact component_test expPoly (D.factor a.1.val).scalar D.exponent D.exponent_pos
      (character_ker D a.1.val) (D.project a.1.val ∘ G) (phase D G a.1)
      ⟨hh.1.1, fun x y hx hy _ => hh.1.2 x y hx hy⟩ hh.2 N hN (f a.1 a.2.1 a.2.2) φ
  have hXT (a : J) : IsTight N hN (X a) := by
    let j := a.1
    let x : M D G V :=
      ⟨(b a.2.1 : A) * (D.idempotent j.val : A),
        mul_mem D G V Q hV hQ hW (D.idempotent j.val) (b a.2.1)⟩
    have heq (i n : ℕ) : ‖X a i n‖ = ‖xi D G V L i n x a.2.2‖ := by
      simp only [X, norm_mul, Circle.norm_coe, one_mul]
      congr 1
      change (L i ((b a.2.1 : A) * (factorInclude D j.val (H D G n j) : A))) a.2.2 =
        (L i (((b a.2.1 : A) * (D.idempotent j.val : A)) * (embed D G (H D G n) : A))) a.2.2
      have he : D.project j.val (embed D G (H D G n)) = H D G n j :=
        congrFun (RetainedModule.project_embed D G (H D G n)) j
      rw [factorInclude_apply, ← he, LocalFactorDecomposition.embed,
        ← show D.equiv (embed D G (H D G n)) j.val =
          D.project j.val (embed D G (H D G n)) from rfl, D.include_project,
        Subalgebra.coe_mul, mul_assoc]
    simpa only [PhaseClassSpec.IsTight, heq] using tight_eval_scalar D G V N hN L b hT x a.2.2
  have hreassemble (i n : ℕ) :
      F (fun a => X a i n) = fun k => rotatedXi D G V L i n (b k) := by
    funext k l
    change (∑ j : Retained D G, X (j, k, l) i n) =
      L i ((b k : A) * (embed D G (fun j => H D G n j *
        algebraMap ℂ _ (((phase D G j n)⁻¹ : Circle) : ℂ)) : A)) l
    rw [embed_sum]
    change _ = L i ((b k : A) * W.val (∑ j : Retained D G, D.embed j.val _)) l
    rw [map_sum, Finset.mul_sum, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change _ = f j k l i (H D G n j * algebraMap ℂ _ (((phase D G j n)⁻¹ : Circle) : ℂ))
    rw [mul_comm (H D G n j), ← Algebra.smul_def, map_smul, smul_eq_mul]
  simpa only [hreassemble] using restricted_joint N hN X hXT hX F hF ψ


end
end ArithmeticShiftLaws.RestrictedApprox

universe v8_closure_a85dfcf5dab72c47_u0
theorem _root_.«ArithmeticShiftLaws».«RestrictedApprox».«restrictedApprox» : _root_.«ArithmeticShiftLaws».«RestrictedApproxSpec».«restrictedApproxStatement».{v8_closure_a85dfcf5dab72c47_u0} :=
  @_root_.«ArithmeticShiftLaws».«RestrictedApprox».«restrictedApprox_conditional».{v8_closure_a85dfcf5dab72c47_u0} (@_root_.«ArithmeticShiftLaws».«ExpPoly».«expPoly»)
