import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AdditiveTests
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Fourier
import Mathlib.Topology.TietzeExtension
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Topology
open scoped BigOperators

namespace ArithmeticShiftLaws

noncomputable section

open private phaseSum pa_of_eventual meanError meanError_le_tail error_limsup_le
  error_le_const clip clip_eq from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure

theorem additiveCharacter : AdditiveTestsSpec.additiveCharacterStatement := by
  intro k A b t hA
  refine ⟨fun j n => Circle.exp (∑ i, t i * A j n i), fun j => ⟨?_, ?_⟩, ?_⟩
  · simp [fun i => additive_one _ (hA j i)]
  · intro m n hm hn hmn
    simp only [fun i => hA j i m n hm hn hmn, mul_add, Finset.sum_add_distrib, Circle.exp_add]
  · intro j n _
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_neg_add, Circle.exp_add, Circle.coe_mul]

private theorem multiplicative_prod {ι : Type*} [Fintype ι] (v : ι → Phase)
    (hv : ∀ i, IsMultiplicative (v i)) : IsMultiplicative (fun n => ∏ i, v i n) := by
  refine ⟨by simp [fun i => (hv i).1], ?_⟩
  intro m n hm hn hmn
  simp only [fun i => (hv i).2 m n hm hn hmn, Finset.prod_mul_distrib]

theorem valuationIndicatorPhase : AdditiveTestsSpec.valuationIndicatorPhaseStatement := by
  classical
  intro p hp S
  let s : ℕ → Circle := fun a => if a ∈ S then -1 else 1
  have square (a : ℕ) : s a * s a = 1 := by
    apply Subtype.ext
    by_cases ha : a ∈ S <;> simp [s, ha]
  let v : Phase := fun n => s 0 * s (primeExponent p n)
  have v_zero (n : ℕ) (hn : primeExponent p n = 0) : v n = 1 := by
    simp only [v, hn, square]
  refine ⟨v, ⟨v_zero 1 (by simp [primeExponent, CoreSpec.primeExponent]), ?_⟩, ?_⟩
  · intro m n hm hn hmn
    have hadd : primeExponent p (m * n) = primeExponent p m + primeExponent p n :=
      Nat.factorization_mul_apply_of_coprime hmn
    by_cases hpm : p ∣ m
    · have hpn : ¬ p ∣ n := fun h =>
        hp.not_dvd_one (by simpa [hmn.gcd_eq_one] using Nat.dvd_gcd hpm h)
      have hz : primeExponent p n = 0 := Nat.factorization_eq_zero_of_not_dvd hpn
      rw [v_zero n hz, mul_one]
      simp only [v, hadd, hz, add_zero]
    · have hz : primeExponent p m = 0 := Nat.factorization_eq_zero_of_not_dvd hpm
      rw [v_zero m hz, one_mul]
      simp only [v, hadd, hz, zero_add]
  · intro n _
    refine ⟨rfl, ?_⟩
    have hs : (s 0 : ℂ) = (if 0 ∈ S then -1 else 1) := by
      by_cases h : 0 ∈ S <;> simp [s, h]
    rw [Set.indicator_apply, ← hs]
    change (if primeExponent p n ∈ S then (1 : ℂ) else 0) =
      (1 - (s 0 : ℂ) * (v n : ℂ)) / 2
    simp only [v, ← mul_assoc, ← Circle.coe_mul, square, one_mul]
    by_cases hn : primeExponent p n ∈ S <;> simp [s, hn]

theorem valuationPatternExpansion : AdditiveTestsSpec.valuationPatternExpansionStatement := by
  classical
  intro k p S hp
  choose v hv hform using fun i => valuationIndicatorPhase (p i) (hp i) (S i)
  let s : Fin k → ℂ := fun i => if 0 ∈ S i then -1 else 1
  let d : Fin k → Fin 2 → ℂ := fun i a => if a = 0 then 1 / 2 else -s i / 2
  let w : Fin k → Fin 2 → Phase := fun i a => if a = 0 then fun _ => 1 else v i
  have hd (i : Fin k) (a : Fin 2) : ‖d i a‖ ≤ 1 := by
    by_cases ha : a = 0
    · norm_num [d, ha, norm_div]
    · by_cases hs : 0 ∈ S i <;> norm_num [d, s, ha, hs, norm_div]
  have hw (i : Fin k) (a : Fin 2) : IsMultiplicative (w i a) := by
    by_cases ha : a = 0
    · simp only [w, ha, ite_true]
      exact ⟨rfl, fun _ _ _ _ _ => by simp⟩
    · simpa [w, ha] using hv i
  have hcard : Fintype.card (Fin k → Fin 2) = 2 ^ k := by simp
  let e : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
    (Fintype.equivFin _).trans (finCongr hcard)
  refine ⟨fun a => ∏ i, d i (e.symm a i), fun a n => ∏ i, w i (e.symm a i) n,
    fun a => ?_, fun a => multiplicative_prod _ (fun i => hw i (e.symm a i)), ?_⟩
  · rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hd i (e.symm a i))
  intro n hn
  have hlocal (i : Fin k) :
      Set.indicator {m | primeExponent (p i) m ∈ S i} (fun _ => (1 : ℂ)) n =
        ∑ a : Fin 2, d i a * (w i a n : ℂ) := by
    rw [(hform i n hn).2, Fin.sum_univ_two]
    by_cases hi : 0 ∈ S i <;> simp [d, w, s, hi] <;> ring
  have hprod :
      Set.indicator {m | ∀ i, primeExponent (p i) m ∈ S i} (fun _ => (1 : ℂ)) n =
        ∏ i, Set.indicator {m | primeExponent (p i) m ∈ S i} (fun _ => (1 : ℂ)) n := by
    by_cases hall : ∀ i, primeExponent (p i) n ∈ S i
    · simp [hall]
    · obtain ⟨i, hi⟩ := not_forall.mp hall
      have hn' : n ∉ {m | ∀ i, primeExponent (p i) m ∈ S i} := hall
      have hi' : n ∉ {m | primeExponent (p i) m ∈ S i} := hi
      rw [Set.indicator_of_notMem hn', Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem hi' _)]
  rw [hprod]
  simp_rw [hlocal]
  rw [Fintype.prod_sum]
  refine (e.symm.sum_comp _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib]
  congr 1
  exact (map_prod Circle.coeHom _ _).symm

theorem valuationPatternPhaseApproximable :
    AdditiveTestsSpec.valuationPatternPhaseApproximableStatement := by
  classical
  intro N hN k p S hp
  obtain ⟨c, v, hc, hv, heq⟩ := valuationPatternExpansion k p S hp
  have hM : (1 : ℝ) ≤ (↑(2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.one_le_pow k 2 (by decide))
  refine ⟨⟨1, fun j n hn => ?_⟩, fun ε hε => ?_⟩
  · by_cases h : ∀ i, primeExponent (p i) n ∈ S i <;> simp [h]
  refine ⟨2 ^ k, fun _ => c, fun _ => v, fun _ a => (hc a).trans hM, fun _ => hv, ?_⟩
  apply lt_of_le_of_lt (error_limsup_le N _ (phaseSum (fun _ => c) (fun _ => v)) ?_) hε
  filter_upwards with j
  unfold meanError prefixAverage CoreSpec.prefixAverage
  have hzero : ∑ n ∈ Finset.Icc 1 (N j),
      ‖Set.indicator {m | ∀ i, primeExponent (p i) m ∈ S i} (fun _ => (1 : ℂ)) n -
        phaseSum (fun _ => c) (fun _ => v) j n‖ = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [heq n (Finset.mem_Icc.mp hn).1]
    simp [phaseSum]
  rw [hzero, zero_div]

private def toTorus {k : ℕ} (L : ℝ) (x : Fin k → ℝ) : UnitAddTorus (Fin k) :=
  fun i => ((x i / L : ℝ) : UnitAddCircle)

private theorem toTorus_add {k : ℕ} (L : ℝ) (x y : Fin k → ℝ) :
    toTorus L (x + y) = toTorus L x + toTorus L y := by
  ext i
  simp [toTorus, Pi.add_apply, add_div]

private theorem extend_toTorus {k : ℕ} (K : ℝ) (hK : 0 < K)
    (ψ : BoundedContinuousFunction (Fin k → ℝ) ℂ) :
    ∃ f : C(UnitAddTorus (Fin k), ℂ),
      (∀ x, ‖f x‖ ≤ ‖ψ‖ + 1) ∧
      ∀ x, ‖x‖ ≤ K → f (toTorus (4 * K) x) = ψ x := by
  let D := Metric.closedBall (0 : Fin k → ℝ) K
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let q : D → UnitAddTorus (Fin k) := fun x => toTorus (4 * K) x.1
  have hq : Continuous q := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' 1).comp
      (((continuous_apply i).comp continuous_subtype_val).div_const _)
  have hqi : Function.Injective q := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hb (z : D) : z.1 i / (4 * K) ∈ Set.Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
      have hmem : z.1 ∈ Metric.closedBall (0 : Fin k → ℝ) K := z.2
      have hz : ‖z.1‖ ≤ K := by rwa [Metric.mem_closedBall, dist_zero_right] at hmem
      have hz' : |z.1 i| ≤ K := (Real.norm_eq_abs _ ▸ norm_le_pi_norm z.1 i).trans hz
      obtain ⟨hl, hu⟩ := abs_le.mp hz'
      exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
        (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
    exact (div_left_inj' (show 4 * K ≠ 0 by positivity)).mp
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hb x) (hb y)).mp (congrFun hxy i))
  let : TietzeExtension ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  let g : C(D, ℂ) := ⟨fun x => ψ x.1, ψ.continuous.comp continuous_subtype_val⟩
  obtain ⟨f, hf⟩ := g.exists_extension' (hq.isClosedEmbedding hqi)
  have hB : 0 < ‖ψ‖ + 1 := by positivity
  refine ⟨⟨fun x => (clip (‖ψ‖ + 1) hB (f x)).1,
    continuous_subtype_val.comp ((clip _ hB).continuous.comp f.continuous)⟩, ?_, ?_⟩
  · intro x
    change ‖(clip _ hB (f x) : ℂ)‖ ≤ ‖ψ‖ + 1
    simpa only [Metric.mem_closedBall, dist_zero_right] using (clip _ hB (f x)).2
  · intro x hx
    let y : D := ⟨x, by simpa [D, Metric.mem_closedBall, dist_zero_right] using hx⟩
    have he : f (q y) = ψ x := congrFun hf y
    change (clip _ hB (f (q y))).1 = ψ x
    rw [he, clip_eq _ hB _ ((ψ.norm_coe_le_norm x).trans (by linarith))]

private def torusPhase {k : ℕ} (a : Fin k → ℤ) (x : UnitAddTorus (Fin k)) : Circle :=
  ∏ i, AddCircle.toCircle (a i • x i)

private theorem torusPhase_add {k : ℕ} (a : Fin k → ℤ) (x y : UnitAddTorus (Fin k)) :
    torusPhase a (x + y) = torusPhase a x * torusPhase a y := by
  simp [torusPhase, Pi.add_apply, smul_add, AddCircle.toCircle_add, Finset.prod_mul_distrib]

private theorem coe_torusPhase {k : ℕ} (a : Fin k → ℤ) (x : UnitAddTorus (Fin k)) :
    (torusPhase a x : ℂ) = UnitAddTorus.mFourier a x := by
  simp only [torusPhase, UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply]
  exact map_prod Circle.coeHom _ _

private theorem torusTest_phaseApproximable (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    {k : ℕ} (A : ℕ → ℕ → Fin k → ℝ) (b : ℕ → Fin k → ℝ)
    (hA : ∀ j i, IsAdditive (fun n => A j n i)) (L : ℝ)
    (f : C(UnitAddTorus (Fin k), ℂ)) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    IsPhaseApproximable N (fun j n => f (toTorus L (A j n - b j))) := by
  refine pa_of_eventual N _ ⟨B, fun j n _ => hB _⟩ fun ε hε => ?_
  obtain ⟨m, a, c, hc⟩ := Fourier.finiteAddTorusApproximation f ε hε
  let v : ℕ → Fin m → Phase := fun j l n => torusPhase (a l) (toTorus L (A j n))
  let d : ℕ → Fin m → ℂ := fun j l =>
    c l * (torusPhase (a l) (toTorus L (-b j)) : ℂ)
  refine ⟨Fin m, inferInstance, d, v, ∑ l, ‖c l‖, ?_, ?_, ?_⟩
  · intro j l
    simp only [d, norm_mul, Circle.norm_coe, mul_one]
    exact Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ l)
  · intro j l
    have hone : A j 1 = 0 := funext (fun i => additive_one _ (hA j i))
    refine ⟨by simp [v, hone, torusPhase, toTorus], ?_⟩
    intro m n hm hn hmn
    have hadd : A j (m * n) = A j m + A j n := funext fun i => hA j i m n hm hn hmn
    simp only [v, hadd, toTorus_add, torusPhase_add]
  · filter_upwards with j
    apply error_le_const N hN _ _ ε j
    intro n hn
    convert (hc (toTorus L (A j n - b j))).le using 2
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    simp only [d, v]
    rw [← coe_torusPhase, sub_eq_neg_add, toTorus_add, torusPhase_add, Circle.coe_mul,
      mul_assoc]

theorem additivePhaseApproximationTests :
    AdditiveTestsSpec.additivePhaseApproximationTestsStatement := by
  intro N hN k A b hA ht ψ
  let X : ℕ → ℕ → Fin k → ℝ := fun j n => A j n - b j
  let T : ℕ → ℕ → ℂ := fun j n => ψ (X j n)
  apply phaseApproximable_of_meanApprox N hN T ⟨‖ψ‖, fun j n _ => ψ.norm_coe_le_norm _⟩
  intro ε hε
  let B := ‖ψ‖ + (‖ψ‖ + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ : 0 < ε / (2 * B) := by positivity
  obtain ⟨R, hR⟩ := ht _ hδ
  let K := max R 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨f, hf, hEq⟩ := extend_toTorus K hK ψ
  let S : ℕ → ℕ → ℂ := fun j n => f (toTorus (4 * K) (X j n))
  refine ⟨S, torusTest_phaseApproximable N hN A b hA _ f _ hf, ?_⟩
  change limsup (meanError N T S) atTop < ε
  refine (error_limsup_le N T S (a := ε / 2) (Eventually.of_forall fun j => ?_)).trans_lt (by linarith)
  let E : Set ℕ := {n | K < ‖X j n‖}
  have htail : (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real E ≤ ε / (2 * B) := by
    have hmeasure : (uniformPrefix (N j) (hN.1 j) : Measure ℕ) E ≤ ENNReal.ofReal (ε / (2 * B)) :=
      (measure_mono fun n hn => (le_max_left R 1).trans_lt hn).trans (hR j).le
    exact (ENNReal.toReal_ofReal hδ.le) ▸ ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
  calc
    _ ≤ B * (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real E :=
      meanError_le_tail N hN T S j E B
        (fun n => (norm_sub_le _ _).trans (add_le_add (ψ.norm_coe_le_norm _) (hf _)))
        (fun n hn => (hEq _ (le_of_not_gt hn)).symm)
    _ ≤ B * (ε / (2 * B)) := mul_le_mul_of_nonneg_left htail hB.le
    _ = ε / 2 := by field_simp

end
end ArithmeticShiftLaws
