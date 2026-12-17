import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalTests
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ExpPoly
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LocalLabels
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AdditiveTests
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ExpPoly
open Filter MeasureTheory
open scoped BigOperators InnerProductSpace Topology

namespace ArithmeticShiftLaws.LocalTests

open CoreSpec PhaseClassSpec LocalTestsSpec MaxDetScaleSpec
  ExpPolySpec TestStabilitySpec WideAnnulusSpec

noncomputable section

universe u

open private average_mono pa_of_eventual phaseSum_one
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PAClosure

variable {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]

private theorem testBound (φ : C(OnePoint ℂ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖φ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
  exact ⟨max 0 C, le_max_left _ _, fun z => (hC z (Set.mem_univ _)).trans (le_max_right _ _)⟩

private theorem average_le_indicator {N : ℕ} (hN : 0 < N) (E : Set ℕ) (B : ℝ)
    (f : ℕ → ℝ) (h : ∀ n ∈ Finset.Icc 1 N, f n ≤ E.indicator (fun _ => B) n) :
    prefixAverage N f ≤ (uniformPrefix N hN : Measure ℕ).real E * B := by
  calc
    _ ≤ prefixAverage N (E.indicator (fun _ => B)) := average_mono _ h
    _ = _ := by
      rw [prefixAverage_eq_integral N hN, integral_indicator_const B MeasurableSet.of_discrete,
        smul_eq_mul]

private theorem average_add_sum {ι : Type*} [Fintype ι] (N : ℕ)
    (f : ℕ → ℝ) (g : ι → ℕ → ℝ) :
    prefixAverage N (fun n => f n + ∑ a, g a n) =
      prefixAverage N f + ∑ a, prefixAverage N (g a) := by
  simp only [prefixAverage, CoreSpec.prefixAverage, Finset.sum_add_distrib, add_div]
  congr 1
  rw [Finset.sum_comm, Finset.sum_div]

/-- Choose the padded size before choosing the coefficients and phases. -/
private theorem padPhaseSum {ι : Type*} [Fintype ι] (B : ℝ) :
    ∃ M : ℕ, ∀ (c : ι → ℂ) (v : ι → Phase),
      (∀ i, ‖c i‖ ≤ B) → (∀ i, IsMultiplicative (v i)) →
      ∃ (d : Fin M → ℂ) (w : Fin M → Phase),
        (∀ i, ‖d i‖ ≤ (M : ℝ)) ∧ (∀ i, IsMultiplicative (w i)) ∧
        ∀ n, (∑ i, d i * (w i n : ℂ)) = ∑ i, c i * (v i n : ℂ) := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt B
  let k := Fintype.card ι
  let e : ι ≃ Fin k := Fintype.equivFin ι
  have hKM : (K : ℝ) ≤ ((k + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K k
  refine ⟨k + K, fun c v hc hv => ?_⟩
  let d : Fin (k + K) → ℂ := Fin.addCases (c ∘ e.symm) (fun _ => 0)
  let w : Fin (k + K) → Phase := Fin.addCases (v ∘ e.symm) (fun _ _ => 1)
  refine ⟨d, w, ?_, ?_, fun n => ?_⟩
  · intro i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simpa [d] using (hc (e.symm a)).trans (hK.le.trans hKM)
    · simp [d]
      positivity
  · intro i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simpa [w] using hv (e.symm a)
    · simpa [w] using phaseSum_one
  · simp only [Fin.sum_univ_add, d, w, Fin.addCases_left, Fin.addCases_right,
      Function.comp_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact e.symm.sum_comp (fun i => c i * (v i n : ℂ))

omit [FiniteDimensional ℂ A] in
private theorem uniformOfVanishes (χ : A →ₐ[ℂ] ℂ) (b : ℕ) (hb : 0 < b)
    (hI : (RingHom.ker χ.toRingHom) ^ b = ⊥) (G : ℕ → A) (hG : IsMultiplicative G)
    (hdiv : ¬ Summable (LocalLabelsSpec.zeroPrimeWeight χ G))
    (φ : C(OnePoint ℂ, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ M N₀ : ℕ, 0 < N₀ ∧
      ∀ N ≥ N₀, ∀ L : A →ₗ[ℂ] ℂ,
        ∃ (c : Fin M → ℂ) (v : Fin M → Phase),
          (∀ i, ‖c i‖ ≤ (M : ℝ)) ∧ (∀ i, IsMultiplicative (v i)) ∧
          prefixAverage N (fun n =>
            ‖φ (L (G n) : OnePoint ℂ) - ∑ i, c i * (v i n : ℂ)‖) < ε := by
  classical
  obtain ⟨C, hC, hφ⟩ := testBound φ
  let δ := ε / (2 * C + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let E : Set ℕ := {n | G n = 0}
  let N' : ℕ → ℕ := fun j => j + 1
  have hN' : IsCutoffSequence N' := ⟨fun j => Nat.succ_pos j, tendsto_add_atTop_nat 1⟩
  have hz : Tendsto (fun j => (uniformPrefix (N' j) (hN'.1 j) : Measure ℕ).real E)
      atTop (𝓝 1) := LocalLabels.vanishes χ b hb hI G hG hdiv N' hN'
  have ht := (tendsto_order.1 hz).1 (1 - δ) (by linarith)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ht
  obtain ⟨M, hM⟩ := padPhaseSum (ι := Fin 1) C
  obtain ⟨c, v, hc, hv, hsv⟩ := hM (fun _ => φ ((0 : ℂ) : OnePoint ℂ)) (fun _ _ => 1)
    (fun _ => hφ _) (fun _ => phaseSum_one)
  refine ⟨M, J + 1, Nat.succ_pos _, fun N hN L => ⟨c, v, hc, hv, ?_⟩⟩
  have hNpos : 0 < N := (Nat.succ_pos J).trans_le hN
  have hEq : N' (N - 1) = N := Nat.sub_add_cancel hNpos
  have hgood := hJ (N - 1) (by omega)
  change 1 - δ < (uniformPrefix (N' (N - 1)) _ : Measure ℕ).real E at hgood
  have hbad : (uniformPrefix N hNpos : Measure ℕ).real Eᶜ < δ := by
    simp only [hEq] at hgood
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    linarith
  have hsum n : (∑ i, c i * (v i n : ℂ)) = φ ((0 : ℂ) : OnePoint ℂ) := by
    rw [hsv]
    simp
  simp only [hsum]
  calc
    _ ≤ (uniformPrefix N hNpos : Measure ℕ).real Eᶜ * (2 * C) := by
      apply average_le_indicator hNpos
      intro n _
      by_cases hn : n ∈ E
      · have hzero : G n = 0 := hn
        simp [hzero, Set.indicator_of_notMem (show n ∉ Eᶜ from fun h => h hn)]
      · rw [Set.indicator_of_mem (show n ∈ Eᶜ from hn)]
        exact (norm_sub_le _ _).trans (by linarith [hφ (L (G n)), hφ (0 : ℂ)])
    _ ≤ δ * (2 * C) := mul_le_mul_of_nonneg_right hbad.le (by positivity)
    _ < ε := by
      have hδeq : δ * (2 * C + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith

private def pattern {Q : Finset ℕ} {K : ℕ} (a : Q → Fin (K + 1)) : Set ℕ :=
  {n | ∀ p : Q, primeExponent p n = (a p : ℕ)}

private theorem pattern_unique {Q : Finset ℕ} {K : ℕ} {a a' : Q → Fin (K + 1)}
    {n : ℕ} (h : n ∈ pattern a) (h' : n ∈ pattern a') : a = a' :=
  funext fun p => Fin.ext ((h p).symm.trans (h' p))

private theorem patternExpansion (Q : Finset ℕ) (hQ : IsPrimeSet Q) (K : ℕ)
    (a : Q → Fin (K + 1)) :
    ∃ (c : Fin (2 ^ Fintype.card Q) → ℂ) (v : Fin (2 ^ Fintype.card Q) → Phase),
      (∀ i, ‖c i‖ ≤ 1) ∧ (∀ i, IsMultiplicative (v i)) ∧
      ∀ n, 0 < n → (pattern a).indicator (fun _ => (1 : ℂ)) n =
        ∑ i, c i * (v i n : ℂ) := by
  classical
  let e : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  obtain ⟨c, v, hc, hv, he⟩ :=
    ArithmeticShiftLaws.valuationPatternExpansion (Fintype.card Q) (fun i => (e i : ℕ))
      (fun i => {(a (e i) : ℕ)}) (fun i => hQ _ (e i).property)
  refine ⟨c, v, hc, hv, fun n hn => ?_⟩
  rw [← he n hn]
  congr 2
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, pattern]
  exact ⟨fun h i => h (e i), fun h p => by simpa using h (e.symm p)⟩

private theorem sumPattern_of_mem {Q : Finset ℕ} {K : ℕ} {n : ℕ}
    (f : (Q → Fin (K + 1)) → ℂ) {a : Q → Fin (K + 1)} (ha : n ∈ pattern a) :
    (∑ i, (pattern i).indicator (fun _ => (1 : ℂ)) n * f i) = f a := by
  classical
  rw [Finset.sum_eq_single a]
  · simp [Set.indicator_of_mem ha]
  · intro i _ hi
    simp [Set.indicator_of_notMem (fun h => hi (pattern_unique h ha))]
  · simp

private theorem tableError {Q : Finset ℕ} {K : ℕ}
    (n : ℕ) (z : ℂ) (f g : (Q → Fin (K + 1)) → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hz : ‖z‖ ≤ C) (hf : ∀ a, ‖f a‖ ≤ C)
    (E : Set ℕ) (hgood : n ∉ E → ∃ a, n ∈ pattern a ∧ z = f a) :
    ‖z - ∑ a, (pattern a).indicator (fun _ => (1 : ℂ)) n * g a‖ ≤
      E.indicator (fun _ => 2 * C) n + ∑ a, ‖f a - g a‖ := by
  classical
  by_cases hn : n ∈ E
  · rw [Set.indicator_of_mem hn]
    by_cases hm : ∃ a : Q → Fin (K + 1), n ∈ pattern a
    · obtain ⟨a, ha⟩ := hm
      rw [sumPattern_of_mem g ha]
      calc
        ‖z - g a‖ ≤ ‖z - f a‖ + ‖f a - g a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add ((norm_sub_le _ _).trans (by linarith [hf a]))
          (Finset.single_le_sum (fun i _ => norm_nonneg (f i - g i)) (Finset.mem_univ a))
    · push Not at hm
      simp only [Set.indicator_of_notMem (hm _), zero_mul, Finset.sum_const_zero, sub_zero]
      exact hz.trans (by linarith [Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) =>
        norm_nonneg (f a - g a))])
  · obtain ⟨a, ha, he⟩ := hgood hn
    rw [Set.indicator_of_notMem hn, zero_add, he, sumPattern_of_mem g ha]
    exact Finset.single_le_sum (fun i _ => norm_nonneg (f i - g i)) (Finset.mem_univ a)

private theorem uniformOfTable (hexp : expPolyStatement) (χ : A →ₐ[ℂ] ℂ) (b : ℕ)
    (hb : 0 < b) (hI : (RingHom.ker χ.toRingHom) ^ b = ⊥) (G : ℕ → A)
    (hG : IsMultiplicative G) (hs : Summable (LocalLabelsSpec.zeroPrimeWeight χ G))
    (φ : C(OnePoint ℂ, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ M N₀ : ℕ, 0 < N₀ ∧
      ∀ N ≥ N₀, ∀ L : A →ₗ[ℂ] ℂ,
        ∃ (c : Fin M → ℂ) (v : Fin M → Phase),
          (∀ i, ‖c i‖ ≤ (M : ℝ)) ∧ (∀ i, IsMultiplicative (v i)) ∧
          prefixAverage N (fun n =>
            ‖φ (L (G n) : OnePoint ℂ) - ∑ i, c i * (v i n : ℂ)‖) < ε := by
  classical
  obtain ⟨v, σ, a, d, basis, hv, hσ, ha, hfactor⟩ :=
    LocalLabels.observationFactorization χ b hb hI G
  -- The first coordinate supplies the exponential and the remaining ones the polynomial.
  let X : ℕ → Row (d + 1) := fun n => WithLp.toLp 2
    (Fin.cons (σ n) (fun i => basis.repr (a n) i))
  let t : Row (d + 1) := WithLp.toLp 2 (Fin.cons 1 (fun _ : Fin d => 0))
  have hX : IsAdditive X := by
    intro m n hm hn hmn
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [X] using hσ m n hm hn hmn
    · change basis.repr (a (m * n)) j = basis.repr (a m) j + basis.repr (a n) j
      rw [ha m n hm hn hmn, map_add, Finsupp.add_apply]
  have ht n : ⟪t, X n⟫_ℝ = σ n := by
    simp [PiLp.inner_apply, Fin.sum_univ_succ, t, X]
  obtain ⟨C, hC, hφ, happ⟩ := hexp (d + 1) (b - 1) φ
  let δ := ε / (2 * (2 * C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Q, hQ, K, table, htable⟩ := LocalLabels.finiteTable χ G hs δ hδ
  let ι := Q → Fin (K + 1)
  -- An exact table entry lets us apply the linear form after restoring the removed factors.
  let E : Set ℕ := {n | ¬ ∃ a : ι, n ∈ pattern a ∧ LocalLabelsSpec.removedPart χ G n = table a}
  let η := ε / ((Fintype.card ι : ℝ) + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨B, N₀, hN₀, happrox⟩ := happ η hη
  choose ci vi hci hvi hpattern using fun i : ι => patternExpansion Q hQ K i
  obtain ⟨M, hM⟩ := padPhaseSum (ι := ι × Fin (2 ^ Fintype.card Q) × Fin B) (B : ℝ)
  refine ⟨M, N₀, hN₀, fun N hN L => ?_⟩
  have hNpos : 0 < N := hN₀.trans_le hN
  obtain ⟨_, _, hsplit, _⟩ := LocalLabels.split χ b hb hI G hG
  choose P hP hobs using fun i : ι => hfactor (table i) (fun _ => L)
  let p : ι → WideAnnulusSpec.Polynomial (d + 1) := fun i => MvPolynomial.rename Fin.succ (P i 0)
  have hp i : (p i).totalDegree ≤ b - 1 :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hP i 0)
  have hentry (i : ι) n (hn : 0 < n) :
      L (table i * LocalLabelsSpec.unitPart χ G n) = (v n : ℂ) * expPolyValue t (p i) (X n) := by
    rw [hobs i 0 n hn, expPolyValue, ht, evaluate, MvPolynomial.eval_rename, ← mul_assoc]
    rfl
  choose marks ce ve _hm _hmass hce herr using fun i : ι =>
    happrox N hN X (p i) t v hX (hp i) hv
  let f : ι → ℕ → ℂ := fun i n => φ (L (table i * LocalLabelsSpec.unitPart χ G n))
  let g : ι → ℕ → ℂ := fun i n => ∑ l, ce i l * (ve i l n : ℂ)
  have herror (i : ι) : prefixAverage N (fun n => ‖f i n - g i n‖) ≤ η / 2 := by
    refine (average_mono N (fun n hn => ?_)).trans (herr i)
    rw [show f i n = φ (((v n : ℂ) * expPolyValue t (p i) (X n)) : OnePoint ℂ) by
      simp only [f, hentry i n (Finset.mem_Icc.mp hn).1]]
  let c : ι × Fin (2 ^ Fintype.card Q) × Fin B → ℂ :=
    fun i => ci i.1 i.2.1 * ce i.1 i.2.2
  let w : ι × Fin (2 ^ Fintype.card Q) × Fin B → Phase :=
    fun i n => vi i.1 i.2.1 n * ve i.1 i.2.2 n
  have hc i : ‖c i‖ ≤ (B : ℝ) := by
    change ‖ci i.1 i.2.1 * ce i.1 i.2.2‖ ≤ (B : ℝ)
    rw [norm_mul]
    calc
      _ ≤ 1 * (B : ℝ) := mul_le_mul (hci _ _) (hce _ _).1 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hw i : IsMultiplicative (w i) := by
    refine ⟨by simp [w, (hvi i.1 i.2.1).1, (hce i.1 i.2.2).2.1.1], ?_⟩
    intro m n hm hn hmn
    simp only [w, (hvi i.1 i.2.1).2 m n hm hn hmn, (hce i.1 i.2.2).2.1.2 m n hm hn hmn]
    ac_rfl
  obtain ⟨c', w', hc', hw', hpack⟩ := hM c w hc hw
  refine ⟨c', w', hc', hw', ?_⟩
  have hsum n (hn : 0 < n) :
      (∑ j, c' j * (w' j n : ℂ)) =
        ∑ i, (pattern i).indicator (fun _ => (1 : ℂ)) n * g i n := by
    rw [hpack n, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [hpattern i n hn, Fintype.sum_prod_type]
    simp only [g, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    simp [c, w]
    ring
  have hbad : (uniformPrefix N hNpos : Measure ℕ).real E ≤ δ := by
    exact (ENNReal.toReal_ofReal hδ.le) ▸
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (htable N hNpos).le
  have hmean n (hn : n ∈ Finset.Icc 1 N) :
      ‖φ (L (G n) : OnePoint ℂ) - ∑ j, c' j * (w' j n : ℂ)‖ ≤
        E.indicator (fun _ => 2 * C) n + ∑ i, ‖f i n - g i n‖ := by
    have hnpos := (Finset.mem_Icc.mp hn).1
    rw [hsum n hnpos]
    refine tableError n _ (fun i => f i n) (fun i => g i n) C hC (hφ _) (fun _ => hφ _) E ?_
    intro h
    change ¬ ¬ ∃ i : ι, n ∈ pattern i ∧ LocalLabelsSpec.removedPart χ G n = table i at h
    obtain ⟨i, hi, he⟩ := not_not.mp h
    exact ⟨i, hi, by rw [(hsplit n hnpos).2, he]⟩
  calc
    _ ≤ prefixAverage N (fun n => E.indicator (fun _ => 2 * C) n + ∑ i, ‖f i n - g i n‖) :=
      average_mono _ hmean
    _ ≤ δ * (2 * C) + ∑ _i : ι, η / 2 := by
      rw [average_add_sum]
      exact add_le_add ((average_le_indicator hNpos E _ _ (fun _ _ => le_rfl)).trans
        (mul_le_mul_of_nonneg_right hbad (by positivity)))
        (Finset.sum_le_sum fun i _ => herror i)
    _ < ε := by
      have hδeq : δ * (2 * (2 * C + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      have hηeq : η * ((Fintype.card ι : ℝ) + 1) = ε := div_mul_cancel₀ _ (by positivity)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      nlinarith

theorem uniformLocalTests_conditional (hexp : expPolyStatement) : uniformLocalTestsStatement.{u} := by
  intro A _ _ _ χ b hb hI G hG φ ε hε
  by_cases hs : Summable (LocalLabelsSpec.zeroPrimeWeight χ G)
  · exact uniformOfTable hexp χ b hb hI G hG hs φ ε hε
  · exact uniformOfVanishes χ b hb hI G hG hs φ ε hε

theorem tightLocalTests_conditional (hexp : expPolyStatement) : tightLocalTestsStatement.{u} := by
  intro A _ _ _ χ b hb hI G hG N hN L hT
  refine ArithmeticShiftLaws.phaseApproximationTests_of_onePoint N hN _ hT fun φ => ?_
  obtain ⟨C, _, hφ⟩ := testBound φ
  refine pa_of_eventual N _ ⟨C, fun j n _ => hφ _⟩ fun ε hε => ?_
  obtain ⟨M, N₀, _, h⟩ := uniformLocalTests_conditional hexp χ b hb hI G hG φ ε hε
  have hrow j : ∃ (c : Fin M → ℂ) (v : Fin M → Phase),
      (∀ i, ‖c i‖ ≤ (M : ℝ)) ∧ (∀ i, IsMultiplicative (v i)) ∧
      (N₀ ≤ N j → prefixAverage (N j) (fun n =>
        ‖φ (L j (G n) : OnePoint ℂ) - ∑ i, c i * (v i n : ℂ)‖) ≤ ε) := by
    by_cases hj : N₀ ≤ N j
    · obtain ⟨c, v, hc, hv, he⟩ := h (N j) hj (L j)
      exact ⟨c, v, hc, hv, fun _ => he.le⟩
    · exact ⟨fun _ => 0, fun _ _ => 1, fun _ => by simp, fun _ => phaseSum_one,
        fun hj' => (hj hj').elim⟩
  choose c v hc hv herr using hrow
  exact ⟨Fin M, inferInstance, c, v, M, hc, hv,
    (hN.2.eventually_ge_atTop N₀).mono fun j hj => herr j hj⟩

end
end ArithmeticShiftLaws.LocalTests

universe v8_closure_d8c0b50760b4773d_u0
theorem _root_.«ArithmeticShiftLaws».«LocalTests».«tightLocalTests» : _root_.«ArithmeticShiftLaws».«LocalTestsSpec».«tightLocalTestsStatement».{v8_closure_d8c0b50760b4773d_u0} :=
  @_root_.«ArithmeticShiftLaws».«LocalTests».«tightLocalTests_conditional».{v8_closure_d8c0b50760b4773d_u0} (@_root_.«ArithmeticShiftLaws».«ExpPoly».«expPoly»)
theorem _root_.«ArithmeticShiftLaws».«LocalTests».«uniformLocalTests» : _root_.«ArithmeticShiftLaws».«LocalTestsSpec».«uniformLocalTestsStatement».{v8_closure_d8c0b50760b4773d_u0} :=
  @_root_.«ArithmeticShiftLaws».«LocalTests».«uniformLocalTests_conditional».{v8_closure_d8c0b50760b4773d_u0} (@_root_.«ArithmeticShiftLaws».«ExpPoly».«expPoly»)
