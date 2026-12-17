import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ExpPoly
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GridTests
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MarkedPolynomials
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.UrysohnsLemma

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TestStability
open Finset MeasureTheory
open scoped BigOperators InnerProductSpace

namespace ArithmeticShiftLaws.ExpPoly

open CoreSpec ExpPolySpec MaxDetScaleSpec WideAnnulusSpec NormalizeDataSpec
  TestStabilitySpec PrimePartsSpec BandDetectionSpec PolyStabilitySpec BinExperimentSpec
  BalancedColour.Specs
open private factorization_primePart from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts

noncomputable section
open scoped Classical

private abbrev coords {m : ℕ} : Row m ≃ₗ[ℝ] (Fin m → ℝ) :=
  WithLp.linearEquiv 2 ℝ _

private def markedRow {m d : ℕ} (J : Row d →ₗ[ℝ] Row m)
    (b : Row d) (z : ℕ → Row d) (E : Finset ℕ) (A : ℕ → Row m)
    (t : Row m) (p : Polynomial m) : MarkedPolynomialsSpec.Row m d :=
  ⟨coords.toLinearMap.comp (J.comp coords.symm.toLinearMap), coords b,
    coords ∘ z, E, coords ∘ A,
    (innerₗ (Row m) t).comp coords.symm.toLinearMap, p⟩

private theorem sum_prefix_primeFactors {N n : ℕ} (hn : n ∈ Icc 1 N)
    {E : Type*} [AddCommMonoid E] (g : ℕ → E)
    (hg : ∀ p, primeExponent p n = 0 → g p = 0) :
    ∑ p ∈ N.primesLE, g p = ∑ p ∈ n.primeFactors, g p := by
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  symm
  apply sum_subset
  · intro p hp
    obtain ⟨hp', hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdiv).trans
      (mem_Icc.mp hn).2, hp'⟩
  · intro p _ hp
    apply hg
    by_contra h
    exact hp (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr h)

private theorem primePart_sum {m N n : ℕ} {E : Finset ℕ} (hE : E ⊆ N.primesLE)
    (hn : n ∈ Icc 1 N) {A : ℕ → Row m} (hA : IsAdditive A) :
    A (primePart E n) =
      ∑ p ∈ n.primeFactors, if p ∈ E then A (p ^ primeExponent p n) else 0 := by
  have hE' : IsPrimeSet E := fun p hp => (Nat.mem_primesLE.mp (hE hp)).2
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  have hpos := (primeParts_spec E n hE' hn0).1
  have hrepr : A (primePart E n) = primePowerSum ∅ (fun p k => A (p ^ k)) (primePart E n) :=
    primePowerSum_unique ∅ _ A (additive_one A hA)
      (fun u v hu hv _ _ hc => hA u v hu hv hc) (fun _ _ _ _ _ => rfl)
      _ hpos (by simp [CoreSpec.Avoids])
  rw [hrepr]
  simp only [primePowerSum, PrimePartsSpec.primePowerSum]
  simp only [notMem_empty, not_false_eq_true, filter_true, ← sum_filter]
  have hfac (p : ℕ) : primeExponent p (primePart E n) =
      if p ∈ E then primeExponent p n else 0 := factorization_primePart E hE' n p
  have hset : (primePart E n).primeFactors = n.primeFactors.filter (· ∈ E) := by
    ext p
    rw [mem_filter, ← Nat.support_factorization, ← Nat.support_factorization,
      Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    change primeExponent p (primePart E n) ≠ 0 ↔ primeExponent p n ≠ 0 ∧ p ∈ E
    by_cases hp : p ∈ E <;> simp [hfac, hp]
  rw [hset]
  exact sum_congr rfl fun p hp => by
    change A (p ^ primeExponent p (primePart E n)) = _
    rw [hfac, ite_eq_left (mem_filter.mp hp).2]

private theorem marked_observation {m d N n : ℕ} (hn : n ∈ Icc 1 N)
    (J : Row d →ₗ[ℝ] Row m) (b W x : Row d) (z : ℕ → Row d)
    (E : Finset ℕ) (A : ℕ → Row m) (t : Row m) (p : Polynomial m)
    (hE : E ⊆ N.primesLE) (hA : IsAdditive A) :
    MarkedPolynomialsSpec.observation (markedRow J b z E A t p) (coords x) n =
      expPolyValue t p
        (J (b + (∑ q ∈ N.primesLE, (primeExponent q n : ℝ) • z q) + W + (x - W)) +
          A (primePart E n)) := by
  suffices hx : MarkedPolynomialsSpec.reconstructed (markedRow J b z E A t p) (coords x) n =
      coords (J (b + (∑ q ∈ N.primesLE, (primeExponent q n : ℝ) • z q) + W + (x - W)) +
          A (primePart E n)) by
    simp only [MarkedPolynomialsSpec.observation, hx]
    rfl
  have hcoord (q : ℕ) :
      MarkedPolynomialsSpec.contribution (markedRow J b z E A t p) q (primeExponent q n) =
        coords (J ((primeExponent q n : ℝ) • z q) +
          if q ∈ E then A (q ^ primeExponent q n) else 0) := by
    by_cases hq : q ∈ E <;>
      simp [MarkedPolynomialsSpec.contribution, markedRow, hq]
  rw [MarkedPolynomialsSpec.reconstructed]

  have hs : (∑ q ∈ n.primeFactors.filter (fun q =>
      q ∈ (markedRow J b z E A t p).E ∨ (markedRow J b z E A t p).z q ≠ 0),
      MarkedPolynomialsSpec.contribution (markedRow J b z E A t p) q (primeExponent q n)) =
      ∑ q ∈ n.primeFactors,
        coords (J ((primeExponent q n : ℝ) • z q) +
          if q ∈ E then A (q ^ primeExponent q n) else 0) := by
    simp only [hcoord]
    apply sum_subset (filter_subset _ _)
    intro q hq hnot
    have hnot' : q ∉ E ∧ z q = 0 := by
      simpa [hq, markedRow] using hnot
    simp [hnot'.1, hnot'.2]
  change coords (J (b + x)) + _ = _
  rw [hs]
  rw [← map_sum, sum_add_distrib, ← map_sum, ← sum_prefix_primeFactors hn
    (fun q => (primeExponent q n : ℝ) • z q) (fun q h => by simp [h]),
    ← primePart_sum hE hn hA]
  simp only [← map_add]
  apply congrArg coords
  simp only [map_add, map_sub]
  abel

private theorem avg_mono (N : ℕ) {a b : ℕ → ℝ}
    (h : ∀ n ∈ Icc 1 N, a n ≤ b n) : prefixAverage N a ≤ prefixAverage N b :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private theorem avg_add (N : ℕ) (a b : ℕ → ℝ) :
    prefixAverage N (fun n => a n + b n) = prefixAverage N a + prefixAverage N b := by
  simp [CoreSpec.prefixAverage, sum_add_distrib, add_div]

private theorem avg_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    prefixAverage N (fun _ => c) = c := by
  simp [CoreSpec.prefixAverage, Nat.card_Icc, show (N : ℝ) ≠ 0 by positivity]

private theorem avg_mul (N : ℕ) (a : ℝ) (b : ℕ → ℝ) :
    prefixAverage N (fun n => a * b n) = a * prefixAverage N b := by
  simp only [prefixAverage, CoreSpec.prefixAverage]
  rw [← mul_sum, mul_div_assoc]

private theorem avg_sum {ι : Type} [Fintype ι] (N : ℕ) (f : ι → ℕ → ℝ) :
    prefixAverage N (fun n => ∑ i, f i n) = ∑ i, prefixAverage N (f i) := by
  simp only [CoreSpec.prefixAverage, sum_div]
  exact sum_comm

private theorem avg_bad {N : ℕ} (S : Finset ℕ) (hS : S ⊆ Icc 1 N) :
    prefixAverage N (fun n => if n ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) / N := by
  simp only [prefixAverage, CoreSpec.prefixAverage]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hS]
  simp

private theorem avg_error {N : ℕ} (hN : 0 < N) {f g : ℕ → ℂ}
    {S : Finset ℕ} (hS : S ⊆ Icc 1 N) {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcard : (S.card : ℝ) ≤ δ * N)
    (hsmall : ∀ n ∈ Icc 1 N, n ∉ S → ‖f n - g n‖ ≤ a)
    (hlarge : ∀ n ∈ Icc 1 N, ‖f n - g n‖ ≤ b) :
    prefixAverage N (fun n => ‖f n - g n‖) ≤ a + b * δ := by
  calc
    _ ≤ prefixAverage N (fun n => a + b * (if n ∈ S then 1 else 0)) := by
      apply avg_mono
      intro n hn
      by_cases hs : n ∈ S
      · simp only [hs, ite_true, mul_one]
        linarith [hlarge n hn]
      · simpa [hs] using hsmall n hn hs
    _ ≤ _ := by
      rw [avg_add, avg_const hN, avg_mul, avg_bad S hS]
      gcongr
      exact (div_le_iff₀ (by positivity)).mpr hcard

private theorem large_box (V δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (d N : ℕ) (_hN : 0 < N) (W : ℕ → Row d),
      prefixAverage N (fun n => ‖W n‖ ^ 2) ≤ V →
      ((((Icc 1 N).filter fun n => ∃ i, R < |W n i|).card : ℝ)) ≤ δ * N := by
  let R := max 1 (V / δ)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨R, hR, fun d N hN W hW => ?_⟩
  let S := (Icc 1 N).filter fun n => ∃ i, R < |W n i|
  have hm : R ^ 2 * ((S.card : ℝ) / N) ≤ V := by
    rw [← avg_bad S (filter_subset _ _), ← avg_mul]
    refine (avg_mono N fun n _ => ?_).trans hW
    by_cases h : n ∈ S
    · obtain ⟨i, hi⟩ := (mem_filter.mp h).2
      simp only [h, ite_true, mul_one]
      rw [EuclideanSpace.real_norm_sq_eq]
      refine le_trans ?_ (single_le_sum (fun j _ => sq_nonneg (W n j)) (mem_univ i))
      rw [← sq_abs (W n i)]
      gcongr
    · simp [h]
  have hN' : (0 : ℝ) < N := by positivity
  have hv : V ≤ δ * R ^ 2 := calc
    V = δ * (V / δ) := by field_simp
    _ ≤ δ * R := mul_le_mul_of_nonneg_left (le_max_right ..) hδ.le
    _ ≤ δ * R ^ 2 := by
      gcongr
      exact le_self_pow₀ (le_max_left ..) (by decide)
  exact (div_le_iff₀ hN').mp ((le_of_mul_le_mul_left (hm.trans (by simpa [mul_comm] using hv)) (by positivity)))

private theorem norm_weighted_sub {ι : Type} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (z : ℂ) (f : ι → ℂ) :
    ‖z - ∑ i, (w i : ℂ) * f i‖ ≤ ∑ i, w i * ‖z - f i‖ := by
  have he : z - ∑ i, (w i : ℂ) * f i = ∑ i, (w i : ℂ) * (z - f i) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum, hs,
      Complex.ofReal_one, one_mul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp [abs_of_nonneg (hw _)]

private theorem smooth_grid_error {d L K : ℕ} (hL : 0 < L)
    (h θ P C δ : ℝ) (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (w : (Fin d → Fin L) → (Fin d → Fin (2*K+1)) → C(GridTestsSpec.Torus d, ℝ))
    (hw : ∀ s a z, 0 ≤ w s a z) (hs : ∀ s z, ∑ a, w s a z = 1)
    (hoff : ∀ s a x, ¬GridTestsSpec.strip θ h s x →
      w s a (GridTestsSpec.turns P x) = if GridTestsSpec.cell K h s x = a then 1 else 0)
    (x : GridTestsSpec.Point d) (T : ℂ)
    (S : (Fin d → Fin L) → (Fin d → Fin (2*K+1)) → ℂ)
    (hT : ‖T‖ ≤ C) (hS : ∀ s a, ‖S s a‖ ≤ C) :
    let U := (↑(Fintype.card (Fin d → Fin L)) : ℂ)⁻¹ *
      ∑ s, ∑ a, (w s a (GridTestsSpec.turns P x) : ℂ) * S s a
    ‖T - U‖ ≤ 2*C ∧
    ((∀ s, ‖T - S s (GridTestsSpec.cell K h s x)‖ ≤ δ) →
      ‖T - U‖ ≤ δ + 2*C*(2*d*θ + 2*d/L)) := by
  let I := Fin d → Fin L
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  let F (s : I) := ∑ a, (w s a (GridTestsSpec.turns P x) : ℂ) * S s a
  have hsum : ∑ _ : I, (Fintype.card I : ℝ)⁻¹ = 1 := by
    simp [hI.ne']
  have hbound (s : I) : ‖T - F s‖ ≤ 2*C := by
    refine (norm_weighted_sub _ (fun a => hw s a _) (hs s _) _ _).trans ?_
    calc
      _ ≤ ∑ a, w s a (GridTestsSpec.turns P x) * (2*C) := by
        apply sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le T (S s a)).trans (by linarith [hS s a])) (hw s a _)
      _ = _ := by rw [← sum_mul, hs, one_mul]
  have hsplit : ‖T - (↑(Fintype.card I) : ℂ)⁻¹ * ∑ s, F s‖ ≤
      ∑ s, (Fintype.card I : ℝ)⁻¹ * ‖T - F s‖ := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_sum] using
      norm_weighted_sub (ι := I) (fun _ => (Fintype.card I : ℝ)⁻¹)
        (fun _ => inv_nonneg.mpr hI.le) hsum T F
  refine ⟨hsplit.trans ?_, fun hclose => hsplit.trans ?_⟩
  · calc
      _ ≤ ∑ _ : I, (Fintype.card I : ℝ)⁻¹ * (2*C) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hbound s) (by positivity)
      _ = _ := by rw [← sum_mul, hsum, one_mul]
  · have hpoint (s : I) :
        ‖T - F s‖ ≤ δ + (if GridTestsSpec.strip θ h s x then 2*C else 0) := by
      by_cases hb : GridTestsSpec.strip θ h s x
      · simp only [hb, ite_true]
        linarith [hbound s]
      · have he : F s = S s (GridTestsSpec.cell K h s x) := by
          simp only [F, hoff _ _ _ hb, apply_ite Complex.ofReal, Complex.ofReal_zero,
            Complex.ofReal_one, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
        simpa [he, hb] using hclose s
    calc
      _ ≤ ∑ s : I, (Fintype.card I : ℝ)⁻¹ *
          (δ + (if GridTestsSpec.strip θ h s x then 2*C else 0)) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpoint s) (by positivity)
      _ = δ + 2*C * (((univ.filter fun s : I => GridTestsSpec.strip θ h s x).card : ℝ) /
          Fintype.card I) := by
        simp only [mul_add, sum_add_distrib, ← sum_mul (a := δ), hsum, one_mul, ← mul_sum,
          ← sum_filter, sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        gcongr
        simpa [I, Fintype.card_fun] using GridTests.stripFraction d L hL θ h hθ x

private abbrev onePhase : Phase := fun _ => 1

private theorem onePhase_mul : IsMultiplicative onePhase :=
  ⟨rfl, by intros; simp⟩

private theorem mulPhase {v u : Phase} (hv : IsMultiplicative v) (hu : IsMultiplicative u) :
    IsMultiplicative (fun n => v n * u n) :=
  ⟨by simp [hv.1, hu.1], fun m n hm hn hc => by
    dsimp only
    rw [hv.2 m n hm hn hc, hu.2 m n hm hn hc]
    ac_rfl⟩

private theorem zpowPhase {v : Phase} (hv : IsMultiplicative v) (k : ℤ) :
    IsMultiplicative (fun n => v n ^ k) :=
  ⟨by simp [hv.1], fun m n hm hn hc => by
    dsimp only
    rw [hv.2 m n hm hn hc, mul_zpow]⟩

private theorem one_allowed (N B : ℕ) (Q : Finset ℕ) (v : Phase) :
    IsExpPolyPhase N B Q v onePhase := by
  refine ⟨onePhase_mul, 0, fun _ => 0, onePhase, 0, ?_⟩
  simp [onePhase_mul, onePhase]

private theorem allowed_mono {N B B' : ℕ} {Q Q' : Finset ℕ} {v w : Phase}
    (h : IsExpPolyPhase N B Q v w) (hB : B ≤ B') (hQ : Q ⊆ Q') :
    IsExpPolyPhase N B' Q' v w := by
  obtain ⟨hw, t, e, u, k, hcost, he, hu, hav, hk, hform⟩ := h
  exact ⟨hw, t, e, u, k, hcost.trans (by exact_mod_cast hB), he, hu,
    fun n hn => hav n (fun p hp => hn p (hQ hp)), hk.trans hB, hform⟩

private theorem allowed_rotate {N B : ℕ} {Q : Finset ℕ} {w v : Phase}
    (h : IsExpPolyPhase N B Q onePhase w) (hv : IsMultiplicative v) (j : ℤ)
    (hj : j.natAbs ≤ B) : IsExpPolyPhase N B Q v (fun n => w n * v n ^ j) := by
  obtain ⟨hw, t, e, u, k, hcost, he, hu, hav, hk, hform⟩ := h
  refine ⟨mulPhase hw (zpowPhase hv _), t, e, u, j, hcost, he, hu, hav, hj, fun n hn => ?_⟩
  simp [hform n hn, onePhase]

private def HasExpansion (N B : ℕ) (v : Phase) (T : ℕ → ℂ) (δ : ℝ) : Prop :=
  ∃ (Q : Finset ℕ) (c : Fin B → ℂ) (w : Fin B → Phase),
    Q ⊆ N.primesLE ∧ (∑ q ∈ Q, (q : ℝ)⁻¹) ≤ B ∧
    (∀ j, ‖c j‖ ≤ B ∧ IsExpPolyPhase N B Q v (w j)) ∧
    prefixAverage N (fun n => ‖T n - ∑ j, c j * (w j n : ℂ)‖) ≤ δ

private theorem pack_expansion {ι : Type} [Fintype ι] {N B : ℕ}
    (hB : Fintype.card ι ≤ B) {v : Phase} {T : ℕ → ℂ} {δ : ℝ}
    (Q : Finset ℕ) (c : ι → ℂ) (w : ι → Phase) (hQ : Q ⊆ N.primesLE)
    (hmass : (∑ q ∈ Q, (q : ℝ)⁻¹) ≤ B)
    (hw : ∀ i, ‖c i‖ ≤ B ∧ IsExpPolyPhase N B Q v (w i))
    (hδ : prefixAverage N (fun n => ‖T n - ∑ i, c i * (w i n : ℂ)‖) ≤ δ) :
    HasExpansion N B v T δ := by
  let e : ι ↪ Fin B := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hB)
  let c' (j : Fin B) : ℂ := if h : j ∈ Set.range e then c (Classical.choose h) else 0
  let w' (j : Fin B) : Phase := if h : j ∈ Set.range e then w (Classical.choose h) else onePhase
  have he (i : ι) : c' (e i) = c i ∧ w' (e i) = w i := by
    have hi : e i ∈ Set.range e := ⟨i, rfl⟩
    have hh : (Classical.choose hi : ι) = i := e.injective (Classical.choose_spec hi)
    simp only [c', w', dite_eq_left hi, hh, and_self]
  have hsum' (n : ℕ) : (∑ j, c' j * (w' j n : ℂ)) = ∑ i, c i * (w i n : ℂ) := by
    calc
      _ = ∑ j ∈ univ.map e, c' j * (w' j n : ℂ) := by
        symm
        apply sum_subset (subset_univ _)
        intro j _ hj
        simp only [c', dite_eq_right (show j ∉ Set.range e by simpa using hj), zero_mul]
      _ = _ := by
        rw [sum_map]
        exact sum_congr rfl fun i _ => by rw [(he i).1, (he i).2]
  refine ⟨Q, c', w', hQ, hmass, fun j => ?_, ?_⟩
  · by_cases h : j ∈ Set.range e
    · simpa only [c', w', dite_eq_left h] using hw (Classical.choose h)
    · simp only [c', w', dite_eq_right h, norm_zero]
      exact ⟨by positivity, one_allowed ..⟩
  · simpa only [hsum'] using hδ

private theorem expansion_mono {N B B' : ℕ} {v : Phase} {T : ℕ → ℂ}
    {δ : ℝ} (h : HasExpansion N B v T δ) (hB : B ≤ B') :
    HasExpansion N B' v T δ := by
  obtain ⟨Q, c, w, hQ, hmass, hw, he⟩ := h
  exact pack_expansion (by simpa using hB) Q c w hQ
    (hmass.trans (by exact_mod_cast hB))
    (fun i => ⟨(hw i).1.trans (by exact_mod_cast hB), allowed_mono (hw i).2 hB (Subset.rfl)⟩) he

private theorem table_grid_error {ι : Type} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (c : ℂ) (hc : ‖c‖ ≤ 1)
    (F G K : ι → ℕ → ℂ) (w : ι → ℕ → ℝ) (C α β : ℝ)
    (hw : ∀ i n, w i n ∈ Set.Icc 0 1)
    (hG : ∀ i n, ‖G i n‖ ≤ C)
    (hF : ∀ i, prefixAverage N (fun n => ‖F i n - G i n‖) ≤ β)
    (hK : ∀ i n, n ∈ Icc 1 N → ‖(w i n : ℂ) - K i n‖ ≤ α) :
    prefixAverage N (fun n =>
      ‖c * (∑ i, (w i n : ℂ) * F i n) - c * (∑ i, K i n * G i n)‖) ≤
        (Fintype.card ι : ℝ) * (β + α * C) := by
  calc
    _ ≤ prefixAverage N (fun n => ∑ i, (‖F i n - G i n‖ + α * C)) := by
      apply avg_mono N
      intro n hn
      rw [← mul_sub, norm_mul, ← sum_sub_distrib]
      refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      have hsplit :
          (w i n : ℂ) * F i n - K i n * G i n =
            (w i n : ℂ) * (F i n - G i n) + ((w i n : ℂ) - K i n) * G i n := by ring
      rw [hsplit]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i n).1]
      apply add_le_add
      · simpa using mul_le_mul_of_nonneg_right (hw i n).2 (norm_nonneg (F i n - G i n))
      · exact mul_le_mul (hK i n hn) (hG i n) (norm_nonneg _) ((norm_nonneg _).trans (hK i n hn))
    _ ≤ _ := by
      rw [avg_sum]
      calc
        _ ≤ ∑ _ : ι, (β + α * C) := by
          apply sum_le_sum
          intro i _
          rw [avg_add, avg_const hN]
          exact add_le_add_left (hF i) _
        _ = _ := by simp [mul_add]

private theorem choose_strips (d : ℕ) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ (L : ℕ) (θ : ℝ), 0 < L ∧ 0 < θ ∧ θ < 1/2 ∧
      2*C*(2*d*θ + 2*d/L) ≤ δ := by
  let T : ℝ := 8 * (C+1) * (d+1)
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (T / δ)
  have hL' : 0 < L := by exact_mod_cast (div_pos hT hδ).trans hL
  let θ := min (1/4 : ℝ) (δ/T)
  refine ⟨L, θ, hL', lt_min (by norm_num) (div_pos hδ hT),
    (min_le_left ..).trans_lt (by norm_num), ?_⟩
  have hfrac : (L : ℝ)⁻¹ ≤ δ/T := by
    apply (le_div_iff₀ hT).mpr
    calc
      _ = T / L := by ring
      _ ≤ δ := (div_le_iff₀ (by positivity)).mpr (by
        simpa [mul_comm] using ((div_lt_iff₀ hδ).mp hL).le)
  have hcost : 8 * C * d ≤ T := by
    dsimp [T]
    gcongr <;> linarith
  calc
    _ ≤ 2*C*(2*d*(δ/T) + 2*d*(δ/T)) := by
      rw [div_eq_mul_inv (2 * (d : ℝ))]
      gcongr
      exact min_le_right .. 
    _ = (8*C*d) * (δ/T) := by ring
    _ ≤ T * (δ/T) := mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = δ := by field_simp

private theorem marked_mass_bound {m d N : ℕ} (J : Row d →ₗ[ℝ] Row m)
    (b : Row d) (z : ℕ → Row d) (E S : Finset ℕ) (A : ℕ → Row m)
    (t : Row m) (p : Polynomial m)
    (hS : ∀ p, z p ≠ 0 → p ∈ S) :
    MarkedPolynomialsSpec.markedPrimes (markedRow J b z E A t p) N ⊆ N.primesLE ∧
    (∑ q ∈ MarkedPolynomialsSpec.markedPrimes (markedRow J b z E A t p) N,
      (q : ℝ)⁻¹) ≤ bandMass E + bandMass S := by
  have hm (q : ℕ) (hq : q ∈ MarkedPolynomialsSpec.markedPrimes (markedRow J b z E A t p) N) :
      q ≤ N ∧ q.Prime ∧ (q ∈ E ∨ z q ≠ 0) := by
    simpa [MarkedPolynomialsSpec.markedPrimes, markedRow] using hq
  refine ⟨fun q hq => Nat.mem_primesLE.mpr ⟨(hm q hq).1, (hm q hq).2.1⟩, ?_⟩
  calc
    _ ≤ ∑ q ∈ E ∪ S, (q : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg
      (fun q hq => mem_union.mpr ((hm q hq).2.2.imp id (hS q))) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have hle := sum_union_inter (s₁ := E) (s₂ := S) (f := fun q : ℕ => (q : ℝ)⁻¹)
      simp only [bandMass, one_div]
      linarith [sum_nonneg (s := E ∩ S) (f := fun q : ℕ => (q : ℝ)⁻¹)
        (fun _ _ => by positivity)]

/-- Uniform finite phase expansion of the smoothed grid and its marked tables. -/
private theorem grid_approximation (m d D : ℕ) (φ : ℂ → ℂ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {C R κ M δ : ℝ} (hC : 0 ≤ C) (hbound : ∀ z, ‖φ z‖ ≤ C)
    (hR : 0 < R) (hκ : 0 < κ) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ (N : ℕ), 0 < N → ∀ (F : MarkedPolynomialsSpec.Row m d),
      IsAdditive F.A → F.P.totalDegree ≤ D →
      (∑ p ∈ MarkedPolynomialsSpec.markedPrimes F N, (p : ℝ)⁻¹) ≤ M →
      ∀ (c : GridTestsSpec.Point d) (e : Fin d → ℕ → ℝ),
        (∀ i, |c i| ≤ 1) → (∀ i, ∑ p ∈ N.primesLE, (e i p)^2 / (p : ℝ) ≤ 1) →
        ∀ (T : ℕ → ℂ) (bad : Finset ℕ), bad ⊆ Icc 1 N →
          (bad.card : ℝ) ≤ 4 * δ * N →
          (∀ n ∈ Icc 1 N, ‖T n‖ ≤ C) →
          (∀ n ∈ Icc 1 N, n ∉ bad →
            let W := GridTestsSpec.normalizedPoint N N.primesLE c e n
            (∀ i, |W i| ≤ R) ∧ ∀ x, GridTestsSpec.squaredLength (W - x) < κ^2 →
              ‖T n - φ (MarkedPolynomialsSpec.observation F x n)‖ ≤ δ) →
          HasExpansion N B onePhase T ((4 + 8*C) * δ) := by
  obtain ⟨L, θ, hL, hθ, hθ', hstrips⟩ := choose_strips d hC hδ
  obtain ⟨K, h, hh, _, _, hreps, w, hw, hws, hoff, hfour⟩ :=
    GridTests.periodicGrid d L hL R κ θ hR hκ hθ hθ'
  let I := Fin d → Fin L
  let X := Fin d → Fin (2*K+1)
  let J := I × X
  let P : ℝ := (2*(K : ℝ)+1)*h
  let τ : ℝ := δ / (Fintype.card J + 1)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨H, a, b, _, hb, happ⟩ := hfour (τ / (C+1)) (by positivity)
  let freq (j : J × Fin H) := a j.1.1 j.1.2 j.2
  choose bound hbound' hfreq using fun j : J × Fin H =>
    GridTests.restrictedCharacters d P (freq j)
  let E := ∑ j, bound j
  have hE (j : J × Fin H) : bound j ≤ E :=
    single_le_sum (fun i _ => hbound' i) (mem_univ j)
  let reps (j : J) := GridTestsSpec.representative h j.1 j.2
  let equiv : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  obtain ⟨K', ht⟩ := MarkedPolynomials.finiteApproximation m d D (Fintype.card J) M C
    φ hM hC hφ hφc hbound τ hτ
  let ι := (J × Fin H) × Fin K'
  obtain ⟨B, hB⟩ := exists_nat_gt (max (Fintype.card ι : ℝ)
    (max (H * K' : ℝ) (max E M)))
  have hsize : Fintype.card ι ≤ B := by
    exact_mod_cast ((le_max_left ..).trans hB.le : (Fintype.card ι : ℝ) ≤ B)
  have hBK : (H * K' : ℝ) ≤ B :=
    (le_max_left ..).trans ((le_max_right ..).trans hB.le)
  have hBE : E ≤ B :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hB.le))
  have hBM : M ≤ B :=
    (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hB.le))
  refine ⟨B, fun N hN F hFA hFP hFM c e hc he T bad hbad hcard hT hclose => ?_⟩
  let Q := MarkedPolynomialsSpec.markedPrimes F N
  have hQ : Q ⊆ N.primesLE := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨by simpa using hp'.1, hp'.2.1⟩
  have hprime : IsPrimeSet N.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2
  choose η t f htf hf hchar using fun j =>
    hfreq j N hN N.primesLE hprime c e hc he
  choose v hv hval _ using fun j : J × Fin H => GridTests.valuationPhase N.primesLE (t j) (f j)
  obtain ⟨g, u, hg, hu, hav, huB, huδ⟩ := ht N F hN hFA hFP hFM (reps ∘ equiv.symm)
  let cp (j : ι) : ℂ := (↑(Fintype.card I) : ℂ)⁻¹ *
    (b j.1.1.1 j.1.1.2 j.1.2 * (η j.1 : ℂ)) * g (equiv j.1.1) j.2
  let vp (j : ι) : Phase := fun n => v j.1 n * u j.2 n
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hI : (1 : ℝ) ≤ Fintype.card I := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hInv : ‖(↑(Fintype.card I) : ℂ)⁻¹‖ ≤ 1 := by
    simpa using inv_le_one_of_one_le₀ hI
  apply pack_expansion hsize Q cp vp hQ (hFM.trans hBM)
  · intro j
    constructor
    · simp only [cp, norm_mul, Circle.norm_coe, mul_one]
      exact (mul_le_mul ((mul_le_mul hInv (hb _ _ _) (norm_nonneg _) (by norm_num)).trans
        (one_mul _).le) (hg _ _) (norm_nonneg _) (by positivity)).trans hBK
    · refine ⟨mulPhase ⟨(hv j.1).1, fun m n hm hn _ => (hv j.1).2 m n hm hn⟩ (hu _),
        t j.1, f j.1, u j.2, 0, (htf j.1).trans ((hE _).trans hBE), hf _, hu _, hav _, by simp,
        fun n _ => ?_⟩
      simp [vp, hval, onePhase]
  · let W (n : ℕ) := GridTestsSpec.normalizedPoint N N.primesLE c e n
    let weight (j : J) (n : ℕ) := w j.1 j.2 (GridTestsSpec.turns P (W n))
    let S (j : J) (n : ℕ) := φ (MarkedPolynomialsSpec.observation F (reps j) n)
    let G (j : J) (n : ℕ) := ∑ i, g (equiv j) i * (u i n : ℂ)
    let U (n : ℕ) := (↑(Fintype.card I) : ℂ)⁻¹ *
      ∑ j, (weight j n : ℂ) * S j n
    let Z (j : J) (n : ℕ) := ∑ i, b j.1 j.2 i * (η (j,i) : ℂ) * (v (j,i) n : ℂ)
    have hU (n : ℕ) (hn : n ∈ Icc 1 N) : ‖T n - U n‖ ≤ 2*C ∧
        (n ∉ bad → ‖T n - U n‖ ≤ 2*δ) := by
      have hs := smooth_grid_error hL h θ P C δ hθ.le hC hδ.le w hw hws hoff
        (W n) (T n) (fun s a => S (s,a) n) (hT n hn) (fun _ _ => hbound _)
      have heU : U n = (↑(Fintype.card I) : ℂ)⁻¹ *
          ∑ s : I, ∑ a : X, (w s a (GridTestsSpec.turns P (W n)) : ℂ) * S (s,a) n := by
        unfold U
        dsimp only [J]
        rw [Fintype.sum_prod_type]
      rw [heU]
      refine ⟨hs.1, fun hgood => (hs.2 fun s => ?_).trans
        (show δ + 2*C*(2*d*θ + 2*d/L) ≤ 2*δ by linarith)⟩
      obtain ⟨hbox, hpert⟩ := hclose n hn hgood
      exact hpert _ (hreps s (W n) hbox)
    have hUavg := avg_error hN hbad (show 0 ≤ 2*δ by positivity)
      (show 0 ≤ 2*C by positivity) hcard (fun n hn => (hU n hn).2) (fun n hn => (hU n hn).1)
    have hZ (j : J) (n : ℕ) (hn : n ∈ Icc 1 N) :
        ‖(weight j n : ℂ) - Z j n‖ ≤ τ / (C+1) := by
      have heq (i : Fin H) :
          UnitAddTorus.mFourier (a j.1 j.2 i) (GridTestsSpec.turns P (W n)) =
          (η (j,i) : ℂ) * (v (j,i) n : ℂ) := by
        exact (hchar (j,i) n (mem_Icc.mp hn).1).trans (by rw [hval])
      simpa only [weight, Z, heq, mul_assoc] using (happ j.1 j.2 (GridTestsSpec.turns P (W n))).le
    have hw' (j : J) (n : ℕ) : weight j n ∈ Set.Icc 0 1 :=
      ⟨hw _ _ _, (single_le_sum (fun a _ => hw j.1 a _) (mem_univ j.2)).trans_eq (hws _ _)⟩
    have htable (j : J) : prefixAverage N (fun n => ‖S j n - G j n‖) ≤ τ := by
      simpa [S, G] using huδ (equiv j)
    have hV := table_grid_error hN _ hInv S G Z weight C (τ / (C+1)) τ
      hw' (fun j n => huB (equiv j) n) htable hZ
    have hfactor (n : ℕ) : (∑ j, cp j * (vp j n : ℂ)) =
        (↑(Fintype.card I) : ℂ)⁻¹ * ∑ j, Z j n * G j n := by
      dsimp only [ι]
      simp only [Fintype.sum_prod_type, cp, vp, Z, G, Circle.coe_mul]
      simp_rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      ring
    have herror :
        (Fintype.card J : ℝ) * (τ + τ / (C+1) * C) ≤ 2 * δ := by
      have hm : τ / (C+1) * C ≤ τ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < C+1)]
        nlinarith [hτ.le]
      calc
        _ ≤ (Fintype.card J : ℝ) * (2*τ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 2*δ := by
          dsimp [τ]
          rw [show (Fintype.card J : ℝ) * (2 * (δ / (Fintype.card J + 1))) =
              (2 * δ * Fintype.card J) / (Fintype.card J + 1) by ring]
          rw [div_le_iff₀ (by positivity)]
          nlinarith
    calc
      _ ≤ prefixAverage N (fun n =>
        ‖T n - U n‖ + ‖U n - ∑ j, cp j * (vp j n : ℂ)‖) :=
          avg_mono N fun n _ => norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        rw [avg_add]
        have hvavg : prefixAverage N (fun n => ‖U n - ∑ j, cp j * (vp j n : ℂ)‖) ≤ 2*δ :=
          (by simpa only [hfactor, U] using hV.trans herror)
        nlinarith

private theorem expValue_coordinates {m d : ℕ} (J : Row d →ₗ[ℝ] Row m)
    (t : Row m) (p : Polynomial m) (a : Row m) (direction : Row d) (q : Polynomial d)
    (hdir : ∀ x, ⟪direction, x⟫_ℝ = ⟪t, J x⟫_ℝ)
    (hq : ∀ x, evaluate q x = (Real.exp ⟪t, a⟫_ℝ : ℂ) * evaluate p (J x + a))
    (x : Row d) :
    expPolyValue t p (J x + a) = expPolyValue direction q x := by
  rw [expPolyValue, expPolyValue, hdir, inner_add_right, Real.exp_add, Complex.ofReal_mul, hq, mul_assoc]

private theorem compact_approximation (stability : testStabilityStatement)
    (m D : ℕ) (φ : ℂ → ℂ) (hφ : Continuous φ) (hK : HasCompactSupport φ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B N₀ : ℕ, 0 < N₀ ∧
      ∀ N ≥ N₀, ∀ (A : ℕ → Row m) (p : Polynomial m) (t : Row m),
        IsAdditive A → p.totalDegree ≤ D →
        HasExpansion N B onePhase (fun n => φ (expPolyValue t p (A n))) ε := by
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  let C := max C' 0
  have hC : 0 ≤ C := le_max_right ..
  have hb (z : ℂ) : ‖φ z‖ ≤ C := by
    by_cases hz : φ z = 0
    · simpa [hz] using hC
    · exact (hC' z (subset_closure hz)).trans (le_max_left ..)
  let δ := min (1/8 : ℝ) (ε / (4 + 8*C))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ' : δ < 1 / 4 := (min_le_left ..).trans_lt (by norm_num)
  have hδerr : (4 + 8*C) * δ ≤ ε := calc
    _ ≤ (4 + 8*C) * (ε / (4 + 8*C)) :=
      mul_le_mul_of_nonneg_left (min_le_right ..) (by linarith)
    _ = _ := by field_simp
  obtain ⟨y, α, β, ηmin, M, V, ρ, κ, N₀, w, _, hαβ, hβ, _, hM, hV, _, hκ, _, hN₀, _, hs⟩ :=
    stability m D δ hδ hδ' φ hφ hK
  obtain ⟨R, hR, hbox⟩ := large_box V δ hδ
  choose B hB using fun i : Fin (m+2) => grid_approximation m i.val D φ hφ hK
    hC hb hR hκ (show 0 ≤ 2*M by positivity) hδ
  refine ⟨∑ i, B i, N₀, by omega, fun N hN A p t hA hp => ?_⟩
  have hN' : 0 < N := by omega
  obtain ⟨hA', _, data, J, _, _, _, _, _, hpoly⟩ := hs N hN A hA
  obtain ⟨direction, q, hd, _, heval, good, hgood, hgcard, hg, _⟩ := hpoly t p hp
  let A' := replaceLargePowers y A
  let E := data.exceptions
  let W := data.rows.remainder N
  let Y := fun n => matrixMul data.B
    (primeContribution (primePool N α E) data.coordinates.labels n)
  let F := markedRow J (data.rows.center N) (data.rows.mark N) E A' t p
  have hFA : IsAdditive F.A := by
    intro a b ha hb hab
    change coords (A' (a * b)) = coords (A' a) + coords (A' b)
    exact (congrArg coords (hA' a b ha hb hab)).trans (map_add coords _ _)
  have hmass := (marked_mass_bound (N := N) J (data.rows.center N) (data.rows.mark N) E data.markSupport
    A' t p data.mark_supported).2.trans (by linarith [data.mass_bound, data.mark_mass] : _ ≤ 2*M)
  have hmoment := data.moment
  let S := (Icc 1 N).filter fun n => ∃ i, R < |W n i|
  have hS : (S.card : ℝ) ≤ δ * N := hbox data.d N hN' W hmoment
  let bad := (Icc 1 N \ good) ∪ S
  have hbad : bad ⊆ Icc 1 N :=
    union_subset sdiff_subset (filter_subset _ _)
  have hbadcard : (bad.card : ℝ) ≤ 4 * δ * N := by
    have hle : ((Icc 1 N \ good).card : ℝ) ≤ 3 * δ * N := by
      rw [card_sdiff_of_subset hgood, Nat.card_Icc, Nat.add_sub_cancel]
      rw [Nat.cast_sub (by simpa using card_le_card hgood)]
      linarith
    have hu : (bad.card : ℝ) ≤ ((Icc 1 N \ good).card : ℝ) + (S.card : ℝ) := by
      exact_mod_cast card_union_le (Icc 1 N \ good) S
    linarith
  have hrbound (i : Fin data.d) : ∑ p ∈ N.primesLE, (data.rows.residual i p)^2 / (p : ℝ) ≤ 1 := by
    have hrsub : primePool N α E \ data.rows.deletion i ⊆ N.primesLE := by
      intro p hp
      have hp' := (mem_sdiff.mp hp).1
      have hmem : p < ⌊(N : ℝ)^α⌋₊ + 1 ∧ p.Prime ∧ p ∉ E := by
        simpa [primePool] using hp'
      have hpow : (N : ℝ) ^ α ≤ N := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN')
          (show α ≤ 1 by linarith)
      have hpcut : (p : ℝ) ≤ (N : ℝ)^α :=
        (Nat.le_floor_iff (by positivity)).mp (by omega)
      exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast hpcut.trans hpow, hmem.2.1⟩
    unfold RowChoices.residual
    have hi := inter_eq_right.mpr hrsub
    dsimp only [E] at hi
    simp only [ite_pow, zero_pow (by decide : 2 ≠ 0), ite_div, zero_div, ← sum_filter,
      filter_mem_eq_inter, hi]
    simpa [sq_abs] using data.rows.residual_bound i
  let i : Fin (m+2) := ⟨data.d, by have := data.dim_le; omega⟩
  have h := hB i N hN' F hFA hp hmass data.rows.slope data.rows.residual data.rows.slope_bound
    hrbound (fun n => φ (expPolyValue t p (A n))) bad hbad hbadcard (fun _ _ => hb _) ?_
  · obtain ⟨Q, c, u, hQ, hmass', hu, he⟩ :=
      expansion_mono h (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    exact ⟨Q, c, u, hQ, hmass', hu, he.trans hδerr⟩
  · intro n hn hn'
    have hng : n ∈ good := by
      by_contra h
      exact hn' (mem_union_left _ (mem_sdiff.mpr ⟨hn, h⟩))
    have hns : n ∉ S := fun h => hn' (mem_union_right _ h)
    have hbox' (i : Fin data.d) : |W n i| ≤ R := by
      by_contra! h
      exact hns (mem_filter.mpr ⟨hn, i, h⟩)
    refine ⟨hbox', fun x hx => ?_⟩
    let u : Row data.d := coords.symm x - W n
    have hu : ‖u‖ ≤ κ := by
      apply le_of_lt
      apply (sq_lt_sq₀ (norm_nonneg _) hκ.le).mp
      rw [EuclideanSpace.real_norm_sq_eq]
      change (∑ j, (GridTestsSpec.normalizedPoint N N.primesLE data.rows.slope
        data.rows.residual n j - x j)^2) < κ^2 at hx
      convert hx using 1
      apply sum_congr rfl
      intro j _
      rw [← neg_sq]
      change (-(x j - W n j))^2 = (W n j - x j)^2
      ring
    have hobs := marked_observation hn J (data.rows.center N) (W n) (coords.symm x)
      (data.rows.mark N) E A' t p data.exceptions_subset hA'
    rw [LinearEquiv.apply_symm_apply, ← data.decomposition n hn] at hobs
    rw [hobs, expValue_coordinates J t p (A' (primePart E n)) _ _ hd (heval _) (Y n + u),
      norm_sub_rev]
    exact (hg n hng).2.2 u hu

private theorem cut_off (φ : C(OnePoint ℂ, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : ℂ → ℂ, Continuous ψ ∧ HasCompactSupport ψ ∧
      ∀ z : ℂ, ‖φ z - (φ (OnePoint.infty : OnePoint ℂ) + ψ z)‖ ≤ δ := by
  let a := φ (OnePoint.infty : OnePoint ℂ)
  obtain ⟨K, _, hK, hsmall⟩ := OnePoint.continuousAt_infty.mp φ.continuous.continuousAt
    (Metric.ball a δ) (Metric.ball_mem_nhds _ hδ)
  obtain ⟨g, hg, _, hgK, hg01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (by simp : Disjoint K ∅)
  let f (z : ℂ) := φ z - a
  let ψ (z : ℂ) := (g z : ℂ) * f z
  refine ⟨ψ, (Complex.continuous_ofReal.comp g.continuous).mul
    ((φ.continuous.comp OnePoint.continuous_coe).sub continuous_const), ?_, fun z => ?_⟩
  · have hgc : HasCompactSupport (fun z => (g z : ℂ)) := by
      exact hgK.comp_left (g := Complex.ofReal) (by simp)
    exact hgc.mul_right
  · have he : φ z - (a + ψ z) = (1 - (g z : ℂ)) * (φ z - a) := by dsimp [ψ, f]; ring
    rw [he]
    by_cases hz : z ∈ K
    · simp [hg hz, hδ.le]
    · rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [(hg01 z).2])]
      have hh : ‖φ z - a‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, a] using hsmall hz
      simpa using (mul_le_mul (show 1 - g z ≤ 1 by linarith [(hg01 z).1])
        hh.le (norm_nonneg _) zero_le_one)

private theorem circle_fourier (g : C(Circle, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset (Unit → ℤ)) (c : (Unit → ℤ) → ℂ),
      ∀ u : Circle, ‖g u - ∑ k ∈ S, c k * ((u ^ k () : Circle) : ℂ)‖ ≤ δ := by
  let x : C(Unit → Circle, ℂ) := ⟨fun v => g (v ()), g.continuous.comp (continuous_apply ())⟩
  obtain ⟨p, hp, _, hnear⟩ :=
    Fourier.finiteTorusApproximation x ‖x‖ δ le_rfl hδ
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  refine ⟨c.support, c, fun u => ?_⟩
  have he (v : Unit → Circle) : p v = ∑ k ∈ c.support, c k * ((v () ^ k () : Circle) : ℂ) := by
    rw [← hc]
    simp [Finsupp.sum, ShiftLimits.FiniteFourierSpec.monomial,
      ShiftLimits.MomentsSpec.circleMonomial, Circle.coe_zpow]
  have hn := ContinuousMap.norm_coe_le_norm (p - x) (fun _ => u)
  simpa only [ContinuousMap.sub_apply, he, x, ContinuousMap.coe_mk, norm_sub_rev] using hn.trans hnear.le

private theorem nearby_rotations {ψ : ℂ → ℂ} (hψ : Continuous ψ)
    (hK : HasCompactSupport ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (z : ℂ) (u v : Circle), dist u v < r →
      ‖ψ ((u : ℂ) * z) - ψ ((v : ℂ) * z)‖ ≤ δ := by
  obtain ⟨R', hR'⟩ := hK.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R := max R' 1
  have hR : 0 < R := (zero_lt_one.trans_le (le_max_right ..))
  have hu := hK.uniformContinuous_of_continuous hψ
  obtain ⟨r, hr, hnear⟩ := Metric.uniformContinuous_iff.mp hu δ hδ
  refine ⟨r / R, div_pos hr hR, fun z u v hv => ?_⟩
  by_cases hz : ‖z‖ ≤ R
  · have he : dist ((u : ℂ) * z) ((v : ℂ) * z) = dist u v * ‖z‖ := by
      rw [show dist u v = dist (u : ℂ) (v : ℂ) from rfl, dist_eq_norm, dist_eq_norm,
        ← sub_mul, norm_mul]
    have hd : dist u v * ‖z‖ < r :=
      (mul_le_mul_of_nonneg_left hz dist_nonneg).trans_lt ((lt_div_iff₀ hR).mp hv)
    exact (by simpa [dist_eq_norm] using (hnear (he.trans_lt hd)).le)
  · have hz' (a : Circle) : ψ ((a : ℂ) * z) = 0 := by
      by_contra h
      have hh := hR' (subset_closure h)
      have hh' : ‖z‖ ≤ R' := by simpa [dist_eq_norm, norm_mul] using Metric.mem_closedBall.mp hh
      exact hz (hh'.trans (le_max_left ..))
    simp [hz', hδ.le]

/-- Approximate the rotation by a finite sum of compactly supported plane tests
multiplied by signed circle characters. -/
private theorem rotation_tests (ψ : ℂ → ℂ) (hψ : Continuous ψ) (hK : HasCompactSupport ψ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (l : ℕ) (f : Fin l → ℂ → ℂ) (a : Fin l → ℂ) (k : Fin l → ℤ),
      (∀ i, Continuous (f i) ∧ HasCompactSupport (f i)) ∧
      ∀ z : ℂ, ∀ u : Circle,
        ‖ψ ((u : ℂ) * z) - ∑ i, a i * ((u ^ k i : Circle) : ℂ) * f i z‖ ≤ 2*δ := by
  obtain ⟨r, hr, hnear⟩ := nearby_rotations hψ hK hδ
  obtain ⟨S, hS⟩ := CompactSpace.elim_nhds_subcover
    (fun u : Circle => Metric.ball u r) (fun _ => Metric.ball_mem_nhds _ hr)
  let bump (s : S) (u : Circle) := max 0 (r - dist u s.val)
  let total (u : Circle) := ∑ s, bump s u
  have htotal (u : Circle) : 0 < total u := by
    have hu : u ∈ ⋃ s ∈ S, Metric.ball s r := by rw [hS]; trivial
    obtain ⟨s, hs, hdist⟩ := by simpa only [Set.mem_iUnion, Metric.mem_ball] using hu
    have hbpos : 0 < bump ⟨s, hs⟩ u := lt_max_of_lt_right (sub_pos.mpr hdist)
    exact hbpos.trans_le (single_le_sum (f := fun s => bump s u)
      (fun s _ => le_max_left 0 _) (mem_univ (⟨s, hs⟩ : S)))
  let g (s : S) : C(Circle, ℂ) :=
    ⟨fun u => (↑(bump s u / total u) : ℂ), Complex.continuous_ofReal.comp
      ((continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))).div
        (continuous_finsetSum _ fun _ _ =>
          continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const)))
        (fun u => (htotal u).ne'))⟩
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  let C := max C' 0
  have hC : 0 ≤ C := le_max_right ..
  have hbounded (z : ℂ) : ‖ψ z‖ ≤ C := by
    by_cases h : ψ z = 0
    · simpa [h] using hC
    · exact (hC' z (subset_closure h)).trans (le_max_left ..)
  let τ : ℝ := δ / ((Fintype.card S + 1) * (C+1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  choose U c hc using fun s => circle_fourier (g s) hτ
  let I := Σ s : S, (U s : Type)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let f (s : S) (z : ℂ) := ψ ((s.val : ℂ) * z)
  refine ⟨Fintype.card I, fun i => f (e.symm i).1,
    fun i => c (e.symm i).1 (e.symm i).2, fun i => (e.symm i).2.val (),
    fun i => ?_, fun z u => ?_⟩
  · let s := (e.symm i).1.val
    refine ⟨hψ.comp (continuous_const.mul continuous_id), ?_⟩
    obtain ⟨K, hK', hzero⟩ := exists_compact_iff_hasCompactSupport.mpr hK
    let s' : ℂ := (s : ℂ)⁻¹
    refine exists_compact_iff_hasCompactSupport.mp
      ⟨(fun z : ℂ => s' * z) '' K, hK'.image (continuous_const.mul continuous_id), fun z hz => ?_⟩
    apply hzero
    intro hmem
    apply hz
    refine ⟨(s : ℂ) * z, hmem, ?_⟩
    change (s : ℂ)⁻¹ * ((s : ℂ) * z) = z
    rw [← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero s), one_mul]
  · have hgs : ∑ s, bump s u / total u = 1 := by rw [← sum_div, ← show total u = _ from rfl, div_self (htotal u).ne']
    have hstep : ‖ψ ((u : ℂ) * z) - ∑ s, g s u * f s z‖ ≤ δ := by
      refine (norm_weighted_sub (fun s => bump s u / total u) (fun _ => by positivity)
        hgs _ _).trans ?_
      calc
        _ ≤ ∑ s, bump s u / total u * δ := by
          apply sum_le_sum
          intro s _
          by_cases hd : dist u s.val < r
          · exact mul_le_mul_of_nonneg_left (hnear _ _ _ hd) (by positivity)
          · have hh : bump s u = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt hd))
            simp [hh]
        _ = _ := by rw [← sum_mul, hgs, one_mul]
    have hsum : (∑ i : Fin (Fintype.card I), c (e.symm i).1 (e.symm i).2 *
        ((u ^ (e.symm i).2.val () : Circle) : ℂ) * f (e.symm i).1 z) =
        ∑ s, (∑ k ∈ U s, c s k * ((u ^ k () : Circle) : ℂ)) * f s z := by
      calc
        _ = ∑ j : I, c j.1 j.2 * ((u ^ j.2.val () : Circle) : ℂ) * f j.1 z := by
          exact e.symm.sum_comp (fun j : I => c j.1 j.2 * ((u ^ j.2.val () : Circle) : ℂ) * f j.1 z)
        _ = _ := by
          dsimp only [I]
          rw [Fintype.sum_sigma]
          simp only [sum_mul]
          apply sum_congr rfl
          intro s _
          simpa using sum_attach (U s) (fun k => c s k * ((u ^ k () : Circle) : ℂ) * f s z)

    rw [hsum]
    rw [two_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ s, g s u * f s z) _).trans (add_le_add hstep ?_)
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ s : S, τ*C := by
        apply sum_le_sum
        intro s _
        rw [← sub_mul, norm_mul]
        exact mul_le_mul (hc s u) (hbounded _) (norm_nonneg _) hτ.le
      _ ≤ δ := by
        rw [sum_const, nsmul_eq_mul]
        change (Fintype.card S : ℝ) * (τ * C) ≤ δ
        dsimp [τ]
        rw [show (Fintype.card S : ℝ) * (δ / ((Fintype.card S + 1) * (C+1)) * C) =
          δ * (Fintype.card S * C) / ((Fintype.card S + 1) * (C+1)) by ring,
          div_le_iff₀ (by positivity)]
        gcongr <;> linarith

private theorem sum_marked_union {ι : Type} (S : Finset ι) (Q : ι → Finset ℕ) :
    (∑ p ∈ S.biUnion Q, (p : ℝ)⁻¹) ≤ ∑ i ∈ S, ∑ p ∈ Q i, (p : ℝ)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have he := sum_union_inter (s₁ := Q i) (s₂ := S.biUnion Q) (f := fun p : ℕ => (p : ℝ)⁻¹)
    have hn : 0 ≤ ∑ p ∈ Q i ∩ S.biUnion Q, (p : ℝ)⁻¹ :=
      sum_nonneg fun _ _ => by positivity
    linarith

private theorem rotation_error {l : ℕ} {N : ℕ} (hN : 0 < N) (v : Phase)
    (T : ℕ → ℂ) (a : Fin l → ℂ) (k : Fin l → ℤ)
    (f g : Fin l → ℕ → ℂ) (b : ℂ) (α β : ℝ)
    (hα : ∀ n ∈ Icc 1 N, ‖T n - (b + ∑ i, a i * ((v n ^ k i : Circle) : ℂ) * f i n)‖ ≤ α)
    (hβ : ∀ i, prefixAverage N (fun n => ‖f i n - g i n‖) ≤ β) :
    prefixAverage N (fun n => ‖T n - (b + ∑ i, a i * ((v n ^ k i : Circle) : ℂ) * g i n)‖) ≤
      α + (∑ i, ‖a i‖) * β := by
  calc
    _ ≤ prefixAverage N (fun n => α + ∑ i, ‖a i‖ * ‖f i n - g i n‖) := by
      apply avg_mono N
      intro n hn
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hα n hn) ?_)
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro i _
      rw [← mul_sub, norm_mul, norm_mul, Circle.norm_coe, mul_one]
    _ ≤ _ := by
      rw [avg_add, avg_const hN, avg_sum, mul_comm (∑ i, ‖a i‖) β, mul_sum]
      apply add_le_add le_rfl
      apply sum_le_sum
      intro i _
      rw [avg_mul, mul_comm β]
      exact mul_le_mul_of_nonneg_left (hβ i) (norm_nonneg _)

theorem expPoly_conditional (stability : testStabilityStatement) : expPolyStatement := by
  intro m D φ
  let b := φ (OnePoint.infty : OnePoint ℂ)
  refine ⟨‖φ‖, norm_nonneg _, fun z => ContinuousMap.norm_coe_le_norm _ _, ?_⟩
  intro ε hε
  let δ := ε / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨ψ, hψ, hψK, hcut⟩ := cut_off φ hδ
  obtain ⟨l, f, a, k, hf, hrot⟩ := rotation_tests ψ hψ hψK hδ
  let Z := ∑ i, ‖a i‖
  have hZ : 0 ≤ Z := sum_nonneg fun _ _ => norm_nonneg _
  let τ := δ / (Z+1)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  choose B N₀ hpos happrox using fun i =>
    compact_approximation stability m D (f i) (hf i).1 (hf i).2 τ hτ
  let ι := Option (Σ i, Fin (B i))
  let N₁ := 1 + ∑ i, N₀ i
  obtain ⟨B', hB'⟩ := exists_nat_gt (max (Fintype.card ι : ℝ)
    (max ‖b‖ (max ((∑ i, B i : ℕ) : ℝ)
      (max (∑ i, ‖a i‖ * (B i : ℝ)) ((∑ i, (k i).natAbs : ℕ) : ℝ)))))
  have hsize : Fintype.card ι ≤ B' :=
    by exact_mod_cast ((le_max_left ..).trans hB'.le : (Fintype.card ι : ℝ) ≤ B')
  have hb' : ‖b‖ ≤ B' := (le_max_left ..).trans ((le_max_right ..).trans hB'.le)
  have hBsum : (∑ i, B i) ≤ B' := by
    exact_mod_cast ((le_max_left ..).trans ((le_max_right ..).trans
      ((le_max_right ..).trans hB'.le)) : ((∑ i, B i : ℕ) : ℝ) ≤ B')
  have hcoef : (∑ i, ‖a i‖ * (B i : ℝ)) ≤ B' :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans
      ((le_max_right ..).trans hB'.le)))
  have hk : (∑ i, (k i).natAbs) ≤ B' := by
    exact_mod_cast ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans
      ((le_max_right ..).trans hB'.le))) : ((∑ i, (k i).natAbs : ℕ) : ℝ) ≤ B')
  refine ⟨B', N₁, by dsimp [N₁]; omega, fun N hN A p t v hA hp hv => ?_⟩
  have hN' : 0 < N := by dsimp [N₁] at hN; omega
  have hN₀ (i : Fin l) : N₀ i ≤ N :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ((Nat.le_add_left ..).trans hN)
  choose Q c w hQ hM hw he using fun i => happrox i N (hN₀ i) A p t hA hp
  let E := univ.biUnion Q
  have hE : E ⊆ N.primesLE := fun p hp => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact hQ i hi
  have hmass : (∑ p ∈ E, (p : ℝ)⁻¹) ≤ B' :=
    (sum_marked_union univ Q).trans ((sum_le_sum fun i _ => hM i).trans (by exact_mod_cast hBsum))
  let c' : ι → ℂ
    | none => b
    | some ⟨i,j⟩ => a i * c i j
  let w' : ι → Phase
    | none => onePhase
    | some ⟨i,j⟩ => fun n => w i j n * v n ^ k i
  let T n := φ (((v n : ℂ) * expPolyValue t p (A n)) : OnePoint ℂ)
  have hexp : HasExpansion N B' v T (ε / 2) := by
    apply pack_expansion hsize E c' w' hE hmass
    · intro j
      cases j with
      | none => exact ⟨hb', one_allowed ..⟩
      | some j =>
        obtain ⟨i,j⟩ := j
        have hiB : B i ≤ B' :=
          (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hBsum
        have hik : (k i).natAbs ≤ B' :=
          (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hk
        refine ⟨?_, allowed_rotate (allowed_mono (hw i j).2 hiB
          (fun p hp => mem_biUnion.mpr ⟨i, mem_univ _, hp⟩)) hv (k i) hik⟩
        change ‖a i * c i j‖ ≤ B'
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hw i j).1 (norm_nonneg _)).trans
          ((single_le_sum (fun _ _ => by positivity) (mem_univ i)).trans hcoef)
    · let F (i : Fin l) (n : ℕ) := f i (expPolyValue t p (A n))
      let G (i : Fin l) (n : ℕ) := ∑ j, c i j * (w i j n : ℂ)
      have hα (n : ℕ) (hn : n ∈ Icc 1 N) :
          ‖T n - (b + ∑ i, a i * ((v n ^ k i : Circle) : ℂ) * F i n)‖ ≤ 3*δ := by
        refine (norm_sub_le_norm_sub_add_norm_sub _
          (b + ψ ((v n : ℂ) * expPolyValue t p (A n))) _).trans ?_
        rw [add_sub_add_left_eq_sub]
        exact (add_le_add (hcut _) (hrot _ _)).trans (by ring_nf; exact le_rfl)
      have hsum (n : ℕ) :
          (∑ j, c' j * (w' j n : ℂ)) = b + ∑ i, a i * ((v n ^ k i : Circle) : ℂ) * G i n := by
        dsimp only [ι]
        rw [Fintype.sum_option, Fintype.sum_sigma]
        simp only [c', w', onePhase, Circle.coe_one, mul_one, G, Circle.coe_mul, mul_sum]
        congr 1
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
      have herr := rotation_error hN' v T a k F G b (3*δ) τ hα he
      simpa only [hsum] using herr.trans (show 3*δ + Z*τ ≤ ε / 2 by
        have ht : Z*τ ≤ δ := by
          dsimp [τ]
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith
        dsimp [δ] at *
        linarith)
  exact hexp

/-- The uniform prefix estimate implies the phase approximation property for
both observations along any sequence of cutoffs tending to infinity. -/
theorem phaseApproximable_of_expPoly (h : expPolyStatement)
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) {m D : ℕ} (φ : C(OnePoint ℂ, ℂ))
    (A : ℕ → ℕ → Row m) (p : ℕ → Polynomial m) (t : ℕ → Row m) (v : ℕ → Phase)
    (hA : ∀ j, IsAdditive (A j)) (hp : ∀ j, (p j).totalDegree ≤ D)
    (hv : ∀ j, IsMultiplicative (v j)) :
    PhaseClassSpec.IsPhaseApproximable N
      (fun j n => φ (expPolyValue (t j) (p j) (A j n) : OnePoint ℂ)) ∧
    PhaseClassSpec.IsPhaseApproximable N
      (fun j n => φ (((v j n : ℂ) * expPolyValue (t j) (p j) (A j n)) : OnePoint ℂ)) := by
  obtain ⟨C, _, hC, h⟩ := h m D φ
  have rotated (u : ℕ → Phase) (hu : ∀ j, IsMultiplicative (u j)) :
      PhaseClassSpec.IsPhaseApproximable N
        (fun j n => φ (((u j n : ℂ) * expPolyValue (t j) (p j) (A j n)) : OnePoint ℂ)) := by
    refine ⟨⟨C, fun _ _ _ => hC _⟩, ?_⟩
    intro ε hε
    obtain ⟨B, N₀, _, happ⟩ := h ε hε
    let T (j n : ℕ) := φ (((u j n : ℂ) * expPolyValue (t j) (p j) (A j n)) : OnePoint ℂ)
    have hex (j : ℕ) : ∃ (c : Fin B → ℂ) (w : Fin B → Phase),
        (∀ i, ‖c i‖ ≤ B ∧ IsMultiplicative (w i)) ∧
        (N₀ ≤ N j → prefixAverage (N j) (fun n => ‖T j n - ∑ i, c i * (w i n : ℂ)‖) ≤ ε/2) := by
      by_cases hj : N₀ ≤ N j
      · obtain ⟨Q, c, w, _, _, hw, he⟩ :=
          happ (N j) hj (A j) (p j) (t j) (u j) (hA j) (hp j) (hu j)
        exact ⟨c, w, fun i => ⟨(hw i).1, (hw i).2.1⟩, fun _ => he⟩
      · exact ⟨fun _ => 0, fun _ => onePhase, fun _ => ⟨by simp, onePhase_mul⟩,
          fun hn => (hj hn).elim⟩
    choose c w hw he using hex
    refine ⟨B, c, w, fun j i => (hw j i).1, fun j i => (hw j i).2, ?_⟩
    let loss (j : ℕ) := prefixAverage (N j) (fun n => ‖T j n - ∑ i, c j i * (w j i n : ℂ)‖)
    have hnonneg (j : ℕ) : 0 ≤ loss j :=
      div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
    have htail : ∀ᶠ j in Filter.atTop, loss j ≤ ε/2 :=
      ((Filter.tendsto_atTop.1 hN.2) N₀).mono fun j hj => he j hj
    exact (Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop hnonneg)
      htail).trans_lt (by linarith)
  exact ⟨by simpa [onePhase] using rotated (fun _ => onePhase) (fun _ => onePhase_mul), rotated v hv⟩

end
end ArithmeticShiftLaws.ExpPoly

theorem _root_.«ArithmeticShiftLaws».«ExpPoly».«expPoly» : _root_.«ArithmeticShiftLaws».«ExpPolySpec».«expPolyStatement» :=
  @_root_.«ArithmeticShiftLaws».«ExpPoly».«expPoly_conditional» (@_root_.«ArithmeticShiftLaws».«TestStability».«testStability»)
