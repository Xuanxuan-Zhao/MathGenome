import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Center
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CenterHullRounding
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CenterHullScales
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MeanRestriction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CenterHullRounding
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CenterHullScales
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CrossDetection
open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace LocalUniformity.Center

noncomputable section

open CenterSpec PairingSpec QuantSpec MeanRestrictionSpec CrossDetectionSpec

open private average_dilation from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pairing
open private location_measure_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalWeights
open private controlledDilation restrictionValues aemeasurable_restrictionError
  measurable_length_extension integrable_divided_testSup testSup_nonnegative
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.MeanRestriction

private theorem mem_mul_of_mem_divide (I : ShortInterval) {p : ℕ} (hp : 0 < p)
    {m : ℤ} (hm : m ∈ (I.divide p).integers) :
    (p : ℤ) * m ∈ I.integers := by
  rw [mem_integers] at hm ⊢
  have := (mem_divide I (p : ℝ) (m : ℝ) (by exact_mod_cast hp)).mp hm
  simpa [mul_comm] using this

private theorem divide_divide (I : ShortInterval) (p q : ℝ) :
    (I.divide p).divide q = I.divide (p * q) := by
  simp [ShortInterval.divide, div_div]

private def realAverage (I : ShortInterval) (f : ℤ → ℝ) : ℝ :=
  (∑ n ∈ I.integers, f n) / I.length

private theorem average_real (I : ShortInterval) (W f : ℤ → ℝ) :
    (I.average (fun n => (f n : ℂ)) W).re =
      realAverage I (fun n => W n * f n) := by
  unfold realAverage ShortInterval.average
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_div, Complex.ofReal_re]

private theorem norm_average_le (I : ShortInterval) (hI : 0 < I.length)
    (W g : ℤ → ℝ) (f : IntegerSequence) (hW : ∀ n, 0 ≤ W n)
    (hf : ∀ n ∈ I.integers, ‖f n‖ ≤ g n) :
    ‖I.average f W‖ ≤ realAverage I (fun n => W n * g n) := by
  rw [ShortInterval.average, norm_div, Complex.norm_real, Real.norm_of_nonneg hI.le,
    realAverage]
  apply div_le_div_of_nonneg_right _ hI.le
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW n)]
  exact mul_le_mul_of_nonneg_left (hf n hn) (hW n)

private def labelMass (p : ℕ) (n : ℤ) : ℝ :=
  if (p : ℤ) ∣ n then p else 0

private theorem labelMass_nonneg (p : ℕ) (n : ℤ) : 0 ≤ labelMass p n := by
  unfold labelMass
  split <;> positivity

private theorem currentWeight_eq (s : Finset ℕ) (ν : ℕ → ℝ) (n : ℤ) :
    currentWeight s ν n.natAbs = ∑ p ∈ s, ν p * labelMass p n := by
  rw [Quant.current_weight_formula]
  simp only [labelMass, Int.natCast_dvd]

private theorem component_le (I : ShortInterval) (s : Finset ℕ) (a : GridArray)
    (ha : GridUnit I s a) {p : ℕ} (hp : p ∈ s) (hpp : 0 < p)
    {n : ℤ} (hn : n ∈ I.integers) :
    ‖gridComponent p (a p) n‖ ≤ labelMass p n := by
  by_cases hd : (p : ℤ) ∣ n
  · have he : (p : ℤ) * (n / (p : ℤ)) = n := Int.mul_ediv_cancel' hd
    have hm : n / (p : ℤ) ∈ (I.divide p).integers := by
      rw [mem_integers, mem_divide _ _ _ (by exact_mod_cast hpp)]
      rw [mul_comm, ← Int.cast_natCast, ← Int.cast_mul, he]
      exact (mem_integers _ _).mp hn
    simp only [gridComponent, labelMass, ite_eq_left hd, norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (ha p hp _ hm)
  · simp [gridComponent, labelMass, hd]

theorem pairing_mass_conditional : pairingMassStatement := by
  intro I s ν W hI hp hν hW hinv x y hx hy
  rw [Pairing.two_grid_split I s ν W x y hp hinv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold firstMass
    have hpow : (fun n : ℤ => (currentWeight s ν n.natAbs : ℂ) ^ 2) =
        fun n => ((currentWeight s ν n.natAbs ^ 2 : ℝ) : ℂ) := by
      simp
    rw [hpow, average_real]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ s, ∑ q ∈ s.erase p,
          (ν p * ν q) * realAverage I (fun n => W n * (labelMass p n * labelMass q n)) := by
        apply Finset.sum_le_sum
        intro p hp'
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq' => ?_)
        have hq := Finset.mem_of_mem_erase hq'
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hν p hp'), Real.norm_of_nonneg (hν q hq)]
        refine mul_le_mul_of_nonneg_left (norm_average_le I hI W _ _ hW ?_)
          (mul_nonneg (hν p hp') (hν q hq))
        intro n hn
        rw [norm_mul, conjugate, norm_star]
        exact mul_le_mul (component_le I s x hx hp' (hp p hp').pos hn)
          (component_le I s y hy hq (hp q hq).pos hn) (norm_nonneg _)
          (labelMass_nonneg _ _)
      _ ≤ ∑ p ∈ s, ∑ q ∈ s,
          (ν p * ν q) * realAverage I (fun n => W n * (labelMass p n * labelMass q n)) := by
        apply Finset.sum_le_sum
        intro p hp'
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        intro q hq _
        exact mul_nonneg (mul_nonneg (hν p hp') (hν q hq)) (div_nonneg
          (Finset.sum_nonneg fun n _ => mul_nonneg (hW n)
            (mul_nonneg (labelMass_nonneg _ _) (labelMass_nonneg _ _))) hI.le)
      _ = realAverage I (fun n => W n * currentWeight s ν n.natAbs ^ 2) := by
        simp only [currentWeight_eq, pow_two, realAverage,
          ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
        congr 1
        simp only [Finset.sum_comm (s := s) (t := I.integers)]
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
  · unfold diagonalMass
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp' => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hν p hp')]
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (hp p hp').pos
    have hJ : 0 < (I.divide ((p : ℝ) ^ 2)).length := div_pos hI (pow_pos hpos _)
    have hav := average_real (I.divide ((p : ℝ) ^ 2)) W (fun _ => 1)
    simp only [Complex.ofReal_one] at hav
    rw [hav]
    refine mul_le_mul_of_nonneg_left (norm_average_le _ hJ W _ _ hW ?_) (sq_nonneg _)
    intro n hn
    have hm : (p : ℤ) * n ∈ (I.divide p).integers := by
      apply mem_mul_of_mem_divide (I.divide (p : ℝ)) (hp p hp').pos
      simpa [divide_divide, pow_two] using hn
    rw [norm_mul, conjugate, norm_star]
    exact (mul_le_mul_of_nonneg_left (hy p hp' _ hm) (norm_nonneg _)).trans
      (by simpa using hx p hp' _ hm)


/-- Moving both grid labels to the second grid gives the current weight there,
including the summand with coincident labels. -/
theorem lifted_twoGrid (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (C : IntegerSequence) (b : GridArray)
    (hp : ∀ p ∈ s, p.Prime) (hW : ∀ p ∈ s, ∀ n : ℤ, W ((p : ℤ) * n) = W n) :
    twoGrid I s ν W (liftSequence C) b =
      weightedAverage s ν (fun q => (I.divide q).average
        (fun n => C ((q : ℤ) * n) * conjugate (b q n))
        (fun n => W n * currentWeight s ν n.natAbs)) := by
  have term (p q : ℕ) (hps : p ∈ s) :
      twoGridTerm I W (liftSequence C) b p q =
      (I.divide q).average (fun n => (labelMass p n : ℂ) *
        (C ((q : ℤ) * n) * conjugate (b q n))) W := by
    unfold twoGridTerm
    rw [mul_comm (p : ℝ) (q : ℝ), ← divide_divide]
    apply average_dilation _ p (hp p hps).pos W _ _ (hW p hps)
    · intro n hn
      simp [labelMass, hn]
    · intro m
      simp only [labelMass, ite_eq_left (dvd_mul_right _ _), Complex.ofReal_natCast,
        liftSequence, mul_left_comm (p : ℤ) (q : ℤ) m]
  unfold twoGrid weightedAverage
  rw [Finset.sum_congr rfl (fun p hp' => by
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl (fun q _ => congrArg ((ν p * ν q) • ·) (term p q hp')))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp only [ShortInterval.average, currentWeight_eq, Complex.real_smul, Complex.ofReal_mul,
    ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, Complex.ofReal_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring


theorem lifted_twoGrid_sub (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (C : IntegerSequence) (b : GridArray)
    (hp : ∀ p ∈ s, p.Prime) (hW : ∀ p ∈ s, ∀ n : ℤ, W ((p : ℤ) * n) = W n) :
    twoGrid I s ν W (liftSequence C) b - conjugate (oneGrid I s ν W b C) =
      weightedAverage s ν (fun q => (I.divide q).average
        (fun n => C ((q : ℤ) * n) * conjugate (b q n))
        (fun n => W n * (currentWeight s ν n.natAbs - 1))) := by
  rw [lifted_twoGrid I s ν W C b hp hW]
  simp only [oneGrid, conjugate, ← starRingEnd_apply, weightedAverage, Complex.real_smul,
    ShortInterval.average, map_sum, map_mul, Complex.conj_ofReal, map_div₀,
    Complex.conj_conj, ← Finset.sum_sub_distrib, ← mul_sub, ← sub_div,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  congr 1
  ext q
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

private theorem average_mul_const (I : ShortInterval) (f : IntegerSequence)
    (W : ℤ → ℝ) (c : ℂ) :
    I.average (fun n => c * f n) W = c * I.average f W := by
  simp only [ShortInterval.average, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- The centered one-grid pairing is a weighted sum of restriction discrepancies. -/
theorem centered_oneGrid_identity (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (C G : IntegerSequence) (c : ℕ → ℂ)
    (hc : weightedAverage s ν c = 0) :
    oneGrid I s ν W (labelMultiple c C) G =
      weightedAverage s ν (fun p => c p *
        ((I.divide p).average
          (fun n => C ((p : ℤ) * n) * conjugate (G ((p : ℤ) * n))) W -
          I.average (fun n => C n * conjugate (G n)) W)) := by
  simp only [oneGrid, labelMultiple, liftSequence, mul_assoc, average_mul_const,
    weightedAverage, Complex.real_smul] at *
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hzero : (∑ x ∈ s, (ν x : ℂ) * (c x * I.average (fun n => C n * conjugate (G n)) W))
      = 0 := by
    simp only [← mul_assoc, ← Finset.sum_mul, hc, zero_mul]
  rw [hzero, sub_zero]

/-- The uncentered one-grid comparison has the same restriction discrepancies. -/
theorem lifted_oneGrid_sub (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (C G : IntegerSequence) (hν : ∑ p ∈ s, ν p = 1) :
    oneGrid I s ν W (liftSequence C) G - I.average (fun n => C n * conjugate (G n)) W =
      weightedAverage s ν (fun p =>
        (I.divide p).average
          (fun n => C ((p : ℤ) * n) * conjugate (G ((p : ℤ) * n))) W -
          I.average (fun n => C n * conjugate (G n)) W) := by
  have hν' : ∑ p ∈ s, (ν p : ℂ) = 1 := by exact_mod_cast hν
  simp only [oneGrid, liftSequence, weightedAverage, Complex.real_smul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hν', one_mul]


/-- Restriction of global atom representatives gives exactly the original atoms. -/
theorem original_atom_hull {N : NilpotentLieGroup.{u, v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ) (I : ShortInterval) :
    SampleHull ({0} ∪ {C : IntegerSequence | ∃ (c : ℂ) (g : M.AdaptedPolynomial),
      ‖c‖ ≤ 1 ∧ C = fun n => c * AtomSpec.nilsequence F g n}) I =
      AtomSpec.closedAtomHull F I := by
  unfold SampleHull AtomSpec.closedAtomHull AtomSpec.atomConvexHull
  congr 2
  rw [Set.image_union, Set.image_singleton]
  congr 1
  ext a
  constructor
  · rintro ⟨C, ⟨c, g, hc, rfl⟩, rfl⟩
    exact ⟨c, g, hc, rfl⟩
  · rintro ⟨c, g, hc, rfl⟩
    exact ⟨_, ⟨c, g, hc, rfl⟩, rfl⟩

theorem inHull_unit (T : Set IntegerSequence) (I : ShortInterval)
    (hT : ∀ C ∈ T, OneBoundedOnIntegers C) (C : IntegerSequence)
    (hC : InHull T I C) {n : ℤ} (hn : n ∈ I.integers) : ‖C n‖ ≤ 1 := by
  have hsample : sampleOn I '' T ⊆ Metric.closedBall (0 : IntervalSample I) 1 := by
    rintro _ ⟨f, hf, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun m => hT f hf m
  have hHull : SampleHull T I ⊆ Metric.closedBall (0 : IntervalSample I) 1 :=
    closure_minimal (convexHull_min hsample (convex_closedBall _ _)) Metric.isClosed_closedBall
  have hu := hHull hC
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hu
  exact hu ⟨n, hn⟩

/-- A bound on a continuous real-linear functional at atoms holds throughout
the closed convex hull. This applies also to conjugate-linear complex pairings. -/
theorem norm_map_le_on_closed_hull {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Set E) (L : E →L[ℝ] F) (B : ℝ)
    (h : ∀ x ∈ T, ‖L x‖ ≤ B) :
    ∀ x ∈ closure (convexHull ℝ T), ‖L x‖ ≤ B := by
  have hsub : T ⊆ L ⁻¹' Metric.closedBall (0 : F) B := by
    intro x hx
    exact mem_closedBall_zero_iff.mpr (h x hx)
  have hconv : Convex ℝ (L ⁻¹' Metric.closedBall (0 : F) B) :=
    (convex_closedBall (0 : F) B).linear_preimage L.toLinearMap
  have hclosed : IsClosed (L ⁻¹' Metric.closedBall (0 : F) B) :=
    Metric.isClosed_closedBall.preimage L.continuous
  intro x hx
  exact mem_closedBall_zero_iff.mp
    (show L x ∈ Metric.closedBall (0 : F) B from closure_minimal (convexHull_min hsub hconv) hclosed hx)


private theorem measurable_realAverage {v V : ℝ → ℝ} (hv : Measurable v) (hV : Measurable V)
    (f : ℤ → ℝ) : Measurable (fun z => realAverage ⟨v z, V z⟩ f) := by
  have hi : Measurable (fun z : ℝ => (ShortInterval.mk (v z) (V z)).integers) :=
    (measurable_of_countable (fun p : ℤ × ℤ => Finset.Ioc p.1 p.2)).comp
      (hv.floor.prodMk (hv.add hV).floor)
  exact ((measurable_of_countable (fun S : Finset ℤ => ∑ n ∈ S, f n)).comp hi).div hV

/-- A window average of a nonnegative sequence is bounded in location mean
by its total mass on a containing interval. -/
private theorem location_average_le (a b Z L U : ℝ) (ha : 0 < a) (hZ : 0 < Z)
    (hL : 0 < L) (hU : 0 ≤ U) (V : ℝ → ℝ) (hV : Measurable V)
    (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ locationRange Z a b)
    (hwin : ∀ z ∈ E, L ≤ V z ∧ V z ≤ U)
    (f : ℤ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    let J : ShortInterval := ⟨a * Z, b * Z + U - a * Z⟩
    IntegrableOn (fun z => realAverage ⟨z, V z⟩ f) E locationMeasure ∧
    (∫ z in E, realAverage ⟨z, V z⟩ f ∂locationMeasure) ≤
      (a * Z)⁻¹ * ((U / L) * ∑ n ∈ J.integers, f n) := by
  let J : ShortInterval := ⟨a * Z, b * Z + U - a * Z⟩
  let g : ℝ → ℝ := fun z => realAverage ⟨z, V z⟩ f
  let H : ℤ → Set ℝ := fun n => Set.Icc ((n : ℝ) - U) n
  let F : ℤ → ℝ → ℝ := fun n => (H n).indicator (fun _ => f n)
  have hmeas : Measurable g := measurable_realAverage measurable_id hV f
  have hmem {z : ℝ} (hz : z ∈ E) {n : ℤ} (hn : n ∈ (ShortInterval.mk z (V z)).integers) :
      n ∈ J.integers ∧ z ∈ H n := by
    have hn' := (mem_integers _ _).mp hn
    change z < (n : ℝ) ∧ (n : ℝ) ≤ z + V z at hn'
    obtain ⟨hlo, hhi⟩ := hsub hz
    constructor
    · rw [mem_integers]
      change a * Z < (n : ℝ) ∧ (n : ℝ) ≤ a * Z + (b * Z + U - a * Z)
      exact ⟨hlo.trans_lt hn'.1, by linarith [hn'.2, (hwin z hz).2]⟩
    · exact ⟨by linarith [hn'.2, (hwin z hz).2], hn'.1.le⟩
  have hgn (z : ℝ) (hz : z ∈ E) : 0 ≤ g z :=
    div_nonneg (Finset.sum_nonneg fun n _ => hf n) (hL.le.trans (hwin z hz).1)
  have hbound (z : ℝ) (hz : z ∈ E) :
      g z ≤ (∑ n ∈ J.integers, F n z) / L := by
    unfold g realAverage
    refine (div_le_div_of_nonneg_left (Finset.sum_nonneg fun n _ => hf n) hL
      (hwin z hz).1).trans (div_le_div_of_nonneg_right ?_ hL.le)
    refine (le_of_eq (Finset.sum_congr rfl (fun n hn => ?_))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (hmem hz hn).1)
        (fun n _ _ => Set.indicator_nonneg (fun _ _ => hf n) _))
    simp [F, (hmem hz hn).2]
  have hfinV : volume E < ⊤ := (measure_mono hsub).trans_lt
    (by simp [locationRange, Real.volume_Icc])
  have hfinL : locationMeasure E < ⊤ := by
    rw [locationMeasure, withDensity_apply _ hE]
    calc
      _ ≤ ∫⁻ _ in E, ENNReal.ofReal (a * Z)⁻¹ := by
        apply lintegral_mono_ae
        exact ae_restrict_of_forall_mem hE fun z hz =>
          ENNReal.ofReal_le_ofReal (inv_anti₀ (mul_pos ha hZ) (hsub hz).1)
      _ < ⊤ := by simpa [setLIntegral_const] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinV
  have hint (m : Measure ℝ) (hm : m E < ⊤) : IntegrableOn g E m := by
    have : IsFiniteMeasure (m.restrict E) := ⟨by simpa [hE] using hm⟩
    apply Integrable.of_bound hmeas.aestronglyMeasurable ((∑ n ∈ J.integers, f n) / L)
    refine ae_restrict_of_forall_mem hE fun z hz => ?_
    rw [Real.norm_of_nonneg (hgn z hz)]
    exact (hbound z hz).trans (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun n _ => by
        by_cases hz' : z ∈ H n
        · simp [F, hz']
        · simpa [F, hz'] using hf n) hL.le)
  refine ⟨hint _ hfinL, ?_⟩
  refine (WeightMom.logarithmicUpperBound E g a Z 1 ha hZ one_pos
    (fun _ hz => (hsub hz).1) hE hmeas hgn (hint _ hfinV)).1.trans
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg ha.le hZ.le)))
  have hfint (n : ℤ) : Integrable (F n) := by
    apply (integrableOn_const (C := f n) (hs := by simp [H, Real.volume_Icc])).integrable_indicator
    exact measurableSet_Icc
  calc
    _ ≤ ∫ z in E, (∑ n ∈ J.integers, F n z) / L := by
      refine setIntegral_mono_on (hint _ hfinV)
        (((integrable_finsetSum _ fun n _ => hfint n).div_const L).integrableOn) hE hbound
    _ = (∑ n ∈ J.integers, ∫ z in E, F n z) / L := by
      rw [integral_div, integral_finsetSum _ fun n _ => (hfint n).integrableOn]
    _ ≤ (∑ n ∈ J.integers, f n * U) / L := by
      apply div_le_div_of_nonneg_right _ hL.le
      apply Finset.sum_le_sum
      intro n _
      calc
        _ ≤ ∫ z, F n z :=
          setIntegral_le_integral (hfint n) (ae_of_all _ fun z => Set.indicator_nonneg (fun _ _ => hf n) z)
        _ = f n * U := by
          simp [F, H, integral_indicator, measurableSet_Icc, Real.volume_real_Icc,
            max_eq_left hU, mul_comm]
    _ = (U / L) * ∑ n ∈ J.integers, f n := by rw [← Finset.sum_mul]; ring


private theorem average_sq_le (I : ShortInterval) (hI : 1 ≤ I.length) (f : ℤ → ℝ) :
    realAverage I f ^ 2 ≤ 2 * realAverage I (fun n => f n ^ 2) := by
  have hpos : 0 < I.length := zero_lt_one.trans_le hI
  have hc : (I.integers.card : ℝ) ≤ 2 * I.length := by
    have hcast : (I.integers.card : ℝ) ≤ I.length + 1 := by
      rw [ShortInterval.integers, Int.card_Ioc]
      have hfloor := Int.floor_le (I.v + I.length)
      have hlt := Int.lt_floor_add_one I.v
      have hnn : 0 ≤ ⌊I.v + I.length⌋ - ⌊I.v⌋ :=
        sub_nonneg.mpr (Int.floor_mono (by linarith))
      have he : ((⌊I.v + I.length⌋ - ⌊I.v⌋).toNat : ℝ) =
          ((⌊I.v + I.length⌋ - ⌊I.v⌋ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [he]
      push_cast
      linarith
    linarith
  unfold realAverage
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  rw [mul_assoc, div_mul_eq_mul_div, pow_two I.length, ← mul_assoc,
    mul_div_cancel_right₀ _ hpos.ne', mul_left_comm]
  refine (sq_sum_le_card_mul_sum_sq (s := I.integers) (f := f)).trans ?_
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun n _ => sq_nonneg (f n))

private theorem realAverage_nonneg (I : ShortInterval) (hI : 0 ≤ I.length)
    (f : ℤ → ℝ) (hf : ∀ n, 0 ≤ f n) : 0 ≤ realAverage I f :=
  div_nonneg (Finset.sum_nonneg fun n _ => hf n) hI

private theorem firstMass_eq (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) :
    firstMass I s ν W = realAverage I (fun n => W n * currentWeight s ν n.natAbs ^ 2) := by
  have hpow (n : ℤ) : (currentWeight s ν n.natAbs : ℂ) ^ 2 =
      ((currentWeight s ν n.natAbs ^ 2 : ℝ) : ℂ) := by norm_cast
  unfold firstMass
  simp_rw [hpow]
  exact average_real I W (fun n => currentWeight s ν n.natAbs ^ 2)

private theorem integral_firstMass_sq_le (a b Z L U : ℝ) (ha : 0 < a) (hZ : 0 < Z)
    (hL : 1 ≤ L) (hU : 0 ≤ U) (V : ℝ → ℝ) (hV : Measurable V)
    (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ locationRange Z a b)
    (hwin : ∀ z ∈ E, L ≤ V z ∧ V z ≤ U)
    (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) :
    let J : ShortInterval := ⟨a * Z, b * Z + U - a * Z⟩
    let f : ℤ → ℝ := fun n => (W n * currentWeight s ν n.natAbs ^ 2) ^ 2
    IntegrableOn (fun z => (firstMass ⟨z, V z⟩ s ν W) ^ 2) E locationMeasure ∧
    (∫ z in E, (firstMass ⟨z, V z⟩ s ν W) ^ 2 ∂locationMeasure) ≤
      2 * ((a * Z)⁻¹ * ((U / L) * ∑ n ∈ J.integers, f n)) := by
  let f : ℤ → ℝ := fun n => W n * currentWeight s ν n.natAbs ^ 2
  obtain ⟨hint, hle⟩ := location_average_le a b Z L U ha hZ (zero_lt_one.trans_le hL)
    hU V hV E hE hsub hwin (fun n => f n ^ 2) (fun _ => sq_nonneg _)
  simp only [firstMass_eq]
  have hfmeas := (measurable_realAverage measurable_id hV f).pow_const 2
  have hdom (z : ℝ) (hz : z ∈ E) :=
    average_sq_le ⟨z, V z⟩ (hL.trans (hwin z hz).1) f
  have hint' := (hint.const_mul 2).mono' hfmeas.aestronglyMeasurable
    (ae_restrict_of_forall_mem hE (fun z hz => by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hdom z hz))
  refine ⟨hint', (setIntegral_mono_on hint' (hint.const_mul 2) hE hdom).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hle (by norm_num)


private def dilationDensity (d : ℕ) (f : ℤ → ℝ) (n : ℤ) : ℝ :=
  if (d : ℤ) ∣ n then d * f (n / d) else 0

private theorem realAverage_dilation (I : ShortInterval) {d : ℕ} (hd : 0 < d)
    (f : ℤ → ℝ) :
    realAverage (I.divide d) f = realAverage I (dilationDensity d f) := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := average_dilation I d hd (fun _ => 1) (fun n => (f n : ℂ))
    (fun n => (dilationDensity d f n : ℂ)) (fun _ => rfl)
    (fun n hn => by simp [dilationDensity, hn]) (fun m => by
      simp [dilationDensity, dvd_mul_right, Int.mul_ediv_cancel_left _ hd'])
  have hre := congrArg Complex.re h
  rw [average_real, average_real] at hre
  simpa using hre

private theorem integral_divided_average_le (a b Z L U : ℝ) (ha : 0 < a) (hZ : 0 < Z)
    (hL : 0 < L) (hU : 0 ≤ U) (V : ℝ → ℝ) (hV : Measurable V)
    (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ locationRange Z a b)
    (hwin : ∀ z ∈ E, L ≤ V z ∧ V z ≤ U) {d : ℕ} (hd : 0 < d)
    (f : ℤ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    let J : ShortInterval := ⟨a * Z, b * Z + U - a * Z⟩
    IntegrableOn (fun z => realAverage ((ShortInterval.mk z (V z)).divide d) f)
      E locationMeasure ∧
    (∫ z in E, realAverage ((ShortInterval.mk z (V z)).divide d) f ∂locationMeasure) ≤
      ((b * Z + U - a * Z) / (a * Z)) * (U / L) * realAverage (J.divide d) f := by
  let J : ShortInterval := ⟨a * Z, b * Z + U - a * Z⟩
  have hdens (n : ℤ) : 0 ≤ dilationDensity d f n := by
    unfold dilationDensity
    split
    · exact mul_nonneg (by positivity) (hf _)
    · exact le_rfl
  simp_rw [realAverage_dilation _ hd]
  obtain ⟨hint, hle⟩ := location_average_le a b Z L U ha hZ hL hU V hV E hE hsub hwin _ hdens
  refine ⟨hint, hle.trans ?_⟩
  change (a * Z)⁻¹ * ((U / L) * ∑ n ∈ J.integers, dilationDensity d f n) ≤
    (J.length / (a * Z)) * (U / L) * realAverage J (dilationDensity d f)
  by_cases hJ : J.length = 0
  · rw [hJ, zero_div, zero_mul, zero_mul]
    have hempty : J.integers = ∅ := by
      ext n
      rw [mem_integers]
      simp [ShortInterval.points, hJ]
    simp [hempty]
  · rw [realAverage]
    field_simp; rfl


open WeightMomSpec

open private log_h_ge_rpow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant
open private log_X_tendsto from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom

private theorem large_location_lower {ι : Type*} {l : Filter ι} {t h P X : ι → ℝ}
    {s : ι → Finset ℕ} {ν : ι → ℕ → ℝ} (hs : LocalScale l t h P X s ν) (B : ℝ) :
    Tendsto (fun i => X i * Real.log (X i) ^ (-B)) l atTop := by
  refine ((tendsto_exp_div_rpow_atTop B).comp (log_X_tendsto hs)).congr' ?_
  filter_upwards [hs.2.choose_spec.2] with i hx
  simp only [Function.comp_apply, Real.exp_log (zero_lt_one.trans hx.1),
    Real.rpow_neg (Real.log_pos hx.1).le, div_eq_mul_inv]

private theorem absorb_fixed_factor {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) {C D : ℝ} (hC : 0 ≤ C) (K : ℝ) :
    ∀ᶠ i in l, K * (Real.exp (t i ^ C) + Real.exp (t i ^ D)) ≤
      Real.exp (t i ^ (max C D + 1)) := by
  let R := max C D
  let K' := max 1 (2 * max 0 K)
  filter_upwards [ht.eventually_ge_atTop (max 1 (Real.log K' + 1))] with i hi
  have ht1 : 1 ≤ t i := (le_max_left _ _).trans hi
  have hp : 1 ≤ t i ^ R := Real.one_le_rpow ht1 (hC.trans (le_max_left _ _))
  have hexp (E : ℝ) (hE : E ≤ R) : Real.exp (t i ^ E) ≤ Real.exp (t i ^ R) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 hE)
  have hlog : Real.log K' ≤ t i - 1 := by linarith [(le_max_right 1 _).trans hi]
  have hK' : 0 < K' := zero_lt_one.trans_le (le_max_left _ _)
  calc
    _ ≤ max 0 K * (Real.exp (t i ^ C) + Real.exp (t i ^ D)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ max 0 K * (Real.exp (t i ^ R) + Real.exp (t i ^ R)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hexp C (le_max_left _ _)) (hexp D (le_max_right _ _)))
        (le_max_left _ _)
    _ = (2 * max 0 K) * Real.exp (t i ^ R) := by ring
    _ ≤ K' * Real.exp (t i ^ R) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_log hK', ← Real.exp_add, Real.rpow_add_one (zero_lt_one.trans_le ht1).ne']
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr ht1)]


private theorem previous_nonneg {o : Option (Finset ℕ × (ℕ → ℝ))}
    (ho : ∀ s ν, o = some (s, ν) → IsProbabilityWeight s ν) (n : ℕ) :
    0 ≤ previousWeight o n := by
  cases o with
  | none => exact zero_le_one
  | some data =>
    obtain ⟨s, ν⟩ := data
    rw [Quant.previous_weight_formula.2]
    exact Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq =>
      mul_nonneg (mul_nonneg ((ho s ν rfl).1 p hp) ((ho s ν rfl).1 q hq))
        (ite_nonneg (Nat.cast_nonneg _) le_rfl)

private theorem pow_sum_label_le {P E : ℝ} (hP : 0 < P) {s : Finset ℕ} {ν : ℕ → ℝ}
    (hband : PrimeBandLaw P s ν) (hcard : P * Real.exp (-E) ≤ (s.card : ℝ)) :
    ∑ p ∈ s, ν p ^ 2 ≤ 2 * Real.exp E / P := by
  have hc : 0 < (s.card : ℝ) := (mul_pos hP (Real.exp_pos _)).trans_le hcard
  have hν := hband.1
  calc
    _ ≤ ∑ p ∈ s, ν p * (2 / (s.card : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hband.2 p hp).2.2.2.2 (hν.1 p hp)
    _ = 2 / (s.card : ℝ) := by rw [← Finset.sum_mul, hν.2, one_mul]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hc hP).mpr
      calc
        _ = (2 * Real.exp E) * (P * Real.exp (-E)) := by
          rw [mul_assoc, mul_left_comm (Real.exp E) P, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)

private theorem average_fourth_le (J : ShortInterval) (hJ : 0 < J.length) (hv : 0 ≤ J.v)
    (s : Finset ℕ) (ν : ℕ → ℝ) (o : Option (Finset ℕ × (ℕ → ℝ)))
    (ho : ∀ s ν, o = some (s, ν) → IsProbabilityWeight s ν) :
    (∑ n ∈ J.integers, (previousGridWeight o n * currentWeight s ν n.natAbs ^ 2) ^ 2) ≤
      J.length * (longMean J (fun n => localWeight .product s ν o n ^ 4) +
        longMean J (fun n => localWeight .current s ν o n ^ 4)) := by
  rw [longMean, longMean, mul_add, ← mul_div_assoc, ← mul_div_assoc,
    mul_comm J.length, mul_div_cancel_right₀ _ hJ.ne', mul_comm J.length,
    mul_div_cancel_right₀ _ hJ.ne', ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  have hnpos : 0 ≤ n := by
    exact_mod_cast hv.trans ((mem_integers _ _).mp hn).1.le
  have habs : n.natAbs = n.toNat := by lift n to ℕ using hnpos; simp
  simp only [previousGridWeight, habs, localWeight]
  let W := previousWeight o n.toNat
  let w := currentWeight s ν n.toNat
  change (W * w ^ 2) ^ 2 ≤ (W * w) ^ 4 + w ^ 4
  have hW : 0 ≤ W := previous_nonneg ho _
  by_cases hlarge : 1 ≤ W
  · have hh : W ^ 2 ≤ W ^ 4 := by
      simpa using pow_le_pow_right₀ hlarge (show (2 : ℕ) ≤ 4 by decide)
    calc
      _ = W ^ 2 * w ^ 4 := by ring
      _ ≤ W ^ 4 * w ^ 4 := mul_le_mul_of_nonneg_right hh (by positivity)
      _ ≤ _ := by rw [← mul_pow]; exact le_add_of_nonneg_right (by positivity)
  · have hh : W ^ 2 ≤ 1 := by nlinarith [mul_nonneg hW (sub_nonneg.mpr (le_of_not_ge hlarge))]
    calc
      _ = W ^ 2 * w ^ 4 := by ring
      _ ≤ 1 * w ^ 4 := mul_le_mul_of_nonneg_right hh (by positivity)
      _ ≤ _ := by rw [one_mul]; exact le_add_of_nonneg_left (by positivity)

private theorem average_previous_eq (J : ShortInterval) (hJ : 0 ≤ J.v)
    (o : Option (Finset ℕ × (ℕ → ℝ))) :
    realAverage J (previousGridWeight o) = longMean J (previousWeight o) := by
  unfold realAverage longMean
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hnpos : 0 ≤ n := by exact_mod_cast hJ.trans ((mem_integers _ _).mp hn).1.le
  lift n to ℕ using hnpos
  simp [previousGridWeight]

private theorem location_windows_bounds {ι : Type*} {l : Filter ι} {t h P X Z : ι → ℝ}
    {s : ι → Finset ℕ} {ν : ι → ℕ → ℝ} (hs : LocalScale l t h P X s ν)
    (B c d : ℝ) (hB : 0 ≤ B) (hc : 0 < c) (hcd : c ≤ d) (J : ℕ)
    (hZ : ∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i ∧ Z i ≤ X i * Real.log (X i) ^ B) :
    ∀ᶠ i in l, 2 ≤ P i ∧ ∀ j : ℕ, j ≤ J →
      1 ≤ c * (h i * P i ^ j) ∧ d * (h i * P i ^ j) ≤ Z i := by
  have hh : Tendsto h l atTop := by
    apply tendsto_atTop_mono' l _ (Real.tendsto_exp_atTop.comp hs.1.1)
    filter_upwards [log_h_ge_rpow hs.1 1, hs.1.2.1] with i hlog hpos
    rw [Real.rpow_one] at hlog
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (zero_lt_one.trans hpos.1))
  have hsmall := (tendsto_order.mp (Quant.comparison_length l t h P hs.1)).2 1 zero_lt_one
  have hscale := WeightMom.rescaledLocationScale l t h P X Z s ν B (J + 1 : ℝ)
    hB (by positivity) hs hZ
  filter_upwards [hh.eventually_ge_atTop (max 2 c⁻¹), hsmall, hs.1.2.1, hscale,
    (large_location_lower hs (B + (J + 1 : ℝ))).eventually_ge_atTop d]
    with i hh hsmall hpos hscale hbig
  have hP : 0 < P i := zero_lt_one.trans hpos.2
  have hhp : h i ≤ P i := by simpa using ((div_lt_iff₀ hP).mp hsmall).le
  refine ⟨((le_max_left _ _).trans hh).trans hhp, fun j hj => ⟨?_, ?_⟩⟩
  · have hh' := (le_max_right 2 c⁻¹).trans hh
    have hpow := one_le_pow₀ hpos.2.le (n := j)
    calc
      1 = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ h i * c := mul_le_mul_of_nonneg_right hh' hc.le
      _ ≤ c * (h i * P i ^ j) := by
        have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hc.le (zero_lt_one.trans hpos.1).le)
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  · let δ := P i ^ (J + 1)
    have hδ : 0 < δ := pow_pos hP _
    have hδR : δ = P i ^ (J + 1 : ℝ) := by rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
    have hlow := (hscale δ (one_le_pow₀ hpos.2.le) hδR.le).1
    calc
      _ ≤ d * δ := by
        apply mul_le_mul_of_nonneg_left _ (hc.le.trans hcd)
        calc
          _ ≤ P i * P i ^ J := mul_le_mul hhp (pow_le_pow_right₀ hpos.2.le hj)
            (by positivity) hP.le
          _ = δ := by simp [δ, pow_succ, mul_comm]
      _ ≤ Z i := (le_div_iff₀ hδ).mp (hbig.trans hlow)


private theorem location_measure_singleton (x : ℝ) : locationMeasure {x} = 0 := by
  simp [locationMeasure, withDensity_apply _ (measurableSet_singleton x)]

set_option maxHeartbeats 600000 in
theorem mass_moments_conditional.{w} : massMomentsStatement.{w} := by
  intro ι l t h P X R Z s old ν μ useOld a b J V hs ho hreg
  obtain ⟨ha, hab, hJ, c, d, B, hc, hcd, hB, hreg⟩ := hreg
  rcases hab.eq_or_lt with rfl | hab
  · refine ⟨1, one_pos, fun A hA => ⟨1, one_pos, ?_⟩⟩
    filter_upwards with i
    intro j hj hj' E hE hsub
    have hzero : locationMeasure E = 0 := measure_mono_null
      (by simpa [locationRange] using hsub) (location_measure_singleton (a * Z i))
    simp [Measure.restrict_eq_zero.mpr hzero, Real.exp_nonneg]
  let o := oldLaw useOld old μ
  have hop : ∀ᶠ i in l, ∀ r m, o i = some (r,m) → IsProbabilityWeight r m := by
    cases useOld
    · simp [o, oldLaw]
    · filter_upwards [(ho rfl).1] with i hi
      intro r m hm
      simp [o, oldLaw] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact hi.2.2.1
  have hZ : ∀ᶠ i in l, X i * Real.log (X i) ^ (-B) ≤ Z i ∧ Z i ≤ X i * Real.log (X i) ^ B := hreg.mono (fun i hi => ⟨hi.2.2.1, hi.2.2.2.1⟩)
  have hwin := location_windows_bounds hs B c d hB hc hcd J hZ
  have hscale := WeightMom.rescaledLocationScale l t h P X Z s ν B 4 hB (by norm_num) hs hZ
  obtain ⟨C₀, hC₀, hband⟩ := hs.2
  obtain ⟨C₁, hC₁, hprev⟩ :=
    (WeightMom.longWeightMoments l t h P X R s old ν μ useOld hs ho .previous).1 1
  obtain ⟨C₂, hC₂, hcur⟩ :=
    (WeightMom.longWeightMoments l t h P X R s old ν μ useOld hs ho .current).1 4
  obtain ⟨C₃, hC₃, hprod⟩ :=
    (WeightMom.longWeightMoments l t h P X R s old ν μ useOld hs ho .product).1 4
  have hd : 0 < d := hc.trans_le hcd
  have hgap : 0 < b - a + 1 := by linarith
  let K : ℝ := ((b - a + 1) / a) * (d / c)
  have hK : 0 < K := mul_pos (div_pos hgap ha) (div_pos hd hc)
  let C := max C₂ C₃ + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_left C₂ C₃]
  have hfirst := absorb_fixed_factor hs.1.1 hC₂.le (2 * K) (D := C₃)
  let D := max C₀ C₁ + 1
  have hD : 0 < D := by dsimp [D]; linarith [le_max_left C₀ C₁]
  have hprec := log_h_ge_rpow hs.1 D
  have hsmall := (tendsto_order.mp (Quant.short_length_subpower l t h P hs.1).2).2
    (1 / 2 : ℝ) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro A hA
  obtain ⟨K₀, hK₀, hdecay⟩ :=
    (Quant.inverse_powers_negligible l t h P hs.1 (1 / 2) (by norm_num)).2 A hA
  refine ⟨2 * K * K₀, by positivity, ?_⟩
  filter_upwards [hreg, hwin, hscale, hband, hop, hprev (B + 5) (by positivity),
    hcur (B + 5) (by positivity), hprod (B + 5) (by positivity),
    (log_X_tendsto hs).eventually_ge_atTop (max 1 (b-a)⁻¹),
    hs.1.2.1, hfirst, hprec, hsmall, hdecay, hs.1.1.eventually_ge_atTop 2]
    with i hi hwin hscale hband hop hprev hcur hprod hlog hpos hfirst hprec hsmall hdecay ht
  intro j hj hjJ E hE hsub
  let L := c * (h i * P i ^ j)
  let U := d * (h i * P i ^ j)
  let Q : ShortInterval := ⟨a * Z i, b * Z i + U - a * Z i⟩
  let W := previousGridWeight (o i)
  have hZp := hi.2.1
  have hL : 1 ≤ L := (hwin.2 j hjJ).1
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hPpos := zero_lt_one.trans hpos.2
  have hhpos := zero_lt_one.trans hpos.1
  have hU : 0 ≤ U := mul_nonneg hd.le (mul_nonneg hhpos.le (pow_nonneg hPpos.le _))
  have hQ : 0 < Q.length := by dsimp [Q]; nlinarith only [mul_pos (sub_pos.mpr hab) hZp, hU]
  have hQv : 0 ≤ Q.v := by dsimp [Q]; positivity
  have hlog1 := (le_max_left 1 _).trans hlog
  have hlogpos := zero_lt_one.trans_le hlog1
  have hgaplog : 1 ≤ (b - a) * Real.log (X i) := by
    have hh := mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans hlog) (sub_nonneg.mpr hab.le)
    rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne')] at hh
  have hQlong {δ : ℝ} (hδ : 1 ≤ δ) (hδP : δ ≤ P i ^ (4 : ℝ)) :
      X i * Real.log (X i) ^ (-(B + 5)) ≤ (Q.divide δ).length := by
    have hδp := zero_lt_one.trans_le hδ
    calc
      _ = (X i * Real.log (X i) ^ (-(B + 4))) / Real.log (X i) := by
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hlogpos]
        congr 2
        ring
      _ ≤ (Z i / δ) * (b - a) := by
        rw [div_le_iff₀ hlogpos]
        exact (hscale δ hδ hδP).1.trans (by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hgaplog (show 0 ≤ Z i / δ by positivity))
      _ ≤ _ := by
        change _ ≤ Q.length / δ
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hδp.le
        dsimp [Q]
        nlinarith
  have hQlong' : X i * Real.log (X i) ^ (-(B + 5)) ≤ Q.length := by
    simpa [ShortInterval.divide] using hQlong (δ := 1) le_rfl (Real.one_le_rpow hpos.2.le (by norm_num))
  have hratio : Q.length / (a * Z i) * (U / L) ≤ K := by
    have hu : U / L = d / c := by
      dsimp [U,L]
      rw [mul_div_mul_right _ _ (by positivity : h i * P i ^ j ≠ 0)]
    rw [hu]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hd.le hc.le)
    apply (div_le_iff₀ (mul_pos ha hZp)).mpr
    dsimp [Q]
    calc
      _ ≤ (b - a + 1) * Z i := by
        nlinarith [(hwin.2 j hjJ).2]
      _ = (b - a + 1) / a * (a * Z i) := by field_simp
  obtain ⟨V', hV', heq⟩ : ∃ V' : ℝ → ℝ, Measurable V' ∧
      ∀ z ∈ locationRange (Z i) a b, V i j z = V' z := by
    obtain ⟨v, hv, h | h⟩ := (hi.2.2.2.2 j hj hjJ).2
    · exact ⟨fun _ => v, measurable_const, h⟩
    · exact ⟨fun z => v * z, measurable_const.mul measurable_id, h⟩
  have hVwin z (hz : z ∈ E) : L ≤ V' z ∧ V' z ≤ U :=
    heq z (hsub hz) ▸ (hi.2.2.2.2 j hj hjJ).1 z (hsub hz)
  have hW n : 0 ≤ W n := previous_nonneg hop _
  have hnon : 0 ≤ Q.length / (a * Z i) * (U / L) :=
    mul_nonneg (div_nonneg hQ.le (mul_nonneg ha.le hZp.le)) (div_nonneg hU hLp.le)
  dsimp only
  have hfirstEq : (∫ z in E, (firstMass ⟨z, V i j z⟩ (s i) (ν i) W) ^ 2 ∂locationMeasure) =
      ∫ z in E, (firstMass ⟨z, V' z⟩ (s i) (ν i) W) ^ 2 ∂locationMeasure :=
    setIntegral_congr_fun hE (fun z hz => by rw [heq z (hsub hz)])
  have hdiagEq : (∫ z in E, diagonalMass ⟨z, V i j z⟩ (s i) (ν i) W ∂locationMeasure) =
      ∫ z in E, diagonalMass ⟨z, V' z⟩ (s i) (ν i) W ∂locationMeasure :=
    setIntegral_congr_fun hE (fun z hz => by rw [heq z (hsub hz)])
  change (∫ z in E, (firstMass ⟨z, V i j z⟩ (s i) (ν i) W) ^ 2 ∂locationMeasure) ≤ _ ∧
    (∫ z in E, diagonalMass ⟨z, V i j z⟩ (s i) (ν i) W ∂locationMeasure) ≤ _
  rw [hfirstEq, hdiagEq]
  constructor
  · have hfourth := average_fourth_le Q hQ hQv (s i) (ν i) (o i) hop
    have hw1 := (le_abs_self _).trans (hcur Q hQv hQlong')
    have hw2 := (le_abs_self _).trans (hprod Q hQv hQlong')
    refine (integral_firstMass_sq_le a b (Z i) L U ha hZp hL hU V' hV' E hE hsub hVwin
      (s i) (ν i) W).2.trans ?_
    calc
      _ ≤ 2 * ((a * Z i)⁻¹ * ((U / L) *
          (Q.length * (Real.exp (t i ^ C₃) + Real.exp (t i ^ C₂))))) := by
        gcongr
        exact hfourth.trans (mul_le_mul_of_nonneg_left (add_le_add hw2 hw1) hQ.le)
      _ = 2 * (Q.length / (a * Z i) * (U / L)) *
          (Real.exp (t i ^ C₂) + Real.exp (t i ^ C₃)) := by ring
      _ ≤ (2 * K) * (Real.exp (t i ^ C₂) + Real.exp (t i ^ C₃)) := by gcongr
      _ ≤ _ := hfirst
  · have hterm p (hp : p ∈ s i) :
        IntegrableOn (fun z => (((ShortInterval.mk z (V' z)).divide ((p : ℝ) ^ 2)).average
          (fun _ => 1) W).re) E locationMeasure ∧
        (∫ z in E, (((ShortInterval.mk z (V' z)).divide ((p : ℝ) ^ 2)).average
          (fun _ => 1) W).re ∂locationMeasure) ≤ K * Real.exp (t i ^ C₁) := by
      have hp0 := (hband.2.2.1.2 p hp).1.pos
      have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp0
      have hpP := (hband.2.2.1.2 p hp).2.2.1
      have hpP' : (p : ℝ) ≤ P i ^ 2 := by
        nlinarith only [hpP, mul_nonneg (sub_nonneg.mpr hwin.1) hPpos.le]
      have hpδ : (p : ℝ) ^ 2 ≤ P i ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
        gcongr
      have hδp : 0 < (p : ℝ) ^ 2 := by positivity
      have he z : (((ShortInterval.mk z (V' z)).divide ((p : ℝ) ^ 2)).average
          (fun _ => 1) W).re =
          realAverage ((ShortInterval.mk z (V' z)).divide (↑(p ^ 2) : ℝ)) W := by
        rw [Nat.cast_pow]
        simpa only [Complex.ofReal_one, mul_one] using
          average_real ((ShortInterval.mk z (V' z)).divide ((p : ℝ) ^ 2)) W (fun _ => 1)
      simp_rw [he]
      obtain ⟨hint, hle⟩ :=
        integral_divided_average_le a b (Z i) L U ha hZp hLp hU V' hV' E hE hsub hVwin
          (pow_pos hp0 2) W hW
      refine ⟨hint, hle.trans ?_⟩
      rw [Nat.cast_pow, average_previous_eq _ (div_nonneg hQv hδp.le)]
      refine (mul_le_mul_of_nonneg_left ?_ hnon).trans
        (mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le)
      simpa [localWeight, Q, o] using (le_abs_self _).trans
        (hprev (Q.divide ((p : ℝ) ^ 2)) (div_nonneg hQv hδp.le)
          (hQlong (one_le_pow₀ hp1) hpδ))
    unfold diagonalMass
    rw [integral_finsetSum _ (fun p hp => (hterm p hp).1.const_mul _)]
    simp only [integral_const_mul]
    have hbnd := pow_sum_label_le (zero_lt_one.trans hpos.2) hband.2.2.1 hband.2.2.2
    have hexp : Real.exp (t i ^ C₀) * Real.exp (t i ^ C₁) ≤ h i := by
      rw [← Real.exp_add, ← Real.exp_log (zero_lt_one.trans hpos.1)]
      apply Real.exp_le_exp.mpr
      refine (add_le_add (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left C₀ C₁))
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right C₀ C₁))).trans
        (?_ : _ ≤ Real.log (h i))
      refine le_trans ?_ hprec
      dsimp [D]
      rw [Real.rpow_add_one (by linarith : t i ≠ 0)]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (Real.rpow_nonneg (by linarith : 0 ≤ t i) (max C₀ C₁))]
    have hhP : h i ≤ P i ^ (1 / 2 : ℝ) := by
      rw [← Real.exp_log (zero_lt_one.trans hpos.1), Real.rpow_def_of_pos (zero_lt_one.trans hpos.2)]
      exact Real.exp_le_exp.mpr (by
        have := (div_lt_iff₀ (Real.log_pos hpos.2)).mp hsmall
        linarith)
    calc
      _ ≤ ∑ p ∈ s i, ν i p ^ 2 * (K * Real.exp (t i ^ C₁)) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hterm p hp).2 (sq_nonneg _)
      _ ≤ (2 * Real.exp (t i ^ C₀) / P i) * (K * Real.exp (t i ^ C₁)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hbnd (by positivity)
      _ = (2 * K) * ((Real.exp (t i ^ C₀) * Real.exp (t i ^ C₁)) / P i) := by ring
      _ ≤ (2 * K) * (P i ^ (1 / 2 : ℝ) / P i) := by gcongr; exact hexp.trans hhP
      _ = (2 * K) * P i ^ (-(1 / 2 : ℝ)) := by
        have hden : P i ^ (1 : ℝ) = P i := Real.rpow_one _
        calc
          _ = (2 * K) * (P i ^ (1 / 2 : ℝ) / P i ^ (1 : ℝ)) := by rw [hden]
          _ = _ := by rw [← Real.rpow_sub (zero_lt_one.trans hpos.2)]; congr 2; ring
      _ ≤ 2 * K * (K₀ * Real.exp (-(t i ^ A))) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdecay) (by positivity)
      _ = _ := by ring


private def restrictionDiscrepancy (I : ShortInterval) (p : ℕ) (W : ℤ → ℝ)
    (F : IntegerSequence) : ℂ :=
  (I.divide p).average (fun n => F ((p : ℤ) * n)) W - I.average F W

private theorem restriction_sum_le (T : Set IntegerSequence) (I : ShortInterval)
    (s : Finset ℕ) (ν : ℕ → ℝ) (o : Option (Finset ℕ × (ℕ → ℝ)))
    (hp : ∀ p ∈ s, 0 < p) (hν : ∀ p ∈ s, 0 ≤ ν p)
    (hI : 0 < I.length) (hv : 0 ≤ I.v)
    (hW : ∀ n, 0 ≤ previousWeight o n)
    (hT : ∀ F ∈ T, OneBoundedOnIntegers F) {F : IntegerSequence} (hF : F ∈ T) :
    (∑ p ∈ s, ν p * ‖restrictionDiscrepancy I p (previousGridWeight o) F‖) ≤
      MeanRestrictionSpec.restrictionError T I s ν o := by
  let W := previousGridWeight o
  let M (p : ℕ) := realAverage (I.divide p) W + realAverage I W
  let D (G : IntegerSequence) := ∑ p ∈ s, ν p * ‖restrictionDiscrepancy I p W G‖
  have hbound (G : IntegerSequence) (hG : G ∈ T) :
      D G ≤ ∑ p ∈ s, ν p * M p := by
    apply Finset.sum_le_sum
    intro p hps
    refine mul_le_mul_of_nonneg_left (norm_sub_le _ _ |>.trans ?_) (hν p hps)
    unfold M
    refine add_le_add ?_ ?_
    · have hp' : 0 < (p : ℝ) := by exact_mod_cast hp p hps
      simpa using norm_average_le (I.divide p) (div_pos hI hp') W (fun _ => 1)
        (fun n => G ((p : ℤ) * n)) (fun n => hW n.natAbs) (fun n _ => hT G hG _)
    · simpa using norm_average_le I hI W (fun _ => 1) G
        (fun n => hW n.natAbs) (fun n _ => hT G hG _)
  have hsubset (G : IntegerSequence) :
      (∑ p ∈ s, ν p *
        ‖(I.divide (p : ℝ)).average
            (fun n => (previousWeight o n.toNat : ℂ) * G ((p : ℤ) * n)) -
          I.average (fun n => (previousWeight o n.toNat : ℂ) * G n)‖) = D G := by
    have eq (J : ShortInterval) (hv' : 0 ≤ J.v) (g : IntegerSequence) :
        J.average (fun n => (previousWeight o n.toNat : ℂ) * g n) = J.average g W := by
      rw [unweighted_average]
      unfold ShortInterval.average
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      have hnpos : 0 ≤ n := by exact_mod_cast hv'.trans ((mem_integers _ _).mp hn).1.le
      lift n to ℕ using hnpos
      simp [W, previousGridWeight]
    apply Finset.sum_congr rfl
    intro p hps
    rw [eq _ (div_nonneg hv (Nat.cast_nonneg _)), eq _ hv]
    rfl
  unfold MeanRestrictionSpec.restrictionError
  simp_rw [hsubset]
  change D F ≤ sSup (insert 0 (D '' T))
  apply le_csSup _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem D hF))
  refine ⟨∑ p ∈ s, ν p * M p, ?_⟩
  rintro x (rfl | ⟨G, hG, rfl⟩)
  · exact Finset.sum_nonneg fun p hps => mul_nonneg (hν p hps)
      (add_nonneg (realAverage_nonneg (I.divide (p : ℝ)) (div_nonneg hI.le (Nat.cast_nonneg _)) W (fun n => hW n.natAbs))
        (realAverage_nonneg I hI.le W (fun n => hW n.natAbs)))
  · exact hbound G hG

theorem centered_oneGrid_le_restriction (T : Set IntegerSequence) (I : ShortInterval)
    (s : Finset ℕ) (ν : ℕ → ℝ) (o : Option (Finset ℕ × (ℕ → ℝ)))
    (hp : ∀ p ∈ s, 0 < p) (hν : ∀ p ∈ s, 0 ≤ ν p)
    (hI : 0 < I.length) (hv : 0 ≤ I.v)
    (hW : ∀ n, 0 ≤ previousWeight o n)
    (hT : ∀ F ∈ T, OneBoundedOnIntegers F)
    {C G : IntegerSequence} (hF : (fun n => C n * conjugate (G n)) ∈ T)
    {c : ℕ → ℂ} (hc : LabelCentered s ν c) :
    ‖oneGrid I s ν (previousGridWeight o) (labelMultiple c C) G‖ ≤
      MeanRestrictionSpec.restrictionError T I s ν o := by
  rw [centered_oneGrid_identity I s ν _ _ _ _ hc.2]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (restriction_sum_le T I s ν o hp hν hI hv hW hT hF)
  apply Finset.sum_le_sum
  intro p hps
  simp only [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν p hps),
    restrictionDiscrepancy]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hc.1 p hps)) (hν p hps)

theorem lifted_oneGrid_le_restriction (T : Set IntegerSequence) (I : ShortInterval)
    (s : Finset ℕ) (ν : ℕ → ℝ) (o : Option (Finset ℕ × (ℕ → ℝ)))
    (hp : ∀ p ∈ s, 0 < p) (hν : IsProbabilityWeight s ν)
    (hI : 0 < I.length) (hv : 0 ≤ I.v)
    (hW : ∀ n, 0 ≤ previousWeight o n)
    (hT : ∀ F ∈ T, OneBoundedOnIntegers F)
    {C G : IntegerSequence} (hF : (fun n => C n * conjugate (G n)) ∈ T) :
    ‖oneGrid I s ν (previousGridWeight o) (liftSequence C) G -
      I.average (fun n => C n * conjugate (G n)) (previousGridWeight o)‖ ≤
      MeanRestrictionSpec.restrictionError T I s ν o := by
  rw [lifted_oneGrid_sub I s ν _ _ _ hν.2]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (restriction_sum_le T I s ν o hp hν.1 hI hv hW hT hF)
  apply Finset.sum_le_sum
  intro p hps
  simp only [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν.1 p hps),
    restrictionDiscrepancy]
  rfl


private theorem norm_average_mul_le_testSup (T : Set IntegerSequence) (I : ShortInterval)
    (hI : 0 < I.length) (f B : IntegerSequence) (hB : B ∈ T)
    (hT : ∀ A ∈ T, OneBoundedOnIntegers A) :
    ‖I.average (fun n => f n * B n)‖ ≤ LocalWeightsSpec.testSup T I f := by
  unfold LocalWeightsSpec.testSup
  apply le_csSup _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hB))
  refine ⟨realAverage I (fun n => ‖f n‖), ?_⟩
  rintro x (rfl | ⟨A, hA, rfl⟩)
  · exact realAverage_nonneg I hI.le _ (fun _ => norm_nonneg _)
  · have h := norm_average_le I hI (fun _ => 1) (fun n => ‖f n‖) (fun n => f n * A n)
      (fun _ => zero_le_one) (fun n _ => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hT A hA n))
    simpa using h

theorem lifted_twoGrid_le_shortWeight (T : Set IntegerSequence) (I : ShortInterval)
    (s : Finset ℕ) (ν : ℕ → ℝ) (o : Option (Finset ℕ × (ℕ → ℝ)))
    (hp : ∀ p ∈ s, p.Prime) (hν : ∀ p ∈ s, 0 ≤ ν p)
    (hI : 0 < I.length) (hv : 0 ≤ I.v)
    (hW : ∀ p ∈ s, ∀ n : ℤ, previousGridWeight o ((p : ℤ) * n) = previousGridWeight o n)
    (hT : ∀ F ∈ T, OneBoundedOnIntegers F) (C : IntegerSequence) (b : GridArray)
    (hF : ∀ q ∈ s, (fun n => C ((q : ℤ) * n) * conjugate (b q n)) ∈ T) :
    ‖twoGrid I s ν (previousGridWeight o) (liftSequence C) b -
      conjugate (oneGrid I s ν (previousGridWeight o) b C)‖ ≤
      MeanRestrictionSpec.shortWeightError T I s ν o := by
  rw [lifted_twoGrid_sub I s ν _ C b hp hW]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro q hq
  simp only [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν q hq)]
  apply mul_le_mul_of_nonneg_left _ (hν q hq)
  let J := I.divide (q : ℝ)
  let f : IntegerSequence := fun n =>
    (previousWeight o n.toNat : ℂ) * ((currentWeight s ν n.toNat : ℂ) - 1)
  let F : IntegerSequence := fun n => C ((q : ℤ) * n) * conjugate (b q n)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (hp q hq).pos
  have he : J.average F (fun n => previousGridWeight o n *
      (currentWeight s ν n.natAbs - 1)) = J.average (fun n => f n * F n) := by
    rw [unweighted_average, ShortInterval.average]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hnpos : 0 ≤ n := by
      have hv' : 0 ≤ J.v := div_nonneg hv hq0.le
      exact_mod_cast hv'.trans ((mem_integers _ _).mp hn).1.le
    lift n to ℕ using hnpos
    simp [f, previousGridWeight]
  rw [he]
  exact norm_average_mul_le_testSup T J (div_pos hI hq0) f F (hF q hq) hT

/-- Products with a conjugated controlled test are controlled. -/
private theorem test_mul_conj {d e : ℕ} {t C D : ℝ} (ht : 2 ≤ t) (hC : 0 < C)
    (_hD : 0 < D) {F G : IntegerSequence} (hF : ControlledSpec.IsTestAt.{0,0} d t C F)
    (hG : ControlledSpec.IsTestAt.{0,0} e t D G) :
    ControlledSpec.IsTestAt.{0,0} (max d e) t (max C D + 1)
      (fun n => F n * conjugate (G n)) := by
  let k := max d e
  let U := max C D
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hU : 0 ≤ U := hC.le.trans (le_max_left _ _)
  have widen {j : ℕ} (hj : j ≤ k) {A : ℝ} (hA : A ≤ U) {f : IntegerSequence}
      (hf : ControlledSpec.IsTestAt.{0,0} j t A f) :
      ControlledSpec.IsTestAt.{0,0} k t U f := by
    obtain ⟨N, m, hm, M, r, B, L, hr, hB, hL, hh⟩ :=
      Controlled.test_exponent_increase j t A U f ht1 hA hf
    exact ⟨N, m, hm.trans hj, M, r, B, L, hr, hB, hL, hh⟩
  have h₁ := widen (le_max_left d e) (le_max_left C D) hF
  have h₂ := Controlled.test_conjugate k (t ^ U) (Real.exp (t ^ U)) (Real.exp (t ^ U)) G
     (widen (le_max_right d e) (le_max_right C D) hG)
  let f : Fin 2 → IntegerSequence := ![F, (fun n => conjugate (G n))]
  have hu : 0 ≤ t ^ U := by positivity
  have he : 1 ≤ Real.exp (t ^ U) := Real.one_le_exp hu
  have hf j : ControlledSpec.HasTestBounds.{0,0} k (t ^ U) (Real.exp (t ^ U))
      (Real.exp (t ^ U)) (f j) := by fin_cases j <;> assumption
  obtain ⟨N, j, hj, M, r, B, L, hr, hB, hL, hh⟩ := Net.test_product k 2 _ _ _ f hu he he hf
  have hdim : 2 * (t ^ U) ≤ t ^ (U + 1) := by
    rw [Real.rpow_add_one ht0.ne', mul_comm]
    exact mul_le_mul_of_nonneg_left ht hu
  have hscale : 2 * Real.exp (t ^ U) ≤ Real.exp (t ^ (U + 1)) := by
    have hh : 1 ≤ t ^ U := Real.one_le_rpow ht1 hU
    rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ)), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    linarith [hdim, hlog, hh]
  have he' : Real.exp (t ^ U) ≤ Real.exp (t ^ (U + 1)) := by
    exact Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
  refine ⟨N, j, hj, M, r, B, L, (by norm_num at hr; exact hr.trans hdim), ?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨q, hq, hq'⟩ := hB x y z
    exact ⟨q, hq, hq'.trans he'⟩
  · exact (by norm_num at hL; exact hL.trans hscale)
  · simpa [f, Fin.prod_univ_two] using hh

private def productFamily (S T : Set IntegerSequence) : Set IntegerSequence :=
  {B | ∃ C ∈ S, ∃ G ∈ T, B = fun n => C n * conjugate (G n)}

private theorem productFamily_controlled {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {S T : ι → Set IntegerSequence} (ht : Tendsto t l atTop)
    (hS : ControlledFamily l t S) (hT : ControlledFamily l t T) :
    ControlledFamily l t (fun i => productFamily (S i) (T i)) := by
  obtain ⟨d, C, hC, hf⟩ := hS
  obtain ⟨e, D, hD, hg⟩ := hT
  refine ⟨max d e, max C D + 1, by linarith [le_max_left C D], ?_⟩
  filter_upwards [hf, hg, ht.eventually_ge_atTop 2] with i hf hg hi
  rintro _ ⟨F, hF, G, hG, rfl⟩
  exact test_mul_conj hi hC hD (hf F hF) (hg G hG)

private def dilationFamily (S : Set IntegerSequence) : Set IntegerSequence :=
  {B | ∃ C ∈ S, ∃ p : ℤ, B = fun n => C (p * n)}

private theorem dilationFamily_controlled {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {S : ι → Set IntegerSequence} (hS : ControlledFamily l t S) :
    ControlledFamily l t (fun i => dilationFamily (S i)) := by
  obtain ⟨d, C, hC, hS⟩ := hS
  refine ⟨d, C, hC, ?_⟩
  filter_upwards [hS] with i hi
  rintro _ ⟨F, hF, p, rfl⟩
  exact controlledDilation d (t i) C F p (hi F hF)

private theorem ControlledFamily.unit_eventually {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {S : ι → Set IntegerSequence} (hS : ControlledFamily l t S) :
    ∀ᶠ i in l, ∀ C ∈ S i, OneBoundedOnIntegers C := by
  obtain ⟨d, D, hD, hS⟩ := hS
  filter_upwards [hS] with i hi C hC
  exact Controlled.test_oneBounded _ _ _ _ _ (hi C hC)

private def extendSample (I : ShortInterval) (x : IntervalSample I) : IntegerSequence :=
  fun n => if hn : n ∈ I.integers then x ⟨n, hn⟩ else 0

private def extendSampleLinear (I : ShortInterval) : IntervalSample I →L[ℝ] IntegerSequence where
  toFun := extendSample I
  map_add' x y := by
    ext n
    by_cases hn : n ∈ I.integers <;> simp [extendSample, hn]
  map_smul' r x := by
    ext n
    by_cases hn : n ∈ I.integers <;> simp [extendSample, hn]
  cont := by
    apply continuous_pi
    intro n
    by_cases hn : n ∈ I.integers
    · simpa [extendSample, hn] using (continuous_apply (⟨n, hn⟩ : I.integers) : Continuous (fun x : IntervalSample I => x ⟨n, hn⟩))
    · simp [extendSample, hn, continuous_const]

private theorem norm_map_le_of_inHull {I : ShortInterval} {T : Set IntegerSequence}
    (L : IntegerSequence →L[ℝ] ℂ) (B : ℝ)
    (hsample : ∀ f g, (∀ n ∈ I.integers, f n = g n) → L f = L g)
    (h : ∀ x ∈ T, ‖L x‖ ≤ B) {x : IntegerSequence} (hx : InHull T I x) :
    ‖L x‖ ≤ B := by
  let L' := L.comp (extendSampleLinear I)
  have he (f : IntegerSequence) : L' (sampleOn I f) = L f := by
    apply hsample
    intro n hn
    simp [extendSampleLinear, extendSample, sampleOn, hn]
  rw [← he]
  refine norm_map_le_on_closed_hull _ L' B ?_ _ hx
  rintro _ ⟨f, hf, rfl⟩
  simpa only [he] using h f hf

private abbrev GridSample (I : ShortInterval) (s : Finset ℕ) :=
  (p : s) → IntervalSample (I.divide p.val)

private def sampleGrid (I : ShortInterval) (s : Finset ℕ) (x : GridArray) : GridSample I s :=
  fun p => sampleOn (I.divide p.val) (x p.val)

private def extendGrid (I : ShortInterval) (s : Finset ℕ) (x : GridSample I s) : GridArray :=
  fun p => if hp : p ∈ s then extendSample (I.divide p) (x ⟨p, hp⟩) else 0

private def extendGridLinear (I : ShortInterval) (s : Finset ℕ) : GridSample I s →L[ℝ] GridArray where
  toFun := extendGrid I s
  map_add' x y := by
    ext p n
    by_cases hp : p ∈ s <;> by_cases hn : n ∈ (I.divide p).integers <;>
      simp [extendGrid, extendSample, hp, hn]
  map_smul' r x := by
    ext p n
    by_cases hp : p ∈ s <;> by_cases hn : n ∈ (I.divide p).integers <;>
      simp [extendGrid, extendSample, hp, hn]
  cont := by
    apply continuous_pi
    intro p
    by_cases hp : p ∈ s
    · simpa [extendGrid, extendSampleLinear, hp, Function.comp_def] using (extendSampleLinear (I.divide p)).continuous.comp
        (continuous_apply (⟨p, hp⟩ : s))
    · simp [extendGrid, hp, continuous_const]

private theorem extendGrid_agrees {I : ShortInterval} {s : Finset ℕ} {x : GridArray}
    {p : ℕ} (hp : p ∈ s) {n : ℤ} (hn : n ∈ (I.divide p).integers) :
    extendGrid I s (sampleGrid I s x) p n = x p n := by
  simp [extendGrid, sampleGrid, extendSample, sampleOn, hp, hn]

private def GridAtoms (I : ShortInterval) (s : Finset ℕ) (T : Set IntegerSequence) : Set GridArray :=
  {x | ∀ p ∈ s, ∃ B ∈ T, sampleOn (I.divide p) (x p) = sampleOn (I.divide p) B}

private theorem norm_map_le_of_inGridHull {I : ShortInterval} {s : Finset ℕ}
    {T : Set IntegerSequence} (L : GridArray →L[ℝ] ℂ) (B : ℝ)
    (hsample : ∀ x y, (∀ p ∈ s, ∀ n ∈ (I.divide p).integers, x p n = y p n) → L x = L y)
    (h : ∀ x ∈ GridAtoms I s T, ‖L x‖ ≤ B) {x : GridArray} (hx : InGridHull T I s x) :
    ‖L x‖ ≤ B := by
  classical
  let S (p : s) := sampleOn (I.divide p.val) '' T
  let L' := L.comp (extendGridLinear I s)
  have h' (v : GridSample I s) (hv : v ∈ Set.pi Set.univ S) : ‖L' v‖ ≤ B := by
    apply h
    intro p hp
    obtain ⟨f, hf, hfv⟩ := hv ⟨p,hp⟩ (Set.mem_univ _)
    refine ⟨f, hf, ?_⟩
    ext n
    simp [extendGridLinear, extendGrid, extendSample, sampleOn, hp, n.property,
      ← hfv]
  have hx' : sampleGrid I s x ∈ closure (convexHull ℝ (Set.pi Set.univ S)) := by
    rw [convexHull_pi, closure_pi_set]
    intro p _
    exact hx p.val p.property
  have hh := norm_map_le_on_closed_hull _ L' B h' _ hx'
  exact (congrArg norm (hsample _ _ (fun p hp n hn => extendGrid_agrees hp hn))) ▸ hh

private theorem avg_congr_samples (I : ShortInterval) (W : ℤ → ℝ)
    {f g : IntegerSequence} (h : ∀ n ∈ I.integers, f n = g n) :
    I.average f W = I.average g W := by
  unfold ShortInterval.average
  rw [Finset.sum_congr rfl (fun n hn => by rw [h n hn])]

private theorem oneGrid_congr_samples {I : ShortInterval} {s : Finset ℕ} {ν : ℕ → ℝ}
    {W : ℤ → ℝ} (hp : ∀ p ∈ s, 0 < p) {x y : GridArray} {F G : IntegerSequence}
    (hx : ∀ p ∈ s, ∀ n ∈ (I.divide p).integers, x p n = y p n)
    (hF : ∀ n ∈ I.integers, F n = G n) :
    oneGrid I s ν W x F = oneGrid I s ν W y G := by
  unfold oneGrid weightedAverage
  apply Finset.sum_congr rfl
  intro p hps
  congr 1
  apply avg_congr_samples
  intro n hn
  rw [hx p hps n hn, hF _ (mem_mul_of_mem_divide I (hp p hps) hn)]

private theorem twoGrid_congr_samples {I : ShortInterval} {s : Finset ℕ} {ν : ℕ → ℝ}
    {W : ℤ → ℝ} (hp : ∀ p ∈ s, 0 < p) {x y b d : GridArray}
    (hx : ∀ p ∈ s, ∀ n ∈ (I.divide p).integers, x p n = y p n)
    (hb : ∀ p ∈ s, ∀ n ∈ (I.divide p).integers, b p n = d p n) :
    twoGrid I s ν W x b = twoGrid I s ν W y d := by
  unfold twoGrid weightedAverage twoGridTerm
  apply Finset.sum_congr rfl
  intro p hps
  congr 1
  apply Finset.sum_congr rfl
  intro q hqs
  congr 1
  apply avg_congr_samples
  intro n hn
  have h₁ : (q : ℤ) * n ∈ (I.divide p).integers := by
    apply mem_mul_of_mem_divide _ (hp q hqs)
    rwa [divide_divide]
  have h₂ : (p : ℤ) * n ∈ (I.divide q).integers := by
    apply mem_mul_of_mem_divide _ (hp p hps)
    rwa [divide_divide, mul_comm]
  rw [hx p hps _ h₁, hb q hqs _ h₂]

private theorem labelMultiple_congr_samples {I : ShortInterval} {s : Finset ℕ}
    (hp : ∀ p ∈ s, 0 < p) {F G : IntegerSequence} (c : ℕ → ℂ)
    (hF : ∀ n ∈ I.integers, F n = G n) :
    ∀ p ∈ s, ∀ n ∈ (I.divide p).integers, labelMultiple c F p n = labelMultiple c G p n :=
  fun p hps _ hn => congrArg (c p * ·) (hF _ (mem_mul_of_mem_divide I (hp p hps) hn))

private def averageLinear {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (I : ShortInterval) (W : ℤ → ℝ) (L : ℤ → E →L[ℝ] ℂ) : E →L[ℝ] ℂ :=
  ((I.length : ℂ)⁻¹) • ∑ n ∈ I.integers, (W n : ℂ) • L n

@[simp] private theorem averageLinear_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (I : ShortInterval) (W : ℤ → ℝ) (L : ℤ → E →L[ℝ] ℂ) (x : E) :
    averageLinear I W L x = I.average (fun n => L n x) W := by
  simp [averageLinear, ShortInterval.average, div_eq_mul_inv, mul_comm]

private def conjugateLinear : ℂ →L[ℝ] ℂ := Complex.conjCLE

@[simp] private theorem conjugateLinear_apply (z : ℂ) : conjugateLinear z = conjugate z := rfl

private def labelMultipleLinear (c : ℕ → ℂ) : IntegerSequence →L[ℝ] GridArray :=
  ContinuousLinearMap.pi fun p => ContinuousLinearMap.pi fun n =>
    c p • ContinuousLinearMap.proj ((p : ℤ) * n)

@[simp] private theorem labelMultipleLinear_apply (c : ℕ → ℂ) (F : IntegerSequence) :
    labelMultipleLinear c F = labelMultiple c F := rfl

private def oneGridLeftLinear (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (G : IntegerSequence) : GridArray →L[ℝ] ℂ :=
  ∑ p ∈ s, ν p • averageLinear (I.divide p) W (fun n =>
    conjugate (G ((p : ℤ) * n)) • (ContinuousLinearMap.proj n : IntegerSequence →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj p : GridArray →L[ℝ] IntegerSequence))

@[simp] private theorem oneGridLeftLinear_apply (I : ShortInterval) (s : Finset ℕ)
    (ν : ℕ → ℝ) (W : ℤ → ℝ) (G : IntegerSequence) (x : GridArray) :
    oneGridLeftLinear I s ν W G x = oneGrid I s ν W x G := by
  simp only [oneGridLeftLinear, oneGrid, weightedAverage, sum_apply,
    smul_apply, averageLinear_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

private def oneGridRightLinear (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (x : GridArray) : IntegerSequence →L[ℝ] ℂ :=
  ∑ p ∈ s, ν p • averageLinear (I.divide p) W (fun n =>
    x p n • conjugateLinear.comp (ContinuousLinearMap.proj ((p : ℤ) * n)))

@[simp] private theorem oneGridRightLinear_apply (I : ShortInterval) (s : Finset ℕ)
    (ν : ℕ → ℝ) (W : ℤ → ℝ) (G : IntegerSequence) (x : GridArray) :
    oneGridRightLinear I s ν W x G = oneGrid I s ν W x G := by
  simp [oneGridRightLinear, oneGrid, weightedAverage, smul_eq_mul]

private def twoGridLeftLinear (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (b : GridArray) : GridArray →L[ℝ] ℂ :=
  ∑ p ∈ s, ν p • ∑ q ∈ s, ν q •
    averageLinear (I.divide ((p : ℝ) * q)) W (fun n =>
      conjugate (b q ((p : ℤ) * n)) • (ContinuousLinearMap.proj ((q : ℤ) * n) : IntegerSequence →L[ℝ] ℂ).comp
        (ContinuousLinearMap.proj p : GridArray →L[ℝ] IntegerSequence))

@[simp] private theorem twoGridLeftLinear_apply (I : ShortInterval) (s : Finset ℕ)
    (ν : ℕ → ℝ) (W : ℤ → ℝ) (b x : GridArray) :
    twoGridLeftLinear I s ν W b x = twoGrid I s ν W x b := by
  simp only [twoGridLeftLinear, twoGrid, twoGridTerm, weightedAverage, sum_apply,
    smul_apply, averageLinear_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

private def twoGridRightLinear (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (x : GridArray) : GridArray →L[ℝ] ℂ :=
  conjugateLinear.comp (twoGridLeftLinear I s ν W x)

@[simp] private theorem twoGridRightLinear_apply (I : ShortInterval) (s : Finset ℕ)
    (ν : ℕ → ℝ) (W : ℤ → ℝ) (x b : GridArray) :
    twoGridRightLinear I s ν W x b = twoGrid I s ν W x b := by
  simpa [twoGridRightLinear] using Pairing.two_grid_hermitian I s ν W b x

private theorem norm_oneGrid_center_extend {I : ShortInterval} {s : Finset ℕ} {ν : ℕ → ℝ}
    {W : ℤ → ℝ} (hp : ∀ p ∈ s, 0 < p) (S U : Set IntegerSequence) (B : ℝ)
    (c : ℕ → ℂ)
    (h : ∀ F ∈ S, ∀ G ∈ U, ‖oneGrid I s ν W (labelMultiple c F) G‖ ≤ B)
    {F G : IntegerSequence} (hF : InHull S I F) (hG : InHull U I G) :
    ‖oneGrid I s ν W (labelMultiple c F) G‖ ≤ B := by
  have hG' (F' : IntegerSequence) (hF' : F' ∈ S) :
      ‖oneGrid I s ν W (labelMultiple c F') G‖ ≤ B := by
    rw [← oneGridRightLinear_apply]
    apply norm_map_le_of_inHull (oneGridRightLinear I s ν W (labelMultiple c F')) B _ _ hG
    · intro x y hxy
      simpa using oneGrid_congr_samples hp (fun _ _ _ _ => rfl) hxy
    · intro x hx
      simpa using h F' hF' x hx
  let L := (oneGridLeftLinear I s ν W G).comp (labelMultipleLinear c)
  have hL (x : IntegerSequence) : L x = oneGrid I s ν W (labelMultiple c x) G := by simp [L]
  rw [← hL]
  apply norm_map_le_of_inHull L B _ _ hF
  · intro x y hxy
    simpa only [hL] using oneGrid_congr_samples hp (labelMultiple_congr_samples hp c hxy)
      (fun _ _ => rfl)
  · simpa only [hL] using hG'

@[simp] private theorem labelMultiple_one (F : IntegerSequence) :
    labelMultiple (fun _ => 1) F = liftSequence F := by
  ext p n
  simp [labelMultiple]

private theorem norm_oneGrid_lift_extend {I : ShortInterval} {s : Finset ℕ} {ν : ℕ → ℝ}
    {W : ℤ → ℝ} (hp : ∀ p ∈ s, 0 < p) (S U : Set IntegerSequence) (B : ℝ)
    (h : ∀ F ∈ S, ∀ G ∈ U, ‖oneGrid I s ν W (liftSequence F) G -
      I.average (fun n => F n * conjugate (G n)) W‖ ≤ B)
    {F G : IntegerSequence} (hF : InHull S I F) (hG : InHull U I G) :
    ‖oneGrid I s ν W (liftSequence F) G -
      I.average (fun n => F n * conjugate (G n)) W‖ ≤ B := by
  have hG' (F' : IntegerSequence) (hF' : F' ∈ S) :
      ‖oneGrid I s ν W (liftSequence F') G -
        I.average (fun n => F' n * conjugate (G n)) W‖ ≤ B := by
    let L := oneGridRightLinear I s ν W (liftSequence F') -
      averageLinear I W (fun n => F' n • conjugateLinear.comp (ContinuousLinearMap.proj n))
    have hL (g : IntegerSequence) : L g = oneGrid I s ν W (liftSequence F') g -
        I.average (fun n => F' n * conjugate (g n)) W := by simp [L, smul_eq_mul]
    rw [← hL]
    apply norm_map_le_of_inHull L B _ _ hG
    · intro x y hxy
      rw [hL, hL, oneGrid_congr_samples hp (fun _ _ _ _ => rfl) hxy]
      congr 1
      exact avg_congr_samples _ _ (fun n hn => by rw [hxy n hn])
    · intro x hx
      simpa only [hL] using h F' hF' x hx
  let L := (oneGridLeftLinear I s ν W G).comp (labelMultipleLinear (fun _ => 1)) -
    averageLinear I W (fun n => conjugate (G n) • ContinuousLinearMap.proj n)
  have hL (f : IntegerSequence) : L f = oneGrid I s ν W (liftSequence f) G -
      I.average (fun n => f n * conjugate (G n)) W := by simp [L, smul_eq_mul, mul_comm]
  rw [← hL]
  apply norm_map_le_of_inHull L B _ _ hF
  · intro x y hxy
    have he := oneGrid_congr_samples (ν := ν) (W := W) hp
      (labelMultiple_congr_samples hp (fun _ => 1) hxy)
      (F := G) (G := G) (fun _ _ => rfl)
    simp only [labelMultiple_one] at he
    rw [hL, hL]
    rw [he]
    congr 1
    exact avg_congr_samples _ _ (fun n hn => by rw [hxy n hn])
  · simpa only [hL] using hG'

private theorem norm_twoGrid_center_extend {I : ShortInterval} {s : Finset ℕ} {ν : ℕ → ℝ}
    {W : ℤ → ℝ} (hp : ∀ p ∈ s, 0 < p) (S T : Set IntegerSequence) (B : ℝ)
    (c : ℕ → ℂ) (h : ∀ F ∈ S, ∀ b ∈ GridAtoms I s T,
      ‖twoGrid I s ν W (labelMultiple c F) b‖ ≤ B)
    {F : IntegerSequence} {b : GridArray} (hF : InHull S I F) (hb : InGridHull T I s b) :
    ‖twoGrid I s ν W (labelMultiple c F) b‖ ≤ B := by
  have hb' (F' : IntegerSequence) (hF' : F' ∈ S) :
      ‖twoGrid I s ν W (labelMultiple c F') b‖ ≤ B := by
    rw [← twoGridRightLinear_apply]
    apply norm_map_le_of_inGridHull (twoGridRightLinear I s ν W (labelMultiple c F')) B _ _ hb
    · intro x y hxy
      simpa using twoGrid_congr_samples hp (fun _ _ _ _ => rfl) hxy
    · intro x hx
      simpa using h F' hF' x hx
  let L := (twoGridLeftLinear I s ν W b).comp (labelMultipleLinear c)
  have hL (x : IntegerSequence) : L x = twoGrid I s ν W (labelMultiple c x) b := by simp [L]
  rw [← hL]
  apply norm_map_le_of_inHull L B _ _ hF
  · intro x y hxy
    simpa only [hL] using twoGrid_congr_samples hp (labelMultiple_congr_samples hp c hxy)
      (fun _ _ _ _ => rfl)
  · simpa only [hL] using hb'

private theorem norm_twoGrid_lift_extend {I : ShortInterval} {s : Finset ℕ} {ν : ℕ → ℝ}
    {W : ℤ → ℝ} (hp : ∀ p ∈ s, 0 < p) (S T : Set IntegerSequence) (B : ℝ)
    (h : ∀ F ∈ S, ∀ b ∈ GridAtoms I s T,
      ‖twoGrid I s ν W (liftSequence F) b - conjugate (oneGrid I s ν W b F)‖ ≤ B)
    {F : IntegerSequence} {b : GridArray} (hF : InHull S I F) (hb : InGridHull T I s b) :
    ‖twoGrid I s ν W (liftSequence F) b - conjugate (oneGrid I s ν W b F)‖ ≤ B := by
  have hb' (F' : IntegerSequence) (hF' : F' ∈ S) :
      ‖twoGrid I s ν W (liftSequence F') b - conjugate (oneGrid I s ν W b F')‖ ≤ B := by
    let L := twoGridRightLinear I s ν W (liftSequence F') -
      conjugateLinear.comp (oneGridLeftLinear I s ν W F')
    have hL (y : GridArray) : L y =
        twoGrid I s ν W (liftSequence F') y - conjugate (oneGrid I s ν W y F') := by simp [L]
    rw [← hL]
    apply norm_map_le_of_inGridHull L B _ _ hb
    · intro x y hxy
      rw [hL, hL, twoGrid_congr_samples hp (fun _ _ _ _ => rfl) hxy,
        oneGrid_congr_samples hp hxy (fun _ _ => rfl)]
    · intro x hx
      simpa only [hL] using h F' hF' x hx
  let L := (twoGridLeftLinear I s ν W b).comp (labelMultipleLinear (fun _ => 1)) -
    conjugateLinear.comp (oneGridRightLinear I s ν W b)
  have hL (f : IntegerSequence) : L f =
      twoGrid I s ν W (liftSequence f) b - conjugate (oneGrid I s ν W b f) := by simp [L]
  rw [← hL]
  apply norm_map_le_of_inHull L B _ _ hF
  · intro x y hxy
    have he := twoGrid_congr_samples (ν := ν) (W := W) hp
      (labelMultiple_congr_samples hp (fun _ => 1) hxy) (b := b) (d := b) (fun _ _ _ _ => rfl)
    simp only [labelMultiple_one] at he
    rw [hL, hL, he, oneGrid_congr_samples hp (fun _ _ _ _ => rfl) hxy]
  · simpa only [hL] using hb'

private theorem shortWeight_control {I : ShortInterval} {s : Finset ℕ} {ν : ℕ → ℝ}
    {o : Option (Finset ℕ × (ℕ → ℝ))} (hp : ∀ p ∈ s, p.Prime) (hν : ∀ p ∈ s, 0 ≤ ν p)
    (hI : 0 < I.length) (hv : 0 ≤ I.v)
    (hW : ∀ p ∈ s, ∀ n : ℤ, previousGridWeight o ((p : ℤ) * n) = previousGridWeight o n)
    (S T : Set IntegerSequence) (hT : ∀ F ∈ productFamily (dilationFamily S) T,
      OneBoundedOnIntegers F) {C : IntegerSequence} (hC : C ∈ S)
    {b : GridArray} (hb : b ∈ GridAtoms I s T) :
    ‖twoGrid I s ν (previousGridWeight o) (liftSequence C) b -
      conjugate (oneGrid I s ν (previousGridWeight o) b C)‖ ≤
      shortWeightError (productFamily (dilationFamily S) T) I s ν o := by
  classical
  choose y hy hy' using hb
  let b' : GridArray := fun q => if h : q ∈ s then y q h else 0
  have hsample p (hps : p ∈ s) n (hn : n ∈ (I.divide p).integers) : b p n = b' p n := by
    simpa [b', hps, sampleOn] using congrFun (hy' p hps) ⟨n, hn⟩
  have hp' p hps := (hp p hps).pos
  rw [twoGrid_congr_samples hp' (fun _ _ _ _ => rfl) hsample,
    oneGrid_congr_samples hp' hsample (fun _ _ => rfl)]
  apply lifted_twoGrid_le_shortWeight _ I s ν o hp hν hI hv hW hT C b'
  intro q hq
  refine ⟨_, ⟨C, hC, (q : ℤ), rfl⟩, y q hq, hy q hq, ?_⟩
  simp [b', hq]

private theorem restrictionValues_bound (T : Set IntegerSequence) (I : ShortInterval)
    (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (hI : 0 < I.length)
    (hp : ∀ p ∈ s, 0 < p) (hν : ∀ p ∈ s, 0 ≤ ν p)
    (hW : ∀ n, 0 ≤ W n) (hT : ∀ C ∈ T, OneBoundedOnIntegers C) :
    ∀ x ∈ restrictionValues T s ν W I, x ≤
      ∑ p ∈ s, ν p * (realAverage (I.divide p) W + realAverage I W) := by
  rintro x (rfl | ⟨F, hF, rfl⟩)
  · apply Finset.sum_nonneg
    intro p hp'
    exact mul_nonneg (hν p hp') (add_nonneg
      (realAverage_nonneg (I.divide p) (div_nonneg hI.le (Nat.cast_nonneg _)) W hW)
      (realAverage_nonneg I hI.le W hW))
  · apply Finset.sum_le_sum
    intro p hp'
    rw [← avg_weight_eq, ← avg_weight_eq]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp p hp'
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (hν p hp')
    · simpa using norm_average_le (I.divide p) (div_pos hI hp0) W (fun _ => 1)
        (fun n => F ((p : ℤ) * n)) hW (fun n _ => hT F hF _)
    · simpa using norm_average_le I hI W (fun _ => 1) F hW (fun n _ => hT F hF _)
where
  avg_weight_eq (J : ShortInterval) (f : IntegerSequence) :
      J.average f W = J.average (fun n => (W n : ℂ) * f n) := by
    rw [unweighted_average, ShortInterval.average]

private theorem restriction_integrable (T : Set IntegerSequence) (s : Finset ℕ)
    (ν : ℕ → ℝ) (o : Option (Finset ℕ × (ℕ → ℝ))) (hp : ∀ p ∈ s, 0 < p)
    (hν : ∀ p ∈ s, 0 ≤ ν p) (ho : ∀ n, 0 ≤ previousWeight o n)
    (hT : ∀ C ∈ T, OneBoundedOnIntegers C)
    (a b Z L U : ℝ) (ha : 0 < a) (hZ : 0 < Z) (hL : 0 < L) (hU : 0 ≤ U)
    (V : ℝ → ℝ) (hV : Measurable V) (E : Set ℝ) (hE : MeasurableSet E)
    (hsub : E ⊆ locationRange Z a b) (hw : ∀ z ∈ E, L ≤ V z ∧ V z ≤ U) :
    let r := fun z => restrictionError T ⟨z, V z⟩ s ν o
    IntegrableOn r E locationMeasure ∧ ∀ z ∈ E, 0 ≤ r z := by
  let W : ℤ → ℝ := fun n => previousWeight o n.toNat
  let N : ℝ → ℝ := fun z => ∑ p ∈ s,
    ν p * (realAverage ((ShortInterval.mk z (V z)).divide p) W + realAverage ⟨z, V z⟩ W)
  have h₁ := (location_average_le a b Z L U ha hZ hL hU V hV E hE hsub hw W
    (fun n => ho n.toNat)).1
  have hN : IntegrableOn N E locationMeasure := by
    apply integrable_finsetSum
    intro p hps
    exact (((integral_divided_average_le a b Z L U ha hZ hL hU V hV E hE hsub hw
      (hp p hps) W (fun n => ho n.toNat)).1.add h₁).const_mul _)
  have hbound z (hz : z ∈ E) := restrictionValues_bound T ⟨z, V z⟩ s ν W
    (hL.trans_le (hw z hz).1) hp hν (fun n => ho n.toNat) hT
  have hbd z (hz : z ∈ E) : BddAbove (restrictionValues T s ν W ⟨z, V z⟩) :=
    ⟨N z, hbound z hz⟩
  have hmeas := aemeasurable_restrictionError T s ν o V hV E hE
    (fun z hz => hL.trans_le (hw z hz).1) hbd
  have hnon z (hz : z ∈ E) : 0 ≤ restrictionError T ⟨z, V z⟩ s ν o :=
    le_csSup (hbd z hz) (Set.mem_insert _ _)
  refine ⟨hN.mono' hmeas.aestronglyMeasurable ?_, hnon⟩
  refine ae_restrict_of_forall_mem hE fun z hz => ?_
  rw [Real.norm_of_nonneg (hnon z hz)]
  exact csSup_le (Set.insert_nonempty _ _) (hbound z hz)

private theorem shortWeight_integrable (T : Set IntegerSequence) (s : Finset ℕ)
    (ν : ℕ → ℝ) (o : Option (Finset ℕ × (ℕ → ℝ))) (hp : ∀ p ∈ s, 0 < p)
    (hν : ∀ p ∈ s, 0 ≤ ν p) (hT : ∀ C ∈ T, OneBoundedOnIntegers C)
    (a b Z L U : ℝ) (ha : 0 < a) (hab : a < b) (hZ : 0 < Z) (hL : 0 < L)
    (V : ℝ → ℝ) (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ locationRange Z a b)
    (hw : LocalWeightsSpec.WindowLength Z a b L U V) :
    let r := fun z => shortWeightError T ⟨z, V z⟩ s ν o
    IntegrableOn r E locationMeasure ∧ ∀ z ∈ E, 0 ≤ r z := by
  have hfin := (location_measure_le a b Z ha hZ E hE hsub hab).trans_lt ENNReal.ofReal_lt_top
  unfold shortWeightError
  refine ⟨?_, ?_⟩
  · apply integrable_finsetSum
    intro p hps
    exact (integrable_divided_testSup locationMeasure T _ hT a b Z p L U ha hab hZ
      (by exact_mod_cast hp p hps) hL V hw E hE hsub hfin).const_mul _
  · intro z hz
    exact Finset.sum_nonneg fun p hps => mul_nonneg (hν p hps)
      (testSup_nonnegative T _ _ hT (div_pos (hL.trans_le (hw.1 z (hsub hz)).1)
        (by exact_mod_cast hp p hps)))

private theorem diagonalMass_integrable (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (hp : ∀ p ∈ s, 0 < p) (hW : ∀ n, 0 ≤ W n) (a b Z L U : ℝ) (ha : 0 < a)
    (hZ : 0 < Z) (hL : 0 < L) (hU : 0 ≤ U)
    (V : ℝ → ℝ) (hV : Measurable V) (E : Set ℝ) (hE : MeasurableSet E)
    (hsub : E ⊆ locationRange Z a b) (hw : ∀ z ∈ E, L ≤ V z ∧ V z ≤ U) :
    IntegrableOn (fun z => diagonalMass ⟨z, V z⟩ s ν W) E locationMeasure ∧
      ∀ z ∈ E, 0 ≤ diagonalMass ⟨z, V z⟩ s ν W := by
  have eq (z : ℝ) (p : ℕ) :
      (((ShortInterval.mk z (V z)).divide ((p : ℝ) ^ 2)).average (fun _ => 1) W).re =
        realAverage ((ShortInterval.mk z (V z)).divide (↑(p ^ 2) : ℝ)) W := by
    rw [Nat.cast_pow]
    simpa using average_real ((ShortInterval.mk z (V z)).divide ((p : ℝ) ^ 2)) W (fun _ => 1)
  simp only [diagonalMass, eq]
  refine ⟨?_, ?_⟩
  · apply integrable_finsetSum
    intro p hps
    exact ((integral_divided_average_le a b Z L U ha hZ hL hU V hV E hE hsub hw
      (pow_pos (hp p hps) 2) W hW).1.const_mul _)
  · intro z hz
    exact Finset.sum_nonneg fun p hps => mul_nonneg (sq_nonneg _)
      (realAverage_nonneg _ (div_nonneg (hL.le.trans (hw z hz).1) (Nat.cast_nonneg _)) W hW)

private theorem controlledFamily_union {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {S T : ι → Set IntegerSequence} (ht : Tendsto t l atTop)
    (hS : ControlledFamily l t S) (hT : ControlledFamily l t T) :
    ControlledFamily l t (fun i => S i ∪ T i) := by
  obtain ⟨d, C, hC, hS⟩ := hS
  obtain ⟨e, D, hD, hT⟩ := hT
  refine ⟨max d e, max C D, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hS, hT, ht.eventually_ge_atTop 1] with i hs ht hi a ha
  have widen {k : ℕ} (hk : k ≤ max d e) {B : ℝ} (hB : B ≤ max C D)
      (h : ControlledSpec.IsTestAt.{0,0} k (t i) B a) :
      ControlledSpec.IsTestAt.{0,0} (max d e) (t i) (max C D) a := by
    obtain ⟨N, j, hj, M, r, Bs, F, hr, hBs, hF, hdata⟩ :=
      Controlled.test_exponent_increase k (t i) B (max C D) a hi hB h
    exact ⟨N, j, hj.trans hk, M, r, Bs, F, hr, hBs, hF, hdata⟩
  exact ha.elim (fun h => widen (le_max_left _ _) (le_max_left _ _) (hs a h))
    (fun h => widen (le_max_right _ _) (le_max_right _ _) (ht a h))

private theorem exp_shift_le {t A C D E : ℝ} (ht : 2 ≤ t)
    (hA : A ≤ E) (hC : C ≤ E) (hD : D ≤ E) :
    Real.exp (t ^ C) * Real.exp (t ^ D) * Real.exp (-(t ^ (E+2))) ≤
      Real.exp (-(t ^ A)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht0 : 0 < t := by linarith
  have hm (x : ℝ) (hx : x ≤ E) : t ^ x ≤ t ^ E :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hx
  have hbig : 4 * t ^ E ≤ t ^ (E + 2) := by
    rw [Real.rpow_add ht0, Real.rpow_two]
    have hpow : (2 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht 2
    have hfour : 4 ≤ t ^ 2 := by norm_num at hpow; exact hpow
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hfour (Real.rpow_nonneg ht0.le E)
  linarith only [hm A hA, hm C hC, hm D hD, hbig, Real.rpow_nonneg ht0.le E]

private theorem exp_shift_one_le {t A C E : ℝ} (ht : 2 ≤ t)
    (hA : A ≤ E) (hC : C ≤ E) (hE : 0 ≤ E) :
    Real.exp (t ^ C) * Real.exp (-(t ^ (E+2))) ≤ Real.exp (-(t ^ A)) := by
  refine le_trans ?_ (exp_shift_le ht hA hC hE)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.exp_pos _).le
    (Real.one_le_exp (by positivity))) (Real.exp_pos _).le

private theorem exp_neg_mono_exponent {t A B : ℝ} (ht : 1 ≤ t) (hAB : A ≤ B) :
    Real.exp (-(t ^ B)) ≤ Real.exp (-(t ^ A)) :=
  Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le ht hAB))

private theorem linear_bound_by_square (q m : ℝ) (hq : 0 < q) :
    m ≤ q⁻¹ * m ^ 2 + q := by
  by_cases hm : m ≤ q
  · exact hm.trans (le_add_of_nonneg_left (by positivity))
  · have h := mul_le_mul_of_nonneg_left (le_of_not_ge hm) (show 0 ≤ m by linarith)
    have he := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hq.le)
    have hh : q⁻¹ * (m * q) = m := by rw [mul_comm m, ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
    rw [hh, ← pow_two] at he
    exact he.trans (le_add_of_nonneg_right hq.le)

private theorem integral_bad_indicator {m : Measure ℝ} {E bad : Set ℝ}
    (hb : MeasurableSet bad) (hbE : bad ⊆ E) (hm : m E < ⊤) {r : ℝ} (hr : 0 ≤ r)
    (hbad : m bad ≤ ENNReal.ofReal r) :
    IntegrableOn (bad.indicator (fun _ => (1 : ℝ))) E m ∧
      (∫ z in E, bad.indicator (fun _ => (1 : ℝ)) z ∂m) ≤ r := by
  have hfin := (measure_mono hbE).trans_lt hm
  refine ⟨((integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).integrable_indicator hb).integrableOn, ?_⟩
  rw [integral_indicator_const 1 hb, smul_eq_mul, mul_one, measureReal_restrict_apply hb, Set.inter_eq_left.mpr hbE]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad).trans_eq (ENNReal.toReal_ofReal hr)

private theorem estimate_envelope {m : Measure ℝ} {E bad : Set ℝ} (_hE : MeasurableSet E)
    (hb : MeasurableSet bad) (hbE : bad ⊆ E) {L t A D C F Cmass Kb Kr Ks Kd : ℝ}
    (ht : 2 ≤ t) (hA : 0 < A) (hD : D = max A Cmass + 2)
    (hF : F = max A (max D C) + 2) (hL : 0 ≤ L)
    (hEL : m E ≤ ENNReal.ofReal L) (hbnd : m bad ≤ ENNReal.ofReal (Kb * Real.exp (-(t ^ F))))
    (hKb : 0 ≤ Kb) (hKr : 0 ≤ Kr) (hKs : 0 ≤ Ks)
    (sq diag r sw : ℝ → ℝ)
    (hSq : IntegrableOn sq E m) (hDiag : IntegrableOn diag E m)
    (hR : IntegrableOn r E m) (hS : IntegrableOn sw E m)
    (hq : (∫ z in E, sq z ∂m) ≤ Real.exp (t ^ Cmass))
    (hd : (∫ z in E, diag z ∂m) ≤ Kd * Real.exp (-(t ^ A)))
    (hr : (∫ z in E, r z ∂m) ≤ Kr * Real.exp (-(t ^ F)))
    (hs : (∫ z in E, sw z ∂m) ≤ Ks * Real.exp (-(t ^ F))) :
    let e : ℝ → ℝ := fun z => Real.exp (-(t ^ A)) + diag z +
      Real.exp (-(t ^ D)) * sq z +
      Real.exp (t ^ D) * bad.indicator (fun _ => (1 : ℝ)) z +
      (Real.exp (t ^ D) * Real.exp (t ^ C)) * r z + r z + sw z
    IntegrableOn e E m ∧ (∫ z in E, e z ∂m) ≤
      (L + Kd + 1 + Kb + Kr + Kr + Ks) * Real.exp (-(t ^ A)) := by
  subst D F
  let D := max A Cmass + 2
  let F := max A (max D C) + 2
  let ρ := Real.exp (-(t ^ A))
  have hfin := hEL.trans_lt ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (m.restrict E) := ⟨by simpa using hfin⟩
  have hρ : IntegrableOn (fun _ => ρ) E m := integrable_const _
  obtain ⟨hBi, hB⟩ := integral_bad_indicator hb hbE hfin (mul_nonneg hKb (Real.exp_pos _).le) hbnd
  have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEL
  rw [ENNReal.toReal_ofReal hL] at hbound
  refine ⟨((((((hρ.add hDiag).add (hSq.const_mul _)).add (hBi.const_mul _)).add
     (hR.const_mul _)).add hR).add hS), ?_⟩
  have hSq' := hSq.const_mul (Real.exp (-(t ^ D)))
  have hBi' := hBi.const_mul (Real.exp (t ^ D))
  have hR' := hR.const_mul (Real.exp (t ^ D) * Real.exp (t ^ C))
  have h01 := hρ.add hDiag
  have h02 := h01.add hSq'
  have h03 := h02.add hBi'
  have h04 := h03.add hR'
  have h05 := h04.add hR
  have heq : (∫ z in E, ρ + diag z + Real.exp (-(t ^ D)) * sq z +
      Real.exp (t ^ D) * bad.indicator (fun _ => (1 : ℝ)) z +
      (Real.exp (t ^ D) * Real.exp (t ^ C)) * r z + r z + sw z ∂m) =
      m.real E * ρ + (∫ z in E, diag z ∂m) +
      Real.exp (-(t ^ D)) * (∫ z in E, sq z ∂m) +
      Real.exp (t ^ D) * (∫ z in E, bad.indicator (fun _ => (1 : ℝ)) z ∂m) +
      (Real.exp (t ^ D) * Real.exp (t ^ C)) * (∫ z in E, r z ∂m) +
      (∫ z in E, r z ∂m) + (∫ z in E, sw z ∂m) := by
    calc
      _ = (∫ z in E, ρ + diag z + Real.exp (-(t ^ D)) * sq z +
          Real.exp (t ^ D) * bad.indicator (fun _ => (1 : ℝ)) z +
          (Real.exp (t ^ D) * Real.exp (t ^ C)) * r z + r z ∂m) +
          (∫ z in E, sw z ∂m) := integral_add h05 hS
      _ = _ := by
        have b₁ := integral_add hρ hDiag
        have b₂ := integral_add h01 hSq'
        have b₃ := integral_add h02 hBi'
        have b₄ := integral_add h03 hR'
        have b₅ := integral_add h04 hR
        simp only [Pi.add_apply] at b₁ b₂ b₃ b₄ b₅
        rw [b₅, b₄, b₃, b₂, b₁]
        simp only [integral_const_mul, setIntegral_const, smul_eq_mul]
  change (∫ z in E, ρ + diag z + Real.exp (-(t ^ D)) * sq z +
    Real.exp (t ^ D) * bad.indicator (fun _ => (1 : ℝ)) z +
    (Real.exp (t ^ D) * Real.exp (t ^ C)) * r z + r z + sw z ∂m) ≤ _
  rw [heq]
  have h₁ : Real.exp (-(t ^ D)) * (∫ z in E, sq z ∂m) ≤ ρ := by
    exact (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le).trans (by
      simpa [D, ρ, mul_comm] using exp_shift_one_le ht (le_max_left A Cmass) (le_max_right A Cmass)
        (hA.le.trans (le_max_left _ _)))
  have h₂ : Real.exp (t ^ D) * (∫ z in E, bad.indicator (fun _ => (1 : ℝ)) z ∂m) ≤ Kb * ρ := by
    have hshift := exp_shift_one_le (C := D) ht (le_max_left A (max D C))
      ((le_max_left D C).trans (le_max_right A (max D C))) (hA.le.trans (le_max_left _ _))
    calc
      _ ≤ Real.exp (t ^ D) * (Kb * Real.exp (-(t ^ F))) :=
        mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
      _ = Kb * (Real.exp (t ^ D) * Real.exp (-(t ^ F))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hshift hKb
  have h₃ : (Real.exp (t ^ D) * Real.exp (t ^ C)) * (∫ z in E, r z ∂m) ≤ Kr * ρ := by
    have hshift := exp_shift_le ht (le_max_left A (max D C))
      ((le_max_left D C).trans (le_max_right A (max D C)))
      ((le_max_right D C).trans (le_max_right A (max D C)))
    calc
      _ ≤ (Real.exp (t ^ D) * Real.exp (t ^ C)) * (Kr * Real.exp (-(t ^ F))) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = Kr * (Real.exp (t ^ D) * Real.exp (t ^ C) * Real.exp (-(t ^ F))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hshift hKr
  have hmono : Real.exp (-(t ^ F)) ≤ ρ :=
    exp_neg_mono_exponent (by linarith) (by dsimp [F]; linarith [le_max_left A (max D C)])
  have h₄ := hr.trans (mul_le_mul_of_nonneg_left hmono hKr)
  have h₅ := hs.trans (mul_le_mul_of_nonneg_left hmono hKs)
  have h₀ : m.real E * ρ ≤ L * ρ :=
    mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-(t ^ A))).le
  dsimp [ρ, D, F] at *
  linarith only [h₀, h₁, h₂, h₃, h₄, h₅, hd]

private theorem centered_estimations_strict.{w}
    (detect : crossDetectionStatement.{w})
    {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (s old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ) (S T U : ι → Set IntegerSequence)
    (hs : LocalScale l t h P X s ν)
    (ho : useOld = true → PreviousPrimeBand l t h R old μ)
    (hreg : IntervalRegime l h P X Z a b J V) (hab : a < b)
    (hS : ControlledFamily l t S) (hT : ControlledFamily l t T)
    (hU : ControlledFamily l t U) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j → j ≤ J →
      let E := locationRange (Z i) a b
      ∃ e : ℝ → ℝ, (∀ z, 0 ≤ e z) ∧ IntegrableOn e E locationMeasure ∧
        (∫ z in E, e z ∂locationMeasure) ≤ K * Real.exp (-(t i ^ A)) ∧
        ∀ z ∈ E,
          let I : ShortInterval := ⟨z, V i j z⟩
          let W := previousGridWeight (oldLaw useOld old μ i)
          ∀ C, InHull (S i) I C →
            (∀ G, InHull (U i) I G →
              ‖oneGrid I (s i) (ν i) W (liftSequence C) G -
                I.average (fun n => C n * conjugate (G n)) W‖ ≤ e z ∧
              ∀ c, LabelCentered (s i) (ν i) c →
                ‖oneGrid I (s i) (ν i) W (labelMultiple c C) G‖ ≤ e z) ∧
            (∀ y, InGridHull (T i) I (s i) y →
              ‖twoGrid I (s i) (ν i) W (liftSequence C) y -
                conjugate (oneGrid I (s i) (ν i) W y C)‖ ≤ e z ∧
              ∀ c, LabelCentered (s i) (ν i) c →
                ‖twoGrid I (s i) (ν i) W (labelMultiple c C) y‖ ≤ e z) := by
  obtain ⟨dS, CS, hCS, hSa⟩ := hS
  obtain ⟨dT, CT, hCT, hTa⟩ := hT
  have hS : ControlledFamily l t S := ⟨dS, CS, hCS, hSa⟩
  have hT : ControlledFamily l t T := ⟨dT, CT, hCT, hTa⟩
  obtain ⟨dG, C, hC, hdetect⟩ :=
    detect l t h P X R Z s old ν μ useOld hs ho a b J V hreg dS dT 0 0 CS CT 1 A
      hCS hCT one_pos hA
  let G : ι → Set IntegerSequence := fun i => {g | ControlledSpec.IsTestAt.{0,0} dG (t i) C g}
  have hG : ControlledFamily l t G := ⟨dG, C, hC, Eventually.of_forall fun _ _ h => h⟩
  let RTest := fun i => productFamily (S i) (U i ∪ G i)
  let STest := fun i => productFamily (dilationFamily (S i)) (T i)
  have hRTest : ControlledFamily l t RTest :=
    productFamily_controlled hs.1.1 hS (controlledFamily_union hs.1.1 hU hG)
  have hSTest : ControlledFamily l t STest :=
    productFamily_controlled hs.1.1 (dilationFamily_controlled hS) hT
  obtain ⟨M, _, hmoment⟩ :=
    mass_moments_conditional l t h P X R Z s old ν μ useOld a b J V hs ho hreg
  obtain ⟨KM, hKM, hmom⟩ := hmoment A hA
  let D := max A M + 2
  let F := max A (max D C) + 2
  have hF : 0 < F := by dsimp [F]; linarith [le_max_left A (max D C)]
  obtain ⟨KB, hKB, hbad⟩ := hdetect F hF
  obtain ⟨KR, hKR, hrest⟩ := MeanRestriction.restrictionInMean
    l t h P X R Z s old ν μ useOld a b J V RTest hs ho hreg hRTest F hF
  obtain ⟨KS, hKS, hshort⟩ := MeanRestriction.shortWeightInMean
    l t h P X R Z s old ν μ useOld a b J V STest hs ho hreg hSTest F hF
  obtain ⟨ha, _, _, cL, cU, B, hcL, hcd, hB, hv⟩ := hreg
  obtain ⟨_, _, hband⟩ := hs.2
  have hdata := hband.mono fun i hi => hi.2.2.1
  let o := oldLaw useOld old μ
  have hoo : ∀ᶠ i in l, ∀ band law, o i = some (band, law) →
      IsProbabilityWeight band law ∧ Disjoint (s i) band ∧ ∀ p ∈ band, p.Prime := by
    cases useOld
    · simp [o, oldLaw]
    · filter_upwards [(ho rfl).1,
        Quant.previous_band_disjoint l t h P R s old ν μ hs.1 (ho rfl) hdata] with i hOld hd
      intro band law he
      simp [o, oldLaw] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hOld.2.2.1, hd, fun p hp => (hOld.2.2.2 p hp).1⟩
  have hwin := location_windows_bounds hs B cL cU hB hcL hcd J
    (hv.mono fun i hi => ⟨hi.2.2.1, hi.2.2.2.1⟩)
  let L₀ := (b - a) / a
  have hL₀ : 0 < L₀ := div_pos (sub_pos.mpr hab) ha
  refine ⟨L₀ + KM + 1 + KB + KR + KR + KS, by positivity, ?_⟩
  have hSuEvt : ∀ᶠ i in l, ∀ C ∈ S i, OneBoundedOnIntegers C := ControlledFamily.unit_eventually hS
  have hTuEvt : ∀ᶠ i in l, ∀ C ∈ T i, OneBoundedOnIntegers C := ControlledFamily.unit_eventually hT
  have hRuEvt : ∀ᶠ i in l, ∀ C ∈ RTest i, OneBoundedOnIntegers C := ControlledFamily.unit_eventually hRTest
  have hWuEvt : ∀ᶠ i in l, ∀ C ∈ STest i, OneBoundedOnIntegers C := ControlledFamily.unit_eventually hSTest
  filter_upwards [hSa, hTa, hSuEvt, hTuEvt, hRuEvt, hWuEvt, hdata, hoo, hv, hwin,
    hmom, hbad, hrest, hshort, hs.1.1.eventually_ge_atTop 2, hs.1.2.1]
    with i hSa hTa hSu hTu hRu hWu hdata hoo hv hwin hmom hbad hr hs' ht hpos
  obtain ⟨bad, hb, hbsub, hbnd, hdetect⟩ := hbad
  intro j hj hj'
  let E := locationRange (Z i) a b
  have hE : MeasurableSet E := measurableSet_Icc
  have hZ := hv.2.1
  have hmeasure := location_measure_le a b (Z i) ha hZ E hE (fun _ hx => hx) hab
  let L := cL * (h i * P i ^ j)
  let U₀ := cU * (h i * P i ^ j)
  have hL : 1 ≤ L := (hwin.2 j hj').1
  have hL' := zero_lt_one.trans_le hL
  have hU₀ : 0 ≤ U₀ := mul_nonneg (hcL.le.trans hcd)
    (mul_nonneg (zero_lt_one.trans hpos.1).le (pow_nonneg (zero_lt_one.trans hpos.2).le _))
  obtain ⟨hV, v, hv', hshape⟩ := hv.2.2.2.2 j hj hj'
  have hwindow : LocalWeightsSpec.WindowLength (Z i) a b L U₀ (V i j) :=
    ⟨hV, hshape.imp (fun h => ⟨v, hv'.le, h⟩) (fun h => ⟨v, hv'.le, h⟩)⟩
  obtain ⟨V', hV', heq⟩ := measurable_length_extension hwindow.2
  have hh z (hz : z ∈ E) : L ≤ V' z ∧ V' z ≤ U₀ := heq z hz ▸ hV z hz
  let W := previousGridWeight (o i)
  have hW₀ n : 0 ≤ previousWeight (o i) n := previous_nonneg (fun r m hm => (hoo r m hm).1) n
  have hW n : 0 ≤ W n := hW₀ n.natAbs
  have hpr p (hp : p ∈ s i) := (hdata.2 p hp).1
  have hp p hps := (hpr p hps).pos
  have hν := hdata.1.1
  have hWinv := Pairing.previous_grid_weight_dilation (P i) (s i) (ν i) (o i) hdata
    (fun r m hm => (hoo r m hm).2)
  let I := fun z => ShortInterval.mk z (V i j z)
  let I' := fun z => ShortInterval.mk z (V' z)
  let r := fun z => restrictionError (RTest i) (I z) (s i) (ν i) (o i)
  let sw := fun z => shortWeightError (STest i) (I z) (s i) (ν i) (o i)
  let sq := fun z => firstMass (I z) (s i) (ν i) W ^ 2
  let diag := fun z => diagonalMass (I z) (s i) (ν i) W
  obtain ⟨hri, hr0⟩ := restriction_integrable (RTest i) (s i) (ν i) (o i) hp hν hW₀ hRu
    a b (Z i) L U₀ ha hZ hL' hU₀ V' hV' E hE (fun _ hx => hx) hh
  have hrI : IntegrableOn r E locationMeasure := hri.congr_fun
    (fun z hz => by simp only [r, I, heq z hz]) hE
  have hrN z (hz : z ∈ E) : 0 ≤ r z := by simpa [r, I, heq z hz] using hr0 z hz
  obtain ⟨hsI, hsN⟩ := shortWeight_integrable (STest i) (s i) (ν i) (o i) hp hν hWu
    a b (Z i) L U₀ ha hab hZ hL' (V i j) E hE (fun _ hx => hx) hwindow
  have hsqI : IntegrableOn sq E locationMeasure :=
    (integral_firstMass_sq_le a b (Z i) L U₀ ha hZ hL hU₀ V' hV' E hE (fun _ hx => hx) hh
      (s i) (ν i) W).1.congr_fun (fun z hz => by simp only [sq, I, heq z hz]) hE
  obtain ⟨hdi, hd0⟩ := diagonalMass_integrable (s i) (ν i) W hp hW a b (Z i) L U₀ ha hZ
    hL' hU₀ V' hV' E hE (fun _ hx => hx) hh
  have hdI : IntegrableOn diag E locationMeasure :=
    hdi.congr_fun (fun z hz => by simp only [diag, I, heq z hz]) hE
  have hdN z (hz : z ∈ E) : 0 ≤ diag z := by simpa [diag, I, heq z hz] using hd0 z hz
  obtain ⟨hqmean, hdmean⟩ := hmom j hj hj' E hE (fun _ hx => hx)
  let ρ := Real.exp (-(t i ^ A))
  let Q := Real.exp (t i ^ D)
  let thresholdInv := Real.exp (t i ^ C)
  let ev : ℝ → ℝ := fun z => ρ + diag z + Q⁻¹ * sq z +
    Q * bad.indicator (fun _ => (1 : ℝ)) z + (Q * thresholdInv) * r z + r z + sw z
  have hQ : 0 < Q := Real.exp_pos _
  have hσ : 0 < thresholdInv := Real.exp_pos _
  have hρ : 0 < ρ := Real.exp_pos _
  have hif z : 0 ≤ bad.indicator (fun _ => (1 : ℝ)) z :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hev (z : ℝ) (hz : z ∈ E) : 0 ≤ ev z := by
    dsimp [ev]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hρ.le (hdN z hz))
      (mul_nonneg (inv_nonneg.mpr hQ.le) (sq_nonneg _))) (mul_nonneg hQ.le (hif z)))
      (mul_nonneg (mul_nonneg hQ.le hσ.le) (hrN z hz))) (hrN z hz)) (hsN z hz)
  have hiEv := estimate_envelope (m := locationMeasure) hE hb hbsub ht hA (rfl : D = _)
    (rfl : F = _) hL₀.le hmeasure hbnd hKB.le hKR.le hKS.le sq diag r sw
    hsqI hdI hrI hsI hqmean hdmean (hr j hj hj' E hE (fun _ hx => hx)) (hs' j hj hj' E hE (fun _ hx => hx))
  have heI : IntegrableOn ev E locationMeasure ∧ (∫ z in E, ev z ∂locationMeasure) ≤
      (L₀ + KM + 1 + KB + KR + KR + KS) * ρ := by
    simpa only [ev, Q, thresholdInv, ρ, ← Real.exp_neg] using hiEv
  let e := E.indicator ev
  refine ⟨e, fun z => Set.indicator_nonneg hev z, ?_, ?_, ?_⟩
  · exact heI.1.congr_fun (fun z hz => (Set.indicator_of_mem hz ev).symm) hE
  · rw [setIntegral_congr_fun hE (fun z hz => Set.indicator_of_mem hz ev)]
    exact heI.2
  intro z hz
  have hzE : z ∈ E := hz
  have hez : e z = ev z := Set.indicator_of_mem hzE ev
  have hsq z : 0 ≤ sq z := sq_nonneg _
  have hzr : 0 ≤ z := (mul_nonneg ha.le hZ.le).trans hz.1
  have hI : 0 < (I z).length := hL'.trans_le (hV z hz).1
  have hRle : r z ≤ e z := by
    rw [hez]
    dsimp only [ev]
    linarith only [hρ.le, hdN z hz, mul_nonneg (inv_nonneg.mpr hQ.le) (hsq z),
      mul_nonneg hQ.le (hif z), mul_nonneg (mul_nonneg hQ.le hσ.le) (hrN z hz), hsN z hz]
  have hSle : sw z ≤ e z := by
    rw [hez]
    dsimp only [ev]
    linarith only [hρ.le, hdN z hz, mul_nonneg (inv_nonneg.mpr hQ.le) (hsq z),
      mul_nonneg hQ.le (hif z), mul_nonneg (mul_nonneg hQ.le hσ.le) (hrN z hz), hrN z hz]
  have hRmem F' (hF' : F' ∈ S i) G' (hG' : G' ∈ U i ∪ G i) :
      (fun n => F' n * conjugate (G' n)) ∈ RTest i := ⟨F', hF', G', hG', rfl⟩
  have hcenter (F' : IntegerSequence) (hF' : F' ∈ S i) (y : GridArray) (hy : y ∈ GridAtoms (I z) (s i) (T i))
      (c : ℕ → ℂ) (hc : LabelCentered (s i) (ν i) c) :
      ‖twoGrid (I z) (s i) (ν i) W (labelMultiple c F') y‖ ≤ e z := by
    have hunitL : GridUnit (I z) (s i) (labelMultiple c F') := by
      intro p hps n hn
      rw [show labelMultiple c F' p n = c p * F' ((p : ℤ) * n) by rfl, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc.1 p hps)).trans (hSu F' hF' _)
    have hunitR : GridUnit (I z) (s i) y := by
      intro p hps n hn
      obtain ⟨B, hB, hs⟩ := hy p hps
      have he : y p n = B n := congrFun hs ⟨n, hn⟩
      rw [he]
      exact hTu B hB n
    have hmass := pairing_mass_conditional (I z) (s i) (ν i) W hI hpr hν hW hWinv
      (labelMultiple c F') y hunitL hunitR
    change _ ≤ firstMass (I z) (s i) (ν i) W + diag z at hmass
    have hquad : firstMass (I z) (s i) (ν i) W ≤ Q⁻¹ * sq z + Q :=
      linear_bound_by_square Q _ hQ
    by_cases hbadz : z ∈ bad
    · simp only [hez, ev, Set.indicator_of_mem hbadz, mul_one]
      linarith only [hmass, hquad, hρ.le, mul_nonneg (mul_nonneg hQ.le hσ.le) (hrN z hz),
        hrN z hz, hsN z hz]
    by_cases hsmall : r z < thresholdInv⁻¹
    · have hbsmall : ‖twoGrid (I z) (s i) (ν i) W (labelMultiple c F') y‖ < ρ := by
        by_contra! hbig
        have hx : IsGridArrayAt (I z) (s i) dS 0 (t i) CS 1 (labelMultiple c F') := by
          intro p hps
          let g := fun n => F' ((p : ℤ) * n)
          have hg := controlledDilation dS (t i) CS F' p (hSa F' hF')
          have hcg := Controlled.test_contract dS _ _ _ g (c p) (hc.1 p hps) hg
          exact ⟨_, Or.inl hcg, fun n hn => by simp [g, labelMultiple, liftSequence]⟩
        have hy' : IsGridArrayAt (I z) (s i) dT 0 (t i) CT 1 y := by
          intro p hps
          obtain ⟨B, hB, ht⟩ := hy p hps
          exact ⟨B, Or.inl (hTa B hB), fun n hn => by simpa [sampleOn] using congrFun ht ⟨n, hn⟩⟩
        obtain ⟨g, hg, hcor, _⟩ := hdetect j hj hj' z hz hbadz (labelMultiple c F') y hx hy' hbig
        have hup := centered_oneGrid_le_restriction (RTest i) (I z) (s i) (ν i) (o i) hp hν hI hzr
          hW₀ hRu (hRmem F' hF' g (Or.inr hg)) hc
        exact (not_lt_of_ge (hcor.trans hup)) (by
          simpa only [thresholdInv, ← Real.exp_neg] using hsmall)
      have hlow : ρ ≤ ev z := by
        dsimp only [ev]
        linarith only [hdN z hz, mul_nonneg (inv_nonneg.mpr hQ.le) (hsq z),
          mul_nonneg hQ.le (hif z), mul_nonneg (mul_nonneg hQ.le hσ.le) (hrN z hz), hrN z hz, hsN z hz]
      rw [hez]
      exact hbsmall.le.trans hlow
    · have hh : Q ≤ (Q * thresholdInv) * r z := by
        have hmul := mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) (mul_nonneg hQ.le hσ.le)
        simpa [mul_assoc, hσ.ne'] using hmul
      rw [hez]
      dsimp only [ev]
      linarith only [hmass, hquad, hh, hρ.le, mul_nonneg hQ.le (hif z), hrN z hz, hsN z hz]
  dsimp only
  intro C' hC'
  refine ⟨?_, ?_⟩
  · intro G' hG'
    refine ⟨?_, ?_⟩
    · apply norm_oneGrid_lift_extend hp (S i) (U i) (e z) _ hC' hG'
      intro F' hF' g hg
      exact (lifted_oneGrid_le_restriction (RTest i) (I z) (s i) (ν i) (o i) hp hdata.1 hI hzr
        hW₀ hRu (hRmem F' hF' g (Or.inl hg))).trans hRle
    · intro c hc
      apply norm_oneGrid_center_extend hp (S i) (U i) (e z) c _ hC' hG'
      intro F' hF' g hg
      exact (centered_oneGrid_le_restriction (RTest i) (I z) (s i) (ν i) (o i) hp hν hI hzr
        hW₀ hRu (hRmem F' hF' g (Or.inl hg)) hc).trans hRle
  · intro y hy
    refine ⟨?_, ?_⟩
    · apply norm_twoGrid_lift_extend hp (S i) (T i) (e z) _ hC' hy
      intro F' hF' b' hb'
      exact (shortWeight_control hpr hν hI hzr hWinv (S i) (T i) hWu hF' hb').trans hSle
    · intro c hc
      apply norm_twoGrid_center_extend hp (S i) (T i) (e z) c _ hC' hy
      exact fun F' hF' b' hb' => hcenter F' hF' b' hb' c hc

theorem centered_estimations_conditional.{w} (detect : crossDetectionStatement.{w}) :
    centeredEstimationsStatement.{w} := by
  intro ι l t h P X R Z s old ν μ useOld a b J V S T U hs ho hreg hS hT hU A hA
  by_cases hab : a < b
  · exact centered_estimations_strict detect l t h P X R Z s old ν μ useOld a b J V S T U
      hs ho hreg hab hS hT hU A hA
  have he : a = b := le_antisymm hreg.2.1 (le_of_not_gt hab)
  subst b
  let V' := fun i j (_ : ℝ) => V i j (a * Z i)
  have hv : IntervalRegime l h P X Z a (a + 1) J V' := by
    obtain ⟨ha, _, hj, c, d, B, hc, hcd, hB, hreg⟩ := hreg
    refine ⟨ha, by linarith, hj, c, d, B, hc, hcd, hB, ?_⟩
    filter_upwards [hreg, hs.1.2.1] with i hi hpos
    refine ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, ?_⟩
    intro j hj hj'
    have h := (hi.2.2.2.2 j hj hj').1 (a * Z i) (by simp [locationRange])
    exact ⟨fun _ _ => h, V' i j 0, (mul_pos hc
      (mul_pos (zero_lt_one.trans hpos.1) (pow_pos (zero_lt_one.trans hpos.2) _))).trans_le h.1,
      Or.inl (fun _ _ => rfl)⟩
  obtain ⟨K, hK, hresult⟩ := centered_estimations_strict detect l t h P X R Z s old ν μ
    useOld a (a+1) J V' S T U hs ho hv (by linarith) hS hT hU A hA
  refine ⟨K, hK, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hregEv⟩ := hv
  filter_upwards [hresult, hregEv] with i hi hregi
  intro j hj hj'
  obtain ⟨e, he0, heI, hemean, he⟩ := hi j hj hj'
  have hE : locationRange (Z i) a a = {a * Z i} := Set.Icc_self _
  refine ⟨e, he0, ?_, ?_, ?_⟩
  · rw [hE]
    simp [IntegrableOn, Measure.restrict_eq_zero.mpr (location_measure_singleton (a * Z i))]
  · rw [hE, Measure.restrict_eq_zero.mpr (location_measure_singleton (a * Z i)), integral_zero_measure]
    positivity
  · intro z hz
    rw [hE, Set.mem_singleton_iff] at hz
    subst z
    have hz' : a * Z i ∈ locationRange (Z i) a (a + 1) := by
      exact ⟨le_rfl, by nlinarith [hregi.2.1.le]⟩
    exact he (a * Z i) hz'

private theorem signedFamily_controlled {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {S : ι → Set IntegerSequence} (hS : ControlledFamily l t S) :
    ControlledFamily l t (fun i => CenterHullRoundingSpec.signedFamily (S i)) := by
  obtain ⟨d, D, hD, hS⟩ := hS
  refine ⟨d, D, hD, ?_⟩
  filter_upwards [hS] with i hi F hF
  rcases hF with hF | ⟨C, hC, rfl⟩
  · exact hi F hF
  · change ControlledSpec.IsTestAt.{0,0} d (t i) D (fun n => -C n)
    simpa only [ControlledSpec.IsTestAt, neg_one_mul] using Controlled.test_contract.{0,0} d
      (t i ^ D) (Real.exp (t i ^ D)) (Real.exp (t i ^ D)) C (-1)
      (by simp) (hi C hC)

private theorem isGridArrayAt_of_samples {I : ShortInterval} {s : Finset ℕ}
    {d : ℕ} {t C : ℝ} {S : Set IntegerSequence} {x : GridArray}
    (hS : ∀ f ∈ S, ControlledSpec.IsTestAt.{0,0} d t C f)
    (hx : ∀ p ∈ s, ∃ f ∈ S, sampleOn (I.divide p) (x p) = sampleOn (I.divide p) f) :
    CrossDetectionSpec.IsGridArrayAt I s d 0 t C 1 x := by
  intro p hp
  obtain ⟨f, hf, heq⟩ := hx p hp
  refine ⟨f, Or.inl (hS f hf), fun n hn => ?_⟩
  simpa only [Complex.ofReal_one, one_mul] using
    (show x p n = f n from congrFun heq ⟨n, hn⟩)

private theorem short_threshold_le_eighth {t A : ℝ} (ht : 8 ≤ t) (hA : 0 ≤ A) :
    Real.exp (-(t ^ (A + 1))) ≤ Real.exp (-(t ^ A)) / 8 := by
  have ht₁ : 1 ≤ t := by linarith
  have hp : 1 ≤ t ^ A := Real.one_le_rpow ht₁ hA
  have hgap : 7 ≤ t ^ (A + 1) - t ^ A := by
    rw [Real.rpow_add_one (by linarith : t ≠ 0)]
    nlinarith only [ht, hp, mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr ht₁)]
  have hfactor : 8 ≤ Real.exp (t ^ (A + 1) - t ^ A) :=
    (by linarith : 8 ≤ t ^ (A + 1) - t ^ A + 1).trans (Real.add_one_le_exp _)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).2
  calc
    Real.exp (-(t ^ (A + 1))) * 8 ≤
        Real.exp (-(t ^ (A + 1))) * Real.exp (t ^ (A + 1) - t ^ A) :=
      mul_le_mul_of_nonneg_left hfactor (Real.exp_pos _).le
    _ = Real.exp (-(t ^ A)) := by rw [← Real.exp_add]; congr 1; ring

private theorem oneGrid_detect_of_half_approx {I : ShortInterval} {s : Finset ℕ}
    {ν : ℕ → ℝ} {W : ℤ → ℝ} {x rounded : GridArray} {G : IntegerSequence} {σ : ℝ}
    (hlarge : σ ≤ ‖oneGrid I s ν W rounded G‖)
    (hclose : ‖oneGrid I s ν W rounded G -
      oneGrid I s ν W ((1 / 2 : ℝ) • x) G‖ ≤ σ / 2) :
    σ ≤ ‖oneGrid I s ν W x G‖ := by
  have htriangle := norm_add_le
    (oneGrid I s ν W rounded G - oneGrid I s ν W ((1 / 2 : ℝ) • x) G)
    (oneGrid I s ν W ((1 / 2 : ℝ) • x) G)
  rw [sub_add_cancel] at htriangle
  have hhalf : ‖oneGrid I s ν W ((1 / 2 : ℝ) • x) G‖ =
      (1 / 2 : ℝ) * ‖oneGrid I s ν W x G‖ := by
    rw [← oneGridLeftLinear_apply, map_smul, oneGridLeftLinear_apply, norm_smul,
      Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  linarith only [htriangle, hlarge, hclose, hhalf]

/-- Apply detection to an atom array that preserves the cross pairing and
approximates the half-difference against every test in the detecting class. -/
theorem hull_detection_conditional.{w}
    (detect : CrossDetectionSpec.crossDetectionStatement.{w})
    (rounding : CenterHullRoundingSpec.roundingStatement)
    (scales : CenterHullScalesSpec.roundingScalesStatement.{w}) :
    CenterSpec.hullDetectionStatement.{w} := by
  intro ι l t h P X R Z s old ν μ useOld a b J V S T hs ho hreg hS hT A hA
  obtain ⟨dS, CS, hCS, hS⟩ := signedFamily_controlled hS
  obtain ⟨dT, CT, hCT, hT⟩ := hT
  obtain ⟨d, C, hC, hdetect⟩ := detect l t h P X R Z s old ν μ useOld hs ho a b J V
    hreg dS dT 0 0 CS CT 1 (A + 1) hCS hCT one_pos (by positivity)
  refine ⟨d, C, hC, ?_⟩
  intro E hE
  obtain ⟨Kd, hKd, hdetect⟩ := hdetect E hE
  obtain ⟨Kr, H, hKr, _, hscales⟩ := scales l t h P X R Z s old ν μ useOld
    a b J V hs ho hreg A C d hA hC E hE
  obtain ⟨_, _, _, c, _, _, hc, _, _, hv⟩ := hreg
  have hbands := hs.2.choose_spec.2.mono fun _ hi => hi.2.2.1
  refine ⟨Kd + Kr, add_pos hKd hKr, ?_⟩
  filter_upwards [hS, hT, hdetect, hscales, hv, hbands, hs.1.2.1,
    hs.1.1.eventually_ge_atTop 8] with i hS hT hdetect hscales hv hband hpos ht
  obtain ⟨badD, hbD, hsubD, hmeasureD, hdetect⟩ := hdetect
  obtain ⟨hW, hWinv, badR, hbR, hsubR, hmeasureR, hscales⟩ := hscales
  refine ⟨badD ∪ badR, hbD.union hbR, Set.union_subset hsubD hsubR, ?_, ?_⟩
  · calc
      _ ≤ locationMeasure badD + locationMeasure badR := measure_union_le _ _
      _ ≤ _ := by
        rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add hmeasureD hmeasureR
  intro j hj hjJ z hz hzgood
  have hzD : z ∉ badD := fun hn => hzgood (Or.inl hn)
  have hzR : z ∉ badR := fun hn => hzgood (Or.inr hn)
  dsimp only
  intro x y hx hy hxy
  let I : ShortInterval := ⟨z, V i j z⟩
  let W := previousGridWeight (oldLaw useOld old μ i)
  let r := Real.exp (-(t i ^ A))
  let σ := Real.exp (-(t i ^ C))
  let u := Real.exp (-(t i ^ (C + 1)))
  let ζ := Real.exp (-(t i ^ H))
  have hI : 0 < I.length := (mul_pos hc (mul_pos
    (zero_lt_one.trans hpos.1) (pow_pos (zero_lt_one.trans hpos.2) j))).trans_le
      ((hv.2.2.2.2 j hj hjJ).1 z hz).1
  have hp (p) (hp : p ∈ s i) : p.Prime := (hband.2 p hp).1
  have hν (p) (hp : p ∈ s i) : 0 ≤ ν i p := hband.1.1 p hp
  have hSunit (f : IntegerSequence) (hf : f ∈ CenterHullRoundingSpec.signedFamily (S i)) :
      OneBoundedOnIntegers f := Controlled.test_oneBounded.{0,0} _ _ _ _ _ (hS f hf)
  have hyUnit : CenterHullRoundingSpec.GridUnit I (s i) y := by
    intro p hp n hn
    obtain ⟨f, hf, heq⟩ := hy p hp
    have hval : y p n = f n := congrFun heq ⟨n, hn⟩
    rw [hval]
    exact Controlled.test_oneBounded.{0,0} _ _ _ _ _ (hT f hf) n
  obtain ⟨q, g, D, B, hD, hB, hg, hnet, hprobes, hcross, htail⟩ :=
    hscales j hj hjJ z ⟨hz, hzR⟩
  have hweights (b : Bool) : CenterHullRoundingSpec.probeWeight W b = W ∨
      CenterHullRoundingSpec.probeWeight W b = (fun _ => 1) := by
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hrow p (hp : p ∈ s i) f
      (hf : f ∈ CenterHullRoundingSpec.signedFamily (S i)) (b : Bool) (k : Fin q) :
      ‖CenterHullRoundingSpec.oneGridRow I (ν i) (CenterHullRoundingSpec.probeWeight W b)
        p f (g k)‖ ≤ D := by
    simpa only [CenterHullRoundingSpec.oneGridRow, Complex.real_smul] using
      (hprobes _ (hweights b)).1 p hp k f (fun n _ => hSunit f hf n)
  obtain ⟨rounded, hrounded, hlarge, hclose⟩ := rounding I (s i) (ν i) W
    (S i) x y q g r u ζ D B hI hp hν hW hWinv (fun f hf => hSunit f (Or.inl hf))
    hx hyUnit (fun k n _ => (hg k).2 n) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_pos _).le hD hB hxy hrow (fun v hv => hcross v y hv hyUnit) htail
  obtain ⟨G, hG, hGW, hG1⟩ := hdetect j hj hjJ z hz hzD rounded y
    (isGridArrayAt_of_samples hS hrounded) (isGridArrayAt_of_samples hT hy)
    ((short_threshold_le_eighth ht hA.le).trans hlarge)
  have hunit := Controlled.test_oneBounded.{0,0} _ _ _ _ _ hG
  have htransfer (b : Bool)
      (hb : σ ≤ ‖oneGrid I (s i) (ν i) (CenterHullRoundingSpec.probeWeight W b) rounded G‖) :
      σ ≤ ‖oneGrid I (s i) (ν i) (CenterHullRoundingSpec.probeWeight W b) x G‖ :=
    oneGrid_detect_of_half_approx hb
      ((hclose b G (fun n _ => hunit n) (hnet G hG)).trans (hprobes _ (hweights b)).2)
  exact ⟨G, hG, htransfer true hGW, htransfer false hG1⟩

end
end LocalUniformity.Center

universe v8_closure_bab36a109b3ead93_u0
theorem _root_.«LocalUniformity».«Center».«centered_estimations» : _root_.«LocalUniformity».«CenterSpec».«centeredEstimationsStatement».{v8_closure_bab36a109b3ead93_u0} :=
  @_root_.«LocalUniformity».«Center».«centered_estimations_conditional».{v8_closure_bab36a109b3ead93_u0} (@_root_.«LocalUniformity».«CrossDetection».«cross_detection».{v8_closure_bab36a109b3ead93_u0})
theorem _root_.«LocalUniformity».«Center».«hull_detection» : _root_.«LocalUniformity».«CenterSpec».«hullDetectionStatement».{v8_closure_bab36a109b3ead93_u0} :=
  @_root_.«LocalUniformity».«Center».«hull_detection_conditional».{v8_closure_bab36a109b3ead93_u0} (@_root_.«LocalUniformity».«CrossDetection».«cross_detection».{v8_closure_bab36a109b3ead93_u0}) (@_root_.«LocalUniformity».«CenterHullRounding».«rounding») (@_root_.«LocalUniformity».«CenterHullScales».«rounding_scales».{v8_closure_bab36a109b3ead93_u0})
theorem _root_.«LocalUniformity».«Center».«mass_moments» : _root_.«LocalUniformity».«CenterSpec».«massMomentsStatement».{v8_closure_bab36a109b3ead93_u0} :=
  @_root_.«LocalUniformity».«Center».«mass_moments_conditional».{v8_closure_bab36a109b3ead93_u0}
theorem _root_.«LocalUniformity».«Center».«pairing_mass» : _root_.«LocalUniformity».«CenterSpec».«pairingMassStatement» :=
  @_root_.«LocalUniformity».«Center».«pairing_mass_conditional»
