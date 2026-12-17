import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DilatedReadings
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DivisorVariance
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.OddBits
import Mathlib.MeasureTheory.Measure.Portmanteau
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WindowConvergence
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal BigOperators

namespace ArithmeticShiftLaws

open DilatedReadingsSpec
open ShiftLimits.ProcessSpec (Path ProcessLaw uniformPrefix shiftedRow finiteProjection)
open OddBitsSpec (HasFairWords)
open CoreSpec (signedExtension)

noncomputable section

open private fair_coin_singleton from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.OddBits

private def avg (g : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (N + 1), g i) / (N + 1 : ℕ)

private theorem prefix_sum (g : ℕ → ℝ) (m : ℕ) :
    (∑ n ∈ Finset.Icc 1 m, g n) = ∑ i ∈ Finset.range m, g (i + 1) := by
  symm
  apply Finset.sum_bij (fun i _ => i + 1)
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr (by omega)
  · intro i _ j _ h
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

private theorem sample_integral {E : Type*} [MeasurableSpace E]
    (read : ℕ → E) (g : E → ℝ) (hg : Measurable g) (N : ℕ) :
    (∫ x, g x ∂(sampledLaw read N : Measure E)) = avg (fun i => g (read (i + 1))) N := by
  rw [sampledLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_countable read).aemeasurable hg.aestronglyMeasurable]
  rw [← ComplexShiftLimits.DivisorVariance.average_eq_integral (cutoff N)]
  exact congrArg (fun t : ℝ => t / (N + 1 : ℕ)) (prefix_sum _ _)

private theorem map_sample {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (read : ℕ → E) {g : E → F} (hg : Measurable g) (N : ℕ) :
    (sampledLaw read N).map g = sampledLaw (g ∘ read) N :=
  Subtype.ext (Measure.map_map hg (measurable_of_countable read))

private theorem prob_map_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : ProbabilityMeasure A) {u : A → B} {v : B → C}
    (hu : Measurable u) (hv : Measurable v) :
    (μ.map u).map v = μ.map (v ∘ u) := Subtype.ext (Measure.map_map hv hu)

private theorem shift_avg_error (g : ℕ → ℝ) (K : ℕ) (C : ℝ) (hg : ∀ i, ‖g i‖ ≤ C) (N : ℕ) :
    ‖avg (fun i => g (i + K)) N - avg g N‖ ≤ (2 * K * C) / (N + 1 : ℕ) := by
  have hs : (∑ i ∈ Finset.range (N + 1), g (i + K)) - ∑ i ∈ Finset.range (N + 1), g i =
      (∑ i ∈ Finset.range K, g (i + (N + 1))) - ∑ i ∈ Finset.range K, g i := by
    have h₁ := Finset.sum_range_add g K (N + 1)
    have h₂ := Finset.sum_range_add g (N + 1) K
    rw [Nat.add_comm K] at h₁
    simp only [Nat.add_comm] at h₁ h₂ ⊢
    linarith
  rw [avg, avg, ← sub_div, hs, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ))]
  have hb (j : ℕ) : ‖∑ i ∈ Finset.range K, g (i + j)‖ ≤ (K : ℝ) * C :=
    (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.range K) => hg (i + j)))
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hb₀ : ‖∑ i ∈ Finset.range K, g i‖ ≤ (K : ℝ) * C := by simpa using hb 0
  linarith [norm_sub_le (∑ i ∈ Finset.range K, g (i + (N + 1))) (∑ i ∈ Finset.range K, g i), hb (N+1)]

private theorem const_over_cutoff (C : ℝ) :
    Tendsto (fun N : ℕ => C / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h :
    Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0))

private theorem avg_unshift {g : ℕ → ℝ} {y : ℝ} (K : ℕ) (C : ℝ) (hg : ∀ i, ‖g i‖ ≤ C)
    (h : Tendsto (avg (fun i => g (i + K))) atTop (𝓝 y)) :
    Tendsto (avg g) atTop (𝓝 y) := by
  have hdist : Tendsto (fun N => dist (avg (fun i => g (i + K)) N) (avg g N)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun N => by
      rw [dist_eq_norm]
      exact shift_avg_error g K C hg N) (const_over_cutoff _)
  exact h.congr_dist hdist

private theorem avg_congr_tail {g h : ℕ → ℝ} {y : ℝ} (K : ℕ)
    (he : ∀ i ≥ K, g i = h i) (ht : Tendsto (avg g) atTop (𝓝 y)) :
    Tendsto (avg h) atTop (𝓝 y) := by
  apply ht.congr_dist
  have hEq : ∀ᶠ N : ℕ in atTop, dist (avg g N) (avg h N) =
      ‖∑ i ∈ Finset.range K, (g i - h i)‖ / ((N + 1 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop K] with N hN
    rw [dist_eq_norm, avg, avg, ← sub_div, ← Finset.sum_sub_distrib, norm_div,
      Real.norm_of_nonneg (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ))]
    have hkn : K + (N + 1 - K) = N + 1 := by omega
    have hs := Finset.sum_range_add (fun i => g i - h i) K (N + 1 - K)
    have hz : ∑ i ∈ Finset.range (N + 1 - K), (g (K + i) - h (K + i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [he _ (by omega), sub_self]
    rw [hkn, hz, add_zero] at hs
    rw [hs]
  exact (const_over_cutoff _).congr' (hEq.mono fun _ hn => hn.symm)

private theorem iid_word_mass {ι : Type*} [Fintype ι] (j : ι → ℤ)
    (hj : Function.Injective j) (w : ι → Bool) :
    (iidBits : Measure (Path Bool)) {x | ∀ i, x (j i) = w i} =
      (1 / 2 : ℝ≥0∞) ^ Fintype.card ι := by
  classical
  let H := Finset.univ.image j
  let t : ℤ → Set Bool := fun a => {b | ∀ i, j i = a → b = w i}
  have hs : {x : Path Bool | ∀ i, x (j i) = w i} = (H : Set ℤ).pi t := by
    ext x
    constructor
    · intro hx a _ i hi
      simpa [← hi] using hx i
    · intro hx i
      exact hx (j i) (by simp [H]) i rfl
  change (Measure.infinitePi (fun _ : ℤ => (fairCoin : Measure Bool))) _ = _
  rw [hs, Measure.infinitePi_pi _ (fun _ _ => Set.toFinite _ |>.measurableSet)]
  have ht : ∀ a ∈ H, (fairCoin : Measure Bool) (t a) = 1 / 2 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    have hh : t (j i) = {w i} := by
      ext b
      simp only [t, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h => h i rfl, fun h k hk => by rwa [hj hk]⟩
    rw [hh]
    exact fair_coin_singleton _
  rw [Finset.prod_congr rfl ht, Finset.prod_const, Finset.card_image_of_injective _ hj,
    Finset.card_univ]

private theorem finite_weak_of_atoms {E : Type*} [Fintype E] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [DiscreteTopology E]
    {u : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (h : ∀ w, Tendsto (fun N => (u N : Measure E).real {w}) atTop (𝓝 ((μ : Measure E).real {w}))) :
    Tendsto u atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simp only [integral_fintype (g.integrable _), smul_eq_mul]
  exact tendsto_finsetSum _ (fun w _ => (h w).mul_const (g w))

private theorem mass_sample {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (read : ℕ → E) (w : E) (N : ℕ) :
    (sampledLaw read N : Measure E).real {w} =
      avg (fun i => if read (i + 1) = w then 1 else 0) N := by
  classical
  rw [← integral_indicator_one (MeasurableSet.singleton w)]
  have hh : Measurable (({w} : Set E).indicator (1 : E → ℝ)) :=
    measurable_const.indicator (MeasurableSet.singleton w)
  rw [sample_integral read _ hh N]
  simp [Set.indicator]

private theorem marked_block_mass (p : ProbabilityMeasure (Fin 2)) {ι : Type*} [Fintype ι]
    (j : ι → ℤ) (hj : Function.Injective j) (r : Fin 2) (w : ι → Bool) :
    ((markedBits p).map (fun x => (x.1, fun i => x.2 (j i))) : Measure (Fin 2 × (ι → Bool)))
      { (r, w) } = (p : Measure (Fin 2)) {r} * (1 / 2 : ℝ≥0∞) ^ Fintype.card ι := by
  have hm : Measurable (fun x : MarkedBits => (x.1, fun i => x.2 (j i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_snd)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm (.singleton _)]
  have he : (fun x : MarkedBits => (x.1, fun i => x.2 (j i))) ⁻¹' {(r,w)} =
      {r} ×ˢ {x : Path Bool | ∀ i, x (j i) = w i} := by
    ext x
    simp [Prod.ext_iff, funext_iff]
  rw [he]
  change ((p : Measure (Fin 2)).prod (iidBits : Measure (Path Bool))) _ = _
  rw [Measure.prod_prod, iid_word_mass j hj]


private theorem fairParity_mass (r : Fin 2) : (fairParity : Measure (Fin 2)) {r} = 1 / 2 := by
  fin_cases r <;> norm_num [fairParity, bernoulliMeasure_apply, unitInterval.toNNReal,
    unitInterval.symm]
  all_goals
    rw [← ENNReal.coe_inv_two]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (show (⟨1 / 2, by norm_num⟩ : ℝ≥0) =
      (2 : ℝ≥0)⁻¹ from by ext; norm_num)

private theorem block_limit {a : ℕ} (ha : 0 < a) (d : Bool) (f : ℕ → Bool)
    (p : ProbabilityMeasure (Fin 2))
    (h : ∀ k (r : Fin 2) (w : Fin k → Bool),
      Tendsto (avg (fun i => if parity (a * (i + 1)) = r then
          OddBitsSpec.wordIndicator f (a * (i + 1)) w else 0))
        atTop (𝓝 ((p : Measure (Fin 2)).real {r} * (1 / 2 : ℝ) ^ k))) :
    Tendsto (markedSample a d f) atTop (𝓝 (markedBits p)) := by
  classical
  let read (n : ℕ) : MarkedBits :=
    (parity (a * n), shiftedRow (signedExtension d f) (a * n))
  have hB (k : ℕ) : Tendsto
      (fun N => (markedSample a d f N).map
        (fun x => (x.1, fun i : Fin k => x.2 (i.val : ℤ)))) atTop
      (𝓝 ((markedBits p).map (fun x => (x.1, fun i : Fin k => x.2 (i.val : ℤ))))) := by
    let j (i : Fin k) : ℤ := i.val
    have hj : Function.Injective j := by
      intro i l he
      apply Fin.ext
      change (i.val : ℤ) = (l.val : ℤ) at he
      exact_mod_cast he
    let project (x : MarkedBits) := (x.1, fun i : Fin k => x.2 (j i))
    change Tendsto (fun N => (sampledLaw read N).map project) atTop (𝓝 ((markedBits p).map project))
    have hproject : Continuous project :=
      continuous_fst.prodMk (continuous_pi fun i => (continuous_apply _).comp continuous_snd)
    apply finite_weak_of_atoms
    rintro ⟨r,w⟩
    simp only [map_sample read hproject.measurable, measureReal_def]
    have hmass : ((markedBits p).map project : Measure _) {(r,w)} = _ :=
      marked_block_mass p j hj r w
    rw [hmass, ENNReal.toReal_mul, ENNReal.toReal_pow, Fintype.card_fin]
    have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rw [hhalf]
    apply (h k r w).congr
    intro N
    rw [← measureReal_def, mass_sample]
    congr 1
    funext i
    have he : (fun t => (read (i + 1)).2 (j t)) =
        fun t => f (a * (i + 1) + t.val) := by
      funext t
      have hpos : 0 < a * (i + 1) := Nat.mul_pos ha (by omega)
      change signedExtension d f (((a * (i + 1) : ℕ) : ℤ) + (t.val : ℤ)) = _
      rw [← Nat.cast_add]
      have hp : 0 < a * (i + 1) + t.val := by omega
      have hz : 0 < ((a * (i + 1) + t.val : ℕ) : ℤ) := by exact_mod_cast hp
      rw [signedExtension, ite_eq_left hz, Int.toNat_natCast]
    by_cases hr : parity (a * (i + 1)) = r <;>
      simp [project, Prod.ext_iff, hr, read, he, OddBitsSpec.wordIndicator,
        funext_iff] at *
  apply (ComplexShiftLimits.WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  -- An even advance puts the whole test window into a word starting at the centre
  -- and preserves the centre mark. The resulting change in prefix averages vanishes.
  let K := 1 + ∑ j ∈ H, j.natAbs
  let T := 2 * K
  let L := a * T
  have hL (j : H) : j.val.natAbs ≤ L := by
    have hh : j.val.natAbs ≤ ∑ j ∈ H, j.natAbs :=
      Finset.single_le_sum (fun i _ => Nat.zero_le i.natAbs) j.property
    have hkl : K ≤ L := by
      change K ≤ a * (2 * K)
      calc
        K ≤ 2 * K := by omega
        _ ≤ a * (2 * K) := Nat.le_mul_of_pos_left _ ha
    exact hh.trans ((show ∑ j ∈ H, j.natAbs ≤ K by dsimp [K]; omega).trans hkl)
  let j (t : H) : Fin (2 * L + 1) := ⟨(t.val + (L : ℤ)).toNat, by have := hL t; omega⟩
  have hj (t : H) : ((j t).val : ℤ) = t.val + (L : ℤ) := by
    have := hL t
    exact Int.toNat_of_nonneg (by omega)
  have hjinj : Function.Injective j := by
    intro s t hst
    apply Subtype.ext
    have hh := congrArg (fun v : Fin (2 * L + 1) => (v.val : ℤ)) hst
    rw [hj, hj] at hh
    omega
  let project (x : MarkedBits) := (x.1, finiteProjection H x.2)
  let moved (x : MarkedBits) := (x.1, fun t : H => x.2 ((j t).val : ℤ))
  have hp : Continuous project :=
    continuous_fst.prodMk ((Finset.continuous_restrict H).comp continuous_snd)
  have hm : Continuous moved :=
    continuous_fst.prodMk (continuous_pi fun t => (continuous_apply _).comp continuous_snd)
  let select (x : Fin 2 × (Fin (2 * L + 1) → Bool)) := (x.1, fun t : H => x.2 (j t))
  have hc : Continuous select :=
    continuous_fst.prodMk (continuous_pi fun t => (continuous_apply _).comp continuous_snd)
  have ht : Tendsto (fun N => (markedSample a d f N).map moved) atTop
      (𝓝 ((markedBits p).map moved)) := by
    have hb : Continuous (fun x : MarkedBits => (x.1, fun i : Fin (2 * L + 1) => x.2 (i.val : ℤ))) :=
      continuous_fst.prodMk (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)
    have heq : select ∘ (fun x : MarkedBits => (x.1, fun i : Fin (2 * L + 1) => x.2 (i.val : ℤ))) =
        moved := rfl
    simpa only [prob_map_map _ hb.measurable hc.measurable, heq] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hB _) hc
  have hlaw : (markedBits p).map moved = (markedBits p).map project := by
    apply Subtype.ext
    apply Measure.ext_of_singleton
    rintro ⟨r,w⟩
    exact (marked_block_mass p _ (fun s t h => hjinj (Fin.ext (by exact_mod_cast h))) r w).trans
      (marked_block_mass p (fun t : H => t.val) Subtype.val_injective r w).symm
  rw [hlaw] at ht
  change Tendsto (fun N => (sampledLaw read N).map project) atTop (𝓝 ((markedBits p).map project))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have ht' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht g
  have hmove (i : ℕ) : moved (read (i + 1)) = project (read ((i + T) + 1)) := by
    have hnat : a * (i + T + 1) = a * (i + 1) + L := by dsimp [L]; ring
    apply Prod.ext
    · change parity (a * (i + 1)) = parity (a * (i + T + 1))
      rw [hnat]
      apply Fin.ext
      change a * (i + 1) % 2 = (a * (i + 1) + L) % 2
      have hL' : L = 2 * (a * K) := by dsimp [L, T]; ring
      rw [hL']
      omega
    · funext t
      change signedExtension d f ((a * (i + 1) : ℕ) + (j t).val) =
        signedExtension d f ((a * (i + T + 1) : ℕ) + t.val)
      rw [hnat, hj, Nat.cast_add]
      congr 1
      omega
  change Tendsto (fun N => ∫ x, g x ∂((sampledLaw read N).map moved : Measure _)) _ _ at ht'
  simp only [map_sample _ hm.measurable, sample_integral _
    _ g.continuous.measurable, Function.comp_apply, hmove] at ht'
  simp only [map_sample _ hp.measurable, sample_integral _ _ g.continuous.measurable, Function.comp_apply]
  exact avg_unshift T ‖g‖ (fun _ => g.norm_coe_le_norm _) ht'


private theorem full_marked_limit (d : Bool) (f : ℕ → Bool)
    (hf : ∀ r, HasFairWords f (OddBitsSpec.parityStart r)) :
    Tendsto (markedSample 1 d f) atTop (𝓝 (markedBits fairParity)) := by
  apply block_limit (by decide)
  intro k r w
  have h := (jointParityFairWords f r (hf r) k w).comp (tendsto_add_atTop_nat 1)
  rw [measureReal_def, fairParity_mass]
  have hh : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [hh]
  apply h.congr
  intro N
  change (∑ n ∈ (Finset.Icc 1 (N+1)).filter (fun n => n % 2 = r.val),
    OddBitsSpec.wordIndicator f n w) / ((N+1 : ℕ) : ℝ) = _
  rw [Finset.sum_filter, prefix_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [parity, Fin.ext_iff]

private theorem even_marked_limit (d : Bool) (f : ℕ → Bool)
    (hf : HasFairWords f (OddBitsSpec.parityStart 0)) :
    Tendsto (markedSample 2 d f) atTop (𝓝 (markedBits (diracProba 0))) := by
  apply block_limit (by decide)
  intro k r w
  have hpar (i : ℕ) : parity (2 * (i + 1)) = 0 := by
    apply Fin.ext
    simp [parity]
  rw [show (fun i => if parity (2 * (i + 1)) = r then
    OddBitsSpec.wordIndicator f (2 * (i + 1)) w else 0) =
      fun i => if (0 : Fin 2) = r then OddBitsSpec.wordIndicator f (2 * (i + 1)) w else 0 by
        simp only [hpar]]
  by_cases hr : (0 : Fin 2) = r
  · subst r
    simp only [ite_true]
    change Tendsto (fun N => avg _ N) _ _
    simpa [avg, OddBitsSpec.wordFrequency, OddBitsSpec.parityStart, mul_add,
      diracProba, measureReal_def, Function.comp_def] using (hf k w).comp (tendsto_add_atTop_nat 1)
  · have hh : avg (fun _ => 0) = fun _ => 0 := by funext N; simp [avg]
    simp [hr, hh, diracProba, measureReal_def]

private theorem sample_congr_tail {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E]
    (x y : ℕ → A) (project : A → E) (hp : Measurable project) (μ : ProbabilityMeasure E)
    (K : ℕ) (he : ∀ n ≥ K, project (x n) = project (y n))
    (ht : Tendsto (fun N => (sampledLaw x N).map project) atTop (𝓝 μ)) :
    Tendsto (fun N => (sampledLaw y N).map project) atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht g
  simp only [map_sample _ hp, sample_integral _ _ g.continuous.measurable, Function.comp_apply] at h ⊢
  exact avg_congr_tail K (fun i hi => congrArg g (he _ (by omega))) h

private def shiftTwo (x : MarkedBits) : MarkedBits := (x.1, fun j => x.2 (j + 2))

private theorem continuous_shiftTwo : Continuous shiftTwo :=
  continuous_fst.prodMk (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)

private theorem shiftTwo_marked (p : ProbabilityMeasure (Fin 2)) :
    (markedBits p).map shiftTwo = markedBits p := by
  apply Subtype.ext
  have hm : Measurable (fun x : Path Bool => fun j => x (j + 2)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  change ((markedBits p).map shiftTwo : Measure MarkedBits) = (markedBits p : Measure MarkedBits)
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map (Prod.map id (fun x : Path Bool => fun j => x (j + 2)))
    ((p : Measure (Fin 2)).prod (iidBits : Measure (Path Bool))) = _
  rw [← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id]
  have he : Measure.map (fun x : Path Bool => fun j => x (j + 2)) (iidBits : Measure (Path Bool)) =
      iidBits := by
    let e : ℤ ≃ ℤ := Equiv.addRight (2 : ℤ)
    have heq : (fun (x : Path Bool) j => x (j + 2)) =
        (MeasurableEquiv.piCongrLeft (fun _ : ℤ => Bool) e.symm : Path Bool → Path Bool) := by
      funext x j
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, e]
    rw [heq]
    exact Measure.infinitePi_map_piCongrLeft (X := fun _ : ℤ => Bool)
      (fun _ : ℤ => (fairCoin : Measure Bool)) e.symm
  rw [he]
  rfl

private theorem translated_marked_limit {a : ℕ} (ha : 0 < a) (d : Bool) (b c : ℕ → Bool)
    (hc : ∀ n, 0 < n → c n = b (n + 2)) (p : ProbabilityMeasure (Fin 2))
    (h : Tendsto (markedSample a d b) atTop (𝓝 (markedBits p))) :
    Tendsto (markedSample a d c) atTop (𝓝 (markedBits p)) := by
  have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_shiftTwo
  rw [shiftTwo_marked] at h'
  let src (f : ℕ → Bool) (n : ℕ) : MarkedBits :=
    (parity (a * n), shiftedRow (signedExtension d f) (a * n))
  change Tendsto (fun N => (sampledLaw (src b) N).map shiftTwo) atTop _ at h'
  simp only [map_sample _ continuous_shiftTwo.measurable] at h'
  apply (ComplexShiftLimits.WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  let project (x : MarkedBits) := (x.1, finiteProjection H x.2)
  have hp : Continuous project :=
    continuous_fst.prodMk ((Finset.continuous_restrict H).comp continuous_snd)
  change Tendsto (fun N => (sampledLaw (src c) N).map project) atTop (𝓝 ((markedBits p).map project))
  let K := 1 + ∑ j ∈ H, j.natAbs
  apply sample_congr_tail (shiftTwo ∘ src b) (src c) project hp.measurable _ K _ <|
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h' hp
  intro n hn
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  have hj : j.val.natAbs ≤ ∑ j ∈ H, j.natAbs :=
    Finset.single_le_sum (fun i _ => Nat.zero_le i.natAbs) j.property
  have han : n ≤ a * n := Nat.le_mul_of_pos_left _ ha
  have hpos : 0 < ((a * n : ℕ) : ℤ) + j.val := by dsimp [K] at hn; omega
  have hpos' : 0 < ((a * n : ℕ) : ℤ) + j.val + 2 := by omega
  change signedExtension d b (((a * n : ℕ) : ℤ) + (j.val + 2)) =
    signedExtension d c (((a * n : ℕ) : ℤ) + j.val)
  rw [← add_assoc]
  simp only [signedExtension, hpos, hpos', ite_true, hc _ (by omega : 0 < (((a * n : ℕ) : ℤ) + j.val).toNat)]
  congr 1
  omega

private theorem continuous_liftedBits (s : ℤ) : Continuous (liftedBits s) := by
  apply continuous_pi
  intro j
  refine ((continuous_apply j).comp continuous_snd).prodMk ?_
  let gate (r : Fin 2) (b : Bool) := if (j + (r.val : ℤ)) % 2 = 0 then b else false
  have hg : Continuous (fun x : Fin 2 × Bool => gate x.1 x.2) := continuous_of_discreteTopology
  exact hg.comp (continuous_fst.prodMk ((continuous_apply (j+s)).comp continuous_snd))

private theorem lifted_limit {a : ℕ} (ha : 0 < a) (d e : Bool) (f : ℕ → Bool)
    (s : ℤ) (C : ℕ) (p : ProbabilityMeasure (Fin 2))
    (h : Tendsto (markedSample a d f) atTop (𝓝 (markedBits p)))
    (hd : ∀ m : ℤ, (C : ℤ) < m → m % 2 = 0 →
      halfReading f m.toNat = signedExtension d f (m + s)) :
    Tendsto (liftedSample a d e f) atTop (𝓝 ((markedBits p).map (liftedBits s))) := by
  let src (n : ℕ) : MarkedBits :=
    (parity (a * n), shiftedRow (signedExtension d f) (a * n))
  let read (n : ℕ) := shiftedRow
    (signedExtension (d,e) (fun m => (f m, halfReading f m))) (a * n)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous_liftedBits s)
  change Tendsto (fun N => (sampledLaw src N).map (liftedBits s)) atTop _ at ht
  simp only [map_sample _ (continuous_liftedBits s).measurable] at ht
  apply (ComplexShiftLimits.WindowConvergence.weakConverges_path_iff _ _).mpr
  intro H
  let project := finiteProjection (E := Bool × Bool) H
  have hp : Continuous project := Finset.continuous_restrict H
  change Tendsto (fun N => (sampledLaw read N).map project) atTop _
  let K := C + 1 + ∑ j ∈ H, j.natAbs
  apply sample_congr_tail (liftedBits s ∘ src) read project hp.measurable _ K _ <|
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hp
  intro n hn
  funext j
  have hj : j.val.natAbs ≤ ∑ j ∈ H, j.natAbs :=
    Finset.single_le_sum (fun i _ => Nat.zero_le i.natAbs) j.property
  have han : n ≤ a * n := Nat.le_mul_of_pos_left _ ha
  let m : ℤ := ((a * n : ℕ) : ℤ) + j.val
  have hC : (C : ℤ) < m := by dsimp [K] at hn; dsimp [m]; omega
  have hm : 0 < m := by omega
  have hpar : (j.val + ((parity (a * n)).val : ℤ)) % 2 = m % 2 := by
    simp only [parity]
    dsimp [m]
    omega
  have hcoord : ((a * n : ℕ) : ℤ) + (j.val + s) = m + s := by dsimp [m]; ring
  change (signedExtension d f m,
      if (j.val + ((parity (a * n)).val : ℤ)) % 2 = 0 then
        signedExtension d f (((a * n : ℕ) : ℤ) + (j.val + s)) else false) =
    signedExtension (d,e) (fun t => (f t, halfReading f t)) m
  rw [hpar, hcoord]
  simp only [signedExtension, hm, ite_true]
  congr 1
  by_cases hz : m % 2 = 0
  · rw [ite_eq_left hz]
    exact (hd _ hC hz).symm
  · have hn' : ¬ 2 ∣ m.toNat := by omega
    simp [hz, halfReading, hn']

private theorem half_b (d : Bool) (b : ℕ → Bool)
    (hb : ∀ n : ℕ, 4 < n → 2 ∣ n → b (n / 2) = b (n - 2))
    (m : ℤ) (hm : (4 : ℤ) < m) (he : m % 2 = 0) :
    halfReading b m.toNat = signedExtension d b (m + (-2)) := by
  have hv : 2 ∣ m.toNat := by omega
  rw [halfReading, ite_eq_left hv, hb _ (by omega) hv, signedExtension, ite_eq_left (by omega)]
  congr 1
  omega

private theorem half_c (d : Bool) (b c : ℕ → Bool)
    (hc : ∀ n : ℕ, 0 < n → c n = b (n + 2))
    (hb : ∀ n : ℕ, 4 < n → 2 ∣ n → b (n / 2) = b (n - 2))
    (m : ℤ) (hm : (4 : ℤ) < m) (he : m % 2 = 0) :
    halfReading c m.toNat = signedExtension d c (m + 0) := by
  have hv : 2 ∣ m.toNat := by omega
  have hx := hb (m.toNat + 4) (by omega) (by omega)
  rw [halfReading, ite_eq_left hv, add_zero, signedExtension, ite_eq_left (by omega),
    hc _ (by omega), hc _ (by omega)]
  convert hx using 2 <;> omega

private theorem ordinary_of_marked (a : ℕ → Bool) (d : Bool)
    (h : Tendsto (markedSample 1 d a) atTop (𝓝 (markedBits fairParity))) :
    Tendsto (fun N => ShiftLawSpec.ordinaryEmpiricalLaw d a (cutoff N)) atTop (𝓝 iidBits) := by
  have he : (markedBits fairParity).map Prod.snd = iidBits := by
    apply Subtype.ext
    change ((markedBits fairParity).map Prod.snd : Measure (Path Bool)) = _
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map Prod.snd ((fairParity : Measure (Fin 2)).prod (iidBits : Measure (Path Bool))) = _
    simp
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_snd
  rw [he] at ht
  simp only [markedSample, map_sample _ measurable_snd] at ht
  simpa [Function.comp_def, sampledLaw, ShiftLawSpec.ordinaryEmpiricalLaw,
    ShiftLimits.ProcessSpec.empiricalLaw] using ht

private theorem bothTrue_limit {u : ℕ → ProcessLaw (Bool × Bool)} {μ : ProcessLaw (Bool × Bool)}
    (h : Tendsto u atTop (𝓝 μ)) :
    Tendsto (fun N => bothTrue (u N)) atTop (𝓝 (bothTrue μ)) := by
  have hE : IsClopen {x : Path (Bool × Bool) | x 0 = (true, true)} :=
    (isClopen_discrete ({(true, true)} : Set (Bool × Bool))).preimage (continuous_apply 0)
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (by simp [hE])

private theorem bothTrue_mass (s : ℤ) :
    bothTrue ((markedBits fairParity).map (liftedBits s)) =
      (1 / 2 : ℝ≥0∞) * (iidBits : Measure (Path Bool)) {x | x 0 = true ∧ x s = true} := by
  let E : Set (Path (Bool × Bool)) := {x | x 0 = (true,true)}
  have hE : MeasurableSet E := (measurable_pi_apply 0) (.singleton _)
  change ((markedBits fairParity).map (liftedBits s) : Measure (Path (Bool × Bool))) E = _
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (continuous_liftedBits s).measurable hE]
  have hset : liftedBits s ⁻¹' E = {0} ×ˢ {x : Path Bool | x 0 = true ∧ x s = true} := by
    ext x
    rcases x with ⟨r, x⟩
    fin_cases r <;> simp [E, liftedBits]
  rw [hset]
  change ((fairParity : Measure (Fin 2)).prod (iidBits : Measure (Path Bool))) _ = _
  rw [Measure.prod_prod, fairParity_mass]

private theorem iid_two_mass (s t : ℤ) (hst : s ≠ t) (x y : Bool) :
    (iidBits : Measure (Path Bool)) {B | B s = x ∧ B t = y} = (1 / 2 : ℝ≥0∞) ^ 2 := by
  let j (i : Bool) := if i then s else t
  let w (i : Bool) := if i then x else y
  have hj : Function.Injective j := by
    intro i k h
    cases i <;> cases k <;> simp_all [j]
  have he : {B : Path Bool | B s = x ∧ B t = y} = {B | ∀ i, B (j i) = w i} := by
    ext B
    exact ⟨fun h i => by cases i <;> simp [j, w, h.1, h.2],
      fun h => ⟨h true, h false⟩⟩
  rw [he, iid_word_mass j hj w]
  rfl

private theorem iid_eval (s : ℤ) :
    Measure.map (fun B : Path Bool => B s) (iidBits : Measure (Path Bool)) = fairCoin :=
  (measurePreserving_eval_infinitePi (fun _ : ℤ => (fairCoin : Measure Bool)) s).map_eq

private theorem bothTrue_b : bothTrue ((markedBits fairParity).map (liftedBits (-2))) = 1 / 8 := by
  rw [bothTrue_mass, iid_two_mass _ _ (by decide)]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow]

private theorem bothTrue_c : bothTrue ((markedBits fairParity).map (liftedBits 0)) = 1 / 4 := by
  rw [bothTrue_mass]
  simp only [and_self]
  have hm := iid_eval 0
  have hm' := congrArg (fun μ : Measure Bool => μ {true}) hm
  rw [Measure.map_apply (measurable_pi_apply (0 : ℤ)) (MeasurableSet.singleton true)] at hm'
  rw [show {x : Path Bool | x 0 = true} = (fun x : Path Bool => x 0) ⁻¹' {true} from rfl,
    hm']
  have hc : (fairCoin : Measure Bool) {true} = 1 / 2 := fair_coin_singleton true
  rw [hc]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul]

private def evenPair (s : ℤ) (B : Path Bool) := (B s, B 0)

private theorem continuous_evenPair (s : ℤ) : Continuous (evenPair s) :=
  (continuous_apply s).prodMk (continuous_apply 0)

private theorem evenPair_independent : iidBits.map (evenPair (-2)) = independentPair := by
  apply Subtype.ext
  change (iidBits.map (evenPair (-2)) : Measure (Bool × Bool)) = _
  rw [ProbabilityMeasure.toMeasure_map]
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  rw [Measure.map_apply (continuous_evenPair _).measurable (MeasurableSet.singleton _)]
  have he : evenPair (-2) ⁻¹' {(x,y)} = {B | B (-2) = x ∧ B 0 = y} := by
    ext B
    simp [evenPair, Prod.ext_iff]
  rw [he, iid_two_mass _ _ (by decide)]
  change _ = ((fairCoin : Measure Bool).prod (fairCoin : Measure Bool)) {(x,y)}
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  change _ = bernoulliMeasure true false _ {x} * bernoulliMeasure true false _ {y}
  rw [fair_coin_singleton x, fair_coin_singleton y, pow_two]

private theorem evenPair_diagonal : iidBits.map (evenPair 0) = diagonalPair := by
  apply Subtype.ext
  change (iidBits.map (evenPair 0) : Measure (Bool × Bool)) = (diagonalPair : Measure (Bool × Bool))
  rw [diagonalPair, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ← iid_eval 0]
  rw [Measure.map_map (g := fun b : Bool => (b,b)) (f := fun x : Path Bool => x 0)
    (measurable_id.prodMk measurable_id) (measurable_pi_apply (0 : ℤ))]
  rfl

private theorem doubled_limit (d e : Bool) (f : ℕ → Bool) (s : ℤ)
    (h : Tendsto (liftedSample 2 d e f) atTop
      (𝓝 ((markedBits (diracProba 0)).map (liftedBits s)))) :
    Tendsto (doubledSample f) atTop (𝓝 (iidBits.map (evenPair s))) := by
  let observe (x : Path (Bool × Bool)) := ((x 0).2, (x 0).1)
  have ho : Continuous observe := (continuous_apply 0).snd.prodMk (continuous_apply 0).fst
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h ho
  rw [prob_map_map _ (continuous_liftedBits s).measurable ho.measurable] at ht
  have he : (markedBits (diracProba 0)).map (observe ∘ liftedBits s) =
      iidBits.map (evenPair s) := by
    apply Subtype.ext
    change ((markedBits (diracProba 0)).map (observe ∘ liftedBits s) : Measure (Bool × Bool)) =
      (iidBits.map (evenPair s) : Measure (Bool × Bool))
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    change Measure.map (observe ∘ liftedBits s) ((Measure.dirac (0 : Fin 2)).prod
      (iidBits : Measure (Path Bool))) = _
    rw [Measure.dirac_prod]
    rw [Measure.map_map (f := Prod.mk (0 : Fin 2))
      (ho.measurable.comp (continuous_liftedBits s).measurable)
      (measurable_const.prodMk measurable_id)]
    congr 1
    funext B
    simp [observe, liftedBits, evenPair]
  rw [he] at ht
  simp only [liftedSample, map_sample _ ho.measurable] at ht
  apply ht.congr
  intro N
  unfold doubledSample
  apply Subtype.ext
  change Measure.map _ (uniformPrefix (cutoff N) : Measure ℕ) = Measure.map _ _
  apply Measure.map_congr
  change _ =ᵐ[uniformOn (Icc 1 (N + 1))] _
  rw [uniformOn, ProbabilityTheory.cond]
  apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [ae_restrict_mem (μ := (Measure.count : Measure ℕ))
    (measurableSet_Icc : MeasurableSet (Icc 1 (N+1)))] with n hn
  have hn' : 0 < 2 * n := by have := hn.1; omega
  have hz : 0 < ((2 * n : ℕ) : ℤ) := by exact_mod_cast hn'
  have hdvd : 2 ∣ 2 * n := dvd_mul_right _ _
  have hdiv : 2 * n / 2 = n := by omega
  simp only [Function.comp_apply, observe, shiftedRow, add_zero, signedExtension, hz, ite_true,
    Int.toNat_natCast, halfReading, hdvd, hdiv]

theorem dilatedReadings : dilatedReadingsStatement := by
  intro first second
  obtain ⟨ξ, b, hb, _, _, _, hwords, hd⟩ := existsOddFairBits first second
  let c (n : ℕ) := b (n + 2)
  have hc (n : ℕ) (_ : 0 < n) : c n = b (n + 2) := rfl
  have hbMark d := full_marked_limit d b hwords
  have hcMark d := translated_marked_limit (by decide : 0 < (1 : ℕ)) d b c hc _ (hbMark d)
  have hbLift (a : ℕ) (ha : 0 < a) (d e : Bool) (p : ProbabilityMeasure (Fin 2))
      (h : Tendsto (markedSample a d b) atTop (𝓝 (markedBits p))) :=
    lifted_limit ha d e b (-2) 4 p h (half_b d b hd)
  have hcLift (a : ℕ) (ha : 0 < a) (d e : Bool) (p : ProbabilityMeasure (Fin 2))
      (h : Tendsto (markedSample a d c) atTop (𝓝 (markedBits p))) :=
    lifted_limit ha d e c 0 4 p h (half_c d b c hc hd)
  have hbEven := even_marked_limit false b (hwords 0)
  have hcEven := translated_marked_limit (by decide : 0 < (2 : ℕ)) false b c hc _ hbEven
  have hdb := doubled_limit false false b (-2) (hbLift 2 (by decide) false false _ hbEven)
  have hdc := doubled_limit false false c 0 (hcLift 2 (by decide) false false _ hcEven)
  rw [evenPair_independent] at hdb
  rw [evenPair_diagonal] at hdc
  refine ⟨ξ, b, c, hb, hc, ?_, ?_, ?_, bothTrue_b, bothTrue_c, ?_, hdb, hdc⟩
  · exact fun d => ⟨hbMark d, hcMark d, ordinary_of_marked b d (hbMark d),
      ordinary_of_marked c d (hcMark d)⟩
  · exact fun d e => ⟨hbLift 1 (by decide) d e _ (hbMark d),
      hcLift 1 (by decide) d e _ (hcMark d)⟩
  · intro d e
    exact ⟨by simpa only [bothTrue_b] using bothTrue_limit (hbLift 1 (by decide) d e _ (hbMark d)),
      by simpa only [bothTrue_c] using bothTrue_limit (hcLift 1 (by decide) d e _ (hcMark d))⟩
  · intro h
    have he := congrArg bothTrue h
    rw [bothTrue_b, bothTrue_c] at he
    have hr := congrArg ENNReal.toReal he
    norm_num at hr

end
end ArithmeticShiftLaws
