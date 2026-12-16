import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PolynomialEntropy
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PartitionApprox

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ShiftLimits

open ProcessSpec EntropySpec PolynomialEntropySpec
open private letterEntropy_map letterEntropy_comp_le letterEntropy_pair_le
  measurePreserving_translate translate from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private exists_fin_error_budget measure_error_iUnion_lt firstLabel firstLabel_eq
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PartitionApprox

noncomputable section

private theorem circleExp_add' (a b : ℝ) :
    circleExp (a + b) = circleExp a * circleExp b := by
  simp only [ProcessSpec.circleExp, mul_add, Circle.exp_add]

private theorem circleExp_uniform : UniformContinuous circleExp := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  have hc : Continuous circleExp :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  refine ⟨r, hr, fun a b hab => ?_⟩
  have hh := h (x := a - b) (by simpa [Real.dist_eq] using hab)
  have hm (z w v : Circle) : dist (z * v) (w * v) = dist z w := by
    change dist ((z : ℂ) * (v : ℂ)) ((w : ℂ) * (v : ℂ)) = dist (z : ℂ) (w : ℂ)
    simp [dist_eq_norm, ← sub_mul]
  rwa [show circleExp 0 = 1 by simp [ProcessSpec.circleExp],
    ← hm _ _ (circleExp b), ← circleExp_add', one_mul, sub_add_cancel] at hh

/-- At integer sites, reducing each coefficient modulo one leaves the phase unchanged. -/
private theorem circleExp_fract_polynomial {d : ℕ} (c : Fin (d + 1) → ℝ) (i : ℤ) :
    circleExp (∑ j, c j * (i : ℝ) ^ (j : ℕ)) =
      circleExp (∑ j, Int.fract (c j) * (i : ℝ) ^ (j : ℕ)) := by
  apply Circle.exp_eq_exp.mpr
  let n : ℤ := ∑ j, ⌊c j⌋ * i ^ (j : ℕ)
  refine ⟨n, ?_⟩
  have hn : (n : ℝ) = ∑ j, (⌊c j⌋ : ℝ) * (i : ℝ) ^ (j : ℕ) := by dsimp [n]; push_cast; rfl
  change 2 * Real.pi * _ = 2 * Real.pi * _ + (n : ℝ) * (2 * Real.pi)
  rw [hn]
  have he : (∑ j, c j * (i : ℝ) ^ (j : ℕ)) =
      (∑ j, Int.fract (c j) * (i : ℝ) ^ (j : ℕ)) +
        ∑ j, (⌊c j⌋ : ℝ) * (i : ℝ) ^ (j : ℕ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold Int.fract
    ring
  rw [he]
  ring

private theorem floor_grid (N : ℕ) (hN : 0 < N) {a : ℝ} (ha : a ∈ Ico 0 1) :
    ∃ k : Fin N, 0 ≤ a - (k.val : ℝ) / N ∧ a - (k.val : ℝ) / N < 1 / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hnon : 0 ≤ ⌊a * N⌋ := Int.floor_nonneg.mpr (mul_nonneg ha.1 hn.le)
  have hlt : ⌊a * N⌋ < (N : ℤ) := Int.floor_lt.mpr (by
    push_cast
    nlinarith [mul_lt_mul_of_pos_right ha.2 hn])
  let k : Fin N := ⟨⌊a * N⌋.toNat, by omega⟩
  have hk : (k.val : ℝ) = (⌊a * N⌋ : ℝ) := by
    change ((⌊a * N⌋.toNat : ℕ) : ℝ) = _
    exact_mod_cast Int.toNat_of_nonneg hnon
  refine ⟨k, sub_nonneg.mpr ((div_le_iff₀ hn).mpr ?_), ?_⟩
  · rw [hk]
    exact Int.floor_le _
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn, hk]
    rw [add_comm]
    exact Int.lt_floor_add_one (a * (N : ℝ))

private abbrev Grid (d k m : ℕ) := Fin (d + 1) → Fin (k * (m + 1) ^ d)

private def gridWord (d k m : ℕ) (u : Grid d k m) (i : Fin m) : Circle :=
  circleExp (∑ j, ((u j).val : ℝ) / ((k * (m + 1) ^ d : ℕ) : ℝ) *
    (i.val : ℝ) ^ (j : ℕ))

private theorem grid_covers (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ (m : ℕ) (x : Path Circle),
      (∃ c : Fin (d + 1) → ℝ, ∀ h : ℤ,
        x h = circleExp (∑ j, c j * (h : ℝ) ^ (j : ℕ))) →
      ∃ u : Grid d k m, ∀ i : Fin m, dist (word m x i) (gridWord d k m u i) < ε := by
  obtain ⟨ρ, hρ, hexp⟩ := Metric.uniformContinuous_iff.mp circleExp_uniform ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ((d + 1 : ℝ) / ρ)
  have hkR : (0 : ℝ) < k := lt_trans (by positivity) hk
  refine ⟨k, Nat.cast_pos.mp hkR, ?_⟩
  rintro m x ⟨c, hc⟩
  let N := k * (m + 1) ^ d
  have hN : 0 < N := Nat.mul_pos (Nat.cast_pos.mp hkR) (pow_pos (Nat.succ_pos m) d)
  choose u hu₀ hu₁ using fun j : Fin (d + 1) =>
    floor_grid N hN ⟨Int.fract_nonneg (c j), Int.fract_lt_one (c j)⟩
  refine ⟨u, fun i => ?_⟩
  change dist (x (i.val : ℤ)) (gridWord d k m u i) < ε
  rw [hc, circleExp_fract_polynomial, gridWord]
  apply hexp
  simp only [Int.cast_natCast, Real.dist_eq, ← Finset.sum_sub_distrib, ← sub_mul]
  rw [abs_of_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg (hu₀ j) (by positivity)))]
  calc
    (∑ j, (Int.fract (c j) - ((u j).val : ℝ) / (N : ℝ)) * (i.val : ℝ) ^ (j : ℕ)) ≤
        ∑ _j : Fin (d + 1), 1 / (k : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have hj : (i.val : ℝ) ^ (j : ℕ) ≤ ((m : ℝ) + 1) ^ d :=
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show i.val ≤ m + 1 by omega)) _).trans
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
            (Nat.le_of_lt_succ j.isLt))
      refine (mul_le_mul (hu₁ j).le hj (by positivity) (by positivity)).trans_eq ?_
      dsimp [N]
      push_cast
      have hp : ((m : ℝ) + 1) ^ d ≠ 0 := by positivity
      field_simp
    _ = (d + 1 : ℝ) / k := by simp [div_eq_mul_inv]
    _ < ρ := (div_lt_iff₀ hkR).mpr (by simpa [mul_comm] using (div_lt_iff₀ hρ).mp hk)

/-- Select a covering word by a measurable finite test. -/
private theorem select_cover {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Finite I] [Nonempty I] (U : I → Set Ω)
    (hU : ∀ j, MeasurableSet (U j)) :
    ∃ S : Ω → I, Measurable S ∧ ∀ x, (∃ j, x ∈ U j) → x ∈ U (S x) := by
  classical
  let bits (x : Ω) (j : I) : Bool := if x ∈ U j then true else false
  let decode (b : I → Bool) : I :=
    if h : ∃ j, b j = true then h.choose else Classical.choice inferInstance
  refine ⟨decode ∘ bits, (measurable_of_finite decode).comp
    (measurable_pi_iff.mpr fun j => Measurable.ite (hU j) measurable_const measurable_const), ?_⟩
  rintro x ⟨j, hj⟩
  have h : ∃ j, bits x j = true := ⟨j, by simp [bits, hj]⟩
  have hspec := h.choose_spec
  change x ∈ U (decode (bits x))
  dsimp only [decode]
  rw [dite_eq_left h]
  simpa [bits] using hspec

/-- Disjoint compact subsets of the cells are separated by a positive distance. -/
private theorem compact_decoding (ν : ProbabilityMeasure Circle) {b : ℕ} [NeZero b]
    {q : Circle → Fin b} (hq : Measurable q) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (G : Set Circle) (R : Circle → Fin b) (r : ℝ),
      MeasurableSet G ∧ (ν : Measure Circle) Gᶜ < η ∧ 0 < r ∧
      ∀ z ∈ G, ∀ y, dist z y < r → R y = q z := by
  classical
  obtain ⟨e, he, hbudget⟩ := exists_fin_error_budget (b := b) hη
  let A (i : Fin b) : Set Circle := q ⁻¹' {i}
  choose C hCA hCc hsmall using fun i : Fin b =>
    (hq (measurableSet_singleton i)).exists_isCompact_sdiff_lt
      (measure_ne_top (ν : Measure Circle) (A i)) he.ne'
  have hsep (i j : Fin b) : ∃ d : ℝ, 0 < d ∧
      (i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, d < dist x y) := by
    by_cases hij : i = j
    · exact ⟨1, zero_lt_one, fun h => (h hij).elim⟩
    · have hd : Disjoint (C i) (C j) :=
        (Disjoint.preimage q (disjoint_singleton.mpr hij)).mono (hCA i) (hCA j)
      obtain ⟨d, hd, h⟩ := Metric.exists_pos_forall_lt_edist (hCc i) (hCc j).isClosed hd
      refine ⟨d, hd, fun _ x hx y hy => ?_⟩
      have h' := h x hx y hy
      rw [edist_dist, ENNReal.ofReal, ENNReal.coe_lt_coe] at h'
      change (d : ℝ) < (Real.toNNReal (dist x y) : ℝ) at h'
      rwa [Real.coe_toNNReal _ dist_nonneg] at h'
  choose d hd hdist using hsep
  let allPairs : Finset (Fin b × Fin b) := Finset.univ
  have hn : allPairs.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let D := allPairs.inf' hn fun a => d a.1 a.2
  have hD : 0 < D := (Finset.lt_inf'_iff _).mpr fun a _ => hd a.1 a.2
  have hmin (i j : Fin b) : D ≤ d i j := Finset.inf'_le _ (Finset.mem_univ (i, j))
  let G := ⋃ i, C i
  let r := D / 2
  refine ⟨G, fun y => firstLabel (fun i => ∃ z ∈ C i, dist z y < r), r,
    MeasurableSet.iUnion (fun i => (hCc i).isClosed.measurableSet), ?_, by positivity, ?_⟩
  · apply (measure_mono (t := ⋃ i, A i \ C i) ?_).trans_lt
      (measure_error_iUnion_lt _ hsmall hbudget)
    intro z hz
    exact mem_iUnion.mpr ⟨q z, by
      refine ⟨by simp [A], fun hc => ?_⟩
      exact hz (mem_iUnion.mpr ⟨q z, hc⟩)⟩
  · intro z hz y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hqi : q z = i := hCA i hi
    rw [hqi]
    apply firstLabel_eq ⟨z, hi, hy⟩
    rintro j ⟨w, hw, hwy⟩
    by_contra hji
    have hzw := (hmin i j).trans_lt (hdist i j (Ne.symm hji) z hi w hw)
    have ht := dist_triangle_right z w y
    dsimp [r] at hy hwy
    linarith

local instance {A : Type*} : MeasurableSpace (Option A) := ⊤

local instance {A : Type*} : DiscreteMeasurableSpace (Option A) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private def correction {Ω A : Type*} (G : Set Ω) (q : Ω → A) (x : Ω) : Option A := by
  classical
  exact if x ∈ G then none else some (q x)

private theorem measurable_correction {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] {G : Set Ω} (hG : MeasurableSet G)
    {q : Ω → A} (hq : Measurable q) : Measurable (correction G q) := by
  classical
  exact Measurable.ite hG measurable_const ((measurable_of_finite (some : A → Option A)).comp hq)

/-- The probability vector of the correction approaches the point mass at `none`
as the measure of the exceptional set tends to zero. -/
private theorem correction_entropy_small {Ω : Type*} [MeasurableSpace Ω]
    (ν : ProbabilityMeasure Ω) {b : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ {G : Set Ω}, MeasurableSet G →
      (ν : Measure Ω) Gᶜ < η → ∀ {q : Ω → Fin b}, Measurable q →
      letterEntropyBits (ν : Measure Ω) (correction G q) < ε := by
  classical
  let t := ε * Real.log 2 / (b + 1 : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨δ₀, hδ₀, h₀⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) t ht
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 1)) t ht
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, ?_⟩
  intro G hG hbad q hq
  let f := correction G q
  let p := OrdinaryV89.ApEntropyDefsSpec.letterLaw (ν : Measure Ω) f
  have hp := OrdinaryV89.letterLaw_isProbabilityVector (ν : Measure Ω)
    (measurable_correction hG hq)
  have hm : ((ν : Measure Ω) Gᶜ).toReal < δ :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hbad
      |>.trans_le (by rw [ENNReal.toReal_ofReal hδ.le])
  have hn : f ⁻¹' {none} = G := by
    ext x
    by_cases hx : x ∈ G <;> simp [f, correction, hx]
  have hclose : ∀ i, Real.negMulLog (p i) < t := by
    intro i
    cases i with
    | none =>
      have hpn : p none = 1 - ((ν : Measure Ω) Gᶜ).toReal := by
        simp only [p, OrdinaryV89.ApEntropyDefsSpec.letterLaw, hn]
        rw [show G = Gᶜᶜ by simp, prob_compl_eq_one_sub hG.compl,
          ENNReal.toReal_sub_of_le (prob_le_one : (ν : Measure Ω) Gᶜ ≤ 1) (by simp),
          ENNReal.toReal_one, compl_compl]
      have hh : dist (p none) 1 < δ₁ := by
        rw [hpn, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
        exact hm.trans_le (min_le_right _ _)
      exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using h₁ hh)
    | some a =>
      have hsub : f ⁻¹' {some a} ⊆ Gᶜ := by
        intro x hx
        by_contra hg
        have hx' : f x = some a := hx
        simp [f, correction, show x ∈ G by simpa using hg] at hx'
      have hh : dist (p (some a)) 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hp.1 _)]
        exact ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans_lt hm).trans_le
          (min_le_left _ _)
      exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using h₀ hh)
  change OrdinaryV89.ApEntropyDefsSpec.entropyReal p / Real.log 2 < ε
  have hsum : OrdinaryV89.ApEntropyDefsSpec.entropyReal p = ∑ i, Real.negMulLog (p i) := by
    unfold OrdinaryV89.ApEntropyDefsSpec.entropyReal OrdinaryV89.ApEntropyDefsSpec.entropy
    rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun i _ =>
      ENNReal.toReal_ofReal (Real.negMulLog_nonneg (hp.1 i) (hp.le_one i))
  rw [hsum, div_lt_iff₀ (Real.log_pos (by norm_num))]
  calc
    (∑ i, Real.negMulLog (p i)) < ∑ _i : Option (Fin b), t :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hclose i)
    _ = ε * Real.log 2 := by
      simp [t, Fintype.card_option, Nat.cast_add]
      field_simp


private theorem letterEntropy_ae_eq {Ω A : Type*} [MeasurableSpace Ω] [Finite A]
    (μ : Measure Ω) {X Y : Ω → A} (h : X =ᵐ[μ] Y) :
    EntropySpec.letterEntropyBits μ X = EntropySpec.letterEntropyBits μ Y := by
  have hl : OrdinaryV89.ApEntropyDefsSpec.letterLaw μ X =
      OrdinaryV89.ApEntropyDefsSpec.letterLaw μ Y := by
    funext a
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [h] with x hx
    simp [hx]
  exact congrArg (fun p => OrdinaryV89.ApEntropyDefsSpec.entropyReal p / Real.log 2) hl

private theorem grid_cost_tendsto (d k : ℕ) (hk : 0 < k) :
    Tendsto (fun m : ℕ =>
      (Real.log (Fintype.card (Grid d k m) : ℝ) / Real.log 2) / (m : ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 0) := by
    convert (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hnat using 1
    ext m
    simp
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlim := (((tendsto_const_div_atTop_nhds_zero_nat (Real.log (k : ℝ))).add
    (hlog.const_mul (d : ℝ))).const_mul ((d : ℝ) + 1)).div_const (Real.log 2)
  simp only [mul_zero, add_zero, zero_div] at hlim
  apply hlim.congr
  intro m
  have hm : 0 < (m : ℝ) + 1 := by positivity
  simp only [Grid, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Real.log_pow, Real.log_mul hkR.ne' (pow_ne_zero _ hm.ne')]
  ring

/-- The grid index and the site corrections determine the true word almost surely. -/
private theorem correction_word_bound (μ : ProcessLaw Circle) (hμ : Stationary μ)
    {b : ℕ} [NeZero b] {q : Circle → Fin b} (hq : Measurable q)
    {d k m : ℕ} (hk : 0 < k) {G : Set Circle} (hG : MeasurableSet G)
    {R : Circle → Fin b} {r : ℝ}
    (hR : ∀ z ∈ G, ∀ y, dist z y < r → R y = q z)
    (hcover : ∀ᵐ x ∂(μ : Measure (Path Circle)), ∃ u : Grid d k m,
      ∀ i : Fin m, dist (ProcessSpec.word m x i) (gridWord d k m u i) < r) :
    letterEntropyBits ((μ.map (symbolCoding q)) : Measure (Path (Fin b))) (ProcessSpec.word m) ≤
      Real.log (Fintype.card (Grid d k m) : ℝ) / Real.log 2 +
        (m : ℝ) * letterEntropyBits (marginal 0 μ : Measure Circle) (correction G q) := by
  classical
  let : NeZero (k * (m + 1) ^ d) := ⟨(Nat.mul_pos hk (pow_pos (Nat.succ_pos m) d)).ne'⟩
  let U (u : Grid d k m) : Set (Path Circle) :=
    ⋂ i : Fin m, {x | dist (x (i.val : ℤ)) (gridWord d k m u i) < r}
  obtain ⟨S, hS, hselect⟩ := select_cover U fun u =>
    MeasurableSet.iInter fun i =>
      measurableSet_lt ((measurable_pi_apply (i.val : ℤ)).dist measurable_const) measurable_const
  let B (x : Path Circle) (i : Fin m) := correction G q (x (i.val : ℤ))
  have hB i : Measurable (fun x => B x i) :=
    (measurable_correction hG hq).comp (measurable_pi_apply (i.val : ℤ))
  have hBm : Measurable B := measurable_pi_iff.mpr hB
  let decode (z : Grid d k m × (Fin m → Option (Fin b))) (i : Fin m) :=
    (z.2 i).getD (R (gridWord d k m z.1 i))
  have hcorrect : (ProcessSpec.word m ∘ symbolCoding q) =ᵐ[(μ : Measure (Path Circle))]
      decode ∘ (fun x => (S x, B x)) := by
    filter_upwards [hcover] with x hx
    have hXu : x ∈ U (S x) := hselect x (by simpa [U, ProcessSpec.word] using hx)
    funext i
    have hi := mem_iInter.mp hXu i
    by_cases h : x (i.val : ℤ) ∈ G
    · simpa [Function.comp_def, ProcessSpec.word, EntropySpec.symbolCoding, decode, B, correction, h]
        using (hR _ h _ hi).symm
    · simp [ProcessSpec.word, EntropySpec.symbolCoding, decode, B, correction, h]
  have hmap : MeasurePreserving (symbolCoding q) (μ : Measure (Path Circle))
      ((μ.map (symbolCoding q)) : Measure (Path (Fin b))) :=
    ⟨measurable_symbolCoding hq, rfl⟩
  have hsite (i : Fin m) : letterEntropyBits (μ : Measure (Path Circle)) (fun x => B x i) =
      letterEntropyBits (marginal 0 μ : Measure Circle) (correction G q) := by
    have heval : MeasurePreserving (fun x : Path Circle => x 0) (μ : Measure (Path Circle))
        (marginal 0 μ : Measure Circle) :=
      ⟨measurable_pi_apply 0, rfl⟩
    have hshift := heval.comp (measurePreserving_translate μ hμ (i.val : ℤ))
    simpa [B, Function.comp_def, translate, zero_add] using letterEntropy_map hshift (measurable_correction hG hq)
  have hblock : letterEntropyBits (μ : Measure (Path Circle)) B ≤
      (m : ℝ) * letterEntropyBits (marginal 0 μ : Measure Circle) (correction G q) := by
    have hh := conditionalEntropyBlockSubadditive (μ : Measure (Path Circle))
      (G := ⊥) bot_le hB
    simpa only [conditionalEntropyBot _ hBm, conditionalEntropyBot _ (hB _),
      hsite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hh
  have hlabel := (letterEntropyRangeBound (μ : Measure (Path Circle)) hS).2
  have hncard : (Set.range S).ncard ≤ Fintype.card (Grid d k m) :=
    (Set.ncard_le_ncard (subset_univ _) (Set.toFinite _)).trans_eq (by simp)
  have hrange : 0 < (Set.range S).ncard := (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨S (fun _ => 1), mem_range_self _⟩
  have hlog := div_le_div_of_nonneg_right
    (Real.log_le_log (show (0 : ℝ) < (Set.range S).ncard by exact_mod_cast hrange)
      (show ((Set.range S).ncard : ℝ) ≤ Fintype.card (Grid d k m) by exact_mod_cast hncard))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hmWord : Measurable (ProcessSpec.word m : Path (Fin b) → Fin m → Fin b) := measurable_word m
  rw [← letterEntropy_map hmap hmWord]
  change EntropySpec.letterEntropyBits (μ : Measure (Path Circle)) (ProcessSpec.word m ∘ symbolCoding q) ≤ _
  rw [letterEntropy_ae_eq _ hcorrect]
  exact (letterEntropy_comp_le _ (hS.prodMk hBm) decode).trans <|
    (letterEntropy_pair_le (μ : Measure (Path Circle)) hS hBm).trans <|
      add_le_add (hlabel.trans hlog) hblock

/-- Polynomial phase laws have zero entropy, by a finite mesh of the coefficients. -/
theorem polynomialPhaseEntropyZero_conditional : polynomialPhaseEntropyZeroStatement := by
  classical
  intro d μ hμ hphase
  apply le_antisymm _ bot_le
  unfold EntropySpec.processEntropy
  refine iSup_le fun b => iSup_le fun q => ?_
  let : NeZero (b : ℕ) := ⟨b.pos.ne'⟩
  suffices h : entropyRate (μ.map (symbolCoding q.val)) ≤ 0 by
    simpa [ENNReal.ofReal_eq_zero] using h
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨η, hη, hηsmall⟩ := correction_entropy_small (marginal 0 μ) (b := (b : ℕ)) hε
  obtain ⟨G, R, r, hG, hGsmall, hr, hR⟩ := compact_decoding (marginal 0 μ) q.property hη
  obtain ⟨k, hk, hcover⟩ := grid_covers d hr
  let e := letterEntropyBits (marginal 0 μ : Measure Circle) (correction G q.val)
  have he : e < ε := hηsmall hG hGsmall q.property
  have hlim := entropyRateTendsto (μ.map (symbolCoding q.val)) (stationary_symbolCoding hμ q.property)
  have hlim' := (grid_cost_tendsto d k hk).add_const e
  rw [zero_add] at hlim'
  have hle : entropyRate (μ.map (symbolCoding q.val)) ≤ e := by
    apply le_of_tendsto_of_tendsto hlim hlim'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hbound := correction_word_bound μ hμ q.property hk hG hR
      (hphase.mono fun x hx => hcover m x hx)
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    exact (div_le_div_of_nonneg_right hbound hmR.le).trans_eq (by
      rw [add_div, mul_comm (m : ℝ) _, mul_div_assoc, div_self hmR.ne', mul_one])
  simpa using hle.trans he.le


end

end ShiftLimits

theorem _root_.«ShiftLimits».«polynomialPhaseEntropyZero» : _root_.«ShiftLimits».«PolynomialEntropySpec».«polynomialPhaseEntropyZeroStatement» :=
  @_root_.«ShiftLimits».«polynomialPhaseEntropyZero_conditional»
