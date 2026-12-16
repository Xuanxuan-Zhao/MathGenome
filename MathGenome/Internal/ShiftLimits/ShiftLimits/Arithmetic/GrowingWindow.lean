import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.EqualityChain
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.GrowingWindow
import Mathlib.Topology.Order.LiminfLimsup

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits

open ArcSpec GrowingWindowSpec

noncomputable section

open private wordEntropy_bounds from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate

private def offsetWord (a : Path Circle) (K : ℕ+) (p m : ℕ) :
    ProbabilityMeasure (Fin m → Circle) :=
  (uniformPrefix K).map (fun n (i : Fin m) => a ((n : ℤ) + p + (i : ℕ)))

private theorem offsetWord_zero (a : Path Circle) (K : ℕ+) (m : ℕ) :
    offsetWord a K 0 m = empiricalWordLaw a K m := by
  rw [empiricalWordLaw_eq_map]
  simp [offsetWord]

private theorem offsetWord_split (α : ℝ) (hα : IsArcLength α) (a : Path Circle)
    (K : ℕ+) (p m n : ℕ) :
    arcWordEntropy α (offsetWord a K p (m + n)) ≤
      arcWordEntropy α (offsetWord a K p m) + arcWordEntropy α (offsetWord a K (p + m) n) := by
  have h := arcWordEntropy_subadditive α hα m n (offsetWord a K p (m + n))
  have hm : (offsetWord a K p (m + n)).map (fun x (i : Fin m) => x (Fin.castAdd n i)) =
      offsetWord a K p m := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [offsetWord, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (Measurable.of_eval fun _ => measurable_pi_apply _)
      (measurable_of_countable _)]
    rfl
  have hn : (offsetWord a K p (m + n)).map (fun x (i : Fin n) => x (Fin.natAdd m i)) =
      offsetWord a K (p + m) n := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [offsetWord, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (Measurable.of_eval fun _ => measurable_pi_apply _)
      (measurable_of_countable _)]
    congr 1
    funext x i
    simp only [Function.comp_apply, Fin.val_natAdd, Int.natCast_add]
    ac_rfl
  rwa [hm, hn] at h

private theorem offsetWord_test_bound (a : Path Circle) (K : ℕ+) (p ℓ : ℕ)
    (g : (Fin ℓ → Circle) → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ w, ‖g w‖ ≤ C) :
    ‖(∫ w, g w ∂(offsetWord a K p ℓ : Measure _)) -
      (∫ w, g w ∂(offsetWord a K 0 ℓ : Measure _))‖ ≤ 2 * C * ((p : ℝ) / (K : ℝ)) := by
  have h := uniformPrefix_translation_bound K (p : ℤ)
    (fun x => g (fun i => a (x + (i : ℕ)))) C (fun _ => hC _)
  simp only [offsetWord, ProbabilityMeasure.toMeasure_map]
  rw [integral_map (measurable_of_countable _).aemeasurable hg.aestronglyMeasurable,
    integral_map (measurable_of_countable _).aemeasurable hg.aestronglyMeasurable]
  simp only [Nat.cast_zero, add_zero, Int.natAbs_natCast] at *
  convert h using 1
  ring

theorem empiricalBlockOffsetBound : empiricalBlockOffsetBoundStatement := by
  intro a K p ℓ S hS
  change |(offsetWord a K p ℓ : Measure _).real S -
    (empiricalWordLaw a K ℓ : Measure _).real S| ≤ (p : ℝ) / (K : ℝ)
  let g (w : Fin ℓ → Circle) : ℝ := S.indicator 1 w - 1 / 2
  have hg : Measurable g := (measurable_const.indicator hS).sub measurable_const
  have hC (w : Fin ℓ → Circle) : ‖g w‖ ≤ 1 / 2 := by
    by_cases hw : w ∈ S <;>
      norm_num [g, Real.norm_eq_abs, Set.indicator_of_mem, Set.indicator_of_notMem, hw]
  have hinter (μ : ProbabilityMeasure (Fin ℓ → Circle)) :
      (∫ w, g w ∂(μ : Measure _)) = (μ : Measure _).real S - 1 / 2 := by
    unfold g
    have hi : Integrable (S.indicator (1 : (Fin ℓ → Circle) → ℝ)) (μ : Measure _) :=
      (integrable_const (1 : ℝ)).indicator hS
    rw [integral_sub hi (integrable_const (1 / 2 : ℝ)), integral_indicator_one hS, integral_const]
    simp
  have h := offsetWord_test_bound a K p ℓ g hg (1 / 2) hC
  rw [hinter, hinter, offsetWord_zero, Real.norm_eq_abs] at h
  simpa only [sub_sub_sub_cancel_right, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using h

private theorem wordLaw_limit {rows : ℕ → Path Circle} {K : ℕ → ℕ+}
    {X : ProcessLaw Circle} (hX : IsShiftLimitAlong rows K X) (ℓ : ℕ) :
    Tendsto (fun j => empiricalWordLaw (rows j) (K j) ℓ) atTop (𝓝 (wordLaw ℓ X)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hX.2 (continuous_pi fun _ => continuous_apply _)

private theorem offsetWord_limit {rows : ℕ → Path Circle} {K : ℕ → ℕ+}
    {X : ProcessLaw Circle} (hX : IsShiftLimitAlong rows K X) (ℓ : ℕ)
    (p : ℕ → ℕ) (hp : Tendsto (fun j => (p j : ℝ) / (K j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => offsetWord (rows j) (K j) (p j) ℓ) atTop (𝓝 (wordLaw ℓ X)) := by
  apply (weakConverges_iff _ _ _).mpr
  intro g
  have hbase := (weakConverges_iff _ _ _).mp (wordLaw_limit hX ℓ) g
  let u (p' j : ℕ) := ∫ w, g w ∂(offsetWord (rows j) (K j) p' ℓ : Measure _)
  have hu : Tendsto (u 0) atTop (𝓝 (∫ w, g w ∂(wordLaw ℓ X : Measure _))) := by
    simpa [u, offsetWord_zero] using hbase
  have herr (j : ℕ) : ‖u (p j) j - u 0 j‖ ≤ 2 * ‖g‖ * ((p j : ℝ) / (K j : ℝ)) := by
    exact offsetWord_test_bound _ _ _ _ g g.continuous.measurable ‖g‖ g.norm_coe_le_norm
  have hzero : Tendsto (fun j => u (p j) j - u 0 j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ => norm_nonneg _) herr (by simpa using hp.const_mul (2 * ‖g‖))
  simpa [u] using hzero.add hu

private theorem eventual_all_offsets {α : ℝ} (hα : IsArcLength α)
    {rows : ℕ → Path Circle} {K : ℕ → ℕ+} {X : ProcessLaw Circle}
    (hX : IsShiftLimitAlong rows K X) (ℓ : ℕ) (m : ℕ → ℕ+)
    (hm : Tendsto (fun j => (m j : ℝ) / (K j : ℝ)) atTop (𝓝 0))
    {c : ℝ} (hc : arcBlockEntropy α X ℓ < c) :
    ∀ᶠ j in atTop, ∀ p : ℕ, p ≤ (m j : ℕ) →
      arcWordEntropy α (offsetWord (rows j) (K j) p ℓ) ≤ c := by
  classical
  let bad (j : ℕ) := ∃ p : ℕ, p ≤ (m j : ℕ) ∧ c < arcWordEntropy α (offsetWord (rows j) (K j) p ℓ)
  let p (j : ℕ) := if h : bad j then h.choose else 0
  have hp (j) : p j ≤ (m j : ℕ) := by
    by_cases h : bad j
    · simpa [p, h] using h.choose_spec.1
    · simp [p, h]
  have hp' : Tendsto (fun j => (p j : ℝ) / (K j : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity)
      (fun j => div_le_div_of_nonneg_right (by exact_mod_cast hp j) (by positivity)) hm
  have h := (continuous_arc_word_entropy α hα ℓ).continuousAt.tendsto.comp
    (offsetWord_limit hX ℓ p hp')
  filter_upwards [h.eventually_lt_const hc] with j hj q hq
  by_contra! hq'
  have hb : bad j := ⟨q, hq, hq'⟩
  exact (not_lt_of_ge (le_of_lt hj)) (by simpa [p, hb] using hb.choose_spec.2)

private theorem sum_blocks_bound {α : ℝ} (hα : IsArcLength α) (a : Path Circle)
    (K : ℕ+) (ℓ r : ℕ) (c : ℝ) :
    ∀ (q p : ℕ),
      (∀ i : ℕ, i < q → arcWordEntropy α (offsetWord a K (p + i * ℓ) ℓ) ≤ c) →
        arcWordEntropy α (offsetWord a K p (q * ℓ + r)) ≤ (q : ℝ) * c + (r : ℝ) := by
  intro q
  induction q with
  | zero =>
    intro p _
    rw [show 0 * ℓ + r = r by omega]
    simpa using (wordEntropy_bounds hα (offsetWord a K p r)).2
  | succ q ih =>
    intro p h
    have hfirst := h 0 (by omega)
    simp only [Nat.zero_mul, add_zero] at hfirst
    have htail := ih (p + ℓ) (fun i hi => by
      rw [show p + ℓ + i * ℓ = p + (i + 1) * ℓ by ring]
      exact h (i + 1) (by omega))
    rw [show (q + 1) * ℓ + r = ℓ + (q * ℓ + r) by rw [Nat.add_mul]; omega]
    refine (offsetWord_split α hα a K p ℓ _).trans ?_
    push_cast
    linarith

private theorem ratio_bounds {α : ℝ} (hα : IsArcLength α) {m : ℕ+}
    (μ : ProbabilityMeasure (Fin (m : ℕ) → Circle)) :
    arcWordEntropy α μ / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (wordEntropy_bounds hα μ).1 (by positivity),
    (div_le_iff₀ (by positivity)).2 (by simpa using (wordEntropy_bounds hα μ).2)⟩

theorem growingWindowUpper : growingWindowUpperStatement := by
  intro α hα rows K X hX m hm hsmall ℓ
  let R (j : ℕ) := arcWordEntropy α (empiricalWordLaw (rows j) (K j) (m j : ℕ)) / (m j : ℝ)
  let J := arcBlockEntropy α X (ℓ : ℕ)
  change limsup R atTop ≤ J / (ℓ : ℝ)
  have hR (j) : R j ∈ Set.Icc (0 : ℝ) 1 := ratio_bounds hα _
  have hlo : atTop.IsBoundedUnder (· ≥ ·) R := isBoundedUnder_of ⟨0, fun j => (hR j).1⟩
  have hhi : atTop.IsBoundedUnder (· ≤ ·) R := isBoundedUnder_of ⟨1, fun j => (hR j).2⟩
  apply (limsup_le_iff hlo.isCoboundedUnder_le hhi).2
  intro y hy
  obtain ⟨z, hz, hzy⟩ := exists_between hy
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hc : J < z * (ℓ : ℝ) := (div_lt_iff₀ hℓ).mp hz
  have hz0 : 0 ≤ z := (div_nonneg (wordEntropy_bounds hα (wordLaw (ℓ : ℕ) X)).1 hℓ.le).trans hz.le
  have hsmall' : Tendsto (fun j => (ℓ : ℝ) / (m j : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (ℓ : ℝ)).comp hm
  filter_upwards [eventual_all_offsets hα hX (ℓ : ℕ) m hsmall hc,
    hsmall'.eventually_lt_const (sub_pos.mpr hzy)] with j hj hj'
  let q := (m j : ℕ) / (ℓ : ℕ)
  let r := (m j : ℕ) % (ℓ : ℕ)
  have hqr : q * (ℓ : ℕ) + r = (m j : ℕ) := by
    simpa only [q, r, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div (m j : ℕ) (ℓ : ℕ)
  have hqℓ : q * (ℓ : ℕ) ≤ (m j : ℕ) := by omega
  have hrℓ : r < (ℓ : ℕ) := Nat.mod_lt _ ℓ.property
  have hsplit := sum_blocks_bound hα (rows j) (K j) (ℓ : ℕ) r (z * (ℓ : ℝ)) q 0
    (fun i hi => hj _ (by simpa using (Nat.mul_le_mul_right (ℓ : ℕ) hi.le).trans hqℓ))
  rw [hqr, offsetWord_zero] at hsplit
  have hqℓ' : (q : ℝ) * (ℓ : ℝ) ≤ (m j : ℝ) := by exact_mod_cast hqℓ
  have hmul := mul_le_mul_of_nonneg_right hqℓ' hz0
  have hrℓ' : (r : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hrℓ.le
  calc
    R j ≤ z + (ℓ : ℝ) / (m j : ℝ) := by
      dsimp [R]
      apply (div_le_iff₀ (by positivity)).2
      rw [add_mul, div_mul_cancel₀ _ (by positivity)]
      linarith [show (q : ℝ) * (z * (ℓ : ℝ)) = (q : ℝ) * (ℓ : ℝ) * z by ring]
    _ < y := by linarith

private def entropyGap (α : ℝ) {f : Phase} {N : ℕ → ℕ+}
    (d : PowerData f N) (j : ℕ) (m : ℕ+) : ℝ :=
  arcWordEntropy α (empiricalWordLaw f.circleExtend (selectedCutoffs d j) (m : ℕ)) /
    (m : ℝ) - arcEntropy α (powerNoiseLaw d j)

private theorem subsequence_with_rate_upper {α : ℝ} (hα : IsArcLength α)
    {f : Phase} {N : ℕ → ℕ+} (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (d : PowerData f N) (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ (t : ℕ → ℕ) (X : ProcessLaw Circle) (ν : ProbabilityMeasure Circle),
      StrictMono t ∧ IsShiftLimitAlong (fun _ => f.circleExtend) (selectedCutoffs d ∘ s ∘ t) X ∧
      WeakConverges atTop (powerNoiseLaw d ∘ s ∘ t) ν ∧
      arcEntropyRate α X ≤ arcEntropy α ν := by
  cases d with
  | noPower hn =>
    obtain ⟨t, X, ht, hX, _, hν, _, _⟩ := exists_noPower_subsequence hn s hs hN
    have hC := (noPowerEqualityChain α hα hn (s ∘ t) (hs.comp ht) X hX).2.2
    exact ⟨t, X, circleHaar, ht, hX, hν, hC.2.2.1.le.trans (hC.2.2.2.1.trans hC.2.2.2.2.1)⟩
  | positive d =>
    obtain ⟨t, L, ht, hL, _, _⟩ := exists_jointPower_subsequence d s hs hN
    have hP := jointPowerLimit d (s ∘ t) L hL
    have hC := (positiveEqualityChain α hα hN d (s ∘ t) (hs.comp ht) L hL).2.2
    exact ⟨t, processMarginal 0 L, _, ht, hP.2.1 0, hP.2.2.2,
      hC.2.2.1.le.trans (hC.2.2.2.1.trans hC.2.2.2.2.1)⟩

private theorem gap_eventually_upper {α : ℝ} (hα : IsArcLength α)
    {f : Phase} {N : ℕ → ℕ+} (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (d : PowerData f N) (m : ℕ → ℕ+) (hm : Tendsto (fun j => (m j : ℕ)) atTop atTop)
    (hsmall : Tendsto (fun j => (m j : ℝ) / (selectedCutoffs d j : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, entropyGap α d j (m j) < ε := by
  by_contra! h
  obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop h
  obtain ⟨t, X, ν, ht, hX, hν, hrate⟩ := subsequence_with_rate_upper hα hN d s hs
  let u := s ∘ t
  have hu := (hs.comp ht).tendsto_atTop
  have hF : Tendsto (fun j => arcEntropy α (powerNoiseLaw d (u j))) atTop
      (𝓝 (arcEntropy α ν)) := (continuous_arc_entropy α hα).continuousAt.tendsto.comp hν
  have hstat := stationary_of_isShiftLimitAlong _ _ X hX
  have hex : ∀ᶠ l : ℕ in atTop, arcBlockEntropy α X l / (l : ℝ) < arcEntropy α ν + ε / 2 :=
    (arcBlockEntropy_limit α hα X hstat).eventually_lt_const (by linarith)
  obtain ⟨l, hl, hlpos⟩ := (hex.and (eventually_ge_atTop 1)).exists
  let ℓ : ℕ+ := ⟨l, hlpos⟩
  let R (j : ℕ) := arcWordEntropy α
    (empiricalWordLaw f.circleExtend (selectedCutoffs d (u j)) (m (u j) : ℕ)) / (m (u j) : ℝ)
  have hlim : limsup R atTop ≤ arcBlockEntropy α X l / (l : ℝ) :=
    growingWindowUpper α hα _ _ X hX (m ∘ u) (hm.comp hu) (hsmall.comp hu) ℓ
  have hbound : atTop.IsBoundedUnder (· ≤ ·) R :=
    isBoundedUnder_of ⟨1, fun j => (ratio_bounds hα _).2⟩
  have hR : ∀ᶠ j in atTop, R j < arcEntropy α ν + ε / 2 :=
    eventually_lt_of_limsup_lt (hlim.trans_lt hl) hbound
  have hF' : ∀ᶠ j in atTop, arcEntropy α ν - ε / 2 < arcEntropy α (powerNoiseLaw d (u j)) :=
    hF.eventually_const_lt (by linarith)
  obtain ⟨j, hj, hj'⟩ := (hR.and hF').exists
  have hb := hbad (t j)
  change ε ≤ R j - arcEntropy α (powerNoiseLaw d (u j)) at hb
  linarith

private theorem fixedBounds_of_window {α : ℝ} (hα : IsArcLength α)
    {f : Phase} {N : ℕ → ℕ+} (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (d : PowerData f N) {m : ℕ → ℕ+} (hw : WindowAsymptotic α d m) :
    ∀ ℓ, ArithmeticEntropyBound α d ℓ := by
  intro ℓ
  change 0 ≤ liminf (fun j => (entropyGap α d j ℓ : EReal)) atTop
  by_contra! h
  obtain ⟨c, hc, hc0⟩ := EReal.exists_between_coe_real h
  have hc' : c < 0 := EReal.coe_neg'.mp hc0
  have hf : ∃ᶠ j in atTop, entropyGap α d j ℓ < c :=
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hc).mono (fun _ hj => EReal.coe_lt_coe_iff.mp hj)
  obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨t, X, ν, ht, hX, hν, _⟩ := subsequence_with_rate_upper hα hN d s hs
  let u := s ∘ t
  have hu := (hs.comp ht).tendsto_atTop
  have hF : Tendsto (fun j => arcEntropy α (powerNoiseLaw d (u j))) atTop
      (𝓝 (arcEntropy α ν)) := (continuous_arc_entropy α hα).continuousAt.tendsto.comp hν
  have hJ := (continuous_arc_word_entropy α hα (ℓ : ℕ)).continuousAt.tendsto.comp
    (wordLaw_limit hX (ℓ : ℕ))
  have hfixed : Tendsto (fun j => entropyGap α d (u j) ℓ) atTop
      (𝓝 (arcBlockEntropy α X (ℓ : ℕ) / (ℓ : ℝ) - arcEntropy α ν)) :=
    (hJ.div_const _).sub hF
  have hle := le_of_tendsto hfixed (Eventually.of_forall fun j => (hbad (t j)).le)
  have hw' : Tendsto (fun j => entropyGap α d (u j) (m (u j))) atTop (𝓝 0) := hw.2.2.comp hu
  have hlong : Tendsto (fun j =>
      arcWordEntropy α (empiricalWordLaw f.circleExtend (selectedCutoffs d (u j)) (m (u j) : ℕ)) /
        (m (u j) : ℝ)) atTop (𝓝 (arcEntropy α ν)) := by
    simpa [entropyGap] using hw'.add hF
  have hlim := growingWindowUpper α hα _ _ X hX (m ∘ u) (hw.1.comp hu) (hw.2.1.comp hu) ℓ
  have hlim' : arcEntropy α ν ≤ arcBlockEntropy α X (ℓ : ℕ) / (ℓ : ℝ) :=
    hlong.limsup_eq.ge.trans hlim
  linarith

private theorem selectedCutoffs_tendsto {f : Phase} {N : ℕ → ℕ+}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (d : PowerData f N) :
    Tendsto (fun j => (selectedCutoffs d j : ℕ)) atTop atTop := by
  cases d with
  | noPower _ => exact hN
  | positive d => exact hN.comp d.approximation.strictMono_subsequence.tendsto_atTop

theorem growingWindowSelection : growingWindowSelectionStatement := by
  classical
  intro α hα f N hN d hfixed b hb
  let K := selectedCutoffs d
  have hK : Tendsto (fun j => (K j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (selectedCutoffs_tendsto hN d)
  have hsqrt : Tendsto (fun j => Real.sqrt (K j : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hK
  let good (j k : ℕ) := ∃ hk : 0 < k,
    (k : ℝ) ≤ min (b j) (Real.sqrt (K j : ℝ)) ∧
      -(1 / (k : ℝ)) < entropyGap α d j ⟨k, hk⟩
  have hall (k : ℕ+) : ∀ᶠ j in atTop, good j (k : ℕ) := by
    have he := ((le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mp (hfixed k)) (((-(1 / (k : ℝ))) : ℝ) : EReal)
      (EReal.coe_neg'.mpr (neg_neg_of_pos (by positivity)))
    filter_upwards [(tendsto_atTop.1 hb) (k : ℝ), (tendsto_atTop.1 hsqrt) (k : ℝ), he] with
      j hj hjs hje
    exact ⟨k.pos, le_min hj hjs, EReal.coe_lt_coe_iff.mp hje⟩
  let a (j : ℕ) := Nat.findGreatest (good j) j
  have ha (k : ℕ+) : ∀ᶠ j in atTop, (k : ℕ) ≤ a j := by
    filter_upwards [eventually_ge_atTop (k : ℕ), hall k] with j hj hk
    exact Nat.le_findGreatest hj hk
  let m (j : ℕ) : ℕ+ := ⟨max 1 (a j), by omega⟩
  have hm : Tendsto (fun j => (m j : ℕ)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [ha ⟨k + 1, by omega⟩] with j hj
    exact (Nat.le_succ k).trans (hj.trans (le_max_right _ _))
  have hmGood : ∀ᶠ j in atTop, good j (m j : ℕ) := by
    filter_upwards [ha 1] with j hj
    have hj' : a j ≠ 0 := by change 1 ≤ a j at hj; omega
    change good j (max 1 (a j))
    change 1 ≤ a j at hj
    rw [max_eq_right hj]
    exact Nat.findGreatest_of_ne_zero rfl hj'
  have hcap : ∀ᶠ j in atTop, (m j : ℝ) ≤ min (b j) (Real.sqrt (K j : ℝ)) :=
    hmGood.mono (fun _ ⟨_, h, _⟩ => h)
  have hsmall : Tendsto (fun j => (m j : ℝ) / (K j : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _
      (tendsto_inv_atTop_zero.comp hsqrt)
    filter_upwards [hcap] with j hj
    have h0 : 0 < Real.sqrt (K j : ℝ) := by positivity
    have hsq := Real.sq_sqrt (show 0 ≤ (K j : ℝ) by positivity)
    apply (div_le_iff₀ (by positivity)).2
    apply (le_trans (le_min_iff.mp hj).2)
    change Real.sqrt (K j : ℝ) ≤ (Real.sqrt (K j : ℝ))⁻¹ * (K j : ℝ)
    conv_rhs =>
      arg 2
      rw [← hsq, pow_two]
    rw [← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]
  refine ⟨m, ⟨hm, hsmall, ?_⟩, hcap⟩
  change Tendsto (fun j => entropyGap α d j (m j)) atTop (𝓝 0)
  apply tendsto_order.2
  refine ⟨fun c hc => ?_, fun c hc => gap_eventually_upper hα hN d m hm hsmall hc⟩
  have hε : Tendsto (fun j => -(1 / (m j : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hm).neg
  filter_upwards [hmGood, hε.eventually_const_lt hc] with j hj hj'
  exact hj'.trans hj.choose_spec.2

theorem growingWindowIff : growingWindowIffStatement := by
  intro α hα f N hN d
  constructor
  · intro h
    obtain ⟨m, hm, _⟩ := growingWindowSelection α hα hN d h
      (fun j => (j : ℝ)) tendsto_natCast_atTop_atTop
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact fixedBounds_of_window hα hN d hm

end
end ShiftLimits
