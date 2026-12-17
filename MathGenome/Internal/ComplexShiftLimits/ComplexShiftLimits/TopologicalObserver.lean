import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopologicalObserver
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ShiftLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EntropyFactors
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EntropyFacts
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Batteries.Tactic.OpenPrivate

open Set Function Filter MeasureTheory Dynamics
open scoped Topology ENNReal BigOperators Uniformity

namespace ComplexShiftLimits.TopologicalObserver

open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec (symbolCoding letterEntropyBits binaryEntropy)
open ShiftLimits.CodingErrorSpec (disagreementProbability meanWordError)

noncomputable section

private theorem ae_orbitWord {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {T : Y → Y} (hT : Continuous T) {φ : Y → ℂ} (hφ : Continuous φ)
    (y : Y) (N : ℕ → Positive) (μ : ProcessLaw ℂ)
    (h : IsOrdinaryShiftLimitAlong (fun n => φ (T^[ (n : ℕ) ] y)) N μ) (m : ℕ) :
    ∀ᵐ x ∂(μ : Measure (Path ℂ)),
      word m x ∈ range (fun z : Y => fun i : Fin m => φ (T^[ (i : ℕ) ] z)) := by
  let a : Path ℂ := fun i => φ (T^[i.toNat] y)
  have h' : IsShiftLimitAlong (fun _ => a) N μ :=
    (ShiftLaws.nonpositiveConvention _ _ _ _ (by
      intro j i hi
      simp [ShiftSpec.extend, a, hi])).mp h
  let S : Set (Path ℂ) :=
    word m ⁻¹' range (fun z : Y => fun i : Fin m => φ (T^[ (i : ℕ) ] z))
  have hS : IsClosed S := by
    change IsClosed (word m ⁻¹' _)
    have hw : Continuous (word (E := ℂ) m) :=
      continuous_pi fun i => continuous_apply ((i : ℕ) : ℤ)
    apply IsClosed.preimage hw
    exact (isCompact_range (continuous_pi fun i : Fin m => hφ.comp (hT.iterate (i : ℕ)))).isClosed
  have hfull (j : ℕ) : (empiricalLaw a (N j) : Measure (Path ℂ)) S = 1 := by
    apply (mem_ae_iff_prob_eq_one hS.measurableSet).mp
    change ∀ᵐ x ∂Measure.map (shiftedRow a) (uniformPrefix (N j) : Measure ℕ), x ∈ S
    apply (ae_map_iff (measurable_of_countable (shiftedRow a)).aemeasurable hS.measurableSet).mpr
    exact ae_of_all _ fun n => ⟨T^[n] y, by
      ext i
      change φ (T^[ (i : ℕ) ] (T^[n] y)) = φ (T^[((n : ℤ) + (i : ℕ)).toNat] y)
      rw [← iterate_add_apply, Int.toNat_add (by positivity) (by positivity)]
      simp [Nat.add_comm]⟩
  have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h'.2 hS
  change Filter.limsup (fun j => (empiricalLaw a (N j) : Measure (Path ℂ)) S) atTop ≤ _ at hp
  simp only [hfull, limsup_const] at hp
  exact (mem_ae_iff_prob_eq_one hS.measurableSet).mpr (le_antisymm prob_le_one hp)

private theorem smallCovers {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (y : Y) (T : Y → Y) (hT : Continuous T) (hzero : coverEntropy T univ = 0)
    {U : SetRel Y Y} (hU : U ∈ 𝓤 Y) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∃ s : Finset Y, s.Nonempty ∧ IsDynCoverOf T univ U m s ∧
      Real.logb 2 (s.card : ℝ) ≤ m * η := by
  have hent : coverEntropyEntourage T univ U ≤ 0 :=
    (coverEntropyEntourage_le_coverEntropy T univ hU).trans_eq hzero
  have hc : (0 : EReal) < ((Real.log 2 * η : ℝ) : EReal) := by
    exact_mod_cast mul_pos (Real.log_pos (by norm_num)) hη
  have hg := ExpGrowth.eventually_le_exp (hent.trans_lt hc)
  filter_upwards [hg] with m hm
  obtain ⟨s, hs, hcard⟩ := (coverMincard_finite_iff T univ U m).mp
    (coverMincard_finite_of_isCompact_uniformContinuous isCompact_univ
      (CompactSpace.uniformContinuous_of_continuous hT) hU m)
  have hsne : s.Nonempty := hs.nonempty (show (univ : Set Y).Nonempty from ⟨y, mem_univ _⟩)
  refine ⟨s, hsne, hs, ?_⟩
  change (coverMincard T univ U m : ℝ≥0∞) ≤
    EReal.exp (((Real.log 2 * η : ℝ) : EReal) * (m : EReal)) at hm
  rw [← hcard, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] at hm
  have hcard' : (s.card : ℝ) ≤ Real.exp (Real.log 2 * η * (m : ℝ)) := by
    simpa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using ENNReal.toReal_mono (by simp) hm
  have hlog := Real.strictMonoOn_log.monotoneOn
    (show (s.card : ℝ) ∈ Ioi 0 from (Nat.cast_pos (α := ℝ)).mpr hsne.card_pos)
    (show Real.exp _ ∈ Ioi (0 : ℝ) from Real.exp_pos _) hcard'
  rw [Real.log_exp] at hlog
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  convert hlog using 1
  ring

private theorem compactCores (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {b : ℕ+} (Q : ℂ → Fin (b : ℕ)) (hQ : Measurable Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Fin (b : ℕ) → Set ℂ,
      (∀ i, K i ⊆ Q ⁻¹' {i}) ∧ (∀ i, IsCompact (K i)) ∧
        ν ((⋃ i, K i)ᶜ) ≤ ENNReal.ofReal ε := by
  let d : ℝ := ε / (b : ℕ)
  have hd : 0 < d := div_pos hε (Nat.cast_pos.mpr b.pos)
  have hx (i : Fin (b : ℕ)) : ∃ K, K ⊆ Q ⁻¹' {i} ∧ IsCompact K ∧
      ν ((Q ⁻¹' {i}) \ K) < ENNReal.ofReal d :=
    (hQ (measurableSet_singleton i)).exists_isCompact_sdiff_lt
      (measure_ne_top _ _) (by simp [hd.not_ge])
  choose K hsub hcomp hmass using hx
  refine ⟨K, hsub, hcomp, ?_⟩
  have hbad : (⋃ i, K i)ᶜ ⊆ ⋃ i, (Q ⁻¹' {i}) \ K i := by
    intro z hz
    exact mem_iUnion.mpr ⟨Q z, rfl, fun hk => hz (mem_iUnion.mpr ⟨Q z, hk⟩)⟩
  calc
    _ ≤ ν (⋃ i, (Q ⁻¹' {i}) \ K i) := measure_mono hbad
    _ ≤ ∑' i, ν ((Q ⁻¹' {i}) \ K i) := measure_iUnion_le _
    _ ≤ ∑' _i : Fin (b : ℕ), ENNReal.ofReal d := ENNReal.tsum_le_tsum fun i => (hmass i).le
    _ = ENNReal.ofReal ε := by
      have hb : (b : ℕ) ≠ 0 := b.pos.ne'
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      dsimp [d]
      have hbR : ((b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hb
      field_simp

private theorem separatedCores {b : ℕ+} (K : Fin (b : ℕ) → Set ℂ)
    (hc : ∀ i, IsCompact (K i)) (hd : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ z ∈ K j, 2 * δ < dist x z := by
  classical
  have hr (p : Fin (b : ℕ) × Fin (b : ℕ)) :
      ∃ r : NNReal, 0 < r ∧ (p.1 ≠ p.2 → ∀ x ∈ K p.1, ∀ z ∈ K p.2, (r : ℝ≥0∞) < edist x z) := by
    by_cases h : p.1 = p.2
    · exact ⟨1, by norm_num, fun hn => (hn h).elim⟩
    · obtain ⟨r, hr, hdist⟩ := Metric.exists_pos_forall_lt_edist (hc _) (hc _).isClosed (hd h)
      exact ⟨r, hr, fun _ => hdist⟩
  choose r hrpos hrsep using hr
  have : Nonempty (Fin (b : ℕ)) := ⟨⟨0, b.pos⟩⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  refine ⟨(r p : ℝ) / 2, half_pos (by exact_mod_cast hrpos p), ?_⟩
  intro i j hij x hx z hz
  have hlt := (ENNReal.coe_le_coe.mpr (hp (i,j) (Finset.mem_univ _))).trans_lt
    (hrsep (i,j) hij x hx z hz)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.zero_le_coe (q := r p))] at hlt
  linarith

private theorem measurableCoverChoice {Ω I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace I] [DecidableEq I] (s : Finset I) (default : I)
    (B : I → Set Ω) (hB : ∀ i, MeasurableSet (B i)) :
    ∃ select : Ω → I, Measurable select ∧
      (∀ x, select x ∈ insert default s) ∧
      ∀ x, (∃ i ∈ s, x ∈ B i) → x ∈ B (select x) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨fun _ => default, measurable_const, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f, hf, hmem, hgood⟩ := ih
    refine ⟨(B i).piecewise (fun _ => i) f, measurable_const.piecewise (hB i) hf, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ B i
      · simp [Set.piecewise, hx]
      · have := hmem x
        simp only [Set.piecewise, ite_eq_right hx, Finset.mem_insert] at this ⊢
        tauto
    · intro x hx
      by_cases hxi : x ∈ B i
      · simp [Set.piecewise, hxi]
      · simp only [Set.piecewise, ite_eq_right hxi]
        apply hgood x
        obtain ⟨j, hj, hxj⟩ := hx
        exact ⟨j, (Finset.mem_insert.mp hj).resolve_left (fun e => hxi (e ▸ hxj)), hxj⟩


open private letterEntropy_map symbolMeasurePreserving measurePreserving_translate translate
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

private theorem encodeBlock {Y : Type*} [MetricSpace Y]
    (T : Y → Y) (φ : Y → ℂ) {m : ℕ} (s : Finset Y) (hs : s.Nonempty)
    {δ : ℝ} (hcover : ∀ z, ∃ c ∈ s, ∀ i : Fin m,
      dist (φ (T^[ (i : ℕ) ] z)) (φ (T^[ (i : ℕ) ] c)) ≤ δ)
    (μ : ProcessLaw ℂ)
    (hsupp : ∀ᵐ x ∂(μ : Measure (Path ℂ)),
      word m x ∈ range (fun z : Y => fun i : Fin m => φ (T^[ (i : ℕ) ] z)))
    {b : ℕ+} {Q : ℂ → Fin (b : ℕ)} (K : Fin (b : ℕ) → Set ℂ)
    (hsub : ∀ i, K i ⊆ Q ⁻¹' {i})
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ z ∈ K j, 2 * δ < dist x z) :
    ∃ Z : Path ℂ → Fin m → Fin (b : ℕ), Measurable Z ∧ (range Z).ncard ≤ s.card ∧
      ∀ᵐ x ∂(μ : Measure (Path ℂ)), ∀ i : Fin m, x (i : ℕ) ∈ ⋃ j, K j →
        Z x i = Q (x (i : ℕ)) := by
  classical
  let : MeasurableSpace Y := ⊤
  let B (c : Y) : Set (Path ℂ) :=
    ⋂ i : Fin m, (fun x : Path ℂ => x (i : ℕ)) ⁻¹' Metric.closedBall (φ (T^[ (i : ℕ) ] c)) δ
  have hB (c : Y) : MeasurableSet (B c) :=
    MeasurableSet.iInter fun i => (measurable_pi_apply _)
      Metric.isClosed_closedBall.measurableSet
  obtain ⟨default, hdefault⟩ := hs
  obtain ⟨select, hm, hmem, hmatch⟩ := measurableCoverChoice s default B hB
  rw [Finset.insert_eq_of_mem hdefault] at hmem
  let label (z : ℂ) : Fin (b : ℕ) :=
    if h : ∃ j, ∃ w ∈ K j, dist w z ≤ δ then h.choose else ⟨0, b.pos⟩
  have hlabel {z w : ℂ} {j : Fin (b : ℕ)} (hw : w ∈ K j) (hd : dist w z ≤ δ) :
      label z = j := by
    have he : ∃ j, ∃ w ∈ K j, dist w z ≤ δ := ⟨j, w, hw, hd⟩
    simp only [label, dite_eq_left he]
    by_contra hn
    obtain ⟨v, hv, hvd⟩ := he.choose_spec
    have hh := hsep _ _ hn _ hv _ hw
    have ht := dist_triangle_right v w z
    linarith
  let code (c : Y) (i : Fin m) := label (φ (T^[ (i : ℕ) ] c))
  let Z := code ∘ select
  refine ⟨Z, (Measurable.of_discrete : Measurable code).comp hm, ?_, ?_⟩
  · have hR : range Z ⊆ code '' (s : Set Y) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨select x, hmem x, rfl⟩
    exact (ncard_le_ncard hR).trans (by simpa using ncard_image_le (f := code) s.finite_toSet)
  · filter_upwards [hsupp] with x hx i hxi
    obtain ⟨z, hz⟩ := hx
    obtain ⟨c, hcs, hdist⟩ := hcover z
    have hmatch' : x ∈ B (select x) := hmatch x ⟨c, hcs, by
      refine mem_iInter.mpr fun k => ?_
      change dist (word m x k) (φ (T^[ (k : ℕ) ] c)) ≤ δ
      rw [← hz]
      exact hdist k⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxi
    have hdi := mem_iInter.mp hmatch' i
    exact (hlabel hj hdi).trans (hsub j hj : Q (x (i : ℕ)) = j).symm

private theorem blockBound {m : ℕ} (hm : 0 < m) (μ : ProcessLaw ℂ) (hμ : Stationary μ)
    {b : ℕ+} {Q : ℂ → Fin (b : ℕ)} (hQ : Measurable Q)
    {G : Set ℂ} (hG : MeasurableSet G)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (hbad : (marginal 0 μ : Measure ℂ) Gᶜ ≤ ENNReal.ofReal ε)
    {Z : Path ℂ → Fin m → Fin (b : ℕ)} (hZ : Measurable Z)
    (hagree : ∀ᵐ x ∂(μ : Measure (Path ℂ)), ∀ i : Fin m, x (i : ℕ) ∈ G →
      Z x i = Q (x (i : ℕ))) :
    letterEntropyBits (μ.map (symbolCoding Q) : Measure (Path (Fin (b : ℕ)))) (word m) ≤
      Real.logb 2 ((range Z).ncard : ℝ) +
      m * (binaryEntropy ε + ε * (Real.log (b : ℕ) / Real.log 2)) := by
  let μ₀ : Measure (Path ℂ) := μ
  let X := word m ∘ symbolCoding Q
  have hX : Measurable X := (ShiftLimits.measurable_word _).comp
    (ShiftLimits.measurable_symbolCoding hQ)
  have hsite (i : Fin m) :
      disagreementProbability μ₀ (fun x => X x i) (fun x => Z x i) ≤ ε := by
    have hle : μ₀ {x | X x i ≠ Z x i} ≤ μ₀ ((fun x : Path ℂ => x (i : ℕ)) ⁻¹' Gᶜ) := by
      apply measure_mono_ae
      filter_upwards [hagree] with x hx hne
      exact fun hgood => hne (hx i hgood).symm
    have heq : μ₀ ((fun x : Path ℂ => x (i : ℕ)) ⁻¹' Gᶜ) =
        (marginal 0 μ : Measure ℂ) Gᶜ := by
      have hp := measurePreserving_translate μ hμ ((i : ℕ) : ℤ)
      have hpre := hp.measure_preimage
        (((measurable_pi_apply (0 : ℤ)) hG.compl).nullMeasurableSet)
      change μ₀ ((fun x : Path ℂ => x (0 + ((i : ℕ) : ℤ))) ⁻¹' Gᶜ) =
        μ₀ ((fun x : Path ℂ => x 0) ⁻¹' Gᶜ) at hpre
      rw [zero_add] at hpre
      change _ = Measure.map (fun x : Path ℂ => x 0) μ₀ Gᶜ
      have heval : Measurable (fun x : Path ℂ => x (0 : ℤ)) := measurable_pi_apply _
      rw [Measure.map_apply heval hG.compl, hpre]
    rw [heq] at hle
    simpa [disagreementProbability, ENNReal.toReal_ofReal hε] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans hbad)
  have hmean : meanWordError μ₀ X Z ∈ Icc (0 : ℝ) ε := by
    refine ⟨by unfold meanWordError disagreementProbability; positivity, ?_⟩
    apply (div_le_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mpr
    calc
      _ ≤ ∑ _i : Fin m, ε := Finset.sum_le_sum fun i _ => hsite i
      _ = ε * m := by simp [mul_comm]
  have hc : 0 ≤ Real.log (b : ℕ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast b.pos)) (Real.log_pos (by norm_num)).le
  have hcost := ShiftLimits.codingCostMonotone hc
    (show meanWordError μ₀ X Z ∈ Icc (0 : ℝ) (1 / 2) from ⟨hmean.1, hmean.2.trans hε'⟩)
    (show ε ∈ Icc (0 : ℝ) (1 / 2) from ⟨hε, hε'⟩) hmean.2
  have herr := (ShiftLimits.wordCodingError (A := Fin (b : ℕ)) μ₀ hX hZ).2
  simp only [Nat.card_fin] at herr
  have hletter : letterEntropyBits μ₀ X =
      letterEntropyBits (μ.map (symbolCoding Q) : Measure (Path (Fin (b : ℕ)))) (word m) :=
    letterEntropy_map (symbolMeasurePreserving μ hQ) (ShiftLimits.measurable_word m)
  rw [← hletter]
  change letterEntropyBits μ₀ X ≤ _
  have hz := (EntropyFacts.letterRangeBound μ₀ hZ).2
  have hdiff := (le_abs_self _).trans
    (herr.trans (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)))
  unfold Real.logb
  linarith only [hz, hdiff]

private theorem rateLeBlock {b m : ℕ} (hm : 0 < m)
    (ν : ProcessLaw (Fin b)) :
    entropyRate ν ≤ letterEntropyBits (ν : Measure (Path (Fin b))) (word m) / (m : ℝ) := by
  let A (n : ℕ+) := letterEntropyBits (ν : Measure (Path (Fin b))) (word (n : ℕ)) /
    ((n : ℕ) : ℝ)
  have hb : BddBelow (range A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg
      (EntropyFacts.letterRangeBound (ν : Measure (Path (Fin b))) (ShiftLimits.measurable_word _)).1
      (Nat.cast_nonneg _)
  exact ciInf_le hb ⟨m, hm⟩

set_option maxHeartbeats 300000 in
theorem ordinaryObserverZero : TopologicalObserverSpec.ordinaryObserverZeroStatement := by
  intro Y _ _ T hT hzero φ hφ y N μ h
  have hμ : Stationary μ := ShiftLaws.stationary _ _ _ h
  change ShiftLimits.EntropySpec.processEntropy μ = 0
  unfold ShiftLimits.EntropySpec.processEntropy
  refine le_antisymm (iSup₂_le fun b Q => ENNReal.ofReal_eq_zero.mpr ?_ |>.le) bot_le
  let ν : ProcessLaw (Fin (b : ℕ)) := μ.map (symbolCoding Q.val)
  let cost (ε : ℝ) := binaryEntropy ε + ε * (Real.log (b : ℕ) / Real.log 2)
  have hrate {ε η : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hη : 0 < η) :
      entropyRate ν ≤ η + cost ε := by
    obtain ⟨K, hsub, hcompact, hbad⟩ :=
      compactCores (marginal 0 μ : Measure ℂ) Q.val Q.property hε
    have hdisj : Pairwise fun i j => Disjoint (K i) (K j) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun z hi hj => hij ?_
      exact (show Q.val z = i from hsub i hi).symm.trans (hsub j hj)
    obtain ⟨δ, hδ, hsep⟩ := separatedCores K hcompact hdisj
    let U : SetRel Y Y := {p | dist (φ p.1) (φ p.2) < δ}
    have hu : U ∈ 𝓤 Y := by
      obtain ⟨r, hr, hc⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous hφ) δ hδ
      exact Metric.mem_uniformity_dist.mpr ⟨r, hr, fun _ _ hd => hc hd⟩
    obtain ⟨m, ⟨s, hsne, hs, hsbound⟩, hmpos⟩ :=
      ((smallCovers y T hT hzero hu hη).and (eventually_gt_atTop (0 : ℕ))).exists
    have hcover (z : Y) : ∃ c ∈ s, ∀ i : Fin m,
        dist (φ (T^[ (i : ℕ) ] z)) (φ (T^[ (i : ℕ) ] c)) ≤ δ := by
      obtain ⟨c, hc, hzc⟩ := hs (mem_univ z)
      exact ⟨c, hc, fun i => (show _ < δ from (mem_dynEntourage.mp hzc) i i.isLt).le⟩
    obtain ⟨Z, hZ, hZcard, hZagree⟩ := encodeBlock T φ s hsne hcover μ
      (ae_orbitWord hT hφ y N μ h m) K hsub hsep
    have hG : MeasurableSet (⋃ i, K i) :=
      MeasurableSet.iUnion fun i => (hcompact i).isClosed.measurableSet
    have hbound := blockBound hmpos μ hμ Q.property hG hε.le hε' hbad hZ hZagree
    have hcard : 0 < (range Z).ncard :=
      (ncard_pos (Set.toFinite (range Z))).mpr (range_nonempty Z)
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (Nat.cast_pos.mpr hcard) (Nat.cast_le.mpr hZcard : ((range Z).ncard : ℝ) ≤ s.card)
    have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
    have hle := rateLeBlock hmpos ν
    apply hle.trans ((div_le_iff₀ hmp).mpr ?_)
    calc
      _ ≤ Real.logb 2 ((range Z).ncard : ℝ) + m * cost ε := hbound
      _ ≤ m * η + m * cost ε := add_le_add (hlog.trans hsbound) le_rfl
      _ = (η + cost ε) * m := by ring
  change entropyRate ν ≤ 0
  by_contra! hp
  have hcont : Continuous cost := by
    unfold cost binaryEntropy
    fun_prop
  have hc0 : cost 0 = 0 := by simp [cost, binaryEntropy, Real.negMulLog]
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    (entropyRate ν / 2) (half_pos hp)
  let ε := min (r / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hr) (by norm_num)
  have hε' : ε ≤ 1 / 2 := min_le_right _ _
  have hdist : dist ε 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    exact (min_le_left (r / 2) (1 / 2)).trans_lt (half_lt_self hr)
  have hsmall := hnear hdist
  rw [hc0, Real.dist_eq, sub_zero] at hsmall
  have hh := hrate hε hε' (show 0 < entropyRate ν / 2 from half_pos hp)
  linarith [le_abs_self (cost ε)]

end
end ComplexShiftLimits.TopologicalObserver
