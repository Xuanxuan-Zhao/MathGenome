import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BlockCondition
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ConditionalCopies
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EntropyFactors
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open ShiftLimits.EntropySpec (letterEntropyBits pathCoding shiftEntropy)

namespace ArithmeticShiftLaws.BlockCondition

open BlockConditionSpecs

noncomputable section

open private letterEntropy_map letterEntropy_comp_le measurePreserving_translate translate from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private entropyRate_nonneg from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy
open private observed_all transportLaw from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private observed_le_completion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

@[fun_prop]
theorem measurableGroup {A : Type*} [MeasurableSpace A] (q : ℕ+) :
    Measurable (group q : Path A → Path (Fin (q : ℕ) → A)) :=
  measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun r =>
    measurable_pi_apply ((q : ℕ) * j + (r : ℕ))

@[fun_prop]
theorem measurableUngroup {A : Type*} [MeasurableSpace A] (q : ℕ+) :
    Measurable (ungroup q : Path (Fin (q : ℕ) → A) → Path A) := by
  unfold ungroup
  exact measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

@[simp]
theorem ungroup_group {A : Type*} (q : ℕ+) (x : Path A) : ungroup q (group q x) = x := by
  funext i
  have hq : (0 : ℤ) < (q : ℕ) := by exact_mod_cast q.pos
  simp only [ungroup, group, Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')]
  rw [Int.mul_ediv_add_emod]

@[simp]
theorem group_ungroup {A : Type*} (q : ℕ+) (x : Path (Fin (q : ℕ) → A)) :
    group q (ungroup q x) = x := by
  funext j r
  have hq : (0 : ℤ) < (q : ℕ) := by exact_mod_cast q.pos
  have hr : ((r : ℕ) : ℤ) < (q : ℕ) := by exact_mod_cast r.isLt
  have hr₀ : (0 : ℤ) ≤ (r : ℕ) := by positivity
  have he := (Int.ediv_emod_unique (a := (q : ℕ) * j + (r : ℕ)) (q := j) hq).2
    ⟨by ring, hr₀, hr⟩
  simp only [group, ungroup, he.1]
  congr 1
  apply Fin.ext
  simp [he.2]

private def groupingEquiv {A : Type*} [MeasurableSpace A] (q : ℕ+) :
    Path A ≃ᵐ Path (Fin (q : ℕ) → A) where
  toFun := group q
  invFun := ungroup q
  left_inv := ungroup_group q
  right_inv := group_ungroup q
  measurable_toFun := measurableGroup q
  measurable_invFun := measurableUngroup q

private theorem group_semiconj {A : Type*} (q : ℕ+) :
    Function.Semiconj (group q : Path A → _) (advance q) shift := by
  intro x
  funext j r
  change x ((q : ℕ) * j + (r : ℕ) + (q : ℕ)) = x ((q : ℕ) * (j + 1) + (r : ℕ))
  congr 1
  ring

private theorem stationaryConditioned {A : Type*} [MeasurableSpace A]
    (μ : ProcessLaw A) (q : ℕ+) {s : Set (Path A)}
    (hs : MeasurableSet s) (hm : (μ : Measure (Path A)) s ≠ 0)
    (hμ : Stationary μ) (hInv : (advance q ⁻¹' s) =ᵐ[(μ : Measure (Path A))] s) :
    Stationary ((conditioned μ s hm).map (group q)) := by
  have hpres : MeasurePreserving (advance q) (μ : Measure (Path A)) μ :=
    measurePreserving_translate μ hμ (q : ℕ)
  have hrestricted := (hpres.restrict_preimage hs).map_eq
  rw [Measure.restrict_congr_set hInv] at hrestricted
  have hcond : MeasurePreserving (advance q)
      (ProbabilityTheory.cond (μ : Measure (Path A)) s) (ProbabilityTheory.cond (μ : Measure (Path A)) s) := by
    refine ⟨hpres.measurable, ?_⟩
    rw [ProbabilityTheory.cond, Measure.map_smul _ hpres.measurable.aemeasurable, hrestricted]
  exact (ShiftLimits.stationary_iff_measurePreserving _).2
    ((show MeasurePreserving (group q) (ProbabilityTheory.cond (μ : Measure (Path A)) s)
      (((conditioned μ s hm).map (group q) : ProcessLaw _) : Measure _) from
        ⟨measurableGroup q, rfl⟩).of_semiconj hcond (group_semiconj q)
          ShiftLimits.measurable_shift)

private theorem cond_real_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {s t : Set Ω} (hs : MeasurableSet s) :
    (ProbabilityTheory.cond μ s).real t = μ.real (t ∩ s) / μ.real s := by
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply, measureReal_restrict_apply' hs,
    ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  rfl

/-- Entropy of a finite observation bounds the mass-weighted entropy
of that observation under conditioning on an event. -/
private theorem entropyUnderConditioning {Ω D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace D] [MeasurableSingletonClass D] [Finite D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) (hm : μ s ≠ 0) {f : Ω → D} (_hf : Measurable f) :
    μ.real s * letterEntropyBits (ProbabilityTheory.cond μ s) f ≤ letterEntropyBits μ f := by
  classical
  let := Fintype.ofFinite D
  let := cond_isProbabilityMeasure hm
  have hsum (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      letterEntropyBits ρ f =
        (∑ a : D, Real.negMulLog (ρ.real (f ⁻¹' {a}))) / Real.log 2 := by
    unfold letterEntropyBits OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal
      OrdinaryV89.ApEntropyDefsSpec.letterEntropy
      OrdinaryV89.ApEntropyDefsSpec.entropy
    rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_ofReal ?_
    exact Real.negMulLog_nonneg (measureReal_nonneg) (measureReal_le_one)
  rw [hsum μ, hsum (ProbabilityTheory.cond μ s), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  let t := f ⁻¹' ({a} : Set D)
  let u := μ.real s
  let v := μ.real sᶜ
  have hu : 0 < u := ENNReal.toReal_pos hm (measure_ne_top _ _)
  have hv : 0 ≤ v := measureReal_nonneg
  have huv : u + v = 1 := (measureReal_add_measureReal_compl hs).trans (by simp [Measure.real])
  let p := (ProbabilityTheory.cond μ s).real t
  let r := μ.real (t \ s) / v
  have hp : 0 ≤ p := measureReal_nonneg
  have hr : 0 ≤ r := div_nonneg measureReal_nonneg hv
  have hrv : μ.real (t \ s) ≤ v := measureReal_mono (fun x hx => hx.2)
  have hr1 : r ≤ 1 := by
    rcases hv.eq_or_lt with he | hpos
    · simp [r, ← he]
    · exact (div_le_one hpos).2 hrv
  have huv' : u * p + v * r = μ.real t := by
    have hup : u * p = μ.real (t ∩ s) := by
      dsimp [p]
      rw [cond_real_apply μ hs]
      change u * (μ.real (t ∩ s) / u) = _
      field_simp
    have hvr : v * r = μ.real (t \ s) := by
      rcases hv.eq_or_lt with he | hpos
      · have hz : μ.real (t \ s) = 0 := le_antisymm (he ▸ hrv) measureReal_nonneg
        simp [← he, hz]
      · dsimp [r]
        field_simp
    rw [hup, hvr]
    exact measureReal_inter_add_sdiff hs
  have hc := Real.concaveOn_negMulLog.2 (show p ∈ Ici (0 : ℝ) from hp)
    (show r ∈ Ici (0 : ℝ) from hr) hu.le hv huv
  change u * Real.negMulLog p + v * Real.negMulLog r ≤ Real.negMulLog (u * p + v * r) at hc
  rw [huv'] at hc
  exact (le_add_of_nonneg_right (mul_nonneg hv (Real.negMulLog_nonneg hr hr1))).trans hc

theorem quantizedEntropyBound : QuantizedEntropyBound := by
  intro A D _ _ _ _ μ q s hs hm P hP n
  have h := entropyUnderConditioning (μ : Measure (Path A)) hs (by simp [hm])
    ((ShiftLimits.measurable_word n).comp ((ShiftLimits.measurable_pathCoding hP).comp (measurableGroup q)))
  have hq : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.pos
  change ((μ : Measure (Path A)) s).toReal * _ ≤ _ at h
  rw [hm, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_inv_mul] at h
  exact (div_le_iff₀ hq).mp h |>.trans_eq (mul_comm _ _)

private theorem entropyRateOfBlockTest {A : Type*} [MeasurableSpace A]
    (μ : ProcessLaw A) (q : ℕ+) (s : Set (Path A)) (hs : MeasurableSet s)
    (hm : (μ : Measure (Path A)) s = ((q : ℕ) : ℝ≥0∞)⁻¹)
    (hμ : Stationary μ)
    (hInv : (advance q ⁻¹' s) =ᵐ[(μ : Measure (Path A))] s)
    (hz : processEntropy μ = 0) (b : ℕ+)
    (P : Path (Fin (q : ℕ) → A) → Fin (b : ℕ)) (hP : Measurable P) :
    entropyRate (((conditioned μ s (by simp [hm])).map (group q)).map (pathCoding P)) = 0 := by
  let ν := (conditioned μ s (by simp [hm])).map (group q)
  let ρ := ν.map (pathCoding P)
  let Q := P ∘ (group q : Path A → _)
  let σ := μ.map (pathCoding Q)
  have hQ : Measurable Q := hP.comp (measurableGroup q)
  have hρ : Stationary ρ :=
    ShiftLimits.stationary_pathCoding (stationaryConditioned μ q hs (by simp [hm]) hμ hInv) hP
  have hσ : Stationary σ := ShiftLimits.stationary_pathCoding hμ hQ
  have hzσ : entropyRate σ = 0 := by
    have hh : ENNReal.ofReal (entropyRate σ) ≤ shiftEntropy μ :=
      le_iSup_of_le b (le_iSup_of_le ⟨Q, hQ⟩ le_rfl)
    rw [ComplexShiftLimits.shiftEntropyEqProcessEntropy μ hμ, hz] at hh
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hh bot_le)) (entropyRate_nonneg σ)
  let Hρ (n : ℕ) := letterEntropyBits (ρ : Measure (Path (Fin (b : ℕ)))) (word n)
  let Hσ (n : ℕ) := letterEntropyBits (σ : Measure (Path (Fin (b : ℕ)))) (word n)
  have hbound (n : ℕ) : Hρ n ≤ (q : ℕ) * Hσ ((q : ℕ) * n) := by
    let f := word n ∘ pathCoding P ∘ (group q : Path A → _)
    have hmapρ : MeasurePreserving (pathCoding P ∘ (group q : Path A → _))
        (ProbabilityTheory.cond (μ : Measure (Path A)) s) (ρ : Measure _) :=
      (show MeasurePreserving (pathCoding P) (ν : Measure _) (ρ : Measure _) from
        ⟨ShiftLimits.measurable_pathCoding hP, rfl⟩).comp ⟨measurableGroup q, rfl⟩
    have hmapσ : MeasurePreserving (pathCoding Q) (μ : Measure (Path A)) (σ : Measure _) :=
      ⟨ShiftLimits.measurable_pathCoding hQ, rfl⟩
    have hw : letterEntropyBits (ProbabilityTheory.cond (μ : Measure (Path A)) s) f = Hρ n :=
      letterEntropy_map hmapρ (ShiftLimits.measurable_word n)
    have hd : letterEntropyBits (μ : Measure (Path A)) f ≤ Hσ ((q : ℕ) * n) := by
      let D (w : Fin ((q : ℕ) * n) → Fin (b : ℕ)) (i : Fin n) : Fin (b : ℕ) :=
        w ⟨(q : ℕ) * (i : ℕ), Nat.mul_lt_mul_of_pos_left i.isLt q.pos⟩
      have hD : f = D ∘ (word ((q : ℕ) * n) ∘ pathCoding Q) := by
        funext x i
        change P (fun j r => x ((q : ℕ) * (j + (i : ℕ)) + (r : ℕ))) =
          P (fun j r => x (((q : ℕ) * j + (r : ℕ)) + (((q : ℕ) * (i : ℕ) : ℕ) : ℤ)))
        congr 1
        funext j r
        congr 1
        push_cast
        ring
      rw [hD]
      exact (letterEntropy_comp_le _ ((ShiftLimits.measurable_word _).comp hmapσ.measurable) D).trans_eq
        (letterEntropy_map hmapσ (ShiftLimits.measurable_word ((q : ℕ) * n)))
    rw [← hw]
    exact (quantizedEntropyBound μ q s hs hm P hP n).trans
      (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
  have hsub : Tendsto (fun n : ℕ => (q : ℕ) * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by
      simpa only [id_eq, one_mul] using (Nat.mul_le_mul_right n (show 1 ≤ (q : ℕ) from q.pos)))
      tendsto_id
  have hlimσ : Tendsto (fun n : ℕ => Hσ n / (n : ℝ)) atTop (𝓝 0) := by
    rw [← hzσ]
    exact ComplexShiftLimits.entropyRateTendsto σ hσ
  have hlim : Tendsto
      (fun n : ℕ => ((q : ℕ) : ℝ)^2 * (Hσ ((q : ℕ) * n) / (((q : ℕ) * n : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (tendsto_const_nhds.mul (hlimσ.comp hsub))
  refine le_antisymm (le_of_tendsto_of_tendsto
    (ComplexShiftLimits.entropyRateTendsto ρ hρ) hlim ?_) (entropyRate_nonneg ρ)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change Hρ n / (n : ℝ) ≤
    ((q : ℕ) : ℝ)^2 * (Hσ ((q : ℕ) * n) / (((q : ℕ) * n : ℕ) : ℝ))
  refine (div_le_div_of_nonneg_right (hbound n) (Nat.cast_nonneg _)).trans_eq ?_
  have hq : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  field_simp

theorem zeroBlockEntropy : ZeroBlockEntropy := by
  intro A _ μ q s hs hm hμ hInv hz
  dsimp only
  have hstat := stationaryConditioned μ q hs (by simp [hm]) hμ hInv
  refine ⟨hstat, ?_⟩
  have hzero : shiftEntropy ((conditioned μ s (by simp [hm])).map (group q)) = 0 := by
    apply le_antisymm ?_ bot_le
    apply iSup_le
    intro b
    apply iSup_le
    intro P
    change ENNReal.ofReal (entropyRate
      (((conditioned μ s (by simp [hm])).map (group q)).map (pathCoding P.val))) ≤ 0
    rw [entropyRateOfBlockTest μ q s hs hm hμ hInv hz b P.val P.property, ENNReal.ofReal_zero]
  exact ⟨hzero, (ComplexShiftLimits.shiftEntropyEqProcessEntropy _ hstat).symm.trans hzero⟩

private theorem observed_postcomp {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure Ω) (X : Ω → Path A)
    (f : Path A → Path B) (g : Path B → Path A) (hf : Measurable f) (hg : Measurable g)
    (h : Function.LeftInverse g f) :
    observedField μ (f ∘ X) univ = observedField μ X univ := by
  rw [observed_all, observed_all]
  congr 1
  apply le_antisymm
  · exact (hf.comp (measurable_iff_comap_le.mpr le_rfl :
      Measurable[MeasurableSpace.comap X inferInstance] X)).comap_le
  · have he : g ∘ f ∘ X = X := funext fun x => h (X x)
    have hh := (hg.comp (measurable_iff_comap_le.mpr le_rfl :
      Measurable[MeasurableSpace.comap (f ∘ X) inferInstance] (f ∘ X))).comap_le
    rwa [he] at hh

private theorem lawUnderConditioning {Ω A D : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace D]
    (μ : ProbabilityMeasure Ω) (B : Ω → Path A) (hB : Measurable B)
    {s : Set (Path A)} (hs : MeasurableSet s) (hm : μ.toMeasure (B ⁻¹' s) ≠ 0)
    {Y : Ω → D} (hY : Measurable Y) {k : Ω → ProbabilityMeasure D}
    (hk : IsConditionalLaw μ.toMeasure (observedField μ.toMeasure B univ) Y k) :
    let ν := @ProbabilityTheory.cond Ω mΩ μ.toMeasure (B ⁻¹' s)
    IsConditionalLaw ν (observedField ν B univ) Y k := by
  dsimp only
  let G := observedField μ.toMeasure B univ
  let : MeasurableSpace Ω := mΩ
  let ν := @ProbabilityTheory.cond Ω mΩ μ.toMeasure (B ⁻¹' s)
  have hGs : MeasurableSet[G] (B ⁻¹' s) := by
    change MeasurableSet[observedField μ.toMeasure B univ] _
    rw [observed_all]
    exact le_eventuallyMeasurableSpace _ ⟨s, hs, rfl⟩
  let d : Ω → ℝ≥0∞ := (B ⁻¹' s).indicator (fun _ => (μ.toMeasure (B ⁻¹' s))⁻¹)
  have hd : Measurable[G] d := measurable_const.indicator hGs
  have hdν : μ.toMeasure.withDensity d = ν := by
    change μ.toMeasure.withDensity ((B ⁻¹' s).indicator (fun _ => (μ.toMeasure (B ⁻¹' s))⁻¹)) = ν
    rw [withDensity_indicator (hB hs), withDensity_const]
    rfl
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hm
  have hd' : EventuallyMeasurable G (ae μ.toMeasure) d :=
    Measurable.eventuallyMeasurable hd
  have hprob : IsProbabilityMeasure (μ.toMeasure.withDensity d) := by rw [hdν]; infer_instance
  have h := ConditionalCopies.densityInvariance μ.toMeasure G
    (observed_le_completion (P := μ.toMeasure) hB univ) Y k hY.nullMeasurable
    hk d hd' hprob
  rw [hdν] at h
  have hac : ν ≪ μ.toMeasure := cond_absolutelyContinuous
  have hle : G ≤ observedField ν B univ := by
    rintro t ⟨v, hv, he⟩
    exact ⟨v, hv, hac.ae_eq he⟩
  refine ⟨h.1.mono hle le_rfl, fun U hU t ht => ?_⟩
  obtain ⟨v, hv, htv⟩ := ht
  have hvG : MeasurableSet[G] v := le_eventuallyMeasurableSpace _ hv
  have he : t =ᵐ[ν.completion] v := htv
  exact (setLIntegral_congr he).trans ((h.2 U hU v hvG).trans
    (measure_congr (he.symm.inter EventuallyEq.rfl)))

theorem conditionalProducts : ConditionalProducts := by
  intro A E _ _ _ _ μ K q s hs hm hInv hprod
  dsimp only
  obtain ⟨hμ, hzero, _, hfinite⟩ := hprod
  let B : Path (A × E) → Path A := background
  let η := conditioned μ (B ⁻¹' s) (by simp [B, hm])
  let ν := η.map (group q)
  let marg := firstProcessMarginal μ
  have hB : Measurable B :=
    measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
  have hbPres : MeasurePreserving B (μ : Measure (Path (A × E))) (marg : Measure (Path A)) :=
    ⟨hB, rfl⟩
  have hbStat : Stationary marg :=
    (ShiftLimits.stationary_iff_measurePreserving _).2
      (hbPres.of_semiconj ((ShiftLimits.stationary_iff_measurePreserving μ).1 hμ)
        (fun _ => rfl) ShiftLimits.measurable_shift)
  have hm' : (marg : Measure (Path A)) s = ((q : ℕ) : ℝ≥0∞)⁻¹ :=
    (hbPres.measure_preimage hs.nullMeasurableSet).symm.trans hm
  have hInv' : (advance q ⁻¹' s) =ᵐ[(marg : Measure (Path A))] s := by
    rw [← hbPres.map_eq]
    have ha : Measurable (advance q : Path A → Path A) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply (j + (q : ℕ))
    have hmeas : MeasurableSet {z : Path A | (z ∈ advance q ⁻¹' s) ↔ z ∈ s} :=
      (((ha hs).mem).iff hs.mem).setOf
    have hh := (ae_map_iff hB.aemeasurable hmeas).2 (hInv.mono fun _ hx => Iff.of_eq hx)
    exact hh.mono fun _ hx => propext hx
  have hν := stationaryConditioned μ q (hB hs) (by simpa only [B, hm] using
    (show ((q : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 by simp)) hμ hInv
  have hBB : Measurable (blockBackground (A := A) (E := E) (q := q)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun r =>
      measurable_fst.comp ((measurable_pi_apply r).comp (measurable_pi_apply j))
  have hMarg : ν.map (blockBackground (q := q)) =
      (conditioned marg s (by simp [hm'])).map (group q) := by
    apply Subtype.ext
    change Measure.map (blockBackground (A := A) (E := E) (q := q))
        (Measure.map (group q) η.toMeasure) =
      Measure.map (group q) (ProbabilityTheory.cond (marg : Measure _) s)
    rw [Measure.map_map hBB (measurableGroup q)]
    change Measure.map (group q ∘ B) η.toMeasure = _
    rw [← Measure.map_map (measurableGroup q) hB]
    congr 1
    change Measure.map B (ProbabilityTheory.cond (μ : Measure _) (B ⁻¹' s)) =
      ProbabilityTheory.cond (marg : Measure _) s
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hB.aemeasurable,
      (hbPres.restrict_preimage hs).map_eq, hbPres.measure_preimage hs.nullMeasurableSet]
  have hBzero : processEntropy (ν.map (blockBackground (q := q))) = 0 := by
    rw [hMarg]
    exact (zeroBlockEntropy marg q s hs hm' hbStat hInv' hzero).2.2
  refine ⟨hν, hBzero, fun J => ?_⟩
  let Y : Path (A × E) → (J → E) := fun x i => (x i).2
  have hY : Measurable Y :=
    measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply (i : ℤ))
  have hk := lawUnderConditioning μ B hB hs (by simp [B, hm]) hY (hfinite J)
  have hgrp : MeasurePreserving (groupingEquiv q : Path (A × E) ≃ᵐ _) η.toMeasure ν.toMeasure :=
    ⟨measurableGroup q, rfl⟩
  have hF : MeasurePreserving (ungroup q) ν.toMeasure η.toMeasure :=
    hgrp.symm (groupingEquiv q)
  have hfinal := (transportLaw hF hB hY hk.1).2 hk
  have hfield : observedField (ν : Measure _) blockBackground univ =
      observedField (ν : Measure _) (B ∘ ungroup q) univ := by
    have he : (group q ∘ B ∘ ungroup q) = blockBackground := by
      funext x j r
      exact congrArg Prod.fst (congrFun (congrFun (group_ungroup q x) j) r)
    rw [← he]
    exact observed_postcomp _ _ _ _ (measurableGroup q) (measurableUngroup q) (ungroup_group q)
  rw [hfield]
  exact hfinal

theorem completedConditionalProducts : CompletedConditionalProducts := by
  intro A E _ _ _ _ μ K q s hs hm hInv hprod
  rw [observed_all] at hs
  obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := hs
  let t := (background (A := A) (E := E)) ⁻¹' u
  have hst : s =ᵐ[(μ : Measure (Path (A × E)))] t := he
  have hmt : (μ : Measure (Path (A × E))) t = ((q : ℕ) : ℝ≥0∞)⁻¹ :=
    (measure_congr hst).symm.trans hm
  have hpres : MeasurePreserving (advance q) (μ : Measure (Path (A × E))) μ :=
    measurePreserving_translate μ hprod.1 (q : ℕ)
  have hpre : (advance q ⁻¹' s) =ᵐ[(μ : Measure (Path (A × E)))] (advance q ⁻¹' t) :=
    hpres.quasiMeasurePreserving.ae hst
  have hInvt := hpre.symm.trans (hInv.trans hst)
  have hsame : conditioned μ s (by simp [hm]) = conditioned μ t (by simp [hmt]) := by
    apply Subtype.ext
    change ProbabilityTheory.cond (μ : Measure (Path (A × E))) s =
      ProbabilityTheory.cond (μ : Measure (Path (A × E))) t
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hst,
      Measure.restrict_congr_set hst]
  dsimp only
  rw [hsame]
  exact conditionalProducts μ K q u hu hmt hInvt hprod

end
end ArithmeticShiftLaws.BlockCondition
