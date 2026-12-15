import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRecenter
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Floor
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace OrdinaryV89.CodingRecenter

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
  CodingVersionsSpec CodingInvariantSpec CodingTransportSpec CodingRecenterSpec

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}

private theorem fractMeasurePreserving (c : ℝ) :
    MeasurePreserving (fun t : ℝ => Int.fract (t + c)) offsetLaw offsetLaw := by
  let q : ℝ → UnitAddCircle := fun t => (t : UnitAddCircle)
  let r : UnitAddCircle → ℝ := fun t => (AddCircle.equivIco 1 0 t).val
  have hq : MeasurePreserving q offsetLaw volume := by
    have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
    rw [zero_add, ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at h
    exact h
  have hrm : Measurable r :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hre (t : ℝ) : r (q t) = Int.fract t := by
    change (AddCircle.equivIco (1 : ℝ) 0 (QuotientAddGroup.mk t)).val = _
    rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one]
  have hr : MeasurePreserving r volume offsetLaw := by
    refine ⟨hrm, ?_⟩
    rw [← hq.map_eq, Measure.map_map hrm hq.measurable]
    exact (Measure.map_congr (by
      filter_upwards [CodingRisk.offsetLaw_ae_mem] with t ht
      exact (hre t).trans (Int.fract_eq_self.mpr ht))).trans Measure.map_id
  have ha : MeasurePreserving (fun t : UnitAddCircle => t + q c) volume volume :=
    measurePreserving_add_right volume (q c)
  convert (hr.comp (ha.comp hq)) using 1
  ext t
  change Int.fract (t + c) = r (q t + q c)
  rw [← AddCircle.coe_add]
  exact (hre (t + c)).symm

theorem jointLaw : JointLaw := by
  intro Ω mΩ B mB P ν hν H i
  letI := P.probability unitCutoff
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  let g (x : Ω) (p : B × ℝ) := (p.1, Int.fract (p.2 + offsetIncrement P H i x))
  have hgm : Measurable (uncurry g) := by
    exact (measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).add
        (measurable_const.div (measurable_const.mul
          (P.measurable_u.comp measurable_fst)))).fract
  have hg (x : Ω) : MeasurePreserving (g x) (ν.prod offsetLaw) (ν.prod offsetLaw) :=
    (MeasurePreserving.id ν).prod (fractMeasurePreserving (offsetIncrement P H i x))
  exact ((CodingObservable.shift_preserves P (i : ℤ)).1 unitCutoff).skew_product hgm
    (Eventually.of_forall fun x => (hg x).map_eq)

private theorem shift_nat (P : PrefixModel Ω) (i : ℕ) :
    shift P (i : ℤ) = (P.S : Ω → Ω)^[i] := by
  simp [shift, zpow_natCast, Equiv.Perm.coe_pow]

private theorem u_shift_nat (P : PrefixModel Ω) (i : ℕ) (x : Ω) :
    P.u (shift P (i : ℤ) x) = P.u x := by
  rw [shift_nat]
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', P.shift_u, ih]

private theorem z_shift_nat (P : PrefixModel Ω) (i : ℕ) (x : Ω) :
    P.z (shift P (i : ℤ) x) = P.z x + (i : ProfiniteInt) := by
  rw [shift_nat]
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', P.shift_z, ih, Nat.cast_succ, add_assoc]

private theorem shift_dilate (P : PrefixModel Ω) (a : ℕ+) (i : ℕ) (x : Ω) :
    shift P ((i : ℤ) * (a.val : ℤ)) (P.D a x) = P.D a (shift P (i : ℤ) x) := by
  have hh : Semiconj (P.D a) (P.S : Ω → Ω) ((P.S : Ω → Ω)^[a.val]) :=
    fun x => congrFun (P.dilate_shift a) x
  rw [← Int.natCast_mul, shift_nat, shift_nat, Nat.mul_comm, Function.iterate_mul]
  exact (hh.iterate_right i x).symm

theorem windowTranslation : WindowTranslation := by
  intro Ω mΩ P H C a i w x ξ hH hu hξ hwrap
  classical
  let y := P.D a x
  let k : ℤ := (i : ℤ) * (a.val : ℤ)
  let y' := shift P k y
  let ξ' := Int.fract (ξ + offsetIncrement P H i x)
  have hlen : 0 < (H : ℝ) * P.u x := mul_pos (Nat.cast_pos.mpr hH) hu
  have hf : ξ' = ξ + offsetIncrement P H i x :=
    Int.fract_eq_self.mpr ⟨add_nonneg hξ.1 (div_nonneg (Nat.cast_nonneg _) hlen.le),
      lt_of_not_ge hwrap⟩
  have hky : k = ((i * a.val : ℕ) : ℤ) := by simp [k]
  have huy : P.u y' = P.u y := by
    dsimp [y']
    rw [hky, u_shift_nat]
  have hzy : P.z y' = P.z y + (k : ProfiniteInt) := by
    dsimp [y']
    rw [hky, z_shift_nat]
    simp
  have htrans : (H : ℝ) * P.u y * offsetIncrement P H i x = (k : ℝ) := by
    dsimp [y, offsetIncrement, k]
    rw [P.dilate_u]
    push_cast
    field_simp
  have hw (j : ℤ) : j ∈ window P H y' ξ' ↔ j + k ∈ window P H y ξ := by
    rw [CodingRisk.mem_window, CodingRisk.mem_window, huy, hf, Int.cast_add]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith only [h₁, h₂, htrans]
  have hs (j : ℤ) : positionScore P H C w y' j = positionScore P H C w y (j + k) := by
    unfold positionScore
    rw [hzy, Int.cast_add]
    congr 1
    abel
  have hg (s : ℝ) (j : ℤ) :
      j ∈ scoreGroup P H C w y' ξ' s ↔ j + k ∈ scoreGroup P H C w y ξ s := by
    simp only [scoreGroup, Finset.mem_filter, hw, hs]
  refine ⟨shift_dilate P a i x, hw, hs, hg, ?_, ?_, ?_⟩
  · intro s j
    change j ∈ revealedIndices P H C w y' ξ' s ↔ j + k ∈ revealedIndices P H C w y ξ s
    simp only [revealedIndices, Finset.mem_filter, hw, hs]
  · change orderedScores P H C w y' ξ' = orderedScores P H C w y ξ
    have hlev : scoreLevels P H C w y' ξ' = scoreLevels P H C w y ξ := by
      ext s
      simp only [scoreLevels, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j + k, (hw j).mp hj, (hs j).symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j - k, (hw (j - k)).mpr (by simpa using hj), by simpa using hs (j - k)⟩
    simp only [orderedScores, hlev]
  · intro s
    change groupPrimes P H C w y' ξ' s = groupPrimes P H C w y ξ s
    unfold groupPrimes
    by_cases h : (scoreGroup P H C w y' ξ' s).Nonempty
    · let j := (scoreGroup P H C w y' ξ' s).min' h
      have hj : j ∈ scoreGroup P H C w y' ξ' s := Finset.min'_mem _ _
      have hj' := (hg s j).mp hj
      have h' : (scoreGroup P H C w y ξ s).Nonempty := ⟨_, hj'⟩
      rw [dite_eq_left h, dite_eq_left h']
      have hmin : (scoreGroup P H C w y ξ s).min' h' = j + k := by
        refine le_antisymm (Finset.min'_le _ _ hj') ?_
        let l := (scoreGroup P H C w y ξ s).min' h'
        have hl : l ∈ scoreGroup P H C w y ξ s := Finset.min'_mem _ _
        have hlj : l - k ∈ scoreGroup P H C w y' ξ' s :=
          (hg s (l - k)).mpr (by simpa using hl)
        have hle : j ≤ l - k := Finset.min'_le _ _ hlj
        change j + k ≤ l
        omega
      ext p
      simp only [Finset.mem_filter, hmin, hzy, Int.cast_add]
      rw [add_assoc, add_comm (k : ProfiniteInt)]
    · have h' : ¬ (scoreGroup P H C w y ξ s).Nonempty := by
        rintro ⟨j, hj⟩
        exact h ⟨j - k, (hg s (j - k)).mpr (by simpa using hj)⟩
      rw [dite_eq_right h, dite_eq_right h']

private theorem measurable_increment (P : PrefixModel Ω) (H i : ℕ) :
    Measurable (offsetIncrement P H i) :=
  measurable_const.div (measurable_const.mul P.measurable_u)

private theorem offset_tail (r : ℝ) :
    offsetLaw {ξ | 1 ≤ ξ + r} = ENNReal.ofReal (min 1 r) := by
  have hm : MeasurableSet {ξ : ℝ | 1 ≤ ξ + r} :=
    measurableSet_le measurable_const (measurable_id.add_const r)
  rw [offsetLaw, Measure.restrict_apply hm]
  have he : {ξ : ℝ | 1 ≤ ξ + r} ∩ Ico 0 1 = Ico (max 0 (1 - r)) 1 := by
    ext ξ
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ico, max_le_iff]
    constructor
    · intro h
      exact ⟨⟨h.2.1, by linarith [h.1]⟩, h.2.2⟩
    · intro h
      exact ⟨by linarith [h.1.2], h.1.1, h.2⟩
  rw [he, Real.volume_Ico]
  congr 1
  rcases le_total r 1 with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), min_eq_right h]
    ring
  · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left h, sub_zero]

private theorem unit_time (P : PrefixModel Ω) :
    (P.M unitCutoff).map P.u = volume.restrict (Ioc 0 1) := by
  let f := fun x => (P.u x, P.z x)
  have hm : Measurable f := P.measurable_u.prodMk P.measurable_z
  letI : IsProbabilityMeasure ProfiniteInt.haar := ProfiniteInt.haar_probability
  change Measure.map (Prod.fst ∘ f) _ = _
  rw [← Measure.map_map measurable_fst hm, P.joint_law, Measure.map_fst_prod]
  rw [measure_univ, one_smul]
  simp [uniformPrefix, unitCutoff, ProbabilityTheory.cond, Real.volume_Ioc]

private theorem wrap_integrated (P : PrefixModel Ω) (H n i : ℕ) (hH : 0 < H) (hi : i < n) :
    (∫⁻ x, offsetLaw {ξ | wrap P H i x ξ} ∂P.M unitCutoff) ≤ wrapBound H n := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (min 1 (offsetIncrement P H n x)) ∂P.M unitCutoff := by
      apply lintegral_mono_ae
      filter_upwards [CodingRisk.prefix_ae_u_pos P unitCutoff] with x hx
      have hd := mul_pos (show 0 < (H : ℝ) from Nat.cast_pos.mpr hH) hx
      simp only [wrap, offsetIncrement]
      rw [offset_tail ((i : ℝ) / ((H : ℝ) * P.u x))]
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.le) hd.le))
    _ = wrapBound H n := by
      have hm : Measurable fun u : ℝ => ENNReal.ofReal (min 1 ((n : ℝ) / ((H : ℝ) * u))) := by
        fun_prop
      rw [wrapBound, ← unit_time P, lintegral_map hm P.measurable_u]
      rfl

theorem wrapProbability : WrapBound := by
  intro Ω mΩ P H n i hH hi
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  have hm : MeasurableSet {X : Ω × ℝ | wrap P H i X.1 X.2} :=
    measurableSet_le measurable_const
      (measurable_snd.add ((measurable_increment P H i).comp measurable_fst))
  rw [Measure.prod_apply hm]
  exact wrap_integrated P H n i hH hi

theorem weightedWrapProbability : WeightedWrapBound := by
  intro Ω mΩ B K mB mK P ν κ hν hκ H n i W hH hi hW hmean
  classical
  letI : IsProbabilityMeasure offsetLaw := CodingRisk.offsetLaw_probability
  let μ := P.M unitCutoff
  let E : Set ((Ω × B) × K × ℝ) := {X | wrap P H i X.1.1 X.2.2}
  let f : (Ω × B) × K × ℝ → ℝ≥0∞ := E.indicator (fun X => W X.1 X.2.1)
  have hE : MeasurableSet E := measurableSet_le measurable_const
    ((measurable_snd.comp measurable_snd).add
      ((measurable_increment P H i).comp (measurable_fst.comp measurable_fst)))
  have hf : Measurable f :=
    (hW.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).indicator hE
  change (∫⁻ X, f X ∂(μ.prod ν).prod (κ.prod offsetLaw)) ≤ _
  rw [lintegral_prod f hf.aemeasurable]
  have hsec (x : Ω × B) : MeasurableSet {ξ | wrap P H i x.1 ξ} :=
    measurableSet_le measurable_const (measurable_id.add_const _)
  have heq : (fun x : Ω × B => ∫⁻ Z, f (x, Z) ∂κ.prod offsetLaw) =ᵐ[μ.prod ν]
      fun x => offsetLaw {ξ | wrap P H i x.1 ξ} := by
    filter_upwards [hmean] with x hx
    have hWₓ : Measurable (W x) := hW.comp measurable_prodMk_left
    rw [show (fun Z : K × ℝ => f (x, Z)) =
        fun Z => W x Z.1 * ({ξ | wrap P H i x.1 ξ} : Set ℝ).indicator (fun _ => 1) Z.2 by
          funext Z
          by_cases h : wrap P H i x.1 Z.2 <;> simp [f, E, h]]
    rw [lintegral_prod_mul hWₓ.aemeasurable
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hsec x)).aemeasurable,
      hx, one_mul, lintegral_indicator (hsec x)]
    simp
  rw [lintegral_congr_ae heq]
  have hm : Measurable fun x => offsetLaw {ξ | wrap P H i x ξ} :=
    measurable_measure_prodMk_left
      (measurableSet_le measurable_const
        (measurable_snd.add ((measurable_increment P H i).comp measurable_fst)))
  have hfst : MeasurePreserving (Prod.fst : Ω × B → Ω) (μ.prod ν) μ :=
    ⟨measurable_fst, by simp⟩
  rw [hfst.lintegral_comp hm]
  exact wrap_integrated P H n i hH hi

theorem wrapLimit : WrapLimit := by
  intro n
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hvol : μ univ = 1 := by simp [μ, Real.volume_Ioc]
  have hl : ∀ᵐ u ∂μ,
      Tendsto (fun H : ℕ => ENNReal.ofReal (min 1 ((n : ℝ) / ((H : ℝ) * u)))) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    have hd := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hu.1
    have ht : Tendsto (fun H : ℕ => (n : ℝ) / ((H : ℝ) * u)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd
    have hc : Continuous (fun t : ℝ => ENNReal.ofReal (min 1 t)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.min continuous_id)
    simpa [Function.comp_def] using (hc.continuousAt.tendsto.comp ht)
  have hm (H : ℕ) : Measurable fun u : ℝ =>
      ENNReal.ofReal (min 1 ((n : ℝ) / ((H : ℝ) * u))) := by fun_prop
  have hf : (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ) ≠ ⊤ := by simp [hvol]
  simpa [wrapBound, μ] using
    tendsto_lintegral_of_dominated_convergence (μ := μ) (fun _ => 1) hm
      (fun H => Eventually.of_forall fun u => by
        simp) hf hl

private theorem condExp_comp {X Y : Type*} {mX : MeasurableSpace X}
    {mY : MeasurableSpace Y} {μ : @Measure X mX} {ν : @Measure Y mY}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → Y} (hf : MeasurePreserving f μ ν) {J : MeasurableSpace Y}
    (hJ : J ≤ mY) {g : Y → ℝ} (hg : Integrable g ν) :
    ν[g | J] ∘ f =ᵐ[μ] μ[g ∘ f | J.comap f] := by
  letI : MeasurableSpace Y := mY
  letI : MeasurableSpace X := mX
  have hle : J.comap f ≤ mX := (MeasurableSpace.comap_mono hJ).trans
    (@Measurable.comap_le X Y mX mY f hf.measurable)
  have hInt := hf.integrable_comp_of_integrable (integrable_condExp (μ := ν) (m := J) (f := g))
  refine ae_eq_condExp_of_forall_setIntegral_eq hle (hf.integrable_comp_of_integrable hg)
    (fun _ _ _ => hInt.integrableOn) ?_ ?_
  · rintro A ⟨B, hB, rfl⟩ _
    have h (q : Y → ℝ) (hq : AEStronglyMeasurable q ν) :
        ∫ y in B, q y ∂ν = ∫ x in f ⁻¹' B, q (f x) ∂μ := by
      have hqm : AEStronglyMeasurable q (μ.map f) := hf.map_eq.symm ▸ hq
      have h' := setIntegral_map (hJ B hB) hqm hf.measurable.aemeasurable
      rwa [hf.map_eq] at h' 
    calc
      _ = ∫ y in B, ν[g | J] y ∂ν :=
        (h _ integrable_condExp.aestronglyMeasurable).symm
      _ = ∫ y in B, g y ∂ν := setIntegral_condExp hJ hg hB
      _ = _ := h _ hg.aestronglyMeasurable
  · exact (stronglyMeasurable_condExp.measurable.comp (comap_measurable f)).stronglyMeasurable.aestronglyMeasurable

private abbrev completionSpace (ρ : Measure Ω) : MeasurableSpace Ω :=
  inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω ρ))

private def completeOn (ρ μ : Measure Ω) (h : μ ≪ ρ) :
    @Measure Ω (completionSpace ρ) :=
  μ.completion.trim (fun _ ⟨B, hB, he⟩ => ⟨B, hB, h.ae_le he⟩)

private theorem completeOn_apply {ρ μ : Measure Ω} (h : μ ≪ ρ) {A : Set Ω}
    (hA : MeasurableSet[completionSpace ρ] A) : completeOn ρ μ h A = μ A :=
  trim_measurableSet_eq _ hA

private theorem completedPreserving {μ ν ρ : Measure Ω} {f : Ω → Ω}
    (hf : MeasurePreserving f μ ν) (hρ : QuasiMeasurePreserving f ρ ρ)
    {hμ : μ ≪ ρ} {hν : ν ≪ ρ} :
    @MeasurePreserving Ω Ω (completionSpace ρ) (completionSpace ρ) f
      (completeOn ρ μ hμ) (completeOn ρ ν hν) := by
  have hm : Measurable[completionSpace ρ, completionSpace ρ] f := by
    rintro A ⟨B, hB, h⟩
    exact ⟨f ⁻¹' B, hf.measurable hB, hρ.ae h⟩
  refine @MeasurePreserving.mk Ω Ω (completionSpace ρ) (completionSpace ρ)
    f _ _ hm ?_
  apply @Measure.ext Ω (completionSpace ρ)
  intro A hA
  rw [@Measure.map_apply Ω Ω (completionSpace ρ) (completionSpace ρ) _ _ hm A hA,
    completeOn_apply hμ (hm hA), completeOn_apply hν hA]
  have hAn : NullMeasurableSet A ρ := hA
  rw [← hf.map_eq]
  exact (Measure.map_apply₀ hf.measurable.aemeasurable
    (hf.map_eq.symm ▸ hAn.mono_ac hν)).symm

private theorem letter_shift (O : Observable P) (j k : ℤ) :
    letter O j ∘ shift P k = letter O (j + k) := by
  funext x
  simp only [letter, shift, Function.comp_apply, zpow_add, Equiv.Perm.mul_apply]

private theorem shiftedInformation (O : Observable P) (H : ℕ) (A : Finset ℤ) (k : ℤ) :
    (finiteInformation O H (A.map (Equiv.subRight k).toEmbedding)).comap (shift P k) =
      finiteInformation O H A := by
  classical
  simp only [finiteInformation, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, letter_shift]
  have hI : (initial P H).comap (shift P k) = initial P H :=
    (CodingTransport.shiftInformation P.toPrefixData k (H : ℝ)).2
  rw [hI]
  congr 1
  apply le_antisymm
  · refine iSup_le fun j => ?_
    obtain ⟨l, hl, he⟩ := Finset.mem_map.mp j.property
    have hj : j.val + k = l := by
      change l - k = j.val at he
      omega
    rw [hj]
    exact le_iSup (fun i : A => MeasurableSpace.comap (letter O i.val) inferInstance) ⟨l, hl⟩
  · refine iSup_le fun j => ?_
    let l : A.map (Equiv.subRight k).toEmbedding := ⟨j.val - k,
      Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩
    have h := le_iSup (fun i : A.map (Equiv.subRight k).toEmbedding =>
      MeasurableSpace.comap (letter O (i.val + k)) inferInstance) l
    simpa [l] using h

open private referenceProbability letter_memLp from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

theorem shiftRisk : ShiftRisk := by
  intro Ω mΩ P O H k
  letI : IsProbabilityMeasure (reference P) := referenceProbability P
  have hm : @MeasurePreserving Ω Ω P.toPrefixData.completedSpace P.toPrefixData.completedSpace
      (shift P k) (reference P) (reference P) := by
    have hp := (CodingObservable.shift_preserves P k).2
    have hc := completedPreserving hp hp.quasiMeasurePreserving
      (hμ := Measure.AbsolutelyContinuous.rfl) (hν := Measure.AbsolutelyContinuous.rfl)
    change @MeasurePreserving Ω Ω P.toPrefixData.completedSpace P.toPrefixData.completedSpace
      (shift P k) ((reference P).trim le_rfl) ((reference P).trim le_rfl) at hc
    have htrim : (reference P).trim le_rfl = reference P := @trim_eq_self Ω P.toPrefixData.completedSpace (reference P)
    exact htrim ▸ hc
  apply ae_all_iff.2
  intro A
  let B := A.map (Equiv.subRight k).toEmbedding
  have hPred := condExp_comp hm (CodingRisk.finiteInformation_le_completed O H B)
    ((letter_memLp O 0).integrable (by norm_num))
  have hPred' :
      finitePrediction O H 0 B ∘ shift P k =ᵐ[reference P] finitePrediction O H k A := by
    change (reference P)[letter O 0 | finiteInformation O H B] ∘ shift P k
      =ᵐ[reference P] (reference P)[letter O 0 ∘ shift P k |
        (finiteInformation O H B).comap (shift P k)] at hPred
    rw [show (finiteInformation O H B).comap (shift P k) = finiteInformation O H A
      from shiftedInformation O H A k, letter_shift, zero_add] at hPred
    exact hPred
  have hRisk := condExp_comp hm (CodingModel.information_le_completed P.toPrefixData H)
    (CodingRisk.integrable_finitePrediction_error O H 0 B)
  have hI : (initial P H).comap (shift P k) = initial P H :=
    (CodingTransport.shiftInformation P.toPrefixData k (H : ℝ)).2
  rw [hI] at hRisk
  have hErr : (fun y => (letter O 0 y - finitePrediction O H 0 B y) ^ 2) ∘ shift P k
      =ᵐ[reference P] fun y => (letter O k y - finitePrediction O H k A y) ^ 2 := by
    filter_upwards [hPred'] with y hy
    have hl := congrFun (letter_shift O 0 k) y
    simp only [Function.comp_apply, zero_add] at hl hy ⊢
    rw [hl, hy]
  exact (hRisk.trans (condExp_congr_ae hErr)).symm

theorem recenteredRisk : RecenteredRisk := by
  intro Ω mΩ P O H a i hH
  classical
  let k : ℤ := (i : ℤ) * (a.val : ℤ)
  have hn := CodingObservable.dilation_nonsingular P a
  have he := (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff).ae_le
    (hn.ae (shiftRisk O H k))
  filter_upwards [he, CodingRisk.prefix_ae_u_pos P unitCutoff] with x hx hu C w ξ hξ hwrap
  let y := P.D a x
  let y' := shift P k y
  let ξ' := Int.fract (ξ + offsetIncrement P H i x)
  have hw := windowTranslation P H C a i w x ξ hH hu hξ hwrap
  dsimp only
  intro s
  let A := revealedIndices P H C w y ξ s
  let B := (window P H y ξ).filter fun j => s < positionScore P H C w y j
  have translate {U V : Finset ℤ} (h : ∀ j, j ∈ V ↔ j + k ∈ U) :
      U.map (Equiv.subRight k).toEmbedding = V := by
    ext j
    rw [h, Finset.mem_map]
    constructor
    · rintro ⟨l, hl, he⟩
      change l - k = j at he
      rwa [show j + k = l by omega]
    · exact fun hj => ⟨j + k, hj, by simp⟩
  have hA := translate (hw.2.2.2.2.1 s)
  have hwin (j : ℤ) : j ∈ window P H y' ξ' ↔ j + k ∈ window P H y ξ := hw.2.1 j
  have hscore (j : ℤ) : positionScore P H C w y' j = positionScore P H C w y (j + k) :=
    hw.2.2.1 j
  have hB : B.map (Equiv.subRight k).toEmbedding =
      (window P H y' ξ').filter (fun j => s < positionScore P H C w y' j) :=
    translate (fun j => by simp only [B, Finset.mem_filter, hwin j, hscore j])
  have h₁ := hx A
  have h₂ := hx B
  change finiteRisk O H k A y = _ at h₁
  change finiteRisk O H k B y = _ at h₂
  rw [hA] at h₁
  rw [hB] at h₂
  exact ⟨h₁, congrArg₂ (· - ·) h₂ h₁⟩

private theorem condExp_enlarge {X : Type*} {mX : MeasurableSpace X}
    {μ : @Measure X mX} [IsFiniteMeasure μ] {J F : MeasurableSpace X}
    (hJF : J ≤ F) (hF : F ≤ mX)
    (hsets : ∀ A, MeasurableSet[F] A → ∃ B, MeasurableSet[J] B ∧ A =ᵐ[μ] B)
    {g : X → ℝ} (hg : Integrable g μ) :
    μ[g | J] =ᵐ[μ] μ[g | F] := by
  letI : MeasurableSpace X := mX
  refine ae_eq_condExp_of_forall_setIntegral_eq hF hg
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.mono hJF).aestronglyMeasurable
  intro A hA _
  obtain ⟨B, hB, he⟩ := hsets A hA
  rw [setIntegral_congr_set he, setIntegral_congr_set (f := g) he,
    setIntegral_condExp (hJF.trans hF) hg hB]

private theorem condExp_cut {X : Type*} {mX J : MeasurableSpace X}
    {μ : @Measure X mX} [IsFiniteMeasure μ] {E : Set X} (hJ : J ≤ mX)
    (hE : MeasurableSet[J] E) {c : ℝ≥0∞} (hc : c ≠ ∞)
    {g : X → ℝ} (hg : Integrable g μ) :
    μ[g | J] =ᵐ[c • μ.restrict E] (c • μ.restrict E)[g | J] := by
  letI : MeasurableSpace X := mX
  haveI : IsFiniteMeasure (c • μ.restrict E) := ⟨by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq hJ (hg.restrict.smul_measure hc)
    (fun _ _ _ => (integrable_condExp.restrict.smul_measure hc).integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro A hA _
  simp only [Measure.restrict_smul, Measure.restrict_restrict (hJ A hA), integral_smul_measure]
  rw [setIntegral_condExp hJ hg (hA.inter hE)]

open private closure_sup le_aeClosure from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
open private prefixCompletion prefixCompletion_probability prefixCompletion_apply
  prefixCompletion_ae_iff measurable_tablePrediction tableMean_bound
  abs_le_measurableSet integrable_bounded_error from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

private theorem completedDilation (P : PrefixModel Ω) (a : ℕ+) :
    let t := scaleCutoff a unitCutoff
    let E := P.toPrefixData.phase a
    let c := (P.M t E)⁻¹
    @MeasurePreserving Ω Ω P.toPrefixData.completedSpace P.toPrefixData.completedSpace
      (P.D a) (prefixCompletion P unitCutoff) (c • (prefixCompletion P t).restrict E) := by
  dsimp only
  let t := scaleCutoff a unitCutoff
  let E := P.toPrefixData.phase a
  let ν := ProbabilityTheory.cond (P.M t) E
  let ρ := P.toPrefixData.reference
  letI : MeasurableSpace Ω := mΩ
  have hf : MeasurePreserving (P.D a) (P.M unitCutoff) ν :=
    ⟨P.measurable_D a, P.dilation_law a unitCutoff⟩
  have hν : ν ≪ ρ := hf.map_eq ▸
    ((CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff).map (P.measurable_D a) |>.trans
      (CodingObservable.dilation_nonsingular P a).absolutelyContinuous)
  have h := completedPreserving hf (CodingObservable.dilation_nonsingular P a)
    (hμ := CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff) (hν := hν)
  have heq : (P.M t E)⁻¹ • (prefixCompletion P t).restrict E =
      completeOn ρ ν hν := by
    apply @Measure.ext Ω P.toPrefixData.completedSpace
    intro A hA
    have hE : MeasurableSet[P.toPrefixData.completedSpace] E :=
      (CodingModel.measurable_phase P.toPrefixData a).nullMeasurableSet
    rw [Measure.smul_apply, Measure.restrict_apply (show MeasurableSet[P.toPrefixData.completedSpace] A from hA),
      prefixCompletion_apply P t _ (hA.inter hE), completeOn_apply hν hA]
    change _ = ν A
    unfold ν ProbabilityTheory.cond
    rw [Measure.smul_apply, Measure.restrict_apply₀]
    exact (show NullMeasurableSet A ρ from hA).mono_ac ((Measure.restrict_le_self.absolutelyContinuous).trans
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData t))
  exact heq.symm ▸ h

private theorem dilationClosure (O : Observable P) (H : ℕ) (a : ℕ+) (A : Finset ℤ) :
    (initial P H).comap (P.D a) ≤ initial P H ∧
    initial P H ≤ aeClosure P.toPrefixData.reference ((initial P H).comap (P.D a)) ∧
    (finiteInformation O H A).comap (P.D a) ≤
      initial P H ⊔ ⨆ j : A, MeasurableSpace.comap (letter O j.val ∘ P.D a) inferInstance ∧
    (initial P H ⊔ ⨆ j : A, MeasurableSpace.comap (letter O j.val ∘ P.D a) inferInstance) ≤
      aeClosure P.toPrefixData.reference ((finiteInformation O H A).comap (P.D a)) := by
  let I := @initial Ω mΩ P H
  let D := @PrefixData.D Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P) a
  let L := I.comap D
  letI : MeasurableSpace Ω := mΩ
  let G : MeasurableSpace Ω := ⨆ j : A, MeasurableSpace.comap (letter O j.val ∘ D) inferInstance
  letI : MeasurableSpace Ω := mΩ
  have hc : aeClosure P.toPrefixData.reference L = I :=
    (CodingTransport.dilationInformation P a (H : ℝ)).2.1
  have hL : L ≤ I := hc ▸ le_aeClosure _ _
  have hI : I ≤ aeClosure P.toPrefixData.reference L := hc.symm ▸ le_rfl
  have hJ : (finiteInformation O H A).comap D = L ⊔ G := by
    simp [finiteInformation, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, L, I, G]
  rw [hJ]
  exact ⟨hL, hI, sup_le_sup hL le_rfl,
    (le_aeClosure _ _).trans (closure_sup hI (le_aeClosure _ _))⟩

open private measurable_completed_condExp from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

private theorem prefixPhaseRisk (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ)
    (t : Cutoff) (E : Set Ω) (hE : MeasurableSet[initial P H] E) (c : ℝ≥0∞)
    (hc : c ≠ ∞) :
    let ν := c • (prefixCompletion P t).restrict E
    let g := letter O j
    Integrable g ν ∧
    Integrable (fun y => (g y - ν[g | finiteInformation O H A] y) ^ 2) ν ∧
    finiteRisk O H j A =ᵐ[ν] ν[(fun y => (g y - ν[g | finiteInformation O H A] y) ^ 2) |
      initial P H] := by
  let ν₀ := prefixCompletion P t
  let ν := c • ν₀.restrict E
  letI : IsProbabilityMeasure ν₀ := prefixCompletion_probability P t
  letI : IsFiniteMeasure ν := ⟨by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  let g := letter O j
  let F := finiteInformation O H A
  let I := @initial Ω mΩ P H
  letI : MeasurableSpace Ω := mΩ
  let pred := tablePrediction O H j A
  let f := fun y => (g y - pred y) ^ 2
  have hI := CodingModel.information_le_completed P.toPrefixData H
  have hF := CodingRisk.finiteInformation_le_completed O H A
  have hEF : MeasurableSet[F] E := (le_sup_left : I ≤ F) _ hE
  have hpm : Measurable[P.toPrefixData.completedSpace] pred :=
    (measurable_tablePrediction O H j A).mono hF le_rfl
  have hgm : Measurable[P.toPrefixData.completedSpace] g :=
    (CodingObservable.letter_properties O j).1.measurable'
  have hgb := (CodingObservable.letter_properties O j).2.2
  have hgp : Integrable g ν₀ := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hgb x)
  have hpb : ∀ᵐ x ∂ν₀, |pred x| ≤ 1 :=
    (prefixCompletion_ae_iff P t (abs_le_measurableSet hpm 1)).mpr
      ((CodingModel.prefix_absolutelyContinuous P.toPrefixData t).ae_le
        ((tableMean_bound O H j A).mono fun x hx => hx (pattern O A x)))
  have hfi : Integrable f ν₀ := integrable_bounded_error hgm hpm hgb hpb
  have htab := CodingVersions.tableVersions O H
  have htab' := htab.2.2 t (CodingModel.prefix_absolutelyContinuous P.toPrefixData t)
  have hAbs := CodingModel.prefix_absolutelyContinuous P.toPrefixData t
  have hpred : pred =ᵐ[ν₀] ν₀[g | F] :=
    (prefixCompletion_ae_iff P t (measurableSet_eq_fun hpm
      (measurable_completed_condExp hF g))).mpr
      (htab'.mono fun x hx => (hx j A).2.1)
  have hris : finiteRisk O H j A =ᵐ[ν₀] ν₀[f | I] := by
    have hrf : Measurable[P.toPrefixData.completedSpace] (finiteRisk O H j A) :=
      measurable_completed_condExp hI _
    apply (prefixCompletion_ae_iff P t
      (measurableSet_eq_fun hrf (measurable_completed_condExp hI f))).mpr
    filter_upwards [hAbs.ae_le htab.2.1, htab'] with x hx hx'
    exact (hx j A).2.2.2.symm.trans (hx' j A).2.2
  have hle : ν ≪ ν₀ := Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
  have hi : Integrable g ν := hgp.restrict.smul_measure hc
  have hpν₀ : pred =ᵐ[ν] ν₀[g | F] := hle.ae_le hpred
  have hpν : pred =ᵐ[ν] ν[g | F] :=
    hpν₀.trans (condExp_cut hF hEF hc hgp)
  have herr : f =ᵐ[ν] (fun y => (g y - ν[g | F] y) ^ 2) := by
    filter_upwards [hpν] with y hy
    simp only [f, hy]
  have hrν₀ : finiteRisk O H j A =ᵐ[ν] ν₀[f | I] := hle.ae_le hris
  exact ⟨hi, (hfi.restrict.smul_measure hc).congr herr,
    hrν₀.trans ((condExp_cut hI hE hc hfi).trans (condExp_congr_ae herr))⟩

set_option maxHeartbeats 750000 in
private theorem dilationRisk_fixed (O : Observable P) (H : ℕ) (a : ℕ+) (i : ℕ)
    (hsmooth : ∀ p : Nat.Primes, p.val ∣ a.val → (p.val : ℝ) ≤ H) (A : Finset ℤ) :
    ∀ᵐ x ∂P.M unitCutoff, finiteRisk O H ((i : ℤ) * (a.val : ℤ)) A (P.D a x) =
      downstairsRisk O H a i A (CodingModel.prefix_absolutelyContinuous P.toPrefixData _) x := by
  let Q := P.toPrefixData
  let D := P.D a
  let k : ℤ := (i : ℤ) * (a.val : ℤ)
  let t := scaleCutoff a unitCutoff
  let E := Q.phase a
  let c := (P.M t E)⁻¹
  let μ := prefixCompletion P unitCutoff
  let ν := c • (prefixCompletion P t).restrict E
  let I := @initial Ω mΩ P H
  letI : MeasurableSpace Ω := mΩ
  let F := finiteInformation O H A
  let L := I.comap D
  let J := F.comap D
  letI : MeasurableSpace Ω := mΩ
  let G : MeasurableSpace Ω := I ⊔ ⨆ j : A, MeasurableSpace.comap (letter O j.val ∘ D) inferInstance
  letI : MeasurableSpace Ω := mΩ
  let g := letter O k
  let v := letter O (i : ℤ)
  have hD : @MeasurePreserving Ω Ω Q.completedSpace Q.completedSpace D μ ν :=
    completedDilation P a
  letI : IsProbabilityMeasure μ := prefixCompletion_probability P unitCutoff
  letI : IsProbabilityMeasure ν := by
    letI : MeasurableSpace Ω := Q.completedSpace
    rw [← hD.map_eq]
    exact ⟨by rw [Measure.map_apply hD.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hc : c ≠ ∞ := by
    have hpos : P.M t E ≠ 0 := by
      intro h
      have hzero : ProbabilityTheory.cond (P.M t) E = 0 := by
        rw [ProbabilityTheory.cond, h, ENNReal.inv_zero, Measure.restrict_eq_zero.mpr h, smul_zero]
      have he := P.dilation_law a unitCutoff
      rw [hzero, Measure.map_eq_zero_iff (P.measurable_D a).aemeasurable] at he
      exact @IsProbabilityMeasure.ne_zero Ω mΩ _ (P.probability unitCutoff) he
    exact ENNReal.inv_ne_top.mpr hpos
  have hE : MeasurableSet[I] E := CodingTransport.smoothPhase Q a (H : ℝ) hsmooth
  have hI := CodingModel.information_le_completed Q H
  have hF := CodingRisk.finiteInformation_le_completed O H A
  have hG : G ≤ Q.completedSpace := by
    refine sup_le hI (iSup_le fun j => ?_)
    have hj := (CodingObservable.letter_properties O j.val).1.measurable'
    letI : MeasurableSpace Ω := Q.completedSpace
    exact (hj.comp hD.measurable).comap_le
  have hcl := dilationClosure O H a A
  have hmref : @Measure.AbsolutelyContinuous Ω Q.completedSpace μ (reference P) := by
    refine @Measure.AbsolutelyContinuous.mk Ω Q.completedSpace μ (reference P) fun S hSm hS => ?_
    rw [prefixCompletion_apply P unitCutoff S hSm]
    exact (CodingModel.prefix_absolutelyContinuous Q unitCutoff) hS
  have transportSets (m n : MeasurableSpace Ω)
      (h : m ≤ @aeClosure Ω mΩ (@PrefixData.reference Ω mΩ Q) n) :
      ∀ A, MeasurableSet[m] A → ∃ B, MeasurableSet[n] B ∧ A =ᵐ[μ] B := by
    intro A hA
    obtain ⟨B, hB, he⟩ := h A hA
    exact ⟨B, hB, hmref.ae_le he⟩
  obtain ⟨hg, herr, hr⟩ := prefixPhaseRisk O H k A t E hE c hc
  have hsign : g ∘ D =ᵐ[μ] O.χ a • v := by
    have hgm : Measurable[Q.completedSpace] g :=
      (CodingObservable.letter_properties O k).1.measurable'
    have hvm : Measurable[Q.completedSpace] v :=
      (CodingObservable.letter_properties O (i : ℤ)).1.measurable'
    have heq : MeasurableSet[Q.completedSpace] {x | (g ∘ D) x = (O.χ a • v) x} := by
      letI : MeasurableSpace Ω := Q.completedSpace
      exact measurableSet_eq_fun (hgm.comp hD.measurable) (measurable_const.mul hvm)
    apply (prefixCompletion_ae_iff P unitCutoff heq).mpr
    have hs := ((CodingObservable.shift_preserves P (i : ℤ)).1 unitCutoff).quasiMeasurePreserving.ae
      ((CodingObservable.dilation_identities O).2 unitCutoff)
    filter_upwards [hs] with x hx
    exact (congrArg O.V (shift_dilate P a i x)).trans (hx a)
  have hsetsG := transportSets G J hcl.2.2.2
  have hsetsI := transportSets I L hcl.2.1
  let χ := O.χ a
  have hχ : χ = -1 ∨ χ = 1 := O.sign a
  letI : MeasurableSpace Ω := Q.completedSpace
  have hgp := hD.integrable_comp_of_integrable hg
  have hp : ν[g | F] ∘ D =ᵐ[μ] χ • μ[v | G] :=
    (condExp_comp hD hF hg).trans
      ((condExp_enlarge hcl.2.2.1 hG hsetsG hgp).trans
        ((condExp_congr_ae hsign).trans (condExp_smul _ _ _)))
  have htest :
      (fun y => (g y - ν[g | F] y) ^ 2) ∘ D =ᵐ[μ]
        (fun x => (v x - μ[v | G] x) ^ 2) := by
    filter_upwards [hp, hsign] with x hx hs
    change (g (D x) - ν[g | F] (D x)) ^ 2 = _
    change ν[g | F] (D x) = χ * μ[v | G] x at hx
    change g (D x) = χ * v x at hs
    rcases hχ with ha | ha <;> rw [hs, hx, ha] <;> ring
  have hr' : (@finiteRisk Ω mΩ P O H k A) ∘ D =ᵐ[μ]
      ν[(fun y => (g y - ν[g | F] y) ^ 2) | I] ∘ D :=
    hD.quasiMeasurePreserving.ae hr
  have hfinal := hr'.trans ((condExp_comp hD hI herr).trans
    ((condExp_enlarge hcl.1 hI hsetsI
      (hD.integrable_comp_of_integrable herr)).trans (condExp_congr_ae htest)))
  letI : MeasurableSpace Ω := mΩ
  change (fun x => finiteRisk O H k A (D x)) =ᵐ[μ]
    downstairsRisk O H a i A (CodingModel.prefix_absolutelyContinuous Q _) at hfinal
  have h₁ : Measurable[Q.completedSpace] (fun x => finiteRisk O H k A (D x)) := by
    have hm : Measurable[Q.completedSpace] (finiteRisk O H k A) :=
      measurable_completed_condExp hI _
    letI : MeasurableSpace Ω := Q.completedSpace
    exact hm.comp hD.measurable
  have h₂ : Measurable[Q.completedSpace]
      (downstairsRisk O H a i A (CodingModel.prefix_absolutelyContinuous Q _)) :=
    measurable_completed_condExp hI _
  have heq := by
    letI : MeasurableSpace Ω := Q.completedSpace
    exact measurableSet_eq_fun h₁ h₂
  exact (prefixCompletion_ae_iff P unitCutoff heq).mp hfinal

theorem dilationRisk : DilationRisk := by
  intro Ω mΩ P O H a i hSmooth h
  have hs := ((CodingObservable.shift_preserves P (i : ℤ)).1 unitCutoff).quasiMeasurePreserving.ae
    ((CodingObservable.dilation_identities O).2 unitCutoff)
  have hR := ae_all_iff.2 (dilationRisk_fixed O H a i hSmooth)
  filter_upwards [hs, hR] with x hx hr
  exact ⟨(congrArg O.V (shift_dilate P a i x)).trans (hx a), hr⟩

/-- Every scale drawn in the paper is eventually smooth enough for the
dilation-risk comparison, uniformly in the admissible multipliers. -/
theorem admissibleDilationSmooth (C D₀ : ℝ) (hD : 1 < D₀) (hC : D₀ + 20 < C) :
    ∀ᶠ H : ℕ in atTop, ∀ b : ℕ, AdmissibleMultiplier H C b →
      ∀ d ∈ auxiliaryFactors H, ∀ a : ℕ+, a.val = b * d →
        ∀ p : Nat.Primes, p.val ∣ a.val → (p.val : ℝ) ≤ H := by
  filter_upwards [CodingBins.multiplierSizes C D₀ hD hC, eventually_ge_atTop (1 : ℕ)]
    with H hsize hH b hb d hd a ha p hp
  have hpow : (H : ℝ) ^ (0.001 : ℝ) ≤ H := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ H by exact_mod_cast hH) (show (0.001 : ℝ) ≤ 1 by norm_num)
  have hpa : (p.val : ℝ) ≤ a.val := by
    exact_mod_cast Nat.le_of_dvd a.property hp
  have habd : (a.val : ℝ) = (b : ℝ) * (d : ℝ) := by exact_mod_cast ha
  exact hpa.trans (habd.symm ▸ (hsize.2.2 b hb d hd).trans hpow)

end
end OrdinaryV89.CodingRecenter
