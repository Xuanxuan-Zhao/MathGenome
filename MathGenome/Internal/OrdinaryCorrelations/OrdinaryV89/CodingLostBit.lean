import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingLostBit
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingModel
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivision
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace OrdinaryV89.CodingLostBit

open CodingLostBitSpec CodingModelSpec
open Specs.OrdinaryV89.ApSampling (fairBit)

noncomputable section

private instance : IsProbabilityMeasure fairBit := by
  unfold fairBit
  infer_instance

private instance : IsProbabilityMeasure bitLaw := by
  unfold bitLaw
  infer_instance

private theorem positiveEmbedding :
    MeasurableEmbedding (Subtype.val : Positive → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioi

private theorem timeMeasurable : Measurable time :=
  measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)

private theorem residueMeasurable : Measurable residue :=
  measurable_snd.comp measurable_fst

private theorem cutoffMeasurable (t : Cutoff) : MeasurableSet (cutoff t) :=
  timeMeasurable measurableSet_Iic

private theorem scaleMeasurable (a : ℕ+) : Measurable (scaleTime a) :=
  ((measurable_const_mul (a.val : ℝ)).comp measurable_subtype_coe).subtype_mk

private theorem tailMeasurable (k : ℕ) : Measurable (tail k) :=
  Measurable.of_eval fun i => measurable_pi_apply (i + k)

private theorem dilateMeasurable (a : ℕ+) : Measurable (dilate a) := by
  unfold dilate
  exact (((scaleMeasurable a).comp (measurable_fst.comp measurable_fst)).prodMk
    ((continuous_const.mul continuous_id).measurable.comp residueMeasurable)).prodMk
      ((tailMeasurable _).comp measurable_snd)

private theorem cutoff_prod (t : Cutoff) :
    cutoff t = (((Subtype.val : Positive → ℝ) ⁻¹' Iic t.val) ×ˢ univ) ×ˢ univ := by
  ext x
  simp [cutoff, time]

private theorem rawTime_map :
    rawTime.map (Subtype.val : Positive → ℝ) = volume.restrict (Ioi 0) := by
  rw [rawTime, positiveEmbedding.map_comap, Subtype.range_coe]

private instance : SigmaFinite rawTime := by
  apply SigmaFinite.of_map rawTime positiveEmbedding.measurable.aemeasurable
  rw [rawTime_map]
  infer_instance

private theorem rawTime_cutoff_map (t : Cutoff) :
    (rawTime.restrict ((Subtype.val : Positive → ℝ) ⁻¹' Iic t.val)).map Subtype.val =
      volume.restrict (Ioc 0 t.val) := by
  rw [← Measure.restrict_map positiveEmbedding.measurable measurableSet_Iic, rawTime_map,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]

private theorem raw_cutoff_mass (t : Cutoff) : raw (cutoff t) = ENNReal.ofReal t.val := by
  have h := congrArg (fun μ : Measure ℝ => μ univ) (rawTime_cutoff_map t)
  rw [Measure.map_apply positiveEmbedding.measurable MeasurableSet.univ,
    preimage_univ] at h
  have hmass : (volume.restrict (Ioc (0 : ℝ) t.val)) univ = ENNReal.ofReal t.val := by
    simp [Real.volume_Ioc]
  rw [hmass] at h
  rw [cutoff_prod, raw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    mul_one, mul_one]
  simpa using h

theorem rawPrefix : rawPrefixStatement := by
  intro t
  rw [prefixLaw, ProbabilityTheory.cond, raw_cutoff_mass, smul_smul,
    ENNReal.mul_inv_cancel (by simpa using t.property) ENNReal.ofReal_ne_top, one_smul]

private instance prefix_probability (t : Cutoff) : IsProbabilityMeasure (prefixLaw t) := by
  refine ⟨?_⟩
  rw [prefixLaw, ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply_univ,
    raw_cutoff_mass, smul_eq_mul, ENNReal.inv_mul_cancel (by simpa using t.property)
      ENNReal.ofReal_ne_top]

private def basePrefix (t : Cutoff) : Measure (Positive × ProfiniteInt) :=
  ((ENNReal.ofReal t.val)⁻¹ •
    rawTime.restrict ((Subtype.val : Positive → ℝ) ⁻¹' Iic t.val)).prod ProfiniteInt.haar

private theorem prefix_prod (t : Cutoff) : prefixLaw t = (basePrefix t).prod bitLaw := by
  rw [prefixLaw, ProbabilityTheory.cond, raw_cutoff_mass, cutoff_prod, raw,
    ← Measure.restrict_prod_eq_prod_univ, ← Measure.restrict_prod_eq_prod_univ,
    basePrefix, Measure.prod_smul_left, Measure.prod_smul_left]

private theorem basePrefix_map (t : Cutoff) :
    (basePrefix t).map (Prod.map (Subtype.val : Positive → ℝ) (id : ProfiniteInt → _)) =
      (uniformPrefix t).prod ProfiniteInt.haar := by
  rw [basePrefix, ← Measure.map_prod_map _ _ positiveEmbedding.measurable measurable_id,
    Measure.map_id, Measure.map_smul _ positiveEmbedding.measurable.aemeasurable, rawTime_cutoff_map,
    uniformPrefix, ProbabilityTheory.cond, Real.volume_Ioc, sub_zero]

theorem productPrefix : productPrefixStatement := by
  intro t
  rw [prefix_prod]
  change Measure.map (Prod.map (Prod.map Subtype.val id) id) _ = _
  rw [← Measure.map_prod_map _ _ (positiveEmbedding.measurable.prodMap measurable_id)
    measurable_id, basePrefix_map, Measure.map_id]

private theorem joint_law (t : Cutoff) :
    Measure.map (fun x => (time x, residue x)) (prefixLaw t) =
      (uniformPrefix t).prod ProfiniteInt.haar := by
  have h := congrArg (Measure.map Prod.fst) (productPrefix t)
  rwa [Measure.map_map measurable_fst (by exact
    (timeMeasurable.prodMk residueMeasurable).prodMk measurable_snd),
    Measure.map_fst_prod, measure_univ, one_smul] at h

private theorem prefix_consistency (s t : Cutoff) (h : s.val < t.val) :
    prefixLaw s = cond (prefixLaw t) (cutoff s) := by
  unfold prefixLaw
  rw [cond_cond_eq_cond_inter' (cutoffMeasurable t) (cutoffMeasurable s)
    (by rw [raw_cutoff_mass]; exact ENNReal.ofReal_ne_top)]
  congr 1
  exact inter_eq_right.mpr (fun x hx => le_trans hx h.le) |>.symm

private def shiftEquiv : Sample ≃ᵐ Sample :=
  (MeasurableEquiv.refl Positive |>.prodCongr (MeasurableEquiv.addRight (1 : ProfiniteInt)))
    |>.prodCongr (MeasurableEquiv.refl Bits)

private theorem shift_preserving (t : Cutoff) :
    MeasurePreserving shiftEquiv (prefixLaw t) (prefixLaw t) := by
  refine ⟨shiftEquiv.measurable, ?_⟩
  change Measure.map (Prod.map (Prod.map id (· + (1 : ProfiniteInt))) id) _ = _
  rw [prefix_prod, ← Measure.map_prod_map _ _ (measurable_id.prodMap (measurable_add_const _))
    measurable_id, Measure.map_id, basePrefix,
    ← Measure.map_prod_map _ _ measurable_id (measurable_add_const _), Measure.map_id]
  congr 2
  simpa only [add_comm] using ProfiniteInt.haar_translation 1

private theorem omega_mul (a b : ℕ+) : omega (a * b) = omega a + omega b := by
  change (a.val * b.val).primeFactorsList.length = _
  exact ((Nat.perm_primeFactorsList_mul a.property.ne' b.property.ne').length_eq).trans
    List.length_append

private theorem dilate_mul (a b : ℕ+) : dilate a ∘ dilate b = dilate (a * b) := by
  funext x
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      simp [dilate, scaleTime, mul_assoc]
    · simp [dilate, mul_assoc]
  · funext i
    simp [dilate, tail, omega_mul, Nat.add_assoc]

private theorem shift_iterate (n : ℕ) (x : Sample) :
    (shift^[n]) x = ((x.1.1, x.1.2 + n), x.2) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih, shift, Nat.cast_succ, add_assoc]

private theorem dilate_shift (a : ℕ+) : dilate a ∘ shift = shift^[a.val] ∘ dilate a := by
  funext x
  simp [Function.comp_apply, shift_iterate, dilate, shift, mul_add]

private theorem borelPresentation : Nonempty (BorelPresentation Sample) := by
  let Ambient := (EReal × ProfiniteInt) × Bits
  let m : MetricSpace Ambient := TopologicalSpace.metrizableSpaceMetric Ambient
  let f : Sample → Ambient :=
    Prod.map (Prod.map (fun u : Positive => (u.val : EReal)) id) id
  have hf : MeasurableEmbedding f :=
    ((EReal.measurableEmbedding_coe.comp positiveEmbedding).prodMap .id).prodMap .id
  have hB : (inferInstance : MeasurableSpace Ambient) = borel Ambient := BorelSpace.measurable_eq
  exact ⟨{
    ambient := Ambient
    metric := m
    compact := inferInstance
    carrier := range f
    carrier_borel := by rw [← hB]; exact hf.measurableSet_range
    equiv := by rw [← hB]; exact hf.equivRange }⟩

theorem model : modelStatement := by
  let P : PrefixData Sample := {
    borelPresentation := borelPresentation
    u := time
    measurable_u := timeMeasurable
    z := residue
    measurable_z := residueMeasurable
    M := prefixLaw
    probability := prefix_probability
    joint_law := joint_law
    consistency := prefix_consistency
    S := shiftEquiv
    shift_preserves := shift_preserving
    shift_u := fun _ => rfl
    shift_z := fun _ => rfl
    D := dilate
    measurable_D := dilateMeasurable
    dilate_u := fun _ _ => rfl
    dilate_z := fun _ _ => rfl
    dilate_one := by funext x; simp [dilate, scaleTime, omega]; rfl
    dilate_mul := dilate_mul
    dilate_shift := dilate_shift
  }
  exact ⟨P, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem tail_preserves (k : ℕ) : bitLaw.map (tail k) = bitLaw := by
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => fairBit)
    (f := fun i => i + k) (fun _ _ h => Nat.add_right_cancel h)

private theorem rawTime_scale (a : ℕ+) :
    rawTime.map (scaleTime a) = (a.val : ℝ≥0∞)⁻¹ • rawTime := by
  have ha : (0 : ℝ) < a.val := Nat.cast_pos.mpr a.property
  have hp : ((a.val : ℝ) * ·) ⁻¹' Ioi 0 = Ioi 0 := by
    rw [preimage_const_mul_Ioi₀ _ ha, zero_div]
  have hcoeff : ENNReal.ofReal |(a.val : ℝ)⁻¹| = (a.val : ℝ≥0∞)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr ha), ENNReal.ofReal_inv_of_pos ha, ENNReal.ofReal_natCast]
  apply positiveEmbedding.map_injective
  rw [Measure.map_map positiveEmbedding.measurable (scaleMeasurable a),
    Measure.map_smul _ positiveEmbedding.measurable.aemeasurable, rawTime_map]
  change Measure.map (((a.val : ℝ) * ·) ∘ (Subtype.val : Positive → ℝ)) rawTime = _
  rw [← Measure.map_map (measurable_const_mul _) positiveEmbedding.measurable, rawTime_map,
    ← hp, ← Measure.restrict_map (measurable_const_mul _) measurableSet_Ioi,
    Real.map_volume_mul_left ha.ne', hcoeff, Measure.restrict_smul]
  rw [hp]

private theorem phaseMeasurable (a : ℕ+) : MeasurableSet (zeroPhase a) := by
  let : NeZero a.val := ⟨a.property.ne'⟩
  exact ((ProfiniteInt.continuous_residue a.val).measurable.comp residueMeasurable)
    (measurableSet_singleton (0 : ZMod a.val))

theorem rawDilation : rawDilationStatement := by
  intro a
  let : NeZero a.val := ⟨a.property.ne'⟩
  change Measure.map (Prod.map (Prod.map (scaleTime a) (ApDivisionSpec.multiply a.val))
    (tail (omega a))) raw = _
  have hz : Measurable (ApDivisionSpec.multiply a.val) :=
    (ApDivision.image a.val).1.measurable
  rw [raw, ← Measure.map_prod_map _ _ ((scaleMeasurable a).prodMap hz) (tailMeasurable _),
    tail_preserves, ← Measure.map_prod_map _ _ (scaleMeasurable a) hz, rawTime_scale,
    ApDivision.pushforward a.val, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top a.val), one_smul]
  have he : zeroPhase a = ((univ ×ˢ ApDivisionSpec.zeroClass a.val) ×ˢ univ) := by
    ext x
    simp [zeroPhase, ApDivisionSpec.zeroClass, residue]
  rw [he]
  rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem cutoff_preimage (a : ℕ+) (t : Cutoff) :
    dilate a ⁻¹' cutoff (scaleCutoff a t) = cutoff t := by
  ext x
  change (a.val : ℝ) * time x ≤ (a.val : ℝ) * t.val ↔ time x ≤ t.val
  exact mul_le_mul_iff_right₀ (Nat.cast_pos.mpr a.property : (0 : ℝ) < a.val)

theorem prefixDilation : prefixDilationStatement := by
  intro a t
  let target := cutoff (scaleCutoff a t)
  let E := zeroPhase a
  let c := ENNReal.ofReal t.val
  have hc : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr t.property
  have hc' : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hmap : Measure.map (dilate a) (prefixLaw t) = c⁻¹ • raw.restrict (target ∩ E) := by
    rw [prefixLaw, ProbabilityTheory.cond, raw_cutoff_mass,
      Measure.map_smul _ (dilateMeasurable a).aemeasurable, ← cutoff_preimage a t,
      ← Measure.restrict_map (dilateMeasurable a) (cutoffMeasurable _), rawDilation a,
      Measure.restrict_restrict (cutoffMeasurable _)]
  have hmass : raw (target ∩ E) = c := by
    have h := congrArg (fun μ : Measure Sample => μ univ) hmap
    rw [Measure.map_apply (dilateMeasurable a) MeasurableSet.univ, preimage_univ,
      measure_univ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h
    calc
      raw (target ∩ E) = c * (c⁻¹ * raw (target ∩ E)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc hc', one_mul]
      _ = c := by rw [← h, mul_one]
  rw [hmap]
  change _ = cond (cond raw target) E
  rw [cond_cond_eq_cond_inter' (cutoffMeasurable _) (phaseMeasurable a)
    (by dsimp [target]; rw [raw_cutoff_mass]; exact ENNReal.ofReal_ne_top),
    ProbabilityTheory.cond, hmass]

private theorem firstBitMeasurable : Measurable firstBit :=
  (measurable_pi_apply 0).comp measurable_snd

private theorem omega_pos (a : ℕ+) (ha : 1 < a.val) : 0 < omega a := by
  apply Nat.pos_of_ne_zero
  intro h
  exact (Nat.primeFactorsList_eq_nil a.val).mp (List.length_eq_zero_iff.mp h) |>.elim
    a.property.ne' ha.ne'

private theorem head_tail_law (k : ℕ) (hk : 0 < k) :
    bitLaw.map (fun w : Bits => (w 0, tail k w)) = fairBit.prod bitLaw := by
  have hInd : iIndepFun (fun i (w : Bits) => w i) bitLaw :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) => b) (fun _ => measurable_id)
  let A : Set ℕ := {0}
  let B : Set ℕ := {i | i ≠ 0}
  have hAB : Disjoint A B := by simp [A, B]
  have h := hInd.indepFun_set A B hAB (fun i => measurable_pi_apply i)
  let head (w : A → Bool) : Bool := w ⟨0, rfl⟩
  let rest (w : B → Bool) (i : ℕ) : Bool := w ⟨i + k, by dsimp [B]; omega⟩
  have hmHead : Measurable head := measurable_pi_apply (⟨0, rfl⟩ : A)
  have hmRest : Measurable rest := Measurable.of_eval fun i =>
    measurable_pi_apply (⟨i + k, by dsimp [B]; omega⟩ : B)
  have hh := h.comp hmHead hmRest
  have h' : IndepFun (fun w : Bits => w 0) (tail k) bitLaw := hh
  rw [h'.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (tailMeasurable k).aemeasurable, tail_preserves, bitLaw, Measure.infinitePi_map_eval]

private theorem product_shuffle {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    Measure.map (fun p : A × (B × C) => (p.2.1, (p.1, p.2.2)))
      (μ.prod (ν.prod ρ)) = ν.prod (μ.prod ρ) := by
  rw [← Measure.prodAssoc_prod (μ := μ) (ν := ν) (τ := ρ),
    Measure.map_map (by fun_prop) (MeasurableEquiv.prodAssoc.measurable)]
  change Measure.map (MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id)
    ((μ.prod ν).prod ρ) = _
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable
    (measurable_swap.prodMap measurable_id), ← Measure.map_prod_map _ _ measurable_swap
    measurable_id, Measure.prod_swap, Measure.map_id, Measure.prodAssoc_prod]

private theorem head_and_tail (t : Cutoff) (k : ℕ) (hk : 0 < k) :
    (prefixLaw t).map (fun x => (firstBit x, (x.1, tail k x.2))) =
      fairBit.prod (prefixLaw t) := by
  let : SFinite (basePrefix t) := by unfold basePrefix; infer_instance
  rw [prefix_prod]
  change Measure.map ((fun p : (Positive × ProfiniteInt) × (Bool × Bits) =>
    (p.2.1, (p.1, p.2.2))) ∘ Prod.map id (fun w : Bits => (w 0, tail k w))) _ = _
  rw [← Measure.map_map (by fun_prop) (measurable_id.prodMap
    ((measurable_pi_apply 0).prodMk (tailMeasurable k))),
    ← Measure.map_prod_map _ _ measurable_id ((measurable_pi_apply 0).prodMk (tailMeasurable k)),
    Measure.map_id, head_tail_law k hk, product_shuffle]

private def scaleBase (a : ℕ+) (x : Sample) : Sample :=
  ((scaleTime a x.1.1, (a.val : ProfiniteInt) * x.1.2), x.2)

private theorem scaleBaseMeasurable (a : ℕ+) : Measurable (scaleBase a) :=
  (((scaleMeasurable a).comp (measurable_fst.comp measurable_fst)).prodMk
    ((continuous_const.mul continuous_id).measurable.comp residueMeasurable)).prodMk measurable_snd

private theorem joint_head_image (a : ℕ+) (ha : 1 < a.val) (t : Cutoff) :
    (prefixLaw t).map (fun x => (firstBit x, dilate a x)) =
      fairBit.prod ((prefixLaw t).map (scaleBase a)) := by
  change Measure.map (Prod.map id (scaleBase a) ∘
    (fun x : Sample => (firstBit x, (x.1, tail (omega a) x.2)))) _ = _
  have hm : Measurable (fun x : Sample => (firstBit x, (x.1, tail (omega a) x.2))) :=
    firstBitMeasurable.prodMk (measurable_fst.prodMk ((tailMeasurable _).comp measurable_snd))
  rw [← Measure.map_map (measurable_id.prodMap (scaleBaseMeasurable a)) hm,
    head_and_tail t _ (omega_pos a ha),
    ← Measure.map_prod_map _ _ measurable_id (scaleBaseMeasurable a), Measure.map_id]

private theorem head_image_marginals (a : ℕ+) (ha : 1 < a.val) (t : Cutoff) :
    (prefixLaw t).map firstBit = fairBit ∧
    (prefixLaw t).map (dilate a) = (prefixLaw t).map (scaleBase a) := by
  constructor
  · have h := congrArg (Measure.map Prod.fst) (joint_head_image a ha t)
    rwa [Measure.map_map measurable_fst (firstBitMeasurable.prodMk (dilateMeasurable a)),
      Measure.map_fst_prod, Measure.map_apply (scaleBaseMeasurable a) MeasurableSet.univ,
      preimage_univ, measure_univ, one_smul] at h
  · have h := congrArg (Measure.map Prod.snd) (joint_head_image a ha t)
    rwa [Measure.map_map measurable_snd (firstBitMeasurable.prodMk (dilateMeasurable a)),
      Measure.map_snd_prod, measure_univ, one_smul] at h

theorem lostBit : lostBitStatement := by
  intro a ha t
  apply (indepFun_iff_map_prod_eq_prod_map_map firstBitMeasurable.aemeasurable
    (dilateMeasurable a).aemeasurable).mpr
  obtain ⟨h₁, h₂⟩ := head_image_marginals a ha t
  rw [h₁, h₂, joint_head_image a ha t]

theorem noRecovery : noRecoveryStatement := by
  intro a ha t
  rintro ⟨g, hg, heq⟩
  have h := (lostBit a ha t).comp measurable_id hg
  have hself : IndepFun firstBit firstBit (prefixLaw t) :=
    h.congr Filter.EventuallyEq.rfl heq.symm
  have hmass : prefixLaw t (firstBit ⁻¹' {true}) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← Measure.map_apply firstBitMeasurable (measurableSet_singleton true),
      (head_image_marginals a ha t).1]
    norm_num [fairBit, bernoulliMeasure_apply, measurableSet_singleton, unitInterval.toNNReal]
    change ((1 / 2 : NNReal) : ℝ≥0∞) = _
    simp [one_div]
  have hbad := hself.measure_inter_preimage_eq_mul {true} {true}
    (measurableSet_singleton true) (measurableSet_singleton true)
  rw [inter_self, hmass] at hbad
  have hreal := congrArg ENNReal.toReal hbad
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv] at hreal

theorem noInverse : noInverseStatement := by
  intro P hM hD a ha
  refine ⟨fun R => ?_⟩
  let t : Cutoff := ⟨1, by norm_num⟩
  have h : ∀ᵐ x ∂prefixLaw t, ∃ hx : dilate a x ∈ P.phase a,
      R.R ⟨dilate a x, hx⟩ = x := by
    have h' : ∀ᵐ x ∂P.M t, ∃ hx : P.D a x ∈ P.phase a, R.R ⟨P.D a x, hx⟩ = x :=
      (CodingModel.prefix_absolutelyContinuous P t).ae_le R.left_inverse
    rw [hM, hD] at h'
    exact h'
  obtain ⟨x, hx, _⟩ := h.exists
  let : Nonempty (P.phase a) := ⟨⟨dilate a x, hx⟩⟩
  let e := MeasurableEmbedding.subtype_coe (CodingModel.measurable_phase P a)
  let g : Sample → Bool := (firstBit ∘ R.R) ∘ e.invFun
  have hg : Measurable g := (firstBitMeasurable.comp R.measurable_R).comp e.measurable_invFun
  apply noRecovery a ha t
  refine ⟨g, hg, h.mono fun y hy => ?_⟩
  obtain ⟨hy, heq⟩ := hy
  have hsub : e.invFun (dilate a y) = ⟨dilate a y, hy⟩ :=
    e.leftInverse_invFun ⟨_, hy⟩
  simp only [g, Function.comp_apply, hsub, heq]

end
end OrdinaryV89.CodingLostBit
