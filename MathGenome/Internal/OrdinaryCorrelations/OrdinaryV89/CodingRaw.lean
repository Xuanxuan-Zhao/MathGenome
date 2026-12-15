import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRaw
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingModel
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.CodingRaw

open CodingModelSpec
open CodingRawSpec hiding raw

noncomputable section

universe v w
variable {Ω : Type v} [MeasurableSpace Ω]

abbrev raw : rawType := CodingRawSpec.raw

private theorem measurable_cutoff (P : PrefixData Ω) (t : Cutoff) :
    MeasurableSet (P.cutoffEvent t) :=
  P.measurable_u measurableSet_Iic

private theorem cutoff_mono (P : PrefixData Ω) {s t : Cutoff} (h : s.val ≤ t.val) :
    P.cutoffEvent s ⊆ P.cutoffEvent t :=
  fun _ hx => le_trans hx h

private theorem cutoff_exhaustion (P : PrefixData Ω) :
    (⋃ n : ℕ, P.cutoffEvent (integerCutoff n)) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (P.u x)
  exact mem_iUnion.mpr ⟨n, hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))⟩

private theorem uniform_map (P : PrefixData Ω) (t : Cutoff) :
    Measure.map P.u (P.M t) = uniformPrefix t := by
  let := ProfiniteInt.haar_probability
  have hj := congrArg (Measure.map Prod.fst) (P.joint_law t)
  rwa [Measure.map_map measurable_fst (P.measurable_u.prodMk P.measurable_z),
    Measure.map_fst_prod, measure_univ, one_smul] at hj

private theorem haar_map (P : PrefixData Ω) (t : Cutoff) :
    Measure.map P.z (P.M t) = ProfiniteInt.haar := by
  have hu : uniformPrefix t univ = 1 := by
    rw [← uniform_map P t, Measure.map_apply P.measurable_u MeasurableSet.univ,
      preimage_univ, (P.probability t).measure_univ]
  have hj := congrArg (Measure.map Prod.snd) (P.joint_law t)
  rwa [Measure.map_map measurable_snd (P.measurable_u.prodMk P.measurable_z),
    Measure.map_snd_prod, hu, one_smul] at hj

private theorem cutoff_mass (P : PrefixData Ω) {s t : Cutoff} (hst : s.val ≤ t.val) :
    P.M t (P.cutoffEvent s) = ENNReal.ofReal (s.val / t.val) := by
  change P.M t (P.u ⁻¹' Iic s.val) = _
  rw [← Measure.map_apply P.measurable_u measurableSet_Iic, uniform_map P t]
  have hi : Ioc (0 : ℝ) t.val ∩ Iic s.val = Ioc 0 s.val := by
    ext x
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hst⟩, h.2⟩⟩
  rw [uniformPrefix, cond_apply measurableSet_Ioc, hi, Real.volume_Ioc, Real.volume_Ioc]
  rw [sub_zero, sub_zero, ENNReal.ofReal_div_of_pos t.property, div_eq_mul_inv, mul_comm]

private theorem prefix_supported (P : PrefixData Ω) (t : Cutoff) :
    (P.M t).restrict (P.cutoffEvent t) = P.M t := by
  let := P.probability t
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change P.M t (P.cutoffEvent t)ᶜ = 0
  rw [measure_compl (measurable_cutoff P t), cutoff_mass P le_rfl,
    div_self t.property.ne', ENNReal.ofReal_one, measure_univ, tsub_self]
  exact measure_ne_top _ _

theorem prefixDensity : prefixDensityStatement := by
  intro Ω _ P s t hst
  rcases lt_or_eq_of_le hst with h | h
  · rw [P.consistency s t h, ProbabilityTheory.cond]
    change (P.M t (P.cutoffEvent s))⁻¹ • (P.M t).restrict (P.cutoffEvent s) = _
    rw [cutoff_mass P hst, ← ENNReal.ofReal_inv_of_pos (div_pos s.property t.property)]
    rw [inv_div]
  · have he : s = t := Subtype.ext h
    subst t
    rw [prefix_supported, div_self s.property.ne', ENNReal.ofReal_one, one_smul]

private def scaled (P : PrefixData Ω) (t : Cutoff) : Measure Ω :=
  ENNReal.ofReal t.val • P.M t

private theorem scaled_restrict (P : PrefixData Ω) {s t : Cutoff} (hst : s.val ≤ t.val) :
    (scaled P t).restrict (P.cutoffEvent s) = scaled P s := by
  unfold scaled
  conv_rhs => rw [prefixDensity P s t hst, smul_smul, ← ENNReal.ofReal_mul s.property.le,
    mul_comm s.val, div_mul_cancel₀ _ s.property.ne']
  rw [Measure.restrict_smul]

theorem restrictRaw : restrictRawStatement := by
  intro Ω _ P t
  let U := fun n => P.cutoffEvent (integerCutoff n)
  let L := disjointed U
  have hL : ∀ n, MeasurableSet (L n) := MeasurableSet.disjointed (fun n => measurable_cutoff P (integerCutoff n))
  have hcover : ⋃ n, L n = univ := (iUnion_disjointed).trans (cutoff_exhaustion P)
  have hsplit := Measure.restrict_iUnion (μ := scaled P t) (disjoint_disjointed U) hL
  rw [hcover, Measure.restrict_univ] at hsplit
  simp only [CodingRawSpec.raw, ← ENNReal.ofReal_natCast]
  change (Measure.sum (fun n => (scaled P (integerCutoff n)).restrict (L n))).restrict
    (P.cutoffEvent t) = scaled P t
  rw [Measure.restrict_sum _ (measurable_cutoff P t), hsplit]
  congr 1
  funext n
  have hn : L n ⊆ U n := disjointed_subset U n
  rcases le_total t.val (integerCutoff n).val with h | h
  · rw [Measure.restrict_comm (measurable_cutoff P t), scaled_restrict P h]
  · have hs : L n ⊆ P.cutoffEvent t := hn.trans (cutoff_mono P h)
    rw [Measure.restrict_restrict (measurable_cutoff P t), inter_eq_right.mpr hs,
      ← scaled_restrict P h, Measure.restrict_restrict_of_subset hn]

theorem uniqueRaw : uniqueRawStatement := by
  intro Ω _ P
  refine ⟨⟨⟨⟨fun n => P.cutoffEvent (integerCutoff n), fun _ => mem_univ _, ?_,
    cutoff_exhaustion P⟩⟩⟩, ?_⟩
  · intro n
    have hm := congrArg (fun μ : Measure Ω => μ univ) (restrictRaw P (integerCutoff n))
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.smul_apply, smul_eq_mul, (P.probability _).measure_univ, mul_one] at hm
    rw [hm]
    exact ENNReal.ofReal_lt_top
  · intro ν hν
    apply Measure.ext_of_iUnion_eq_univ (cutoff_exhaustion P)
    intro n
    rw [hν, restrictRaw]

private theorem prefix_ac_raw (P : PrefixData Ω) (t : Cutoff) : P.M t ≪ raw P := by
  apply (Measure.absolutelyContinuous_smul (ENNReal.ofReal_ne_zero_iff.mpr t.property)).trans
  rw [← restrictRaw P t]
  exact Measure.absolutelyContinuous_restrict

theorem nullEquivalence : nullEquivalenceStatement := by
  intro Ω _ P
  constructor
  · unfold CodingRawSpec.raw
    exact Measure.absolutelyContinuous_sum_left fun n =>
      Measure.absolutelyContinuous_restrict.trans
        (Measure.smul_absolutelyContinuous.trans (CodingModel.prefix_absolutelyContinuous P _))
  · unfold PrefixData.reference
    exact Measure.absolutelyContinuous_sum_left fun n =>
      Measure.smul_absolutelyContinuous.trans (prefix_ac_raw P _)

theorem rawMarginal : rawMarginalStatement := by
  intro Ω _ P
  have hu : ⋃ n : ℕ, Iic ((integerCutoff n).val) = (univ : Set ℝ) := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n, hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))⟩
  apply Measure.ext_of_iUnion_eq_univ hu
  intro n
  let t := integerCutoff n
  change (Measure.map P.u (raw P)).restrict (Iic t.val) =
    (volume.restrict (Ioi (0 : ℝ))).restrict (Iic t.val)
  rw [Measure.restrict_map P.measurable_u measurableSet_Iic,
    show P.u ⁻¹' Iic t.val = P.cutoffEvent t from rfl, restrictRaw P t,
    Measure.map_smul, uniform_map, uniformPrefix, ProbabilityTheory.cond,
    Real.volume_Ioc, sub_zero, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr t.property) ENNReal.ofReal_ne_top,
    one_smul, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  exact P.measurable_u.aemeasurable

theorem shiftRaw : shiftRawStatement := by
  intro Ω _ P
  refine ⟨P.S.measurable, ?_⟩
  apply Measure.ext_of_iUnion_eq_univ (cutoff_exhaustion P)
  intro n
  let t := integerCutoff n
  have hpre : P.S ⁻¹' P.cutoffEvent t = P.cutoffEvent t := by
    ext x
    change P.u (P.S x) ≤ t.val ↔ P.u x ≤ t.val
    rw [P.shift_u]
  rw [Measure.restrict_map P.S.measurable (measurable_cutoff P t), hpre, restrictRaw,
    Measure.map_smul, (P.shift_preserves t).map_eq]
  exact P.S.measurable.aemeasurable

private theorem phase_mass (P : PrefixData Ω) (a : ℕ+) (t : Cutoff) :
    P.M t (P.phase a) = (a.val : ℝ≥0∞)⁻¹ := by
  let : NeZero a.val := ⟨a.property.ne'⟩
  let C : Set ProfiniteInt := {z | ProfiniteInt.residue a.val z = 0}
  have hC : MeasurableSet C :=
    (ProfiniteInt.continuous_residue a.val).measurable (measurableSet_singleton _)
  change P.M t (P.z ⁻¹' C) = _
  rw [← Measure.map_apply P.measurable_z hC, haar_map P t]
  exact ProfiniteInt.haar_residue_mass _ _

private theorem scale_preimage (P : PrefixData Ω) (a : ℕ+) (t : Cutoff) :
    P.D a ⁻¹' P.cutoffEvent (scaleCutoff a t) = P.cutoffEvent t := by
  ext x
  change P.u (P.D a x) ≤ (a.val : ℝ) * t.val ↔ P.u x ≤ t.val
  rw [P.dilate_u]
  exact mul_le_mul_iff_right₀ (show 0 < (a.val : ℝ) from Nat.cast_pos.mpr a.property)

private theorem scaled_exhaustion (P : PrefixData Ω) (a : ℕ+) :
    (⋃ n : ℕ, P.cutoffEvent (scaleCutoff a (integerCutoff n))) = univ := by
  have ha : 0 < (a.val : ℝ) := Nat.cast_pos.mpr a.property
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (P.u x / (a.val : ℝ))
  refine mem_iUnion.mpr ⟨n, ?_⟩
  change P.u x ≤ (a.val : ℝ) * ((n.succ : ℕ) : ℝ)
  rw [mul_comm, ← div_le_iff₀ ha]
  exact hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))

private theorem map_raw_cutoff (P : PrefixData Ω) (a : ℕ+) (t : Cutoff) :
    (Measure.map (P.D a) (raw P)).restrict (P.cutoffEvent (scaleCutoff a t)) =
      ENNReal.ofReal t.val • Measure.map (P.D a) (P.M t) := by
  rw [Measure.restrict_map (P.measurable_D a) (measurable_cutoff P _),
    scale_preimage, restrictRaw, Measure.map_smul _ (P.measurable_D a).aemeasurable]

private theorem restrict_phase_cutoff (P : PrefixData Ω) (a : ℕ+) (t : Cutoff) :
    ((raw P).restrict (P.phase a)).restrict (P.cutoffEvent (scaleCutoff a t)) =
      ENNReal.ofReal t.val • cond (P.M (scaleCutoff a t)) (P.phase a) := by
  rw [Measure.restrict_comm (measurable_cutoff P _),
    restrictRaw, Measure.restrict_smul, ProbabilityTheory.cond, phase_mass,
    inv_inv, smul_smul]
  congr 1
  change ENNReal.ofReal ((a.val : ℝ) * t.val) = _
  rw [mul_comm, ENNReal.ofReal_mul t.property.le]
  simp

theorem dilationLaw : dilationLawStatement := by
  intro Ω _ P a
  constructor
  · intro h t
    have ht := congrArg (fun μ : Measure Ω =>
      μ.restrict (P.cutoffEvent (scaleCutoff a t))) h
    rw [map_raw_cutoff, restrict_phase_cutoff] at ht
    have hc := congrArg (fun μ : Measure Ω => (ENNReal.ofReal t.val)⁻¹ • μ) ht
    simpa only [smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr t.property)
        ENNReal.ofReal_ne_top, one_smul] using hc
  · intro h
    apply Measure.ext_of_iUnion_eq_univ (scaled_exhaustion P a)
    intro n
    rw [map_raw_cutoff, restrict_phase_cutoff, h (integerCutoff n)]

private theorem dilation_preserving (P : PrefixData Ω) (a : ℕ+) (h : HasDilationLaw P a) :
    MeasurePreserving (P.D a) (raw P) ((raw P).restrict (P.phase a)) :=
  ⟨P.measurable_D a, (dilationLaw P a).mpr h⟩

theorem dilationNonsingular : dilationNonsingularStatement := by
  intro Ω _ P a h
  have hd := (dilation_preserving P a h).quasiMeasurePreserving.mono_right
    Measure.absolutelyContinuous_restrict
  exact ⟨hd, hd.mono (nullEquivalence P).2 (nullEquivalence P).1⟩

private theorem inverse_preserving (P : PrefixData Ω) (a : ℕ+) (h : HasDilationLaw P a)
    (R : P.DilationInverse a) :
    MeasurePreserving (inverse P a R) ((raw P).restrict (P.phase a)) (raw P) := by
  classical
  have hm : Measurable (inverse P a R) := by
    unfold inverse
    exact R.measurable_R.dite measurable_subtype_coe (CodingModel.measurable_phase P a)
  refine ⟨hm, ?_⟩
  have hleft : inverse P a R ∘ P.D a =ᵐ[raw P] id := by
    filter_upwards [(nullEquivalence P).1.ae_le R.left_inverse] with x hx
    obtain ⟨hx, he⟩ := hx
    simpa only [Function.comp_apply, id_eq, inverse, dite_eq_left hx] using he
  rw [← (dilationLaw P a).mpr h, Measure.map_map hm (P.measurable_D a),
    Measure.map_congr hleft, Measure.map_id]

theorem inverseNonsingular : inverseNonsingularStatement := by
  intro Ω _ P a h R
  have hi := (inverse_preserving P a h R).quasiMeasurePreserving
  exact ⟨hi, hi.mono ((nullEquivalence P).2.restrict _) (nullEquivalence P).1⟩

theorem dilationRestriction : dilationRestrictionStatement := by
  intro Ω _ P a h A hA
  refine ⟨P.measurable_D a, ?_⟩
  rw [← Measure.restrict_map (P.measurable_D a) hA, (dilationLaw P a).mpr h,
    Measure.restrict_restrict hA]

theorem inverseRestriction : inverseRestrictionStatement := by
  intro Ω _ P a h R B hB
  have hi := inverse_preserving P a h R
  refine ⟨hi.measurable, ?_⟩
  rw [← Measure.restrict_restrict (hi.measurable hB), ← Measure.restrict_map hi.measurable hB,
    hi.map_eq]

private theorem substitution_of_preserving {f : Ω → Ω} {μ ν : Measure Ω}
    (h : MeasurePreserving f μ ν) : Substitution.{v, w} f μ ν := by
  constructor
  · intro g hg
    rw [← h.map_eq] at hg ⊢
    exact (lintegral_map' hg h.measurable.aemeasurable).symm
  · intro E _ _ g hg
    refine ⟨h.integrable_comp_of_integrable hg, ?_⟩
    rw [← h.map_eq] at hg ⊢
    exact (integral_map h.measurable.aemeasurable hg.aestronglyMeasurable).symm

theorem changeOfVariables : changeOfVariablesStatement.{v, w} := by
  intro Ω _ P a h
  exact ⟨fun A hA => substitution_of_preserving (dilationRestriction P a h A hA),
    fun R B hB => substitution_of_preserving (inverseRestriction P a h R B hB)⟩

end
end OrdinaryV89.CodingRaw
