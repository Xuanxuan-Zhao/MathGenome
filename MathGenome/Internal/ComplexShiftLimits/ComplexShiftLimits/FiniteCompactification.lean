import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteCompactification
import Mathlib.MeasureTheory.Measure.Prokhorov

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace ComplexShiftLimits.FiniteCompactification

noncomputable section

open FiniteCompactificationSpec (Disc)

abbrev radial := FiniteCompactificationSpec.radial
abbrev compactify := @FiniteCompactificationSpec.compactify

private theorem radial_norm (z : ℂ) : ‖(radial z : ℂ)‖ = ‖z‖ / (1 + ‖z‖) := by
  change ‖z / ((1 + ‖z‖ : ℝ) : ℂ)‖ = _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem radial_norm_lt (z : ℂ) : ‖(radial z : ℂ)‖ < 1 := by
  rw [radial_norm, div_lt_one (by positivity)]
  linarith

private abbrev Interior := {w : Disc // ‖(w : ℂ)‖ < 1}

private def expand (w : Interior) : ℂ := (w.1 : ℂ) / ((1 - ‖(w.1 : ℂ)‖ : ℝ) : ℂ)

private theorem expand_norm (w : Interior) :
    ‖expand w‖ = ‖(w.1 : ℂ)‖ / (1 - ‖(w.1 : ℂ)‖) := by
  have h := w.2
  rw [expand, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

private def radialHomeomorph : ℂ ≃ₜ Interior where
  toFun z := ⟨radial z, radial_norm_lt z⟩
  invFun := expand
  left_inv z := by
    have hp : 0 < 1 + ‖z‖ := by positivity
    have h : 1 - ‖(radial z : ℂ)‖ = (1 + ‖z‖)⁻¹ := by
      rw [radial_norm]
      field_simp
      ring
    change (radial z : ℂ) / ((1 - ‖(radial z : ℂ)‖ : ℝ) : ℂ) = z
    rw [h]
    change z / ((1 + ‖z‖ : ℝ) : ℂ) / (((1 + ‖z‖)⁻¹ : ℝ) : ℂ) = z
    rw [Complex.ofReal_inv, div_inv_eq_mul, div_mul_cancel₀ _ (by exact_mod_cast hp.ne')]
  right_inv w := by
    have hp : 0 < 1 - ‖(w.1 : ℂ)‖ := sub_pos.mpr w.2
    have h : 1 + ‖expand w‖ = (1 - ‖(w.1 : ℂ)‖)⁻¹ := by
      rw [expand_norm]
      field_simp
      ring
    apply Subtype.ext
    apply Subtype.ext
    change expand w / ((1 + ‖expand w‖ : ℝ) : ℂ) = (w.1 : ℂ)
    rw [h, Complex.ofReal_inv, div_inv_eq_mul, expand,
      div_mul_cancel₀ _ (by exact_mod_cast hp.ne')]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_id.div
    · fun_prop
    · intro z
      exact_mod_cast (show 0 < 1 + ‖z‖ by positivity).ne'
  continuous_invFun := by
    unfold expand
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro w
    exact_mod_cast (sub_pos.mpr w.2).ne'

private theorem radial_embedding : IsEmbedding radial :=
  IsEmbedding.subtypeVal.comp radialHomeomorph.isEmbedding

private theorem compactify_embedding {ι M : Type*} [TopologicalSpace M] :
    IsEmbedding (compactify : M × (ι → ℂ) → M × (ι → Disc)) :=
  IsEmbedding.id.prodMap (IsEmbedding.piMap fun _ => radial_embedding)

private theorem compactify_range {ι M : Type*} :
    range (compactify : M × (ι → ℂ) → M × (ι → Disc)) =
      {x | ∀ i, ‖(x.2 i : ℂ)‖ < 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact fun i => radial_norm_lt (y.2 i)
  · intro hx
    let y (i : ι) : Interior := ⟨x.2 i, hx i⟩
    refine ⟨(x.1, fun i => radialHomeomorph.symm (y i)), Prod.ext rfl ?_⟩
    funext i
    exact congrArg Subtype.val (radialHomeomorph.apply_symm_apply (y i))

/-- An open set before compactification is the preimage of an open set in
the compactified space. The open-set criterion therefore transfers the limit
once its probability mass is carried by the image. -/
theorem weakConverges : FiniteCompactificationSpec.weakConvergenceStatement := by
  intro ι _ M _ _ _ _ _ laws limit hconv hfinite
  let f : M × (ι → ℂ) → M × (ι → Disc) := compactify
  have he : IsEmbedding f := compactify_embedding
  have hrange : MeasurableSet (range f) := by
    rw [show range f = {x | ∀ i, ‖(x.2 i : ℂ)‖ < 1} from compactify_range]
    rw [show {x : M × (ι → Disc) | ∀ i, ‖(x.2 i : ℂ)‖ < 1} =
      ⋂ i, {x | ‖(x.2 i : ℂ)‖ < 1} by ext x; simp]
    exact MeasurableSet.iInter fun i =>
      (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hm : MeasurableEmbedding f := he.measurableEmbedding hrange
  have ha : ∀ᵐ x ∂(limit : Measure (M × (ι → Disc))), x ∈ range f := by
    rw [show range f = {x | ∀ i, ‖(x.2 i : ℂ)‖ < 1} from compactify_range]
    exact hfinite
  have hmap : Measure.map f ((limit : Measure _).comap f) = (limit : Measure _) :=
    (hm.map_comap _).trans (Measure.restrict_eq_self_of_ae_mem ha)
  let law : ProbabilityMeasure (M × (ι → ℂ)) :=
    ⟨(limit : Measure _).comap f, ⟨by
      simpa using (hm.map_apply ((limit : Measure _).comap f) univ).symm.trans
        (congrArg (fun μ : Measure (M × (ι → Disc)) => μ univ) hmap)⟩⟩
  have hlift : law.map f = limit := Subtype.ext hmap
  refine ⟨law, hlift, tendsto_of_forall_isOpen_le_liminf' ?_⟩
  intro G hG
  obtain ⟨U, hU, rfl⟩ := he.isInducing.isOpen_iff.mp hG
  have hmeasure (μ : ProbabilityMeasure (M × (ι → ℂ))) :
      (μ.map f : Measure _) U = (μ : Measure _) (f ⁻¹' U) :=
    hm.map_apply _ _
  have hfconv : Tendsto (fun n => (laws n).map f) atTop (𝓝 limit) := hconv
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hfconv hU
  rw [← hlift] at h
  simpa only [hmeasure] using h

theorem coordinateTightness : FiniteCompactificationSpec.coordinateTightnessStatement := by
  intro ι _ M _ _ _ _ laws limit hconv i ε hε
  let get (x : M × (ι → ℂ)) := x.2 i
  have hget : Continuous get := (continuous_apply i).comp continuous_snd
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous laws limit hconv hget
  have htight : IsTightMeasureSet
      {((law : ProbabilityMeasure ℂ) : Measure ℂ) |
        law ∈ insert (limit.map get) (range fun n => (laws n).map get)} :=
    isTightMeasureSet_of_isCompact_closure h.isCompact_insert_range.closure
  obtain ⟨K, hK, hmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight ε hε
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨R, hR.le, fun law hlaw => ?_⟩
  have hmem : (law.map get : Measure ℂ) ∈
      {((μ : ProbabilityMeasure ℂ) : Measure ℂ) |
        μ ∈ insert (limit.map get) (range fun n => (laws n).map get)} := by
    refine ⟨law.map get, ?_, rfl⟩
    rcases mem_insert_iff.mp hlaw with rfl | ⟨n, rfl⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_range_self n)
  refine (measure_mono (show {x : M × (ι → ℂ) | R < ‖x.2 i‖} ⊆
    get ⁻¹' Kᶜ from fun x hx hxK => (not_lt_of_ge (hKR _ hxK)) hx)).trans ?_
  rw [← Measure.map_apply hget.measurable hK.isClosed.measurableSet.compl]
  exact hmass _ hmem

theorem simultaneousTightness : FiniteCompactificationSpec.simultaneousTightnessStatement := by
  intro ι _ M _ _ _ _ _ laws limit hconv ε hε
  obtain ⟨tol, htol, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose R hR hbound using fun i => coordinateTightness laws limit hconv i (tol i) (htol i)
  refine ⟨R, hR, ?_, fun law hlaw => ?_⟩
  · have hbox : {x : M × (ι → ℂ) | ∀ i, ‖x.2 i‖ ≤ R i} =
        (univ : Set M) ×ˢ Set.pi univ (fun i => Metric.closedBall (0 : ℂ) (R i)) := by
      ext x
      simp [Set.mem_pi, Metric.mem_closedBall, dist_zero_right]
    rw [hbox]
    exact isCompact_univ.prod (isCompact_univ_pi fun i => isCompact_closedBall _ _)
  · have hcompl : {x : M × (ι → ℂ) | ∀ i, ‖x.2 i‖ ≤ R i}ᶜ =
        ⋃ i, {x : M × (ι → ℂ) | R i < ‖x.2 i‖} := by
      ext x
      simp
    rw [hcompl]
    exact ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i =>
      hbound i law hlaw)).trans hsum.le

end

end ComplexShiftLimits.FiniteCompactification
