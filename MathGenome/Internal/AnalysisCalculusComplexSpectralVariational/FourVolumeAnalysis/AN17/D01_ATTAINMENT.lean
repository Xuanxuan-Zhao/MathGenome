import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_ATTAINMENT
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CellBounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.AffineBounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C01_01
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.Structure

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_RELAXATION
open Filter MeasureTheory VariationalNotes.Sobolev VariationalNotes.Existence.Specs
open scoped Topology
namespace FourVolumeAnalysis.AN17

set_option maxHeartbeats 1000000 in
theorem attainment_conditional (relax : RelaxationSpecs.relaxation) :
    AttainmentSpecs.attainment := by
  intro m n _ _ p α C f hf Q μ D F R A
  obtain ⟨hrepr, hrel⟩ := relax (p := p) hf A
  refine ⟨hrepr, ?_⟩
  intro b hb K
  obtain ⟨hi, hl, _, hr⟩ := hrel b hb
  have : IsProbabilityMeasure μ :=
    ⟨by rw [show μ = volume.restrict (unitCube n : Set (Domain n)) from rfl,
      Measure.restrict_apply_univ, volume_unitCube]⟩
  have hα := hf.2.1
  have estimate (u) (hu : u ∈ K) : α * ‖D u‖ ^ p.real - C ≤ R u := by
    have hpow := lp_power_integrable p μ (D u)
    calc
      _ = ∫ x, α * ‖D u x‖ ^ p.real - C ∂μ := by
        rw [integral_sub (hpow.const_mul α) (integrable_const C), integral_const_mul,
          integral_lp_power p μ (D u)]
        simp
      _ ≤ R u := integral_mono ((hpow.const_mul α).sub (integrable_const C))
        (hi u hu).2.1 (fun x => ((cellBounds hf).2 (D u x)).2.2.1)
  let J := fun u => (R u : WithTop ℝ)
  have closedK : WeakSequentiallyClosed K := by
    intro v u hv ht
    obtain ⟨w, hw, he⟩ := (affine_closed Q p b).2.mem_of_tendsto ht
      (Eventually.of_forall fun j => Set.mem_image_of_mem (toWeakSpace ℝ _) (hv j))
    exact (toWeakSpace ℝ _).injective he ▸ hw
  have proper : ProperOn J K :=
    ⟨⟨b, by simp [K, affineClass]⟩, WithTop.coe_lt_top _⟩
  have lower : ∃ r : ℝ, ∀ u ∈ K, (r : WithTop ℝ) ≤ J u := by
    refine ⟨-C, fun u hu => WithTop.coe_le_coe.mpr ?_⟩
    apply le_trans _ (estimate u hu)
    linarith [mul_nonneg hα.le (Real.rpow_nonneg (norm_nonneg (D u)) p.real)]
  have coerc : CoerciveOn J K := by
    intro a
    let S := {u ∈ K | J u ≤ (a : WithTop ℝ)}
    refine (AffineBounds.affine_compactness (NeZero.pos n) Q (unitCube_isBounded n)
      m p hf.1 b S (fun _ h => h.1) ?_).1
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨max 1 ((a+C)/α), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    change ‖D u‖ ≤ _
    rcases le_total ‖D u‖ 1 with h | h
    · exact le_max_of_le_left h
    have hle : R u ≤ a := WithTop.coe_le_coe.mp hu.2
    have hpw := Real.rpow_le_rpow_of_exponent_le h hf.1.le
    rw [Real.rpow_one] at hpw
    apply le_max_of_le_right
    exact hpw.trans ((le_div_iff₀ hα).mpr (by linarith [estimate u hu.1]))
  have lsc : WeakSequentialLowerSemicontinuousOn J K := by
    intro v u hv hu ht
    exact hl u hu v ⟨hv, (weakTendsto_iff v u).mp ht⟩
  obtain ⟨r, hmin, ⟨u, hu, he⟩, _⟩ :=
    weakDirectMethod (reflexive Q p hf.1) J K closedK proper lower coerc lsc
  have hru : R u = r := WithTop.coe_eq_coe.mp he
  have minimal (v) (hv : v ∈ K) : R u ≤ R v := by
    rw [hru, ← EReal.coe_le_coe_iff, ← hmin]
    exact iInf₂_le_of_le v hv le_rfl
  refine ⟨u, hu, minimal, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (minimal v hv).trans (hi v hv).2.2
  · intro t ht
    obtain ⟨v, ⟨hv, _⟩, htend⟩ := (hr u hu).2
    exact ge_of_tendsto htend (Eventually.of_forall fun j => ht ⟨v j, hv j, rfl⟩)

end FourVolumeAnalysis.AN17

theorem _root_.«FourVolumeAnalysis».«AN17».«attainment» : _root_.«FourVolumeAnalysis».«AN17».«AttainmentSpecs».«attainment» :=
  @_root_.«FourVolumeAnalysis».«AN17».«attainment_conditional» (@_root_.«FourVolumeAnalysis».«AN17».«relaxation»)
