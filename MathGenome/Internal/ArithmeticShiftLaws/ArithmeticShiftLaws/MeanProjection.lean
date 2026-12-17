import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MeanProjection
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Projections
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MeanProjection

open Filter Function MeasureTheory ShiftLimits.ProcessSpec
open scoped Topology

namespace ArithmeticShiftLaws.MeanProjection

open ComplexShiftLimits.MeanProjection (invariantField koopman invariantField_le)

theorem unitaryMeanProjection : Specs.UnitaryMeanProjection :=
  ComplexShiftLimits.MeanProjection.unitaryMeanProjection

theorem fixedSubspace : Specs.FixedSubspace :=
  ComplexShiftLimits.MeanProjection.fixedSubspace

theorem ergodicIffFixedConstants : Specs.ErgodicIffFixedConstants :=
  ComplexShiftLimits.MeanProjection.ergodicIffFixedConstants

theorem koopmanMeanProjection : Specs.KoopmanMeanProjection :=
  ComplexShiftLimits.MeanProjection.koopmanMeanProjection

theorem koopmanMeanConditionalExpectation : Specs.KoopmanMeanConditionalExpectation := by
  intro Ω mΩ μ _ T hT f
  obtain ⟨hm, hlim⟩ := koopmanMeanProjection hT f
  let : Fact (invariantField μ T ≤ mΩ) := ⟨hm⟩
  refine ⟨(lpMeas ℂ ℂ (invariantField μ T) 2 μ).starProjection f, hlim, ?_⟩
  simpa only [Lp.toLp_coeFn] using
    Projections.conditionalProjection (invariantField μ T) hm (f : Ω → ℂ) (Lp.memLp f)

private theorem coe_koopman_iterate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ) (n : ℕ) :
    (((koopman hT : Lp ℂ 2 μ → Lp ℂ 2 μ)^[n]) f : Ω → ℂ) =ᵐ[μ]
      (f : Ω → ℂ) ∘ T^[n] := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ T]
    exact (Lp.coeFn_compMeasurePreserving _ hT).trans
      (hT.quasiMeasurePreserving.ae_eq_comp ih)

private theorem coe_koopman_average
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ) (n : ℕ) :
    ((birkhoffAverage ℂ (koopman hT) id n f : Lp ℂ 2 μ) : Ω → ℂ) =ᵐ[μ]
      birkhoffAverage ℂ T (f : Ω → ℂ) n := by
  have hs := (Lp.coeFn_finsetSum (Finset.range n)
    (fun j => (koopman hT : Lp ℂ 2 μ → Lp ℂ 2 μ)^[j] f)).trans
    (eventuallyEq_sum (fun j _ => coe_koopman_iterate hT f j))
  have ha := Lp.coeFn_smul ((n : ℂ)⁻¹)
    (∑ j ∈ Finset.range n, (koopman hT : Lp ℂ 2 μ → Lp ℂ 2 μ)^[j] f)
  filter_upwards [ha, hs] with x hax hsx
  simp only [Finset.sum_apply, Function.comp_apply] at hsx
  simpa [birkhoffAverage, birkhoffSum, Pi.smul_apply] using hax.trans
    (congrArg (((n : ℂ)⁻¹) • ·) hsx)

private theorem shift_preserving {E : Type*} [MeasurableSpace E] (law : ProcessLaw E)
    (h : Stationary law) : MeasurePreserving shift (law : Measure (Path E)) law :=
  ⟨Measurable.of_eval (fun i => measurable_pi_apply (i + 1)),
    congrArg (fun p : ProcessLaw E => (p : Measure (Path E))) h⟩

theorem stationaryMeanConditionalExpectation : Specs.StationaryMeanConditionalExpectation := by
  intro E _ law hstat f hf
  let μ : Measure (Path E) := law
  let hT := shift_preserving law hstat
  let F := hf.toLp f
  let A := fun N => birkhoffAverage ℂ (koopman hT) id N F
  have hA (N : ℕ) : (A N : Path E → ℂ) =ᵐ[μ] birkhoffAverage ℂ shift f N :=
    (coe_koopman_average hT F N).trans
      (hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℂ hf.coeFn_toLp N)
  have hN (N : ℕ) : MemLp (birkhoffAverage ℂ shift f N) 2 μ :=
    (Lp.memLp (A N)).ae_eq (hA N)
  have hrep (N : ℕ) : (hN N).toLp (birkhoffAverage ℂ shift f N) = A N :=
    Lp.ext ((hN N).coeFn_toLp.trans (hA N).symm)
  obtain ⟨p, hp, hpcond⟩ := koopmanMeanConditionalExpectation hT F
  refine ⟨p, hN, ?_, hpcond.trans (condExp_congr_ae hf.coeFn_toLp)⟩
  simpa only [hrep] using hp

private theorem pullback_semiconj
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {ν : Measure Y}
    {S : Ω → Ω} {T : Y → Y} {X : Ω → Y}
    (hS : MeasurePreserving S μ μ) (hT : MeasurePreserving T ν ν)
    (hX : MeasurePreserving X μ ν) (hXT : Semiconj X S T) :
    Semiconj (Lp.compMeasurePreservingₗᵢ ℂ X hX : Lp ℂ 2 ν → Lp ℂ 2 μ)
      (koopman hT) (koopman hS) := by
  intro f
  apply Lp.ext
  have hl := (Lp.coeFn_compMeasurePreserving (koopman hT f) hX).trans
    (hX.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hT))
  have hr := (Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving X hX f) hS).trans
    (hS.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hX))
  exact hl.trans (EventuallyEq.trans (Eventually.of_forall fun x => congrArg f (hXT x).symm)
    hr.symm)

theorem ergodicFactorConditionalExpectation : Specs.ErgodicFactorConditionalExpectation := by
  intro Ω Y _ _ μ ν _ _ S T X hS hX hXT hErg g hg
  let hT := hErg.toMeasurePreserving
  let P : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ X hX
  let f := hg.toLp g
  obtain ⟨q, hq, hqcond⟩ := koopmanMeanConditionalExpectation hT f
  have hqmem : q ∈ lpMeas ℂ ℂ (invariantField ν T) 2 ν :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (stronglyMeasurable_condExp.aestronglyMeasurable.congr hqcond.symm)
  have hqfix : koopman hT q = q := by
    change q ∈ (koopman hT).eqLocus (1 : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    rw [fixedSubspace hT]
    exact hqmem
  obtain ⟨c, hc⟩ := ((ergodicIffFixedConstants hT).mp hErg q).mp hqfix
  have hcmean : c = ∫ y, g y ∂ν := by
    calc
      c = ∫ y, Function.const Y c y ∂ν := by simp
      _ = ∫ y, q y ∂ν := integral_congr_ae hc.symm
      _ = ∫ y, ν[(f : Y → ℂ) | invariantField ν T] y ∂ν := integral_congr_ae hqcond
      _ = ∫ y, f y ∂ν := integral_condExp invariantField_le
      _ = ∫ y, g y ∂ν := integral_congr_ae hg.coeFn_toLp
  have hcomm : Semiconj P (koopman hT) (koopman hS) := pullback_semiconj hS hT hX hXT
  have havg (N : ℕ) :
      P (birkhoffAverage ℂ (koopman hT) id N f) =
        birkhoffAverage ℂ (koopman hS) id N (P f) := by
    simp only [birkhoffAverage, birkhoffSum, map_smul, map_sum, id_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hcomm.iterate_right j f
  have hPq : Tendsto (fun N => birkhoffAverage ℂ (koopman hS) id N (P f)) atTop (𝓝 (P q)) := by
    simpa only [Function.comp_def, havg] using (P.continuous.tendsto q).comp hq
  obtain ⟨p, hp, hpcond⟩ := koopmanMeanConditionalExpectation hS (P f)
  have hpf : (P f : Ω → ℂ) =ᵐ[μ] g ∘ X :=
    (Lp.coeFn_compMeasurePreserving f hX).trans
      (hX.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
  have hpc : (p : Ω → ℂ) =ᵐ[μ] Function.const Ω c := by
    rw [tendsto_nhds_unique hp hPq]
    exact (Lp.coeFn_compMeasurePreserving q hX).trans
      (hX.quasiMeasurePreserving.ae_eq_comp hc)
  rw [← hcmean]
  exact (condExp_congr_ae hpf.symm).trans (hpcond.symm.trans hpc)

theorem joiningConditionalExpectation : Specs.JoiningConditionalExpectation := by
  intro A E _ _ joint hstat hErg g b hg hb
  let μ : Measure (Path (A × E)) := joint
  let ν : Measure (Path E) := secondProcessMarginal joint
  let X : Path (A × E) → Path E := fun x i => (x i).2
  have hX : MeasurePreserving X μ ν :=
    ⟨Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)), rfl⟩
  have hL2 : MemLp g 2 ν :=
    (memLp_const b).mono' hg.aestronglyMeasurable (Eventually.of_forall fun x =>
      hb x)
  exact ergodicFactorConditionalExpectation (shift_preserving joint hstat) hX
    (fun _ => rfl) hErg g hL2

end ArithmeticShiftLaws.MeanProjection
