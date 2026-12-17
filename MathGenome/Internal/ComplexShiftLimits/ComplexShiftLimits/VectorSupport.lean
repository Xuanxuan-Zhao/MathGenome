import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.VectorSupport
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Recovery
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TorusFibre
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.MeasurableIntegral
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate MeasureTheory InnerProductSpace
open ShiftLimits.ProcessSpec
open ComplexShiftLimits.EntropySpec ComplexShiftLimits.NoiseSpec ComplexShiftLimits.LatticeSpec

namespace ComplexShiftLimits.VectorSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open private character_continuous torusFourierMoment_rotate torusLaw_eq_of_fourier
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TorusFibre
open private measurable_kernel completed_mono map_completion
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

abbrev signalObservationLaw := @VectorSupportSpec.signalObservationLaw

private def signal {s : ℕ} (x : Path (Torus s × Torus s)) : Path (Torus s) :=
  fun i => (x i).1

private def obs {s : ℕ} (x : Path (Torus s × Torus s)) : Path (Torus s) :=
  fun i => (x i).2

private def pairObservation {s : ℕ} (sg : Path (Torus s) × Path (Torus s)) :
    Path (Torus s × Torus s) := fun i => (sg.1 i, sg.1 i * sg.2 i)

@[fun_prop] private theorem measurable_signal {s : ℕ} : Measurable (signal (s := s)) := by
  exact measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)

@[fun_prop] private theorem measurable_obs {s : ℕ} : Measurable (obs (s := s)) := by
  exact measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i)

@[fun_prop] private theorem continuous_signal {s : ℕ} : Continuous (signal (s := s)) :=
  continuous_pi fun i => continuous_fst.comp (continuous_apply i)

@[fun_prop] private theorem continuous_obs {s : ℕ} : Continuous (obs (s := s)) :=
  continuous_pi fun i => continuous_snd.comp (continuous_apply i)

@[fun_prop] private theorem continuous_pairObservation {s : ℕ} :
    Continuous (pairObservation (s := s)) :=
  continuous_pi fun i => ((continuous_apply i).comp continuous_fst).prodMk
    (((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))

private theorem measurable_pairObservation {s : ℕ} :
    Measurable (pairObservation (s := s)) := by fun_prop

private theorem continuous_rotate {s : ℕ} (ν : ProbabilityMeasure (Torus s)) :
    Continuous (fun a => rotateTorusLaw a ν) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro f
  simp only [rotateTorusLaw]
  have hc : Continuous (Function.uncurry (fun a z : Torus s => f (a * z))) := by
    exact f.continuous.comp (continuous_fst.mul continuous_snd)
  have h := continuous_parametric_integral_of_continuous (μ := (ν : Measure _)) hc
    (s := Set.univ) isCompact_univ
  simp only [Measure.restrict_univ] at h
  convert h using 1
  funext a
  exact integral_map (by fun_prop) f.continuous.aestronglyMeasurable

private theorem rotate_mul {s : ℕ} (a b : Torus s) (ν : ProbabilityMeasure (Torus s)) :
    rotateTorusLaw a (rotateTorusLaw b ν) = rotateTorusLaw (a * b) ν := by
  apply Subtype.ext
  change ((ν : Measure (Torus s)).map (fun z => b * z)).map (fun z => a * z) =
    (ν : Measure (Torus s)).map (fun z => (a * b) * z)
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_assoc]

private theorem rotate_injective {s : ℕ} (ν : ProbabilityMeasure (Torus s))
    (h : torusStabilizer ν = {1}) : Function.Injective (fun a => rotateTorusLaw a ν) := by
  intro a b hab
  have he := congrArg (rotateTorusLaw b⁻¹) hab
  simp only [rotate_mul, inv_mul_cancel] at he
  have h1 : rotateTorusLaw (1 : Torus s) ν = ν := by
    apply Subtype.ext
    change (ν : Measure (Torus s)).map (fun z => 1 * z) = _
    simp
  rw [h1] at he
  have hm : b⁻¹ * a ∈ torusStabilizer ν := he
  rw [h, mem_singleton_iff, inv_mul_eq_one] at hm
  exact hm.symm

private theorem measurable_rotate {s : ℕ} (ν : ProbabilityMeasure (Torus s)) :
    Measurable (fun a => rotateTorusLaw a ν) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro u hu
  change Measurable (fun a => (ν : Measure (Torus s)).map (fun z => a * z) u)
  have he (a : Torus s) : (ν : Measure (Torus s)).map (fun z => a * z) u =
      (ν : Measure (Torus s)) (Prod.mk a ⁻¹' ((fun p : Torus s × Torus s => p.1 * p.2) ⁻¹' u)) :=
    Measure.map_apply (measurable_const.mul measurable_id) hu
  simp_rw [he]
  exact measurable_measure_prodMk_left (measurable_mul hu)

private theorem stationary_iid {s : ℕ} (ν : ProbabilityMeasure (Torus s)) :
    Stationary (iid ν) := by
  apply Subtype.ext
  exact Measure.map_infinitePi_infinitePi_of_inj (add_left_injective (1 : ℤ))

private theorem stationary_pair {s : ℕ} {σ : ProcessLaw (Torus s)}
    (ν : ProbabilityMeasure (Torus s)) (hσ : Stationary σ) :
    Stationary (signalObservationLaw σ ν) := by
  apply Subtype.ext
  have hm : Measurable (shift (E := Torus s)) := by unfold shift; fun_prop
  have hm' : Measurable (shift (E := Torus s × Torus s)) := by unfold shift; fun_prop
  have hs : (σ : Measure (Path (Torus s))).map shift = σ :=
    congrArg ProbabilityMeasure.toMeasure hσ
  have hn : (iid ν : Measure (Path (Torus s))).map shift = iid ν :=
    congrArg ProbabilityMeasure.toMeasure (stationary_iid ν)
  let Q := (σ : Measure (Path (Torus s))).prod (iid ν : Measure (Path (Torus s)))
  change (Q.map pairObservation).map shift = Q.map pairObservation
  rw [Measure.map_map hm' measurable_pairObservation]
  change Measure.map (pairObservation ∘ Prod.map shift shift) Q = _
  rw [← Measure.map_map measurable_pairObservation (hm.prodMap hm)]
  unfold Q
  rw [← Measure.map_prod_map _ _ hm hm, hs, hn]

private theorem firstMarginal {s : ℕ} (σ : ProcessLaw (Torus s))
    (ν : ProbabilityMeasure (Torus s)) :
    firstProcessMarginal (signalObservationLaw σ ν) = σ := by
  apply Subtype.ext
  change (((σ : Measure (Path (Torus s))).prod (iid ν : Measure (Path (Torus s)))).map
    pairObservation).map signal = (σ : Measure (Path (Torus s)))
  rw [Measure.map_map measurable_signal measurable_pairObservation]
  change Measure.map Prod.fst _ = _
  simp

private abbrev rotatedPath {s : ℕ} (ν : ProbabilityMeasure (Torus s))
    (x : Path (Torus s × Torus s)) (i : ℤ) := rotateTorusLaw (signal x i) ν

private theorem finiteRotation {s : ℕ} (ν : ProbabilityMeasure (Torus s))
    (a : Path (Torus s)) (J : Finset ℤ) :
    (iid ν : Measure (Path (Torus s))).map (fun g (i : J) => a i * g i) =
      Measure.pi (fun i : J => (rotateTorusLaw (a i) ν : Measure _)) := by
  change (Measure.infinitePi (fun _ : ℤ => (ν : Measure _))).map
    ((fun (g : J → Torus s) (i : J) => a i * g i) ∘
      (J.restrict : Path (Torus s) → J → Torus s)) = _
  have hr : Measurable (J.restrict : Path (Torus s) → J → Torus s) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℤ)
  rw [← Measure.map_map (by fun_prop) hr, Measure.infinitePi_map_restrict]
  let f (i : J) (z : Torus s) := a i * z
  have (i : J) : IsProbabilityMeasure ((ν : Measure (Torus s)).map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const.mul measurable_id).aemeasurable).2 inferInstance
  exact Measure.pi_map_pi (f := f) (fun _ => (measurable_const.mul measurable_id).aemeasurable)

private theorem measurable_finiteKernelProduct {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {K : Ω → Path (ProbabilityMeasure E)}
    (J : Finset ℤ) (hK : ∀ i : J, Measurable (fun x => K x i)) :
    Measurable (finiteKernelProduct K J) := by
  apply Measurable.subtype_mk
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨v, hv, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_fun_prod _ fun i _ =>
    (Measure.measurable_coe (show MeasurableSet (v i) from hv i (mem_univ i))).comp
      (measurable_subtype_coe.comp (hK i))

set_option maxHeartbeats 800000 in
private theorem rotatedHypotheses {s : ℕ} {σ : ProcessLaw (Torus s)}
    (ν : ProbabilityMeasure (Torus s)) (hσ : Stationary σ) (hz : processEntropy σ = 0) :
    RecoveryHypotheses (signalObservationLaw σ ν) (rotatedPath ν) := by
  let μ := signalObservationLaw σ ν
  let P : Measure (Path (Torus s × Torus s)) := μ
  have hrot : Measurable (fun a => rotateTorusLaw a ν) := measurable_rotate ν
  have hs : Measurable[observedField P signal univ] signal := by
    let f : Path (Torus s × Torus s) → (↑(univ : Set ℤ) : Type) → Torus s := fun x i => signal x i
    have hf : Measurable[observedField P signal univ] f := (Measurable.of_comap_le le_rfl :
      Measurable[MeasurableSpace.comap f inferInstance] f).mono le_eventuallyMeasurableSpace le_rfl
    exact (@measurable_pi_iff _ ℤ _ (observedField P signal univ) _ signal).2 fun i =>
      (measurable_pi_apply (⟨i, mem_univ i⟩ : (univ : Set ℤ))).comp hf
  have hk : ∀ i, Measurable[observedField P signal univ] (fun x => rotatedPath ν x i) :=
    fun i => hrot.comp ((measurable_pi_apply i).comp hs)
  refine ⟨stationary_pair ν hσ, by simpa only [firstMarginal] using hz,
    (@measurable_pi_iff _ ℤ _ (observedField P signal univ) _ (rotatedPath ν)).2 hk,
    ae_of_all _ (fun _ => rfl), fun J => ?_⟩
  let k := finiteKernelProduct (rotatedPath ν) J
  have hkm : Measurable[observedField P signal univ] k :=
    @measurable_finiteKernelProduct _ _ (observedField P signal univ) _ (rotatedPath ν) J
      (fun i => hk i)
  refine ⟨hkm, fun u hu t ht => ?_⟩
  obtain ⟨t', ⟨v, hv, rfl⟩, ht'⟩ := ht
  let t₀ : Set (Path (Torus s × Torus s)) := signal ⁻¹' ((fun (a : Path (Torus s)) (i : (univ : Set ℤ)) => a (i : ℤ)) ⁻¹' v)
  have hf : Measurable (fun x (i : (univ : Set ℤ)) => signal (s := s) x i) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply (i : ℤ)).comp measurable_signal
  have ht₀ : MeasurableSet t₀ := hf hv
  let u₀ : Set (Path (Torus s × Torus s)) := (fun x (i : J) => obs (s := s) x i) ⁻¹' u
  have hu₀ : MeasurableSet u₀ :=
    (measurable_pi_iff.2 fun i : J => (measurable_pi_apply (i : ℤ)).comp measurable_obs) hu
  have hkm₀ : Measurable fun x => (k x : Measure _) u := by
    have hkm' : Measurable k :=
      measurable_finiteKernelProduct J fun i =>
        hrot.comp ((measurable_pi_apply (i : ℤ)).comp measurable_signal)
    exact (Measure.measurable_coe hu).comp (measurable_subtype_coe.comp hkm')
  change (∫⁻ x in t, (k x : Measure _) u ∂P.completion) =
    P.completion (t ∩ (fun x (i : J) => obs (s := s) x i) ⁻¹' u)
  rw [Measure.restrict_congr_set (show t =ᵐ[P.completion] t₀ from ht')]
  change _ = P (t ∩ u₀)
  have htc : t =ᵐ[P] t₀ := ht'
  rw [measure_congr (htc.inter (Filter.EventuallyEq.rfl : _ =ᵐ[P] _))]
  rw [← lintegral_indicator ht₀.nullMeasurableSet]
  have hid : @Measurable (NullMeasurableSpace _ P) (Path (Torus s × Torus s)) _ _ id :=
    fun _ h => h.nullMeasurableSet
  have heq := lintegral_map (hkm₀.indicator ht₀) hid (μ := P.completion)
  rw [map_completion P measurable_id, Measure.map_id] at heq
  refine heq.symm.trans ?_
  let Q := (σ : Measure (Path (Torus s))).prod (iid ν : Measure (Path (Torus s)))
  have hP : P = Q.map pairObservation := rfl
  rw [hP, lintegral_map (hkm₀.indicator ht₀) measurable_pairObservation,
    Measure.map_apply measurable_pairObservation (ht₀.inter hu₀),
    Measure.prod_apply (measurable_pairObservation (ht₀.inter hu₀)),
    lintegral_prod _ (by fun_prop)]
  apply lintegral_congr
  intro a
  by_cases ha : (fun i : (univ : Set ℤ) => a i) ∈ v
  · have he : ∀ g : Path (Torus s), pairObservation (a, g) ∈ t₀ := fun _ => ha
    simp only [indicator_of_mem (he _), k]
    change (∫⁻ _ : Path (Torus s),
      Measure.pi (fun i : J => (rotateTorusLaw (a i) ν).toMeasure) u ∂(iid ν).toMeasure) = _
    rw [lintegral_const, measure_univ, mul_one, ← finiteRotation ν a J]
    have hr : Measurable (fun (g : Path (Torus s)) (i : J) => a i * g i) :=
      measurable_pi_iff.2 fun i => (measurable_const (a := a i)).mul
        (measurable_pi_apply (i : ℤ))
    refine (Measure.map_apply (μ := (iid ν).toMeasure) hr hu).trans ?_
    congr 1
    ext g
    simp [t₀, u₀, ha, signal, obs, pairObservation]
  · have he : ∀ g : Path (Torus s), pairObservation (a, g) ∉ t₀ := fun _ => ha
    simp only [indicator_of_notMem (he _), lintegral_zero]
    have hempty : Prod.mk a ⁻¹' (pairObservation ⁻¹' (t₀ ∩
        (fun x (i : J) => obs (s := s) x i) ⁻¹' u)) = ∅ := by
      ext g
      simp [t₀, ha, signal, obs, pairObservation]
    rw [hempty, measure_empty]

open private observed_mono from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPast

private theorem kernel_measurable_past {s : ℕ} {σ : ProcessLaw (Torus s)}
    (ν : ProbabilityMeasure (Torus s)) (hσ : Stationary σ) (hz : processEntropy σ = 0) :
    let P : Measure (Path (Torus s × Torus s)) := signalObservationLaw σ ν
    Measurable[observedField P obs (Iio 0)] (rotatedPath ν) := by
  intro P
  have hh : kernelField P (rotatedPath ν) = remotePast P obs :=
    (Recovery.recovery _ _ (rotatedHypotheses ν hσ hz)).1
  apply (measurable_kernel P (rotatedPath ν)).mono _ le_rfl
  rw [hh]
  have he : {i : ℤ | i ≤ -(1 : ℤ)} = Iio 0 := by ext i; simp only [mem_ofPred_eq, mem_Iio]; omega
  rw [← he]
  exact iInf_le _ (1 : ℕ+)

private theorem measurable_fourier {s : ℕ} (u : ExponentVector s) :
    Measurable (fun v : ProbabilityMeasure (Torus s) => torusFourierMoment v u) := by
  let κ : ProbabilityTheory.Kernel (ProbabilityMeasure (Torus s)) (Torus s) :=
    ⟨ProbabilityMeasure.toMeasure, measurable_subtype_coe⟩
  exact ((continuous_subtype_val.comp (character_continuous u)).stronglyMeasurable.integral_kernel
        (κ := κ)).measurable

theorem recoverSignalAndNoise : VectorSupportSpec.recoverSignalAndNoise := by
  intro s σ ν hs hz hn
  let P : Measure (Path (Torus s × Torus s)) := signalObservationLaw σ ν
  let e := ((continuous_rotate ν).isClosedEmbedding (rotate_injective ν hn)).isEmbedding.toHomeomorph
  refine ⟨⟨e, fun a => rfl⟩, ?_⟩
  have hk : Measurable[observedField P obs univ] (rotatedPath ν) :=
    (kernel_measurable_past ν hs hz).mono (observed_mono (subset_univ (Iio 0))) le_rfl
  have hS : Measurable[observedField P obs univ] signal := by
    refine (@measurable_pi_iff _ ℤ _ (observedField P obs univ) _ signal).2 fun i => ?_
    let T (a : Torus s) (u : ExponentVector s) := torusFourierMoment (rotateTorusLaw a ν) u
    have hc : Continuous T := continuous_pi fun u => by
      simp only [T, torusFourierMoment_rotate]
      exact (continuous_subtype_val.comp (character_continuous u)).mul continuous_const
    have hi : Function.Injective T := fun a b h =>
      rotate_injective ν hn (torusLaw_eq_of_fourier _ _ (fun u => congrFun h u))
    apply (hc.isClosedEmbedding hi).measurableEmbedding.measurable_comp_iff.mp
    refine (@measurable_pi_iff _ (ExponentVector s) _ (observedField P obs univ) _ _).2 fun u => ?_
    exact (measurable_fourier u).comp ((measurable_pi_apply i).comp hk)
  refine ⟨hS, (@measurable_pi_iff _ ℤ _ (observedField P obs univ) _ _).2 fun i => ?_⟩
  let g : Path (Torus s × Torus s) → (↑(univ : Set ℤ) : Type) → Torus s := fun x j => obs x j
  have hg : Measurable[observedField P obs univ] g :=
    (Measurable.of_comap_le le_rfl : Measurable[MeasurableSpace.comap g inferInstance] g).mono
      le_eventuallyMeasurableSpace le_rfl
  exact (((measurable_pi_apply i).comp hS).inv).mul
    ((measurable_pi_apply (⟨i, mem_univ i⟩ : (univ : Set ℤ))).comp hg)

private theorem continuous_monomial {s : ℕ} (F : Finset ℤ) (v : ℤ → ExponentVector s) :
    Continuous (fun x : Path (Torus s) => ∏ i ∈ F, (torusCharacter (v i) (x i) : ℂ)) :=
  continuous_finsetProd _ fun i _ =>
    continuous_subtype_val.comp ((character_continuous (v i)).comp (continuous_apply i))

private theorem integral_weighted_monomial {s : ℕ} (σ : ProcessLaw (Torus s))
    (ν : ProbabilityMeasure (Torus s)) (F : Finset ℤ) (v : ℤ → ExponentVector s)
    (f : Path (Torus s) → ℂ) (hf : Continuous f) :
    (∫ x, f (signal x) * ∏ i ∈ F, (torusCharacter (v i) (obs x i) : ℂ)
      ∂(signalObservationLaw σ ν : Measure _)) =
    (∫ a, f a * ∏ i ∈ F, ((torusCharacter (v i) (a i) : ℂ) * torusFourierMoment ν (v i))
      ∂σ.toMeasure) := by
  have hm : Continuous fun x : Path (Torus s × Torus s) =>
      f (signal x) * ∏ i ∈ F, (torusCharacter (v i) (obs x i) : ℂ) :=
    (hf.comp (by fun_prop)).mul ((continuous_monomial F v).comp (by fun_prop))
  change (∫ x, _ ∂(σ.toMeasure.prod (iid ν).toMeasure |>.map pairObservation)) = _
  rw [integral_map measurable_pairObservation.aemeasurable hm.aestronglyMeasurable]
  have hint : Integrable ((fun x => f (signal x) *
      ∏ i ∈ F, (torusCharacter (v i) (obs x i) : ℂ)) ∘ pairObservation)
      (σ.toMeasure.prod (iid ν).toMeasure) :=
    (hm.comp continuous_pairObservation).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_prod _ hint).trans ?_
  apply integral_congr_ae
  filter_upwards with a
  change (∫ g : Path (Torus s), f a * ∏ i ∈ F,
    (torusCharacter (v i) (a i * g i) : ℂ) ∂(iid ν).toMeasure) = _
  rw [integral_const_mul]
  congr 1
  let m : (F → Torus s) → ℂ := fun z => ∏ i : F, (torusCharacter (v i) (z i) : ℂ)
  have hmc : Continuous m := continuous_finsetProd _ fun i _ =>
    continuous_subtype_val.comp ((character_continuous (v i)).comp (continuous_apply i))
  calc
    _ = ∫ g, m ((fun k (i : F) => a i * k i) g) ∂(iid ν).toMeasure := by
      apply integral_congr_ae
      filter_upwards with g
      exact (Finset.prod_coe_sort F (fun i => (torusCharacter (v i) (a i * g i) : ℂ))).symm
    _ = ∫ z, m z ∂Measure.pi (fun i : F => (rotateTorusLaw (a i) ν : Measure _)) := by
      rw [← finiteRotation ν a F]
      have hr : Measurable (fun (g : Path (Torus s)) (i : F) => a i * g i) :=
        measurable_pi_iff.2 fun i => (measurable_const (a := a i)).mul
          (measurable_pi_apply (i : ℤ))
      exact (integral_map hr.aemeasurable hmc.aestronglyMeasurable).symm
    _ = _ := by
      let μ (i : F) := (rotateTorusLaw (a i) ν).toMeasure
      refine (integral_fintype_prod_eq_prod (μ := μ)
        (fun (i : F) (z : Torus s) => (torusCharacter (v i) z : ℂ))).trans ?_
      change (∏ i : F, torusFourierMoment (rotateTorusLaw (a i) ν) (v i)) = _
      simp only [torusFourierMoment_rotate]
      exact Finset.prod_coe_sort F (fun i =>
        (torusCharacter (v i) (a i) : ℂ) * torusFourierMoment ν (v i))

private theorem integral_monomial {s : ℕ} (σ : ProcessLaw (Torus s))
    (ν : ProbabilityMeasure (Torus s)) (F : Finset ℤ) (v : ℤ → ExponentVector s) :
    mixedTorusMoment (secondProcessMarginal (signalObservationLaw σ ν)) F v =
      ∫ a, ∏ i ∈ F, ((torusCharacter (v i) (a i) : ℂ) * torusFourierMoment ν (v i))
        ∂σ.toMeasure := by
  change (∫ x : Path (Torus s), ∏ i ∈ F, (torusCharacter (v i) (x i) : ℂ)
      ∂((signalObservationLaw σ ν).toMeasure.map obs)) = _
  rw [integral_map
    (by fun_prop : Measurable (obs (s := s))).aemeasurable
    (continuous_monomial F v).aestronglyMeasurable]
  simpa only [one_mul] using integral_weighted_monomial σ ν F v (fun _ => 1) continuous_const

/-- A countably generated observable of a completed pullback has a measurable
version on the observation space. -/
private theorem factor_completed {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [mE : MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] (P : Measure Ω)
    {f : Ω → D} {g : Ω → E}
    (hg : Measurable[completedField P (MeasurableSpace.comap f inferInstance)] g) :
    ∃ k : D → E, Measurable k ∧ g =ᵐ[P] k ∘ f := by
  classical
  obtain ⟨U, hU, hgen⟩ := (inferInstance : MeasurableSpace.CountablyGenerated E).1
  have hsets (u : U) : ∃ v : Set D, MeasurableSet v ∧ g ⁻¹' (u : Set E) =ᵐ[P] f ⁻¹' v := by
    have hu : MeasurableSet (u : Set E) := by
      rw [hgen]
      exact .basic _ u.property
    obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := hg hu
    exact ⟨v, hv, he⟩
  choose v hv he using hsets
  have : Countable U := hU.to_subtype
  let A := {x | ∀ u : U, x ∈ g ⁻¹' (u : Set E) ↔ x ∈ f ⁻¹' v u}
  have ha : ∀ᵐ x ∂P, x ∈ A :=
    eventually_countable_forall.2 fun u => (he u).mono fun _ h => iff_of_eq h
  let fa : A → D := f ∘ Subtype.val
  let ga : A → E := g ∘ Subtype.val
  have hm : Measurable[MeasurableSpace.comap fa inferInstance] ga := by
    show @Measurable A E (MeasurableSpace.comap fa inferInstance) mE ga
    rw [hgen]
    refine @measurable_generateFrom _ _ (MeasurableSpace.comap fa inferInstance) U ga fun u hu => ⟨v ⟨u, hu⟩, hv ⟨u, hu⟩, ?_⟩
    ext x
    exact (x.property ⟨u, hu⟩).symm
  obtain ⟨k, hk, hk'⟩ := hm.exists_eq_measurable_comp
  refine ⟨k, hk, ha.mono fun x hx => ?_⟩
  exact congrFun hk' ⟨x, hx⟩

open private character_sum character_single from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TorusFibre

private abbrev PastCoordinate (s : ℕ) := (↑(Iio (0 : ℤ)) : Type) × Fin s

private def past {s : ℕ} (x : Path (Torus s × Torus s)) (i : PastCoordinate s) :
    Circle := obs x i.1 i.2

@[fun_prop] private theorem measurable_past {s : ℕ} : Measurable (past (s := s)) := by
  exact measurable_pi_iff.2 fun j =>
    (measurable_pi_apply j.2).comp ((measurable_pi_apply (j.1 : ℤ)).comp measurable_obs)

private theorem past_completed {s : ℕ} (P : Measure (Path (Torus s × Torus s))) :
    observedField P obs (Iio 0) ≤ completedField P (MeasurableSpace.comap (past (s := s)) inferInstance) := by
  apply completed_mono
  let M := MeasurableSpace.comap (past (s := s)) inferInstance
  have hm : Measurable[M] (fun x (i : (Iio (0 : ℤ) : Set ℤ)) => obs (s := s) x i) :=
    (@measurable_pi_iff _ (↑(Iio (0 : ℤ)) : Type) _ M _ _).2 fun i =>
      (@measurable_pi_iff _ (Fin s) _ M _ _).2 fun j =>
        (measurable_pi_apply (i, j)).comp (comap_measurable (past (s := s)))
  exact hm.comap_le

private theorem past_monomial {s : ℕ} (H : Finset (PastCoordinate s))
    (a : PastCoordinate s → ℤ) (u : ExponentVector s) :
    ∃ (F : Finset ℤ) (v : ℤ → ExponentVector s),
      (∀ h ∈ F, h < 0) ∧ v 0 = u ∧
      ∀ x, FourierTestsSpec.cylinderMonomial H a (past x) =
        ∏ i ∈ F, (torusCharacter (v i) (obs x i) : ℂ) := by
  classical
  let time (i : PastCoordinate s) : ℤ := i.1
  let F := H.image time
  let v (j : ℤ) : ExponentVector s :=
    if j = 0 then u else ∑ i ∈ H with time i = j, Pi.single i.2 (a i)
  have hF (h : ℤ) (hh : h ∈ F) : h < 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    exact i.1.property
  refine ⟨F, v, hF, by simp [v], fun x => ?_⟩
  change (∏ i ∈ H, (past x i : ℂ) ^ a i) = _
  rw [← Finset.prod_fiberwise_of_maps_to (t := F) (g := time)
    (fun i hi => Finset.mem_image_of_mem time hi)]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [v, ite_eq_right (ne_of_lt (hF j hj)), character_sum]
  change _ = Circle.coeHom (∏ i ∈ H with time i = j, torusCharacter (Pi.single i.2 (a i)) (obs x j))
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [character_single]
  change (past x i : ℂ) ^ a i = (↑(obs x j i.2 ^ a i) : ℂ)
  rw [Circle.coe_zpow, ← (Finset.mem_filter.mp hi).2]
  rfl

private theorem pairing {s : ℕ} (σ : ProcessLaw (Torus s)) (ν : ProbabilityMeasure (Torus s))
    (F : Finset ℤ) (v : ℤ → ExponentVector s) (hF : 0 ∉ F) :
    (∫ x, ((torusCharacter (v 0) (signal x 0) : ℂ) * torusFourierMoment ν (v 0)) *
        ∏ i ∈ F, (torusCharacter (v i) (obs x i) : ℂ)
        ∂(signalObservationLaw σ ν : Measure _)) =
      mixedTorusMoment (secondProcessMarginal (signalObservationLaw σ ν)) (insert 0 F) v := by
  classical
  let f (a : Path (Torus s)) :=
    (torusCharacter (v 0) (a 0) : ℂ) * torusFourierMoment ν (v 0)
  have hf : Continuous f :=
    (continuous_subtype_val.comp ((character_continuous (v 0)).comp (continuous_apply 0))).mul
      continuous_const
  change (∫ x, f (signal x) * _ ∂(signalObservationLaw σ ν).toMeasure) = _
  rw [integral_weighted_monomial σ ν F v f hf, integral_monomial]
  simp only [Finset.prod_insert hF, f]

set_option maxHeartbeats 800000 in
private theorem exists_past_moment {s : ℕ} (σ : ProcessLaw (Torus s))
    (ν : ProbabilityMeasure (Torus s)) (hs : Stationary σ) (hz : processEntropy σ = 0)
    (u : ExponentVector s) (hu : torusFourierMoment ν u ≠ 0) :
    ∃ (F : Finset ℤ) (v : ℤ → ExponentVector s),
      (∀ h ∈ F, h < 0) ∧ v 0 = u ∧
      mixedTorusMoment (secondProcessMarginal (signalObservationLaw σ ν)) (insert 0 F) v ≠ 0 := by
  classical
  by_contra! hzero
  let P : Measure (Path (Torus s × Torus s)) := signalObservationLaw σ ν
  let Q : Measure (PastCoordinate s → Circle) := P.map past
  let Y (x : Path (Torus s × Torus s)) := conj (torusFourierMoment (rotatedPath ν x 0) u)
  have hY : Measurable[observedField P obs (Iio 0)] Y :=
    Complex.continuous_conj.measurable.comp ((measurable_fourier u).comp
      ((measurable_pi_apply 0).comp (kernel_measurable_past ν hs hz)))
  obtain ⟨k, hk, he⟩ := factor_completed P (hY.mono (past_completed P) le_rfl)
  have hp : MeasurePreserving (past (s := s)) P Q := ⟨measurable_past, rfl⟩
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_past.aemeasurable).2 inferInstance
  have hnorm (x : Path (Torus s × Torus s)) : ‖Y x‖ = ‖torusFourierMoment ν u‖ := by
    simp [Y, torusFourierMoment_rotate]
  have hkb : ∀ᵐ z ∂Q, ‖k z‖ ≤ ‖torusFourierMoment ν u‖ := by
    change ∀ᵐ z ∂P.map past, ‖k z‖ ≤ _
    rw [ae_map_iff measurable_past.aemeasurable (measurableSet_le hk.norm measurable_const)]
    filter_upwards [he] with x hx
    exact le_of_eq ((congrArg norm hx).symm.trans (hnorm x))
  let g : Lp ℂ 2 Q := (MemLp.of_bound hk.aestronglyMeasurable _ hkb).toLp k
  let C : Lp ℂ 2 Q →L[ℂ] Lp ℂ 2 P := (Lp.compMeasurePreservingₗᵢ ℂ past hp).toContinuousLinearMap
  let y := C g
  have hac : ∀ w : Lp ℂ 2 Q, C w =ᵐ[P] w ∘ past :=
    fun w => Lp.coeFn_compMeasurePreserving w hp
  have hgk : g =ᵐ[Q] k := MemLp.coeFn_toLp _
  have hgk' : (g : _ → ℂ) ∘ past =ᵐ[P] k ∘ past := hp.quasiMeasurePreserving.ae_eq_comp hgk
  have hyg : y =ᵐ[P] Y := (hac g).trans (hgk'.trans he.symm)
  let L : Lp ℂ 2 Q →L[ℂ] ℂ := (innerSL ℂ y).comp C
  have hgen (H : Finset (PastCoordinate s)) (a : PastCoordinate s → ℤ) :
      L (ContinuousMap.toLp 2 Q ℂ (FourierTestsSpec.cylinderMonomial H a)) = 0 := by
    let m := FourierTestsSpec.cylinderMonomial H a
    let w := ContinuousMap.toLp 2 Q ℂ m
    have hw : C w =ᵐ[P] m ∘ past := (hac w).trans
      ((ae_map_iff measurable_past.aemeasurable
        (measurableSet_eq_fun (Lp.stronglyMeasurable w).measurable m.continuous.measurable)).mp
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) Q m))
    obtain ⟨F, v, hF, hv, hm⟩ := past_monomial H a u
    change ⟪y, C w⟫_ℂ = 0
    rw [L2.inner_def]
    calc
      _ = ∫ x, ((torusCharacter (v 0) (signal x 0) : ℂ) * torusFourierMoment ν (v 0)) *
            ∏ i ∈ F, (torusCharacter (v i) (obs x i) : ℂ) ∂P := by
        apply integral_congr_ae
        filter_upwards [hyg, hw] with x hx₁ hx₂
        rw [hx₁, hx₂, RCLike.inner_apply', Function.comp_apply]
        change conj (Y x) * FourierTestsSpec.cylinderMonomial H a (past x) = _
        rw [hm, hv]
        simp [Y, torusFourierMoment_rotate]
      _ = 0 := (pairing σ ν F v (fun h => (lt_irrefl 0) (hF 0 h))).trans (hzero F v hF hv)
  have hd := FourierTests.cylinderL2Density Q
  have hsub : Submodule.span ℂ (range (fun Ha : Finset (PastCoordinate s) ×
      (PastCoordinate s → ℤ) => ContinuousMap.toLp 2 Q ℂ
        (FourierTestsSpec.cylinderMonomial Ha.1 Ha.2))) ≤ LinearMap.ker L.toLinearMap := by
    rw [Submodule.span_le]
    rintro w ⟨⟨H, a⟩, hw⟩
    exact (congrArg L hw.symm).trans (hgen H a)
  have hLg : L g = 0 := by
    apply closure_minimal hsub (isClosed_eq L.continuous continuous_const)
    exact hd g
  have hy0 : y = 0 := inner_self_eq_zero.mp hLg
  have he0 : Y =ᵐ[P] 0 := hyg.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hy0)
  obtain ⟨x, hx⟩ := he0.exists
  apply hu
  apply norm_eq_zero.mp
  rw [← hnorm x, hx]
  exact norm_zero

theorem survivingExponents_eq_fourierSupport :
    VectorSupportSpec.survivingExponents_eq_fourierSupport := by
  classical
  intro s σ ν hs hz
  refine ⟨?_, exists_past_moment σ ν hs hz⟩
  ext u
  constructor
  · rintro ⟨F, v, j, hj, hm, rfl⟩ hn
    apply hm
    change mixedTorusMoment (secondProcessMarginal (signalObservationLaw σ ν)) F v = 0
    rw [integral_monomial σ ν F v]
    have hp (a : Path (Torus s)) :
        ∏ i ∈ F, ((torusCharacter (v i) (a i) : ℂ) * torusFourierMoment ν (v i)) = 0 :=
      Finset.prod_eq_zero hj (by simp [hn])
    simp only [hp, integral_zero]
  · intro hu
    obtain ⟨F, v, _, hv, hm⟩ := exists_past_moment σ ν hs hz u hu
    exact ⟨insert 0 F, v, 0, Finset.mem_insert_self _ _, hm, hv⟩

end
end ComplexShiftLimits.VectorSupport
