import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.IntegerNoise
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimePowerTranslate
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.VectorRecovery
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelRecovery
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ComponentFrequencies
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundEntropy
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Probability.Independence.Process.Basic
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RotatedProduct
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators ENNReal

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.IntegerNoise

open CoreSpec RetainedModuleSpec ShiftLawSpec RotatedProductSpec
open ComponentFrequencySpec CharacterDataSpec IntegerNoiseSpec BackgroundSpec RotatedScaleSpec
open ResidueSpecs

noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] ResidueSpecs.profiniteIntType

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

open private continuousScalarAction coordinateAction_eval from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleEquation
open private finiteDimensional_retained from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.LawOrbit

open private probability_map_comp from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

open private map_completion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

open private observed_all measurableFiniteProduct conditionalCongr from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge

private def asKernel {B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    (k : B → ProbabilityMeasure E) (hk : Measurable k) : Kernel B E :=
  ⟨fun b => (k b : Measure E), measurable_subtype_coe.comp hk⟩

private instance asKernel_markov {B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    (k : B → ProbabilityMeasure E) (hk : Measurable k) : IsMarkovKernel (asKernel k hk) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure ((k _) : Measure E))⟩

/-- Rectangle tests characterize the completed conditional-law identity. -/
private theorem conditionalLaw_iff_joint {Ω B E : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace E]
    (P : ProbabilityMeasure Ω) {B₀ : Ω → B} {Y : Ω → E}
    (hB : Measurable B₀) (hY : Measurable Y)
    {k : B → ProbabilityMeasure E} (hk : Measurable k) :
    IsConditionalLaw P (completedField P (MeasurableSpace.comap B₀ inferInstance)) Y (k ∘ B₀) ↔
      P.toMeasure.map (fun x => (B₀ x, Y x)) =
        (P.toMeasure.map B₀) ⊗ₘ asKernel k hk := by
  let M := P.toMeasure
  let κ := asKernel k hk
  let j : NullMeasurableSpace Ω M → Ω := id
  have hj : MeasurePreserving j M.completion M := by
    refine ⟨fun _ hs => hs.nullMeasurableSet, ?_⟩
    exact (map_completion M measurable_id).trans Measure.map_id
  have rect {s : Set B} {t : Set E} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      (M.map (fun x => (B₀ x, Y x))) (s ×ˢ t) = (M.map B₀ ⊗ₘ κ) (s ×ˢ t) ↔
        M.completion (B₀ ⁻¹' s ∩ Y ⁻¹' t) =
          ∫⁻ x in B₀ ⁻¹' s, (k (B₀ x) : Measure E) t ∂M.completion := by
    rw [Measure.map_apply (hB.prodMk hY) (hs.prod ht), Measure.compProd_apply_prod hs ht,
      setLIntegral_map hs (κ.measurable_coe ht) hB]
    exact iff_of_eq (congrArg₂ Eq rfl
      (hj.setLIntegral_comp_preimage (hB hs) ((κ.measurable_coe ht).comp hB)).symm)
  constructor
  · intro h
    apply Measure.ext_prod
    intro s t hs ht
    exact (rect hs ht).mpr (h.2 t ht _ (le_eventuallyMeasurableSpace _ ⟨s, hs, rfl⟩)).symm
  · intro h
    have hmk : Measurable[MeasurableSpace.comap B₀ inferInstance] (k ∘ B₀) :=
      hk.comp (measurable_iff_comap_le.mpr le_rfl)
    refine ⟨hmk.mono le_eventuallyMeasurableSpace le_rfl, fun t ht s hs => ?_⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := hs
    have he' : s =ᵐ[M.completion] B₀ ⁻¹' u := he
    rw [Measure.restrict_congr_set he', measure_congr (he'.inter EventuallyEq.rfl)]
    exact ((rect hu ht).mp (congrArg (fun m : Measure (B × E) => m (u ×ˢ t)) h)).symm

/-- Push a conditional law through a measurable map depending on the base. -/
private theorem conditionalLaw_map_with_base {Ω B E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace F]
    (P : ProbabilityMeasure Ω) {B₀ : Ω → B} {Y : Ω → E}
    (hB : Measurable B₀) (hY : Measurable Y)
    {k : B → ProbabilityMeasure E} (hk : Measurable k)
    (h : IsConditionalLaw P (completedField P (MeasurableSpace.comap B₀ inferInstance)) Y (k ∘ B₀))
    (f : B × E → F) (hf : Measurable f) :
    let l : B → ProbabilityMeasure F := fun b => (k b).map (fun x => f (b, x))
    Measurable l ∧
      IsConditionalLaw P (completedField P (MeasurableSpace.comap B₀ inferInstance))
        (fun x => f (B₀ x, Y x)) (l ∘ B₀) := by
  let κ := asKernel k hk
  let η := (Kernel.id ×ₖ κ).map f
  have hη (b : B) : η b = (k b : Measure E).map (fun x => f (b, x)) := by
    ext u hu
    have hs : Measurable (fun x : E => f (b, x)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    rw [Kernel.map_apply' _ hf _ hu, Kernel.id_prod_apply' _ _ (hf hu),
      Measure.map_apply hs hu]
    rfl
  let l : B → ProbabilityMeasure F := fun b => (k b).map (fun x => f (b, x))
  have hlm (b : B) : (l b : Measure F) = η b := by
    rw [hη, ProbabilityMeasure.toMeasure_map]
  have hl : Measurable l := by
    have hℓ : Measurable (fun b => (l b : Measure F)) := by
      simpa only [hlm] using η.measurable
    exact hℓ.subtype_mk
  refine ⟨hl, (conditionalLaw_iff_joint P hB (hf.comp (hB.prodMk hY)) hl).mpr ?_⟩
  let Bf : B × E → B × F := fun z => (z.1, f z)
  have hBf : Measurable Bf := measurable_fst.prodMk hf
  change P.toMeasure.map (Bf ∘ fun x => (B₀ x, Y x)) =
    P.toMeasure.map B₀ ⊗ₘ asKernel l hl
  rw [← Measure.map_map hBf (hB.prodMk hY), (conditionalLaw_iff_joint P hB hY hk).mp h]
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply hBf (hs.prod ht), Measure.compProd_apply (hBf (hs.prod ht)),
    Measure.compProd_apply_prod hs ht]
  simp only [← lintegral_indicator hs]
  apply lintegral_congr
  intro b

  by_cases hb : b ∈ s
  · simp only [Set.indicator_of_mem hb]
    change (κ b) _ = (l b : Measure F) t
    have hs' : Measurable (fun x : E => f (b, x)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    rw [hlm, hη, Measure.map_apply hs' ht]
    congr 1
    ext x
    simp [Bf, hb]
  · simp only [Set.indicator_of_notMem hb]
    have hempty : Prod.mk b ⁻¹' (Bf ⁻¹' (s ×ˢ t)) = ∅ := by
      ext x
      simp [Bf, hb]
    rw [hempty, measure_empty]

/-- Base-dependent coordinate maps preserve conditional products. -/
private theorem transport_product {Ω B E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace F]
    (P : ProbabilityMeasure Ω) {B₀ : Ω → B} {Y : Ω → ℤ → E}
    (hB : Measurable B₀) (hY : Measurable Y)
    {k : B → ℤ → ProbabilityMeasure E} (hk : Measurable k)
    (hsite : ∀ i, IsConditionalLaw P (completedField P (MeasurableSpace.comap B₀ inferInstance))
      (fun x => Y x i) (fun x => k (B₀ x) i))
    (hblock : ∀ I : Finset ℤ,
      IsConditionalLaw P (completedField P (MeasurableSpace.comap B₀ inferInstance))
        (fun x (i : I) => Y x i) (finiteKernelProduct (k ∘ B₀) I))
    (f : ℤ → B × E → F) (hf : ∀ i, Measurable (f i)) :
    let l : B → ℤ → ProbabilityMeasure F := fun b i => (k b i).map (fun y => f i (b, y))
    let X : Ω → ℤ → F := fun x i => f i (B₀ x, Y x i)
    Measurable l ∧
    (∀ i, IsConditionalLaw P (completedField P (MeasurableSpace.comap B₀ inferInstance))
      (fun x => X x i) (fun x => l (B₀ x) i)) ∧
    ∀ I : Finset ℤ, IsConditionalLaw P (completedField P (MeasurableSpace.comap B₀ inferInstance))
      (fun x (i : I) => X x i) (finiteKernelProduct (l ∘ B₀) I) := by
  let sites := fun i => conditionalLaw_map_with_base P hB ((measurable_pi_apply i).comp hY)
    ((measurable_pi_apply i).comp hk) (hsite i) (f i) (hf i)
  refine ⟨measurable_pi_iff.mpr fun i => (sites i).1, fun i => (sites i).2, fun I => ?_⟩
  let g : B × (I → E) → (I → F) := fun x i => f i (x.1, x.2 i)
  have hg : Measurable g :=
    measurable_pi_iff.mpr fun i => (hf i).comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hkI : Measurable (finiteKernelProduct k I) := measurableFiniteProduct hk I
  have hYI : Measurable (fun x (i : I) => Y x i) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hY
  have h := (conditionalLaw_map_with_base P hB hYI hkI (hblock I) g hg).2
  convert h using 1
  funext x
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.pi (fun i : I => ((k (B₀ x) i).map (fun y => f i (B₀ x, y))).toMeasure) =
    ((finiteKernelProduct k I (B₀ x)).map (fun z => g (B₀ x, z))).toMeasure
  simp only [ProbabilityMeasure.toMeasure_map]
  exact (Measure.pi_map_pi fun i : I =>
    ((hf i).comp (measurable_const.prodMk measurable_id)).aemeasurable).symm

private theorem constant_conditional_law {Ω B E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace E]
    (P : ProbabilityMeasure Ω) {B₀ : Ω → B} {Y : Ω → E}
    (hB : Measurable B₀) (hY : Measurable Y) (ν : ProbabilityMeasure E)
    (h : IsConditionalLaw P (completedField P (MeasurableSpace.comap B₀ inferInstance))
      Y (fun _ => ν)) :
    P.map Y = ν ∧ IndepFun B₀ Y P.toMeasure := by
  have hj := (conditionalLaw_iff_joint P hB hY (k := fun _ => ν) measurable_const).mp h
  have he : asKernel (fun _ : B => ν) measurable_const = Kernel.const B ν.toMeasure := rfl
  rw [he, Measure.compProd_const] at hj
  have hm : P.toMeasure.map Y = ν := by
    ext t ht
    have heq := congrArg (fun m : Measure (B × E) => m (univ ×ˢ t)) hj
    simpa only [Measure.map_apply (hB.prodMk hY) (MeasurableSet.univ.prod ht),
      Set.mk_preimage_prod, preimage_univ, univ_inter, Measure.prod_prod,
      measure_univ, one_mul, Measure.map_apply hY ht] using heq
  refine ⟨ProbabilityMeasure.toMeasure_injective ?_, ?_⟩
  · rwa [ProbabilityMeasure.toMeasure_map]
  · exact (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hY.aemeasurable).mpr (hm ▸ hj)

/-- Constant finite-block conditional laws give iid noise independent of the base. -/
private theorem iid_of_constant_products {Ω B E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace E]
    (P : ProbabilityMeasure Ω) {B₀ : Ω → B} {Y : Ω → ℤ → E}
    (hB : Measurable B₀) (hY : Measurable Y) (ν : ProbabilityMeasure E)
    (hsite : ∀ i, IsConditionalLaw P (completedField P (MeasurableSpace.comap B₀ inferInstance))
      (fun x => Y x i) (fun _ => ν))
    (hblock : ∀ I : Finset ℤ,
      IsConditionalLaw P (completedField P (MeasurableSpace.comap B₀ inferInstance))
        (fun x (i : I) => Y x i) (finiteKernelProduct (fun _ _ => ν) I)) :
    IndepFun Y B₀ P.toMeasure ∧ iIndepFun (fun i x => Y x i) P.toMeasure ∧
      ∀ i, P.map (fun x => Y x i) = ν := by
  have hy i := (measurable_pi_apply i).comp hY
  have hlaw (i : ℤ) : P.map (fun x => Y x i) = ν :=
    (constant_conditional_law P hB (hy i) ν (hsite i)).1
  have hf (I : Finset ℤ) : Measurable (fun x (i : I) => Y x i) :=
    measurable_pi_iff.mpr fun i => hy i
  have hI (I : Finset ℤ) := constant_conditional_law P hB (hf I)
    (finiteKernelProduct (fun _ : Unit => fun _ => ν) I ()) (hblock I)
  refine ⟨(IndepFun.indepFun_process hB hy (fun I => (hI I).2)).symm, ?_, hlaw⟩
  apply iIndepFun_iff_finset.mpr
  intro I
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i : I => (hy i).aemeasurable)).mpr ?_
  have hproj := congrArg ProbabilityMeasure.toMeasure (hI I).1
  rw [ProbabilityMeasure.toMeasure_map] at hproj
  change P.toMeasure.map (fun x (i : I) => Y x i) = _
  rw [hproj]
  change Measure.pi (fun _ : I => (ν : Measure E)) = Measure.pi _
  apply congrArg Measure.pi
  funext i
  exact (congrArg ProbabilityMeasure.toMeasure (hlaw (i : ℤ))).symm

private theorem map_empirical {J : Type} {m r : ℕ} {F : Type*} [MeasurableSpace F]
    (f : Sample J m r → F) (hf : Measurable f)
    (N : ℕ+) (t : J → ℝ) (w : J → CompletePhase) (p : PhaseIndex → Phase)
    (O : ℕ → ObservationSite m r) (default : RotatedProductSpec.Readings r) :
    (RotatedProductSpec.empirical N t w p O default).map f =
      (ShiftLimits.ProcessSpec.uniformPrefix N).map (f ∘ fun n : ℕ =>
        (((n : profiniteIntValue), (n : ℝ) / (N : ℕ),
          fun h i => BackgroundSpec.frequencyPhase (t i) ((n : ℤ) + h)),
         fun h =>
          let z := (n : ℤ) + h
          ((fun i => (w i).circleExtend z,
            fun i => signedExtension 1 (PhaseCorrectionsSpec.completePart (p i)) z,
            fun i => signedExtension 1 (p i) z),
           signedExtension (0, 0, 0, default) O z))) := by
  unfold RotatedProductSpec.empirical
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hf (measurable_of_countable _)

local instance sampleTopology {J : Type} {m r : ℕ} : TopologicalSpace (Sample J m r) := by
  unfold Sample RotatedProductSpec.Joint
  infer_instance

local instance sampleBorel {J : Type} [Countable J] {m r : ℕ} : BorelSpace (Sample J m r) := by
  letI : BorelSpace (Point J) := inferInstance
  letI : BorelSpace (PhaseSite J) := inferInstance
  letI : BorelSpace (ObservationSite m r) := inferInstance
  unfold Sample RotatedProductSpec.Joint
  infer_instance

private abbrev MarkedLawSite (J : Type) (m r : ℕ) :=
  profiniteIntValue × ℝ × Path ((J → Circle) × (PhaseSite J × ObservationSite m r))

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
  {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {V : ℕ → A}
  {m r : ℕ}

private def rows (b : Module.Basis (Fin m) ℂ (M D G V))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ) (j n : ℕ) :
    ObservationSite m r :=
  (fun k => xi D G V L j n (b k),
   fun k => RestrictedApproxSpec.rotatedXi D G V L j n (b k),
   fun k => rotatedObservation D G V L t j n (b k),
   ScaleReadingsSpec.linearScaleReadings V L j n)

private def samples (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (w : ℕ → SiteIndex D G → CompletePhase) (p : ℕ → PhaseIndex → Phase)
    (default : RotatedProductSpec.Readings r) (j : ℕ) :
    ProbabilityMeasure (Sample (SiteIndex D G) m r) :=
  let e : Retained D G ≃ SiteIndex D G := Fintype.equivFin _
  RotatedProductSpec.empirical (N j) (fun i => t j (e.symm i)) (w j) (p j)
    (rows b L t j) default

private theorem one_site_limit (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (w : ℕ → SiteIndex D G → CompletePhase) (p : ℕ → PhaseIndex → Phase)
    (default : RotatedProductSpec.Readings r) (P : ProbabilityMeasure (Sample (SiteIndex D G) m r))
    (hP : Tendsto (samples b N L t w p default) atTop (𝓝 P)) :
    Tendsto (ScaleEquationSpec.empirical b N L t) atTop
      (𝓝 (P.map fun x => (centre x.1, rotated x 0))) := by
  let f : Sample (SiteIndex D G) m r → Base × RotatedProductSpec.Coordinates m r :=
    fun x => (centre x.1, rotated x 0)
  have hf : Continuous f := by unfold f centre rotated; fun_prop
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP hf
  convert h using 1
  funext j
  unfold samples ScaleEquationSpec.empirical
  rw [map_empirical _ hf.measurable]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  have hpos : ∀ᵐ n ∂(ShiftLimits.ProcessSpec.uniformPrefix (N j)).toMeasure, 0 < n := by
    change ∀ᵐ n ∂ProbabilityTheory.uniformOn (Set.Icc 1 (N j : ℕ)), 0 < n
    rw [ae_iff]
    exact (uniformOn_eq_zero_iff (finite_Icc _ _)).mpr (by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact hn.2 (Nat.succ_le_iff.mp hn.1.1))
  filter_upwards [hpos] with n hn
  simp [f, centre, rotated, rows, CoreSpec.signedExtension, hn]

private def toRecovery (b : Module.Basis (Fin m) ℂ (M D G V))
    (x : Sample (SiteIndex D G) m r) : ScaleDecodeSpec.JointSpace D G V (r := r) :=
  (x.1.1, fun h => ScaleDecodeSpec.coordinates D G V (b.constr ℂ (vector x h)),
    fun (h, c, d) => readings x h c d)

private theorem continuous_toRecovery (b : Module.Basis (Fin m) ℂ (M D G V)) :
    Continuous (toRecovery (r := r) b) := by
  have eval (k : Fin (Module.finrank ℂ (M D G V))) :
      Continuous (fun y : RotatedProductSpec.Coordinates m r =>
        ScaleDecodeSpec.coordinates D G V (b.constr ℂ y) k) := by
    simp only [ScaleDecodeSpec.coordinates, Module.Basis.constr_apply_fintype,
      Module.Basis.equivFun_apply]
    fun_prop
  unfold toRecovery vector readings
  exact continuous_fst.fst.prodMk
    ((continuous_pi fun h => continuous_pi fun k =>
      (eval k).comp (continuous_apply h |>.comp continuous_snd |>.snd.fst)).prodMk
      (continuous_pi fun ⟨h, c, d⟩ => by fun_prop))

private theorem recovery_limit (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (w : ℕ → SiteIndex D G → CompletePhase) (p : ℕ → PhaseIndex → Phase)
    (default : RotatedProductSpec.Readings r) (P : ProbabilityMeasure (Sample (SiteIndex D G) m r))
    (hP : Tendsto (samples b N L t w p default) atTop (𝓝 P)) :
    Tendsto (ScaleDecodeSpec.empiricalLaw D G V L 0 default N) atTop
      (𝓝 (P.map (toRecovery b))) := by
  have hf := continuous_toRecovery (r := r) b
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP hf
  convert h using 1
  funext j
  unfold samples ScaleDecodeSpec.empiricalLaw
  rw [map_empirical _ hf.measurable]
  congr 1
  funext n
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext h
    apply congrArg (ScaleDecodeSpec.coordinates D G V)
    apply b.ext
    intro k
    simp only [vector, Module.Basis.constr_basis]
    by_cases hs : 0 < (n : ℤ) + h <;> simp [CoreSpec.signedExtension, hs, rows]
  · funext a
    rcases a with ⟨h, c, d⟩
    simp only [Function.comp_def, ScaleDecodeSpec.sample, toRecovery, readings,
      ScaleReadingsSpec.signedScaleReading]
    by_cases hs : 0 < (n : ℤ) + h <;> simp [CoreSpec.signedExtension, hs, rows,
      ScaleReadingsSpec.linearScaleReadings, ScaleReadingsSpec.scaleReadings]

private theorem decoded_readings (b : Module.Basis (Fin m) ℂ (M D G V))
    (Q : Finset Nat.Primes) (hV : IsMultiplicative V) (hG : IsMultiplicative G)
    (hQ : StableSpanSpec.IsStablePrimeSet V (Q.image (fun p => p.val)))
    (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p => p.val)))
    (hred : ∀ n, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p => p.val)) n)
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (w : ℕ → SiteIndex D G → CompletePhase) (p : ℕ → PhaseIndex → Phase)
    (default : RotatedProductSpec.Readings r) (P : ProbabilityMeasure (Sample (SiteIndex D G) m r))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hP : Tendsto (samples b N L t w p default) atTop (𝓝 P)) :
    ∀ᵐ x ∂P.toMeasure, ∀ h : ℤ, ∀ c d : ℕ+,
      readings x h c d = ScaleDecodeSpec.decode D G V Q c d (localBase x.1 h).1
        (b.constr ℂ (vector x h)) := by
  let P' := P.map (toRecovery b)
  obtain ⟨recover, hr, hrec⟩ := VectorRecovery.interrecovery D G V Q hV hG hQ hW hred (r := r)
  have hl : IsPrefixLimit N (ScaleDecodeSpec.empiricalLaw D G V L 0 default N) P' :=
    ⟨id, strictMono_id, hN, recovery_limit b N L t w p default P hP⟩
  have h := (hrec L 0 default N P' hl).1
  have hm := (continuous_toRecovery (r := r) b).measurable
  change ∀ᵐ x ∂P'.toMeasure, _ at h
  rw [ProbabilityMeasure.toMeasure_map] at h
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with x hx h c d
  simpa only [toRecovery, ScaleDecode.ofCoordinates_coordinates, localBase] using (hx h).1 c d

private theorem borel_marked {J : Type} [Countable J] {m r : ℕ} : BorelSpace (MarkedLawSite J m r) := by
  letI : BorelSpace (Point J) := inferInstance
  letI : BorelSpace (PhaseSite J) := inferInstance
  letI : BorelSpace (ObservationSite m r) := inferInstance
  letI : BorelSpace ((J → Circle) × (PhaseSite J × ObservationSite m r)) := inferInstance
  unfold MarkedLawSite
  infer_instance

private def markedView {J : Type} {m r : ℕ} (x : Sample J m r) :
    MarkedLawSite J m r :=
  (x.1.1, x.1.2.1, fun h => (x.1.2.2 h, x.2 h))

private def markedRestore {J : Type} {m r : ℕ} (x : MarkedLawSite J m r) :
    Sample J m r :=
  ((x.1, x.2.1, fun h => (x.2.2 h).1), fun h => (x.2.2 h).2)

private theorem marked_stationary (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (w : ℕ → SiteIndex D G → CompletePhase) (p : ℕ → PhaseIndex → Phase)
    (default : RotatedProductSpec.Readings r) (P : ProbabilityMeasure (Sample (SiteIndex D G) m r))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hP : Tendsto (samples b N L t w p default) atTop (𝓝 P)) :
    (P.map markedView).map ComplexShiftLimits.BackgroundJoiningSpec.markedShift =
      P.map markedView := by
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  letI : BorelSpace (MarkedLawSite (SiteIndex D G) m r) := borel_marked
  letI : PolishSpace (PhaseSite (SiteIndex D G)) := inferInstance
  letI : PolishSpace (ObservationSite m r) := inferInstance
  let e : Retained D G ≃ SiteIndex D G := Fintype.equivFin _
  let a j z : (SiteIndex D G → Circle) × (PhaseSite (SiteIndex D G) × ObservationSite m r) :=
    (fun i => frequencyPhase (t j (e.symm i)) z,
      ((fun i => (w j i).circleExtend z,
        fun i => CoreSpec.signedExtension 1 (PhaseCorrectionsSpec.completePart (p j i)) z,
        fun i => CoreSpec.signedExtension 1 (p j i) z),
       CoreSpec.signedExtension (0, 0, 0, default) (rows b L t j) z))
  have hv : Continuous (@markedView (SiteIndex D G) m r) := by
    unfold markedView
    fun_prop
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP hv
  have hweak : ComplexShiftLimits.ShiftSpec.IsMarkedShiftLimitAlong a N (P.map markedView) := by
    refine ⟨hN, ?_⟩
    convert h using 1
    funext j
    unfold samples ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
    rw [map_empirical _ hv.measurable]
    rfl
  exact ComplexShiftLimits.BackgroundJoining.markedStationary a N _ hweak

private theorem background_limit (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (w : ℕ → SiteIndex D G → CompletePhase) (p : ℕ → PhaseIndex → Phase)
    (default : RotatedProductSpec.Readings r) (P : ProbabilityMeasure (Sample (SiteIndex D G) m r))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hP : Tendsto (samples b N L t w p default) atTop (𝓝 P))
    (ht : HasPolynomialFrequencyGrowth N t) :
    IsAllowedBackground (P.map Prod.fst) := by
  let e : Retained D G ≃ SiteIndex D G := Fintype.equivFin _
  refine ⟨N, (fun j i => t j (e.symm i)), (fun i => ht (e.symm i)), hN, ?_⟩
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP continuous_fst
  convert h using 1
  funext j
  unfold samples BackgroundSpec.backgroundEmpiricalLaw ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
  rw [map_empirical _ measurable_fst]
  rfl

open LawOrbitSpec

private theorem base_measure_eq :
    baseMeasure = residuePositionLawValue.toMeasure := by
  change (haarValue.prod volume).restrict (univ ×ˢ Ioo (0 : ℝ) 1) =
    haarValue.prod (volume.restrict (Icc (0 : ℝ) 1))
  rw [← Measure.prod_restrict, Measure.restrict_univ, restrict_Ioo_eq_restrict_Icc]

private theorem translate_base_preserving (h : ℤ) :
    MeasurePreserving (fun z : Base => (translateValue h z.1, z.2)) baseMeasure baseMeasure := by
  rw [base_measure_eq]
  letI : IsFiniteMeasure positionMeasureValue :=
    inferInstanceAs (IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)))
  exact (ResidueLimits.translationInvariant (diagonalValue h)).prod
    (MeasurePreserving.id positionMeasureValue)

private theorem one_site_orbit (b : Module.Basis (Fin m) ℂ (M D G V))
    (Q : Finset Nat.Primes) (hV : IsMultiplicative V) (hG : IsMultiplicative G)
    (hQ : StableSpanSpec.IsStablePrimeSet V (Q.image (fun p => p.val)))
    (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p => p.val)))
    (hred : ∀ n, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p => p.val)) n)
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (w : ℕ → SiteIndex D G → CompletePhase) (p : ℕ → PhaseIndex → Phase)
    (default : RotatedProductSpec.Readings r) (P : ProbabilityMeasure (Sample (SiteIndex D G) m r))
    (C : Nat.Primes → Torus D G)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hP : Tendsto (samples b N L t w p default) atTop (𝓝 P))
    (hC : ∀ p : Nat.Primes, Tendsto (fun j => rotationPhase D G t j p) atTop (𝓝 (C p)))
    (ρ : Base → ProbabilityMeasure (RotatedProductSpec.Coordinates m r))
    (hρ : Measurable ρ) (hcentre : IsCentreLaw P rotated ρ) :
    let E := RotatedProductSpec.Coordinates m r
    ∃ (act : B D G →+* Module.End ℂ (M D G V))
      (_ : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
      (M₀ : Module (B D G) E),
      letI := M₀
      ∃ tower : IsScalarTower ℂ (B D G) E,
        letI := tower
        (∀ (g : (B D G)ˣ) (y : E), (g : B D G) • y = ScaleEquationSpec.coordinateAction b act g y) ∧
        ∃ (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1),
          FixedLawConclusion (primePowerLabels D G hH hOne C) (asKernel ρ hρ) ∧
          ∀ h, MeasurePreserving (fun x : Sample (SiteIndex D G) m r => localBase x.1 h)
            P.toMeasure baseMeasure := by
  let act : B D G →+* Module.End ℂ (M D G V) :=
    RetainedModule.action D G V (Q.image (fun p : Nat.Primes => p.val)) hV hQ hW
  have hact (a : B D G) (x : M D G V) : (act a x : A) = (x : A) * (embed D G a : A) := rfl
  let f := fun x : Sample (SiteIndex D G) m r => centre x.1
  have hf : Measurable f := measurable_fst.fst.prodMk measurable_fst.snd.fst
  have hy : Measurable (fun x : Sample (SiteIndex D G) m r => rotated x 0) := by
    unfold rotated
    fun_prop
  let P' := P.map (fun x => (f x, rotated x 0))
  obtain ⟨hmarg, _, hH, hOne, m, tower, hcoord, horbit⟩ :=
    LawOrbit.oneSiteFixedLaw V hV _ hQ W hW D G hG hred b act hact N L t C P' hN hC
      (one_site_limit b N L t w p default P hP)
  have hmap : P'.toMeasure = P.toMeasure.map f ⊗ₘ asKernel ρ hρ :=
    (ProbabilityMeasure.toMeasure_map _).trans
      ((conditionalLaw_iff_joint P hf hy hρ).mp hcentre)
  have hfst : P'.toMeasure.fst = P.toMeasure.map f := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.fst, Measure.map_map measurable_fst (hf.prodMk hy)]
    rfl
  refine ⟨act, hact, m, tower, hcoord, hH, hOne, horbit (asKernel ρ hρ) ?_, fun h => ?_⟩
  · rw [hfst, hmap]
  · have hhf : MeasurePreserving f P.toMeasure baseMeasure :=
      ⟨hf, hfst.symm.trans (hmarg.trans base_measure_eq.symm)⟩
    exact (translate_base_preserving h).comp hhf

private def pathRotation (x : Point (SiteIndex D G)) (h : ℤ) : Torus D G :=
  fun j => x.2.2 h (Fintype.equivFin _ j)

private theorem apply_rotation_empirical (b : Module.Basis (Fin m) ℂ (M D G V))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (j n : ℕ) :
    ScaleEquationSpec.coordinateAction b act (rotation D G t j n)
      (fun k => rotatedObservation D G V L t j n (b k)) =
        fun k => xi D G V L j n (b k) := by
  rw [coordinateAction_eval b act]
  funext k
  let u := rotation D G t j n
  change L j ((act (u : B D G) (b k) : A) *
    (embed D G (H D G n * ↑(u⁻¹)) : A)) = L j ((b k : A) * embed D G (H D G n))
  rw [hact, mul_assoc, ← Subalgebra.coe_mul, ← RetainedModule.embed_mul,
      mul_left_comm, Units.mul_inv, mul_one]

private theorem restore_rotations (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (w : ℕ → SiteIndex D G → CompletePhase) (p : ℕ → PhaseIndex → Phase)
    (default : RotatedProductSpec.Readings r) (P : ProbabilityMeasure (Sample (SiteIndex D G) m r))
    (hP : Tendsto (samples b N L t w p default) atTop (𝓝 P))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) :
    ∀ᵐ x ∂P.toMeasure, ∀ h : ℤ, vector x h =
      ScaleEquationSpec.coordinateAction b act (scalarUnits D G (pathRotation x.1 h)) (rotated x h) := by
  apply ae_all_iff.mpr
  intro h
  let φ : Sample (SiteIndex D G) m r → Torus D G × RotatedProductSpec.Coordinates m r :=
    fun x => (pathRotation x.1 h, rotated x h)
  have hφ : Continuous φ := by
    unfold φ pathRotation rotated
    fun_prop
  let F : Set (Sample (SiteIndex D G) m r) := {x | vector x h =
    ScaleEquationSpec.coordinateAction b act (1 * scalarUnits D G (φ x).1) (φ x).2}
  have hv : Continuous (fun x : Sample (SiteIndex D G) m r => vector x h) := by
    unfold vector
    fun_prop
  have hF : IsClosed F := isClosed_eq hv ((continuousScalarAction b act hact 1).comp hφ)
  have hmass (j : ℕ) : (samples b N L t w p default j).toMeasure F = 1 := by
    unfold samples RotatedProductSpec.empirical
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _) hF.measurableSet]
    let M := (ShiftLimits.ProcessSpec.uniformPrefix (N j)).toMeasure
    change M _ = 1
    refine (congrArg M (Set.eq_univ_of_forall ?_)).trans (measure_univ (μ := M))
    intro n
    change _ = _
    dsimp only [F, φ, vector, rotated, pathRotation, Prod.fst, Prod.snd]
    let z := (n : ℤ) + h
    by_cases hz : 0 < z
    · have hrot : (fun i : Retained D G => BackgroundSpec.frequencyPhase (t j i) z) =
          rotationPhase D G t j z.toNat := by
        funext i
        have hz' : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hz.le
        change (if 0 < z then Circle.exp (t j i * Real.log (z : ℝ)) else 1) =
          Circle.exp (t j i * Real.log (z.toNat : ℝ))
        rw [ite_eq_left hz, hz']
      simp only [one_mul, CoreSpec.signedExtension,
        show (0 : ℤ) < (n : ℤ) + h from hz, ite_eq_left]
      let e : Retained D G ≃ SiteIndex D G := Fintype.equivFin _
      let bg : Point (SiteIndex D G) :=
        ((n : profiniteIntValue), (n : ℝ) / (N j : ℕ),
          fun h i => BackgroundSpec.frequencyPhase (t j (e.symm i)) ((n : ℤ) + h))
      have hbg : pathRotation (D := D) (G := G) bg h = rotationPhase D G t j z.toNat := by
        funext i
        change BackgroundSpec.frequencyPhase (t j (e.symm (e i))) z = _
        rw [Equiv.symm_apply_apply]
        exact congrFun hrot i
      change (fun k => xi D G V L j z.toNat (b k)) =
        ScaleEquationSpec.coordinateAction b act (scalarUnits D G (pathRotation bg h)) (fun k =>
            rotatedObservation D G V L t j z.toNat (b k))
      rw [hbg]
      exact (apply_rotation_empirical b L t act hact j _).symm
    · simp only [CoreSpec.signedExtension, show ¬ 0 < (n : ℤ) + h from hz,
        one_mul]
      symm
      ext k l
      simp [ScaleEquationSpec.coordinateAction]

  have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP hF
  simp only [hmass, limsup_const] at hp
  have ho : F ∈ ae P.toMeasure := (mem_ae_iff_prob_eq_one hF.measurableSet).mpr
    (le_antisymm (prob_le_one) hp)
  have h' : ∀ᵐ x ∂P.toMeasure, x ∈ F := ho
  filter_upwards [h'] with x hx
  have hxx : vector x h = ScaleEquationSpec.coordinateAction b act
      (1 * scalarUnits D G (pathRotation x.1 h)) (rotated x h) := hx
  simpa only [one_mul] using hxx

end Algebra

open OrbitCoordinatesSpec PrimeIncrementsSpec LawOrbitSpec

private theorem series_law {B E : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] [Module B E] [IsScalarTower ℂ B E]
    (A : UnitCocycleSpec.PrimePowerLabels B) (ρ : Kernel Base E) (S : Submodule B E) (hS : S ≠ ⊥)
    (ν₀ : ProbabilityMeasure S) (K : Subgroup (imageAlgebra S)ˣ) (hK : K.Normal)
    (hstab : ∀ u : (imageAlgebra S)ˣ, u ∈ K ↔ LawOrbitSpec.translate (imageAlgebra S) ν₀ u = ν₀)
    (hcpt : IsCompact (K : Set (imageAlgebra S)ˣ))
    (e : (imageAlgebra S)ˣ ⧸ K ≃ₜ
      Set.range (fun g : (imageAlgebra S)ˣ => LawOrbitSpec.translate (imageAlgebra S) ν₀ g))
    (he : ∀ g : (imageAlgebra S)ˣ, (e (QuotientGroup.mk g)).val =
      LawOrbitSpec.translate (imageAlgebra S) ν₀ g)
    (b : Base → (imageAlgebra S)ˣ ⧸ K)
    (hb : @Measurable _ _ _ (borel _) b)
    (hlaw : ∀ᵐ z ∂baseMeasure, ρ z = Measure.map Subtype.val ((e (b z)).val : Measure S))
    (hsol : ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      ∀ᵐ x ∂(PartialDilationsSpec.ambientMeasure.restrict (PartialDilationsSpec.domain c d 1)),
        b (PartialDilationsSpec.dilation c d x) = b x * QuotientGroup.mk (s := K)
          (imageUnit S (UnitCocycleSpec.rescalingMultiplier A c d x.1))) :
    let D := imageAlgebra S
    letI := imageCommRing S
    letI := hK
    letI : MeasurableSpace Dˣ := borel Dˣ
    let A' := mapLabels (actionHom S).rangeRestrict.toRingHom A
    ∃ (ν : ProbabilityMeasure S) (a d : ℕ)
      (q : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a d))
      (γ : ℝ →+ GStar a d) (ψ : profiniteIntValueˣ →* Multiplicative (GStar a d))
      (F : profiniteIntValue → GStar a d),
      (∀ g : Dˣ, g ∈ K ↔ LawOrbitSpec.translate D ν g = ν) ∧
      Continuous γ ∧ FactorsThroughResidue ψ ∧ energy q A' γ ψ < ⊤ ∧
      Measurable F ∧ TendstoInMeasure haarValue (compensatedSum q A' γ ψ) atTop F ∧
      let f := CompensatedSeriesSpec.translate γ ψ F
      SatisfiesAdditiveRescaling q A' f ∧
      (∃ g : Base → Dˣ, Measurable g ∧ ∀ᵐ z ∂baseMeasure, unitClass q (g z) = f z) ∧
      ∀ g : Base → Dˣ, Measurable g → (∀ᵐ z ∂baseMeasure, unitClass q (g z) = f z) →
        ∀ᵐ z ∂baseMeasure, ρ z = Measure.map Subtype.val (LawOrbitSpec.translate D ν (g z) : Measure S) := by
  let D := imageAlgebra S
  letI : FiniteDimensional ℂ S := (inferInstance : FiniteDimensional ℂ ↥(S.restrictScalars ℂ))
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  letI : CommRing D := imageCommRing S
  letI : K.Normal := hK
  letI : MeasurableSpace Dˣ := borel Dˣ
  letI : IsTopologicalAddGroup D := inferInstanceAs (IsTopologicalAddGroup ↥D.toSubmodule)
  letI : ContinuousSMul ℂ D := inferInstanceAs (ContinuousSMul ℂ ↥D.toSubmodule)
  letI : FiniteDimensional ℂ D := (inferInstance : FiniteDimensional ℂ ↥(actionHom S).toLinearMap.range)
  letI : IsModuleTopology ℂ D := isModuleTopologyOfFiniteDimensional
  let A' := mapLabels (actionHom S).rangeRestrict.toRingHom A
  obtain ⟨a, d, q, repr, hr, hrepr⟩ := OrbitCoordinates.quotientCoordinates D Module.finrank_pos K hcpt
  let fb : Base → GStar a d := fun x => (q (b x)).toAdd
  have hfb : Measurable fb := by
    letI := borel (Dˣ ⧸ K)
    letI : BorelSpace (Dˣ ⧸ K) := ⟨rfl⟩
    exact (show Continuous (fun u : Dˣ ⧸ K => (q u).toAdd) from q.continuous).measurable.comp hb
  have hab : SatisfiesAdditiveRescaling q A' fb := by
    intro c d _ _ hcd
    filter_upwards [hsol c d hcd] with x hx
    rw [PrimeIncrements.additiveIncrement_eq_unitClass q (actionHom S).rangeRestrict.toRingHom A]
    change (q (b (PartialDilationsSpec.dilation c d x))).toAdd - (q (b x)).toAdd =
      (q (QuotientGroup.mk (s := K) (imageUnit S (UnitCocycleSpec.rescalingMultiplier A c d x.1)))).toAdd
    rw [hx, map_mul, toAdd_mul, add_sub_cancel_left]
  obtain ⟨γ, ψ, hγ, hψ, henergy⟩ := (PrimePowerTranslate.criterion q A').mp ⟨fb, hfb, hab⟩
  obtain ⟨F, hF, hlim, hformula⟩ := PrimePowerTranslate.formula q A' γ ψ hγ hψ henergy
  let f := CompensatedSeriesSpec.translate γ ψ F
  obtain ⟨k, heq⟩ := (hformula fb hfb).mp hab
  obtain ⟨hmf, _, hsf, _, _⟩ := CompensatedSeries.construction q A' γ ψ hγ hψ F hF hlim
  let a₀ := repr k
  have ha₀ : unitClass q a₀ = k := hrepr k
  let ν := LawOrbitSpec.translate D ν₀ a₀
  have hmul (ν' : ProbabilityMeasure S) (u v : Dˣ) :
      LawOrbitSpec.translate D (LawOrbitSpec.translate D ν' u) v =
        LawOrbitSpec.translate D ν' (v * u : Dˣ) := by
    apply ProbabilityMeasure.toMeasure_injective
    unfold LawOrbitSpec.translate
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (v : D).val.continuous.measurable (u : D).val.continuous.measurable]
    rfl
  have hOne (μ : ProbabilityMeasure S) : LawOrbitSpec.translate D μ (1 : D) = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [LawOrbitSpec.translate, ProbabilityMeasure.toMeasure_map]
    change Measure.map id μ.toMeasure = μ.toMeasure
    exact Measure.map_id
  have hinj : Function.Injective (fun ν' : ProbabilityMeasure S => LawOrbitSpec.translate D ν' a₀) := by
    intro u v huv
    have h := congrArg (fun μ : ProbabilityMeasure S => LawOrbitSpec.translate D μ (a₀⁻¹ : Dˣ)) huv
    change LawOrbitSpec.translate D (LawOrbitSpec.translate D u a₀) (a₀⁻¹ : Dˣ) =
      LawOrbitSpec.translate D (LawOrbitSpec.translate D v a₀) (a₀⁻¹ : Dˣ) at h
    simpa only [hmul, inv_mul_cancel, Units.val_one, hOne] using h
  have hstab' (g : Dˣ) : g ∈ K ↔ LawOrbitSpec.translate D ν g = ν := by
    rw [hstab g]
    have hc : LawOrbitSpec.translate D ν g =
        LawOrbitSpec.translate D (LawOrbitSpec.translate D ν₀ g) a₀ := by
      unfold ν
      rw [hmul, hmul, mul_comm g a₀]
    rw [hc]
    exact ⟨fun h => congrArg (fun μ => LawOrbitSpec.translate D μ a₀) h, fun h => hinj h⟩
  refine ⟨ν, a, d, q, γ, ψ, F, hstab', hγ, hψ, henergy, hF, hlim, hsf 1,
    ⟨repr ∘ f, hr.comp hmf, Eventually.of_forall (fun x => hrepr (f x))⟩, ?_⟩
  intro g _ hg
  filter_upwards [hg, hlaw, heq] with x hx₁ hx₂ hx₃
  have hq : (QuotientGroup.mk (g x * a₀) : Dˣ ⧸ K) = b x := by
    apply q.injective
    apply Multiplicative.toAdd.injective
    rw [QuotientGroup.mk_mul, map_mul, toAdd_mul]
    change unitClass q (g x) + unitClass q a₀ = fb x
    rw [hx₁, ha₀, hx₃]
  rw [hx₂, ← hq, he]
  rw [← hmul ν₀ a₀ (g x)]

private theorem measurable_lookup {Ω E F K : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace K]
    [Countable K] [MeasurableSingletonClass K]
    {k : Ω → K} {x : Ω → E} (hk : Measurable k) (hx : Measurable x)
    (f : K → E → F) (hf : ∀ k, Measurable (f k)) :
    Measurable (fun a => f (k a) (x a)) :=
  (measurable_from_prod_countable_left
    (f := fun p : E × K => f p.2 p.1) hf).comp (hx.prodMk hk)

section Decoder

open ResidueQuotientSpec ScaleTablesSpec
open private primesThrough removedSupport measurableTailEvent from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTables

variable {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
  {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {V : ℕ → A}
  {m r : ℕ}

private theorem continuous_basisEvaluation (b : Module.Basis (Fin m) ℂ (M D G V)) (a : A) :
    Continuous (fun x : RotatedProductSpec.Coordinates m r =>
      ScaleDecodeSpec.evaluate D G V (b.constr ℂ x) a) := by
  by_cases ha : a ∈ M D G V
  · simp only [ScaleDecodeSpec.evaluate, dite_eq_left ha, Module.Basis.constr_apply_fintype]
    refine continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const : Continuous (fun _ : RotatedProductSpec.Coordinates m r =>
      b.equivFun ⟨a, ha⟩ j)).smul (continuous_apply j)
  · simpa only [ScaleDecodeSpec.evaluate, dite_eq_right ha] using continuous_const

set_option maxHeartbeats 1000000 in
/-- Measurability of the exact gated decoder, including the finprod default on
residues for which infinitely many of the removed local factors are nonidentity. -/
private theorem measurable_decode (b : Module.Basis (Fin m) ℂ (M D G V))
    (Q : Finset Nat.Primes) (c d : ℕ+) :
    Measurable (fun x : profiniteIntValue × RotatedProductSpec.Coordinates m r =>
      ScaleDecodeSpec.decode D G V Q c d x.1 (b.constr ℂ x.2)) := by
  classical
  letI : NeZero d.val := ⟨d.ne_zero⟩
  let X := profiniteIntValue × RotatedProductSpec.Coordinates m r
  let Y := Divisible d.val × RotatedProductSpec.Coordinates m r
  let gate : Set X := {x | dividesValue d.val x.1}
  have hgate : MeasurableSet gate :=
    measurable_fst ((OrdinaryV89.ProfiniteInt.isClopen_residue_fiber d.val 0).1.measurableSet)
  let pre : gate → Y := fun x => (⟨x.1.1, x.2⟩, x.1.2)
  have hpre : Measurable pre := by
    have hc : Measurable (Subtype.val : gate → X) := measurable_subtype_coe
    have hleft : Measurable (fun x : gate => x.val.1) := measurable_fst.comp hc
    have hright : Measurable (fun x : gate => x.val.2) := measurable_snd.comp hc
    exact hleft.subtype_mk.prodMk hright
  let res : Y → profiniteIntValue := fun x => rescale c.val d.val x.1
  have hres : Measurable res := (ResidueQuotient.rescaleContinuous c.val d.val).measurable.comp measurable_fst
  let P : Finset {p : ℕ // p ∈ (c.val * d.val).primeFactors} :=
    (c.val * d.val).primeFactors.attach
  let F (y : ℕ) : Finset Nat.Primes := Q ∪ primesThrough y
  let index (y : ℕ) (x : Y) : (F y → ℕ) × (P → ℕ) × (P → ℕ) :=
    (fun p => valuationValue p (res x), fun p =>
      valuationValue ⟨p.val.val, Nat.prime_of_mem_primeFactors p.val.property⟩ (res x),
     fun p => valuationValue ⟨p.val.val, Nat.prime_of_mem_primeFactors p.val.property⟩ x.1.val)
  have hi (y) : Measurable (index y) := by
    unfold index
    refine (measurable_pi_iff.mpr fun (p : F y) =>
      (ComplexShiftLimits.measurableValuation p.val).comp hres).prodMk ?_
    have hs : Measurable (fun x : Y => x.1.val) := measurable_subtype_coe.comp measurable_fst
    refine (measurable_pi_iff.mpr fun (p : P) =>
      (ComplexShiftLimits.measurableValuation ⟨p.val.val, Nat.prime_of_mem_primeFactors p.val.property⟩).comp hres).prodMk ?_
    exact measurable_pi_iff.mpr fun (p : P) =>
      (ComplexShiftLimits.measurableValuation ⟨p.val.val, Nat.prime_of_mem_primeFactors p.val.property⟩).comp hs
  let coeff (y : ℕ) (finite : Bool) (k : (F y → ℕ) × (P → ℕ) × (P → ℕ)) : A :=
    ScaleDecodeSpec.coefficient D G V
      (∏ p ∈ Q.attach, p.val.val ^ k.1 ⟨p.val, Finset.mem_union_left _ p.property⟩)
      ((if finite then ∏ p ∈ (primesThrough y).attach,
        R D G (p.val.val ^ k.1 ⟨p.val, Finset.mem_union_right _ p.property⟩) else 1) *
        (↑(∏ p : P, unitValue D G (H D G (p.val.val ^ k.2.1 p)) /
          unitValue D G (H D G (p.val.val ^ k.2.2 p))) : B D G))
  let test (y : ℕ) (finite : Bool) (x : Y) :=
    ScaleDecodeSpec.evaluate D G V (b.constr ℂ x.2) (coeff y finite (index y x))
  have htest (y : ℕ) (finite : Bool) : Measurable (test y finite) := by
    let K := (F y → ℕ) × (P → ℕ) × (P → ℕ)
    letI : Countable K := inferInstanceAs (Countable ((F y → ℕ) × (P → ℕ) × (P → ℕ)))
    letI : MeasurableSingletonClass K :=
      inferInstanceAs (MeasurableSingletonClass ((F y → ℕ) × (P → ℕ) × (P → ℕ)))
    have hpro : Measurable (Prod.snd : Y → RotatedProductSpec.Coordinates m r) := measurable_snd
    exact measurable_lookup (K := K) (hi y) hpro
      (fun k x => ScaleDecodeSpec.evaluate D G V (b.constr ℂ x) (coeff y finite k))
      (fun k => (continuous_basisEvaluation b (coeff y finite k)).measurable)
  let good (y : ℕ) : Set Y := (res ⁻¹' tailEvent D G y)ᶜ
  have hg (y : ℕ) : MeasurableSet (good y) := (hres (measurableTailEvent D G y)).compl
  let finiteSet := ⋃ y, good y
  have hfinite : MeasurableSet finiteSet := MeasurableSet.iUnion hg
  let pred (y : ℕ) (x : Y) := x ∈ good y ∨ x ∉ finiteSet
  letI : ∀ y, DecidablePred (pred y) := fun y x => Classical.propDecidable (pred y x)
  have hex (x : Y) : ∃ y, pred y x := by
    by_cases h : x ∈ finiteSet
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr h⟩
  let decodeOn (x : Y) := ScaleDecodeSpec.evaluate D G V (b.constr ℂ x.2)
    (ScaleDecodeSpec.coefficient D G V (residuePrimePart Q (res x))
      (residueRemoved D G (res x) * (scaleRatio D G c.val d.val x.1 : B D G)))
  have hdecodeOn : Measurable decodeOn := by
    have hmeas := Measurable.find (p := pred) (f := fun y => (finiteSet.piecewise
      (test y true) (test y false))) (fun y => (htest y true).piecewise hfinite (htest y false))
      (fun y => (hg y).union hfinite.compl) hex
    convert hmeas using 1
    funext x
    let y := Nat.find (hex x)
    have hy := Nat.find_spec (hex x)
    change decodeOn x = finiteSet.piecewise (test y true) (test y false) x
    have hprime : residuePrimePart Q (res x) =
        ∏ p ∈ Q.attach, p.val.val ^ (index y x).1 ⟨p.val, Finset.mem_union_left _ p.property⟩ := by
      exact (Finset.prod_attach Q (fun p : Nat.Primes => p.val ^ valuationValue p (res x))).symm
    have hratio : scaleRatio D G c.val d.val x.1 =
        ∏ p : P, unitValue D G (H D G (p.val.val ^ (index y x).2.1 p)) /
          unitValue D G (H D G (p.val.val ^ (index y x).2.2 p)) := by
      let g (p : {p : ℕ // p ∈ (c.val * d.val).primeFactors}) : (B D G)ˣ :=
        let q : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
        unitValue D G (H D G (p.val ^ valuationValue q (res x))) /
          unitValue D G (H D G (p.val ^ valuationValue q x.1.val))
      exact (Finset.prod_attach P g).symm
    by_cases hx : x ∈ finiteSet
    · have hgood : x ∈ good y := hy.resolve_right (fun hn => hn hx)
      have hr := finprod_eq_prod_of_mulSupport_subset _ (removedSupport D G (res x) hgood)
      rw [Set.piecewise_eq_of_mem _ _ _ hx]
      unfold decodeOn test coeff
      rw [hprime, hratio]
      unfold residueRemoved
      rw [hr]
      rw [show (∏ p ∈ (primesThrough y).attach,
        R D G (p.val.val ^ (index y x).1 ⟨p.val, Finset.mem_union_right _ p.property⟩)) =
          ∏ p ∈ primesThrough y, removedFactor D G (res x) p from
        Finset.prod_attach (primesThrough y) (removedFactor D G (res x))]
      simp only [ite_true]
    · have hinf : (Function.mulSupport (removedFactor D G (res x))).Infinite := by
        intro hfin
        let s := hfin.toFinset
        let pmax := s.sup (fun p => p.val)
        apply hx
        refine Set.mem_iUnion.mpr ⟨pmax, ?_⟩
        rintro ⟨p, hp, hp'⟩
        exact (not_lt_of_ge (Finset.le_sup (f := fun p : Nat.Primes => p.val)
          (hfin.mem_toFinset.mpr hp'))) hp
      rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      simp [decodeOn, test, coeff, hprime, hratio, residueRemoved, finprod_of_infinite_mulSupport hinf]
  exact (hdecodeOn.comp hpre).dite measurable_const hgate

end Decoder

section Inversion

variable {Ω Base₀ B E : Type*} [MeasurableSpace Ω] [MeasurableSpace Base₀]
  [CommRing B] [Algebra ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [Module B E] [IsScalarTower ℂ B E]

private theorem inverse_orbit_noise
    (P : ProbabilityMeasure Ω) (z : Ω → Base₀) (Y : Ω → Path E)
    (hz : Measurable z) (hY : Measurable Y)
    (S : Submodule B E) (ν : ProbabilityMeasure S)
    (g : ℤ → Base₀ → (imageAlgebra S)ˣ)
    (hg : ∀ h, @Measurable _ _ _ (borel _) (g h))
    (k : Base₀ → Path (ProbabilityMeasure E)) (hk : Measurable k)
    (hsite : ∀ i, IsConditionalLaw P (completedField P (MeasurableSpace.comap z inferInstance))
      (fun x => Y x i) (fun x => k (z x) i))
    (hblock : ∀ I : Finset ℤ,
      IsConditionalLaw P (completedField P (MeasurableSpace.comap z inferInstance))
        (fun x (i : I) => Y x i) (finiteKernelProduct (k ∘ z) I))
    (htrans : ∀ h, ∀ᵐ x ∂P.toMeasure, (k (z x) h : Measure E) =
      Measure.map Subtype.val (LawOrbitSpec.translate (imageAlgebra S) ν (g h (z x)) : Measure S)) :
    ∃ noise : Ω → Path S, Measurable noise ∧ IndepFun noise z P.toMeasure ∧
      iIndepFun (fun h x => noise x h) P.toMeasure ∧ (∀ h, P.map (fun x => noise x h) = ν) ∧
      ∀ᵐ x ∂P.toMeasure, ∀ h, Y x h =
        ((g h (z x) : imageAlgebra S).val (noise x h) : S).val := by
  classical
  let D := imageAlgebra S
  letI : MeasurableSpace Dˣ := borel Dˣ
  letI : BorelSpace Dˣ := ⟨rfl⟩
  let cut (x : E) : S := if hx : x ∈ S then ⟨x, hx⟩ else 0
  have hSc : MeasurableSet (S : Set E) := (S.restrictScalars ℂ).closed_of_finiteDimensional.measurableSet
  have hcut : Measurable cut := measurable_id.dite measurable_const hSc
  let f (h : ℤ) (p : Base₀ × E) : S :=
    ((g h p.1)⁻¹ : Dˣ).val.val (cut p.2)
  have hf (h : ℤ) : Measurable (f h) := by
    have hcont : Continuous (fun p : Dˣ × S => (p.1⁻¹ : Dˣ).val.val p.2) :=
      (continuous_subtype_val.comp (Units.continuous_val.comp continuous_fst.inv)).clm_apply continuous_snd
    exact hcont.measurable.comp (((hg h).comp measurable_fst).prodMk (hcut.comp measurable_snd))
  let noise (x : Ω) (h : ℤ) := f h (z x, Y x h)
  have hnoise : Measurable noise := measurable_pi_iff.mpr fun h => (hf h).comp
    (hz.prodMk ((measurable_pi_apply h).comp hY))
  obtain ⟨_, hxsite, hxblock⟩ := transport_product P hz hY hk hsite hblock f hf
  have hpush (h : ℤ) : ∀ᵐ x ∂P.toMeasure,
      (k (z x) h).map (fun y => f h (z x, y)) = ν := by
    filter_upwards [htrans h] with x hx
    let u : Dˣ := g h (z x)
    let a : E → S := fun y => f h (z x, y)
    have ha : Measurable a := (hf h).comp (measurable_const.prodMk measurable_id)
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, hx, LawOrbitSpec.translate]
    rw [Measure.map_map ha measurable_subtype_coe, Measure.map_map
      (ha.comp measurable_subtype_coe) (u.val.val.continuous.measurable)]
    convert Measure.map_id (μ := ν.toMeasure) using 2
    funext s
    have huu : (u⁻¹ : Dˣ).val.val (u.val.val s) = s := by
      change ((u⁻¹ : Dˣ).val.val * u.val.val) s = s
      simp only [← Subalgebra.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Subalgebra.coe_one, one_apply_eq_self]
    simpa [Function.comp_def, a, f, u, cut] using huu
  have hsite' (i : ℤ) := conditionalCongr (hxsite i) (hpush i)
  have hblock' (I : Finset ℤ) : IsConditionalLaw P
      (completedField P (MeasurableSpace.comap z inferInstance))
      (fun x (i : I) => noise x i) (finiteKernelProduct (fun _ _ => ν) I) := by
    apply conditionalCongr (hxblock I)
    filter_upwards [ae_all_iff.mpr hpush] with x hx
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.pi (fun i : I => ((k (z x) i).map (fun y => f i (z x, y))).toMeasure) =
      Measure.pi (fun _ : I => ν.toMeasure)
    exact congrArg Measure.pi (funext fun i => congrArg ProbabilityMeasure.toMeasure (hx i))
  obtain ⟨hind, hiid, hlaw⟩ := iid_of_constant_products P hz hnoise ν hsite' hblock'
  refine ⟨noise, hnoise, hind, hiid, hlaw, ae_all_iff.mpr fun h => ?_⟩
  have hs (h : ℤ) : ∀ᵐ x ∂P.toMeasure, Y x h ∈ S := by
    have hv : ∀ᵐ x ∂P.toMeasure, (k (z x) h : Measure E) S = 1 := by
      filter_upwards [htrans h] with x hx
      rw [hx, Measure.map_apply measurable_subtype_coe hSc]
      have he₁ : (Subtype.val : S → E) ⁻¹' (S : Set E) = univ := by ext; simp
      rw [he₁, measure_univ]
    have he := (hsite h).2 (S : Set E) hSc univ MeasurableSet.univ
    have hv' : ∀ᵐ x : NullMeasurableSpace Ω P.toMeasure ∂P.toMeasure.completion,
        (k (z x) h : Measure E) S = 1 := hv
    have he' : P.toMeasure {x | Y x h ∈ S} = 1 := by
      calc
        P.toMeasure {x | Y x h ∈ S} =
            P.toMeasure.completion (univ ∩ (fun x => Y x h) ⁻¹' (S : Set E)) := by
          simp only [univ_inter]
          rfl
        _ = ∫⁻ x : NullMeasurableSpace Ω P.toMeasure in univ,
            (k (z x) h : Measure E) S ∂P.toMeasure.completion := he.symm
        _ = ∫⁻ _ : NullMeasurableSpace Ω P.toMeasure in univ, 1 ∂P.toMeasure.completion :=
          lintegral_congr_ae (ae_restrict_of_ae hv')
        _ = 1 := by
          rw [Measure.restrict_univ, lintegral_const, one_mul]
          change P.toMeasure univ = 1
          exact measure_univ
    exact (mem_ae_iff_prob_eq_one (((measurable_pi_apply h).comp hY) hSc)).mpr he'
  filter_upwards [hs h] with x hx
  let u := g h (z x)
  have huu : u.val.val ((u⁻¹ : Dˣ).val.val (cut (Y x h))) = (⟨Y x h, hx⟩ : S) := by
    change (u.val.val * (u⁻¹ : Dˣ).val.val) (cut (Y x h)) = _
    simp only [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Subalgebra.coe_one, one_apply_eq_self, cut, dite_eq_left hx]
  exact (congrArg Subtype.val huu).symm

end Inversion

section Assembly

variable {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
  {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W} {V : ℕ → A}
  {m r : ℕ}

private theorem localBase_measurable {J : Type} (h : ℤ) :
    Measurable (fun z : Point J => localBase z h) :=
  ((ResidueLimits.translationInvariant (diagonalValue h)).measurable.comp measurable_fst).prodMk
    measurable_snd.fst

private theorem common_noise (b : Module.Basis (Fin m) ℂ (M D G V))
    (Q : Finset Nat.Primes) (hV : IsMultiplicative V) (hG : IsMultiplicative G)
    (hQ : StableSpanSpec.IsStablePrimeSet V (Q.image (fun p => p.val)))
    (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p => p.val)))
    (hred : ∀ n, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p => p.val)) n)
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (w : ℕ → SiteIndex D G → CompletePhase) (p : ℕ → PhaseIndex → Phase)
    (default : RotatedProductSpec.Readings r) (P : ProbabilityMeasure (Sample (SiteIndex D G) m r))
    (C : Nat.Primes → Torus D G)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hP : Tendsto (samples b N L t w p default) atTop (𝓝 P))
    (hC : ∀ p : Nat.Primes, Tendsto (fun j => rotationPhase D G t j p) atTop (𝓝 (C p)))
    (ρ : Base → ProbabilityMeasure (RotatedProductSpec.Coordinates m r))
    (hcentre : IsCentreLaw P rotated ρ) (hprod : HasLocalProduct P rotated ρ) :
    CommonNoise D G V b C P := by
  obtain ⟨act, hact, modu, tower, hcoord, hH, hOne, horb, hmp⟩ :=
    one_site_orbit b Q hV hG hQ hW hred N L t w p default P C hN hP hC ρ hprod.1 hcentre
  letI := modu
  letI := tower
  obtain ⟨S, hS, hzero, horb⟩ := horb
  have hrot := restore_rotations b N L t w p default P hP act hact
  have hy : Measurable (@rotated (SiteIndex D G) m r) := by unfold rotated; fun_prop
  refine ⟨act, hact, modu, tower, hcoord, hH, hOne, ρ, hprod, S, hS, ?_, ?_⟩
  · intro hbot
    have hzero' (h : ℤ) : ∀ᵐ x ∂P.toMeasure, rotated x h = 0 := by
      have hr := (hmp h).quasiMeasurePreserving.ae (hzero hbot)
      have hconst : (fun x => ρ (localBase x.1 h)) =ᵐ[P.toMeasure]
          (fun _ => (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure _)) :=
        hr.mono fun x hx => ProbabilityMeasure.toMeasure_injective hx
      have he := (constant_conditional_law P measurable_fst ((measurable_pi_apply h).comp hy)
        ⟨Measure.dirac 0, inferInstance⟩ (conditionalCongr (hprod.2.1 h) hconst)).1
      have hmeas := congrArg ProbabilityMeasure.toMeasure he
      rw [ProbabilityMeasure.toMeasure_map] at hmeas
      change Measure.map (fun x => rotated x h) P.toMeasure = Measure.dirac 0 at hmeas
      have haq : ∀ᵐ y ∂P.toMeasure.map (fun x => rotated x h), y = 0 := by
        rw [hmeas, ae_dirac_eq]
        rfl
      exact ae_of_ae_map ((measurable_pi_apply h).comp hy).aemeasurable haq
    filter_upwards [hrot, ae_all_iff.mpr hzero'] with x hx hy h
    rw [hx h, hy h, ← hcoord, smul_zero]
  · intro hnz
    haveI : FiniteDimensional ℂ (B D G) := finiteDimensional_retained D G
    obtain ⟨ν₀, K, hK, _, hstab, hcpt, e, he, bc, hbc, hlaw, hsol, _⟩ := horb hnz
    obtain ⟨ν, a, d, q, γ, ψ, F, hs, hγ, hψ, henergy, hF, hlim, hf, hrep, hseries⟩ :=
      series_law (primePowerLabels D G hH hOne C) (asKernel ρ hprod.1) S hnz ν₀ K hK
        hstab hcpt e he bc hbc hlaw hsol
    refine ⟨ν, K, hK, a, d, q, γ, ψ, F, hs, hcpt, hγ, hψ, henergy, hF, hlim, hf, hrep, ?_⟩
    intro g hg hgq
    have heq := hseries g hg hgq
    refine ⟨heq, ?_⟩
    let k (z : Point (SiteIndex D G)) (h : ℤ) := ρ (localBase z h)
    have hk : Measurable k := measurable_pi_iff.mpr fun h => hprod.1.comp (localBase_measurable h)
    obtain ⟨noise, hnoise, hind, hiid, hl, hrep⟩ :=
      inverse_orbit_noise P Prod.fst rotated measurable_fst hy S ν
        (fun h z => g (localBase z h)) (fun h => hg.comp (localBase_measurable h)) k hk
        hprod.2.1 hprod.2.2 (fun h => (hmp h).quasiMeasurePreserving.ae heq)
    refine ⟨noise, hnoise, hind, hiid, hl, ?_⟩
    filter_upwards [hrot, hrep] with x hx hnoise h
    refine ⟨hnoise h, ?_⟩
    rw [hx h, ← hcoord]
    change ((scalarUnits D G (pathRotation x.1 h) : (B D G)ˣ) : B D G) • rotated x h = _
    rw [hnoise h]
    rfl

private theorem marked_readings_stationary
    (P : ProbabilityMeasure (Sample (SiteIndex D G) m r))
    (hP : (P.map markedView).map ComplexShiftLimits.BackgroundJoiningSpec.markedShift =
      P.map markedView) :
    Stationary (P.map fun x => ShiftLimits.ProcessSpec.pairPaths
      (expandBackground x.1) (readings x)) := by
  letI : BorelSpace (MarkedLawSite (SiteIndex D G) m r) := borel_marked
  let f (x : Sample (SiteIndex D G) m r) := ShiftLimits.ProcessSpec.pairPaths
    (expandBackground x.1) (readings x)
  let F := f ∘ @markedRestore (SiteIndex D G) m r
  have hf : Measurable f := by
    unfold f ShiftLimits.ProcessSpec.pairPaths readings
    exact measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp
      (ArithmeticShiftLaws.measurableExpandBackground.comp measurable_fst)).prodMk
      (measurable_snd.snd.snd.snd.comp ((measurable_pi_apply i).comp measurable_snd))
  have hv : Measurable (@markedView (SiteIndex D G) m r) :=
    (show Continuous (@markedView (SiteIndex D G) m r) by unfold markedView; fun_prop).measurable
  have hr : Measurable (@markedRestore (SiteIndex D G) m r) :=
    (show Continuous (@markedRestore (SiteIndex D G) m r) by unfold markedRestore; fun_prop).measurable
  have hF := hf.comp hr
  have hre : P.map f = (P.map markedView).map F := by
    rw [probability_map_comp _ hv hF]
    rfl
  have hshift : Measurable (@ComplexShiftLimits.BackgroundJoiningSpec.markedShift
      ((SiteIndex D G → Circle) × (PhaseSite (SiteIndex D G) × ObservationSite m r))) := by
    refine (((ResidueLimits.translationInvariant (diagonalValue 1)).measurable.comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk ?_))
    exact measurable_pi_iff.mpr fun i => (measurable_pi_apply (i + 1)).comp measurable_snd.snd
  have he : ShiftLimits.ProcessSpec.shift ∘ F =
      F ∘ ComplexShiftLimits.BackgroundJoiningSpec.markedShift := by
    funext x i
    change ((translateValue (i + 1) x.1, x.2.1, (x.2.2 (i + 1)).1), _) =
      ((translateValue i (translateValue 1 x.1), x.2.1, (x.2.2 (i + 1)).1), _)
    have ht : translateValue (i + 1) x.1 = translateValue i (translateValue 1 x.1) := by
      simp only [translateValue, diagonalValue, Int.cast_add]
      abel
    rw [ht]
    rfl
  change (P.map f).map ShiftLimits.ProcessSpec.shift = P.map f
  rw [hre]
  have hs : Measurable (@ShiftLimits.ProcessSpec.shift (Site (SiteIndex D G) × RotatedProductSpec.Readings r)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (i + 1)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hs hF, he, ← Measure.map_map hF hshift]
  simpa only [ProbabilityMeasure.toMeasure_map] using
    congrArg (fun q : ProbabilityMeasure (MarkedLawSite (SiteIndex D G) m r) =>
      (q.map F).toMeasure) hP

private theorem conditionalLaw_congr_left {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {F : MeasurableSpace Ω} {X Y : Ω → E} {K : Ω → ProbabilityMeasure E}
    (h : @IsConditionalLaw Ω E mΩ _ P F X K) (he : X =ᵐ[P] Y) :
    @IsConditionalLaw Ω E mΩ _ P F Y K := by
  refine ⟨h.1, fun s hs t ht => (h.2 s hs t ht).trans ?_⟩
  apply measure_congr
  let Ω' := @NullMeasurableSpace Ω mΩ P
  let P' := @Measure.completion Ω mΩ P
  have he' : (X ⁻¹' s : Set Ω') =ᵐ[P'] Y ⁻¹' s := he.preimage s
  filter_upwards [he'] with x hx
  exact congrArg (fun p : Prop => x ∈ (t : Set Ω') ∧ p) hx

private theorem observed_kernel (b : Module.Basis (Fin m) ℂ (M D G V))
    (Q : Finset Nat.Primes) (P : ProbabilityMeasure (Sample (SiteIndex D G) m r))
    (hbg : IsAllowedBackground (P.map Prod.fst))
    (hstat : Stationary (P.map fun x => ShiftLimits.ProcessSpec.pairPaths
      (expandBackground x.1) (readings x)))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hrot : ∀ᵐ x ∂P.toMeasure, ∀ h : ℤ, vector x h =
      ScaleEquationSpec.coordinateAction b act (scalarUnits D G (pathRotation x.1 h)) (rotated x h))
    (hdecode : ∀ᵐ x ∂P.toMeasure, ∀ h : ℤ, ∀ c d : ℕ+,
      readings x h c d = ScaleDecodeSpec.decode D G V Q c d (localBase x.1 h).1
        (b.constr ℂ (vector x h)))
    (ρ : Base → ProbabilityMeasure (RotatedProductSpec.Coordinates m r))
    (hprod : HasLocalProduct P rotated ρ) : ObservedConclusion P readings := by
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  let k (z : Point (SiteIndex D G)) (h : ℤ) := ρ (localBase z h)
  have hk : Measurable k := measurable_pi_iff.mpr fun h => hprod.1.comp (localBase_measurable h)
  let f h (x : Point (SiteIndex D G) × RotatedProductSpec.Coordinates m r) : RotatedProductSpec.Readings r :=
    fun c d => ScaleDecodeSpec.decode D G V Q c d (localBase x.1 h).1 (b.constr ℂ
      (ScaleEquationSpec.coordinateAction b act (scalarUnits D G (pathRotation x.1 h)) x.2))
  have hf (h : ℤ) : Measurable (f h) := by
    have ha : Continuous (fun x : Point (SiteIndex D G) × RotatedProductSpec.Coordinates m r =>
        ScaleEquationSpec.coordinateAction b act (scalarUnits D G (pathRotation x.1 h)) x.2) := by
      simpa only [Function.comp_def, one_mul] using (continuousScalarAction b act hact 1).comp
        ((show Continuous fun x : Point (SiteIndex D G) => pathRotation x h by unfold pathRotation; fun_prop).comp
          continuous_fst |>.prodMk continuous_snd)
    exact measurable_pi_iff.mpr fun c => measurable_pi_iff.mpr fun d =>
      (measurable_decode b Q c d).comp
        (((localBase_measurable h).fst.comp measurable_fst).prodMk ha.measurable)
  have hy : Measurable (@rotated (SiteIndex D G) m r) := by unfold rotated; fun_prop
  obtain ⟨hl, hs, hb⟩ := transport_product P measurable_fst hy hk hprod.2.1 hprod.2.2 f hf
  let K (x : Sample (SiteIndex D G) m r) (h : ℤ) := (k x.1 h).map (fun y => f h (x.1, y))
  have hX : Measurable (@readings (SiteIndex D G) m r) := by unfold readings; fun_prop
  have hB : Measurable (expandBackground ∘ (Prod.fst : Sample (SiteIndex D G) m r → _)) :=
    ArithmeticShiftLaws.measurableExpandBackground.comp measurable_fst
  have hfield : observedField P.toMeasure (expandBackground ∘ (Prod.fst : Sample (SiteIndex D G) m r → _)) univ =
      completedField P.toMeasure (MeasurableSpace.comap Prod.fst inferInstance) :=
    (observed_all _ _).trans (ArithmeticShiftLaws.backgroundFieldExpand _ _)
  have hrep : ∀ᵐ x ∂P.toMeasure, ∀ h : ℤ, readings x h = f h (x.1, rotated x h) := by
    filter_upwards [hdecode, hrot] with x hx hy h
    funext c d
    exact (hx h c d).trans (by rw [hy])
  have heq : RecoveryBridgeSpecs.RealizationProduct P (expandBackground ∘ Prod.fst) readings K := by
    unfold RecoveryBridgeSpecs.RealizationProduct
    rw [hfield]
    refine ⟨fun i => conditionalLaw_congr_left (hs i) (hrep.mono fun x hx => (hx i).symm), ?_⟩
    intro I
    exact conditionalLaw_congr_left (hb I) (hrep.mono fun x hx => funext fun i => (hx i).symm)
  have hz : processEntropy (P.map (expandBackground ∘ Prod.fst)) = 0 := by
    rw [← probability_map_comp _ measurable_fst ArithmeticShiftLaws.measurableExpandBackground]
    exact BackgroundEntropy.entropyZero _ hbg
  obtain ⟨κ, hκ, hkx, hkp, hkf, _, _, _, _⟩ := KernelRecovery.realizedRecovery P
    (expandBackground ∘ Prod.fst) readings hB hX hstat hz K heq
  exact ⟨K, heq, κ, hκ, hkx, hkp, hkf⟩

end Assembly

private def approximationSubsequence {m r : ℕ} (a : ApproximationData m r) (φ : ℕ → ℕ) :
    ApproximationData m r :=
  { a with coeff := a.coeff ∘ φ, phase := a.phase ∘ φ }

private theorem approximation_subsequence {m r : ℕ} (a : ApproximationData m r)
    (N : ℕ → ℕ+) (X : ℕ → ℕ → RotatedProductSpec.Coordinates m r)
    (ha : a.Valid (fun j => (N j : ℕ)) X) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    (approximationSubsequence a φ).Valid (fun j => (N (φ j) : ℕ)) (X ∘ φ) := by
  refine ⟨ha.1, ?_, fun k d i j => ha.2.2.1 k d i (φ j), ?_⟩
  · intro i
    obtain ⟨hm, C, t, ht⟩ := ha.2.1 i
    exact ⟨fun j => hm (φ j), C, t ∘ φ, fun j => ht (φ j)⟩
  · intro k d
    let u j n := ‖a.test k (X j n) - ∑ i ∈ Finset.range (a.terms k d),
      a.coeff j (k, d, i) * (a.phase j (k, d, i) n : ℂ)‖
    let v j := CoreSpec.prefixAverage (N j) (u j)
    have hu (j n : ℕ) : u j n ≤ ‖a.test k‖ + (a.terms k d : ℝ) ^ 2 := by
      apply (norm_sub_le _ _).trans
      gcongr
      · exact (a.test k).norm_coe_le_norm _
      · apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑ _ ∈ Finset.range (a.terms k d), (a.terms k d : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            simpa [norm_mul] using ha.2.2.1 k d i j
          _ = _ := by simp [pow_two]
    have hv (j : ℕ) : v j ≤ ‖a.test k‖ + (a.terms k d : ℝ) ^ 2 := by
      have hn : 0 < ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).pos
      change (∑ n ∈ Finset.Icc 1 (N j : ℕ), u j n) / ((N j : ℕ) : ℝ) ≤ _
      apply (div_le_iff₀ hn).mpr
      calc
        _ ≤ ∑ _ ∈ Finset.Icc 1 (N j : ℕ), (‖a.test k‖ + (a.terms k d : ℝ) ^ 2) :=
          Finset.sum_le_sum fun n _ => hu j n
        _ = _ := by simp [Nat.card_Icc, mul_add, mul_comm]
    have hz (j : ℕ) : 0 ≤ v j := by
      unfold v CoreSpec.prefixAverage
      positivity
    have hvc : (Filter.map φ atTop).IsCoboundedUnder (· ≤ ·) v :=
      IsBoundedUnder.isCoboundedUnder_flip
        (isBoundedUnder_of_eventually_ge (Eventually.of_forall (f := Filter.map φ atTop) hz))
    have hvb : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) v :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall hv)
    exact (hφ.tendsto_atTop.limsup_comp_le_limsup hvc hvb).trans_lt (ha.2.2.2 k d)

private theorem choose_frequencies {I : Type*} {s : ℕ}
    (e : I ≃ Fin s) (N : ℕ → ℕ+) (v : Fin s → CompletePhase)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (given : Option (ℕ → I → ℝ))
    (hI : given = none → APhaseEstimatesSpec.PhaseInverseEstimate)
    (hfixed : ∀ t, given = some t → HasPolynomialFrequencyGrowth N t ∧
      ∀ i : Fin s, FixedCharacterDistance N (fun _ => v i) (fun j => t j (e.symm i))) :
    ∃ (ψ : ℕ → ℕ) (t : ℕ → I → ℝ)
      (Γ : Submodule ℤ (CharacterExponent (Fin s))),
      StrictMono ψ ∧ HasPolynomialFrequencyGrowth (N ∘ ψ) t ∧
      (∀ t₀, given = some t₀ → t = t₀ ∘ ψ ∧ Γ = ⊤) ∧
      (APhaseEstimatesSpec.PhaseInverseEstimate ∨ Γ = ⊤) ∧
      let w := removeComponentFrequencies v (fun j i => t j (e.symm i))
      (∀ a ∈ Γ, FixedCharacterDistance (N ∘ ψ) (fun j => characterMonomial (w j) a) (fun _ => 0)) ∧
      ∀ a ∉ Γ, ∀ K : ℕ, ∀ᶠ j in atTop, ¬ ComparisonSucceeds (N (ψ j))
        (characterMonomial (w j) a) K := by
  cases given with
  | none =>
    obtain ⟨ψ, Γ, rank, b₀, d, S, t, hψ, _, _, _, _, hmultiple⟩ :=
      ArithmeticShiftLaws.componentFrequencies N v hN
    obtain ⟨ht, _, _, hp, hn⟩ := hmultiple 1
    let f := Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin s)
    let Γ' := Γ.comap f.toLinearMap
    let t' : ℕ → I → ℝ := fun j k => t j (e k)
    refine ⟨ψ, t', Γ', hψ, (fun k => ?_), (by simp), Or.inl (hI rfl), ?_, ?_⟩
    · simpa [t'] using ht (e k)
    · intro a ha
      have he : (fun j i => t' j (e.symm i)) = t :=
        funext fun j => funext fun i => congrArg (t j) (e.apply_symm_apply i)
      change FixedCharacterDistance (N ∘ ψ)
        (fun j => characterMonomial (removeComponentFrequencies v (fun j i => t' j (e.symm i)) j) a) _
      rw [he]
      have hh := hp a ha
      simp only [one_mul] at hh
      exact hh
    · intro a ha K
      have he : (fun j i => t' j (e.symm i)) = t :=
        funext fun j => funext fun i => congrArg (t j) (e.apply_symm_apply i)
      change ∀ᶠ j in atTop, ¬ ComparisonSucceeds (N (ψ j))
        (characterMonomial (removeComponentFrequencies v (fun j i => t' j (e.symm i)) j) a) K
      rw [he]
      have hh := hn a ha K
      simp only [one_mul] at hh
      exact hh
  | some t =>
    obtain ⟨ht, hc⟩ := hfixed t rfl
    obtain ⟨_, _, hp⟩ := ArithmeticShiftLaws.givenComponentFrequencies N v
      (fun j i => t j (e.symm i)) hN (fun i => ht (e.symm i)) hc 1
    refine ⟨id, t, ⊤, strictMono_id, ht, ?_, Or.inr rfl, ?_, ?_⟩
    · rintro _ h
      cases h
      exact ⟨rfl, rfl⟩
    · intro a _
      simpa only [one_mul, Function.comp_id] using hp a
    · simp

universe u

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Conditional closure of the integer-site theorem with the frozen rotated product as premise. -/
theorem integerNoise_conditional
    (rotatedProduct : RotatedProductSpec.rotatedProductStatement.{u}) :
    IntegerNoiseSpec.integerNoiseStatement.{u} := by
  classical
  intro A iA aA fA V Q W D G hV hQ hW hG hred r m b N L hN hL default ν₀ hlim
  dsimp only
  intro given hgiven
  let J := SiteIndex D G
  let e : Retained D G ≃ J := Fintype.equivFin _
  let v : J → CompletePhase := fun i => completePhase (RetainedModuleSpec.phase D G (e.symm i))
  have hI : given = none → APhaseEstimatesSpec.PhaseInverseEstimate := by
    intro hg
    subst given
    exact hgiven
  have hfixed : ∀ t, given = some t → HasPolynomialFrequencyGrowth N t ∧
      ∀ i : J, FixedCharacterDistance N (fun _ => v i) (fun j => t j (e.symm i)) := by
    intro t hg
    subst given
    exact hgiven
  obtain ⟨ψ, t, Γ, hψ, ht, hchosen, hinv, hpos, hneg⟩ :=
    choose_frequencies e N v hN.2 given hI hfixed
  let N' := N ∘ ψ
  let L' := L ∘ ψ
  have hN' : IsCutoffSequence (fun j => (N' j : ℕ)) :=
    ⟨fun j => (N' j).pos, hN.2.comp hψ.tendsto_atTop⟩
  have hL' : PhaseClassSpec.IsTight _ hN' (fun j => CoreSpec.observe V (L' j)) := by
    intro ε hε
    obtain ⟨R, hR⟩ := hL ε hε
    exact ⟨R, fun j => hR (ψ j)⟩
  have hlim' : IsOrdinaryShiftLimitAlong default (ScaleReadingsSpec.linearScaleReadings V L') N' ν₀ :=
    ⟨hN'.2, hlim.2.comp hψ.tendsto_atTop⟩
  have hr₀ := @rotatedProduct A iA aA fA
  let Q₀ : Finset ℕ := Q.image (fun p : Nat.Primes => p.val)
  have hr₁ := hr₀ V Q₀ W D G
  have hr₂ := hr₁ hV
  have hr₃ := hr₂ hQ
  have hr₄ := hr₃ hW hG hred
  have hr₅ := hr₄ r m b N' L'
  have hr₆ := hr₅ hN'
  have hr₇ := hr₆ hL'
  have hr₈ := hr₇ t Γ ht
  have hr₉ := hr₈ hpos
  have hr₁₀ := hr₉ hneg hinv
  have hstep := hr₁₀ default ν₀ hlim'
  rcases hstep with ⟨a, φ, _, _, C, d, P, _, ρ, ha, hφ, _, _, hC, hd, hP, hm, _, _, hcentre, hproduct⟩
  let χ := ψ ∘ φ
  let a' := approximationSubsequence a φ
  let t' := t ∘ φ
  let w := removeComponentFrequencies v (fun j i => t' j (e.symm i))
  have hN'' : Tendsto (fun j => (N (χ j) : ℕ)) atTop atTop :=
    hN.2.comp (hψ.comp hφ).tendsto_atTop
  have ht' : HasPolynomialFrequencyGrowth (N ∘ χ) t' := by
    intro i
    obtain ⟨R, hR, h⟩ := ht i
    exact ⟨R, hR, fun j => h (φ j)⟩
  have hweak : Tendsto (samples b (N ∘ χ) (L ∘ χ) t' w a'.phase default) atTop (𝓝 P) := hP
  have hdec := decoded_readings b Q hV hG hQ hW hred (N ∘ χ) (L ∘ χ) t' w a'.phase default P hN'' hweak
  refine ⟨χ, t', C, Γ, a', d, P, hψ.comp hφ, ht', ?_, hC, ?_, hd, hweak, hm, hdec, ?_⟩
  · intro t₀ h
    obtain ⟨he, hΓ⟩ := hchosen _ h
    exact ⟨congrArg (fun f => f ∘ φ) he, hΓ⟩
  · exact approximation_subsequence a N' _ ha φ hφ
  · intro hL
    obtain ⟨σ, _, hlocal⟩ := hproduct hL
    have hcommon := common_noise b Q hV hG hQ hW hred (N ∘ χ) (L ∘ χ) t' w a'.phase
      default P C hN'' hweak hC ρ hcentre hlocal
    have hcommonCopy := hcommon
    obtain ⟨act, hact, _⟩ := hcommonCopy
    have hrot := restore_rotations b (N ∘ χ) (L ∘ χ) t' w a'.phase default P hweak act hact
    have hbg := background_limit b (N ∘ χ) (L ∘ χ) t' w a'.phase default P hN'' hweak ht'
    have hstat := marked_readings_stationary P
      (marked_stationary b (N ∘ χ) (L ∘ χ) t' w a'.phase default P hN'' hweak)
    exact ⟨hcommon, observed_kernel b Q P hbg hstat act hact hrot hdec ρ hlocal⟩

end
end ArithmeticShiftLaws.IntegerNoise

universe v8_closure_073408e8da192d2f_u0
theorem _root_.«ArithmeticShiftLaws».«IntegerNoise».«integerNoise» : _root_.«ArithmeticShiftLaws».«IntegerNoiseSpec».«integerNoiseStatement».{v8_closure_073408e8da192d2f_u0} :=
  @_root_.«ArithmeticShiftLaws».«IntegerNoise».«integerNoise_conditional».{v8_closure_073408e8da192d2f_u0} (@_root_.«ArithmeticShiftLaws».«RotatedProduct».«rotatedProduct».{v8_closure_073408e8da192d2f_u0})
