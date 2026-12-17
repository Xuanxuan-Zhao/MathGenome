import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueRepresentation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ErgodicProjection
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundFourier
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.Probability.Kernel.CompProdEqIff
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Set Function Filter
open ShiftLimits.ProcessSpec (Path shift)
open ComplexShiftLimits.EntropySpec
open MeasurableSpace
open scoped ENNReal

namespace ArithmeticShiftLaws

noncomputable section

open private preserving_backgroundShift from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundProjection
open private measurableResidueInvariantData from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ErgodicProjection
open private conditionalLaw_iff_rectangles from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ModelSampling
open private measurableFiniteProduct from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private map_completion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private theorem measurable_translate (h : ℤ) : Measurable (ResidueSpecs.translateValue h) :=
  (continuous_id.add continuous_const).measurable

/-- The product of a measurable family of site laws is a measurable path kernel. -/
private def productPathKernel {B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    (k : B → Path (ProbabilityMeasure E)) (hk : Measurable k) : Kernel B (Path E) where
  toFun b := Measure.infinitePi fun h => (k b h : Measure E)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    apply MeasurableSpace.induction_on_inter
      (C := fun s _ => Measurable (fun b => (Measure.infinitePi fun h =>
        (k b h : Measure E)) s))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · simp
    · rintro s hs
      obtain ⟨J, t, ht, rfl⟩ := (mem_measurableCylinders s).1 hs
      have he (b : B) := Measure.infinitePi_cylinder
        (fun h : ℤ => (k b h : Measure E)) ht
      simp_rw [he]
      exact (Measure.measurable_coe ht).comp
        (measurable_subtype_coe.comp (measurableFiniteProduct hk J))
    · intro s hs hm
      simpa only [measure_compl hs (measure_ne_top _ _), measure_univ] using
        (show Measurable (fun b => (fun _ : B => (1 : ℝ≥0∞)) b -
          (Measure.infinitePi fun h => (k b h : Measure E)) s) from measurable_const.sub hm)
    · intro s hd hs hm
      simpa only [measure_iUnion hd hs] using Measurable.tsum hm

private instance {B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    (k : B → Path (ProbabilityMeasure E)) (hk : Measurable k) :
    IsMarkovKernel (productPathKernel k hk) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩

private theorem productPathKernel_cylinder {B E : Type*} [MeasurableSpace B] [MeasurableSpace E]
    {k : B → Path (ProbabilityMeasure E)} (hk : Measurable k) (b : B)
    (J : Finset ℤ) (s : Set (J → E)) (hs : MeasurableSet s) :
    productPathKernel k hk b (cylinder J s) = (finiteKernelProduct k J b : Measure _) s :=
  Measure.infinitePi_cylinder _ hs

/-- Restricting the joining to an invariant data event produces an invariant
subprobability measure on the observed path. Ergodicity fixes this measure. -/
private theorem invariantData_independent
    {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {S : Ω → Ω} {T : Y → Y}
    {a : Ω → A} {X : Ω → Y} (hS : MeasurePreserving S Q Q)
    (ha : Measurable a) (haS : a ∘ S =ᵐ[Q] a)
    (hX : Measurable X) (hXT : Semiconj X S T) (he : Ergodic T (Q.map X))
    {U : Set A} (hU : MeasurableSet U) {V : Set Y} (hV : MeasurableSet V) :
    Q ((fun x => (a x, X x)) ⁻¹' (U ×ˢ V)) = (Q.map a) U * (Q.map X) V := by
  let W := a ⁻¹' U
  let R := Q.restrict W
  let ν := R.map X
  have hW : MeasurableSet W := ha hU
  have hWS : S ⁻¹' W =ᵐ[Q] W := haS.mono fun x hx => by
    change (a (S x) ∈ U) = (a x ∈ U)
    rw [show a (S x) = a x from hx]
  have hSR : MeasurePreserving S R R := by
    simpa only [Measure.restrict_congr_set hWS] using hS.restrict_preimage hW
  have hTν : MeasurePreserving T ν ν := by
    refine ⟨he.toMeasurePreserving.measurable, ?_⟩
    change (R.map X).map T = R.map X
    rw [Measure.map_map he.toMeasurePreserving.measurable hX,
      ← show X ∘ S = T ∘ X from funext hXT,
      ← Measure.map_map hX hS.measurable, hSR.map_eq]
  obtain ⟨c, hc⟩ := he.eq_smul_of_absolutelyContinuous hTν
    ((Measure.restrict_le_self.absolutelyContinuous : R ≪ Q).map hX)
  have hc' : (Q.map a) U = c := by
    have h := congrArg (fun m : Measure Y => m univ) hc
    simpa [ν, R, W, Measure.map_apply hX, Measure.map_apply ha hU] using h
  have h := congrArg (fun m : Measure Y => m V) hc
  rw [hc']
  simpa [ν, R, W, Measure.map_apply hX hV, Measure.restrict_apply (hX hV),
    Set.mk_preimage_prod, inter_comm] using h

private abbrev Z := OrdinaryV89.ProfiniteInt
private abbrev H : Measure Z := ResidueSpecs.haarValue

private def residueFibre {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (K : Kernel (Z × A) (Path E)) (a : A) : Kernel Z (Path E) :=
  K.comap (fun z => (z, a)) (measurable_id.prodMk measurable_const)

private instance {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (K : Kernel (Z × A) (Path E)) [IsMarkovKernel K] (a : A) :
    IsMarkovKernel (residueFibre K a) :=
  inferInstanceAs (IsMarkovKernel (K.comap _ _))

private theorem mixture_apply {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (K : Kernel (Z × A) (Path E)) [IsMarkovKernel K] (a : A)
    (s : Set (Path E)) (hs : MeasurableSet s) :
    ((H ⊗ₘ residueFibre K a).map Prod.snd) s = ∫⁻ z, K (z, a) s ∂H := by
  rw [Measure.map_apply measurable_snd hs, show Prod.snd ⁻¹' s = univ ×ˢ s from univ_prod.symm,
    Measure.compProd_apply_prod .univ hs, Measure.restrict_univ]
  rfl

private def residueMixture {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (K : Kernel (Z × A) (Path E)) [IsMarkovKernel K] : Kernel A (Path E) where
  toFun a := (H ⊗ₘ residueFibre K a).map Prod.snd
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
    simp_rw [mixture_apply K _ s hs]
    exact (K.measurable_coe hs).lintegral_prod_left

private instance {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (K : Kernel (Z × A) (Path E)) [IsMarkovKernel K] :
    IsMarkovKernel (residueMixture K) :=
  ⟨fun a => ⟨by
    change ((H ⊗ₘ residueFibre K a).map Prod.snd) univ = 1
    rw [mixture_apply K a univ .univ]
    simp⟩⟩

private theorem invariantProductMarginal {I : Type*} [Countable I]
    (μ : BackgroundSpec.Law I) (hm : BackgroundSpec.IsAllowedBackground μ) :
    let P : Measure (BackgroundSpec.Point I) := μ
    P.map (residueInvariantData P) = H.prod (P.map (InvariantDataSpec.invariantData P)) := by
  intro P
  let f : ℝ × (ℤ → I → Circle) → ErgodicProjectionSpec.InvariantData P :=
    fun x => InvariantDataSpec.invariantData P (0, x)
  have hf : Measurable f :=
    (measurableInvariantData P).comp (measurable_const.prodMk measurable_id)
  have h₁ : residueInvariantData P = Prod.map id f := rfl
  have h₂ : InvariantDataSpec.invariantData P = f ∘ Prod.snd := rfl
  rw [h₁, h₂, ← Measure.map_map hf measurable_snd]
  calc
    _ = (H.prod (P.map Prod.snd)).map (Prod.map id f) :=
      congrArg (Measure.map (Prod.map id f)) (BackgroundFourier.independentResidues μ hm).1
    _ = _ := by rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]

private theorem realizedResidueJoint {A E : Type*} [MeasurableSpace A]
    [MeasurableSpace E] [StandardBorelSpace E]
    {k : Z × A → ProbabilityMeasure E} (hk : Measurable k) (a : A)
    (Kfun : Z × A → Path (ProbabilityMeasure E))
    (hKfun : Kfun = fun x h => k (ResidueSpecs.translateValue h x.1, x.2))
    (hK : Measurable Kfun) :
    ∃ j : ProbabilityMeasure (Z × Path E),
      ModelSpec.isResidueModelJoint (fun z => k (z, a)) j ∧
      (ModelSpec.observationLaw j : Measure (Path E)) = residueMixture (productPathKernel Kfun hK) a := by
  let M := H ⊗ₘ residueFibre (productPathKernel Kfun hK) a
  have hM : M.map Prod.fst = H := Measure.fst_compProd _ _
  let j : ProbabilityMeasure (Z × Path E) := ⟨M, inferInstance⟩
  refine ⟨j, ⟨hk.comp (measurable_id.prodMk measurable_const), hM, ?_⟩, rfl⟩
  intro J
  let L : Z → Path (ProbabilityMeasure E) := fun z => Kfun (z, a)
  have hL : Measurable L := hK.comp (measurable_id.prodMk measurable_const)
  change IsConditionalLaw M _ (J.restrict ∘ Prod.snd)
    (finiteKernelProduct ((fun z h => k (ResidueSpecs.translateValue h z, a)) ∘ Prod.fst) J)
  have hL_eq : L = (fun z h => k (ResidueSpecs.translateValue h z, a)) := by
    dsimp only [L]
    rw [hKfun]
  rw [← hL_eq]
  apply (conditionalLaw_iff_rectangles M (f := J.restrict) (measurableFiniteProduct hL J)).mpr
  intro b s hb hs
  rw [hM, show M = H ⊗ₘ residueFibre (productPathKernel Kfun hK) a from rfl,
    Measure.compProd_apply_prod hb ((Finset.measurable_restrict J : Measurable (J.restrict : Path E → J → E)) hs)]
  apply lintegral_congr
  intro z
  exact productPathKernel_cylinder hK (z, a) J s hs

theorem residueRepresentation : ResidueRepresentationSpec.representationStatement := by
  intro E _ _ law hmodel he
  obtain ⟨I, _, μ, κ, joint, hm, hlaw⟩ := hmodel
  let P : Measure (BackgroundSpec.Point I) := μ
  let Q : Measure (BackgroundSpec.Point I × Path E) := joint
  let ν : Measure (Path E) := law
  have hobs : Q.map Prod.snd = ν := congrArg ProbabilityMeasure.toMeasure hlaw
  have hfst : Q.map Prod.fst = P := congrArg ProbabilityMeasure.toMeasure hm.2.2.1
  obtain ⟨k, hk, _, hblocks⟩ := ergodicKernelDescent μ κ joint hm (by rwa [hlaw])
  let A := ErgodicProjectionSpec.InvariantData P
  let a : BackgroundSpec.Point I × Path E → A := InvariantDataSpec.invariantData P ∘ Prod.fst
  let η : Measure A := Q.map a
  have ha : Measurable a := (measurableInvariantData P).comp measurable_fst
  let : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance
  let S : BackgroundSpec.Point I × Path E → BackgroundSpec.Point I × Path E :=
    fun x => (BackgroundSpec.backgroundShift x.1, shift x.2)
  have hS : MeasurePreserving S Q Q :=
    ⟨((preserving_backgroundShift μ hm.1).measurable.comp measurable_fst).prodMk
      (he.toMeasurePreserving.measurable.comp measurable_snd),
      congrArg ProbabilityMeasure.toMeasure (ModelSampling.stationarity μ κ joint hm).1⟩
  have haS : a ∘ S =ᵐ[Q] a :=
    (⟨measurable_fst, hfst⟩ : MeasurePreserving Prod.fst Q P).quasiMeasurePreserving.ae
      (aeInvariantDataShift P)
  let R : BackgroundSpec.Point I × Path E → Z × A := residueInvariantData P ∘ Prod.fst
  have hR : Measurable R := measurable_fst.fst.prodMk ha
  have hη : η = P.map (InvariantDataSpec.invariantData P) := by
    rw [show η = Q.map a from rfl, ← Measure.map_map (measurableInvariantData P) measurable_fst, hfst]
  have hRP : Q.map R = H.prod η := by
    rw [show R = residueInvariantData P ∘ Prod.fst from rfl,
      ← Measure.map_map (measurableResidueInvariantData P) measurable_fst,
      hfst, hη]
    exact invariantProductMarginal μ hm.1
  let Kfun : Z × A → Path (ProbabilityMeasure E) :=
    fun x h => k (ResidueSpecs.translateValue h x.1, x.2)
  have hK : Measurable Kfun := Measurable.of_eval fun h =>
    hk.comp (((measurable_translate h).comp measurable_fst).prodMk measurable_snd)
  let K := productPathKernel Kfun hK
  let L := residueMixture K
  have hrectangle (b : Set A) (hb : MeasurableSet b)
      (J : Finset ℤ) (s : Set (J → E)) (hs : MeasurableSet s) :
      (η ⊗ₘ L) (b ×ˢ cylinder J s) = (η.prod ν) (b ×ˢ cylinder J s) := by
    have hc : MeasurableSet (cylinder J s) := (Finset.measurable_restrict J : Measurable (J.restrict : Path E → J → E)) hs
    rw [Measure.compProd_apply_prod hb hc, Measure.prod_prod]
    have hind := invariantData_independent hS ha haS measurable_snd
      (fun _ => rfl) (by rw [hobs]; exact he) hb hc
    rw [hobs] at hind
    change _ = η b * ν (cylinder J s)
    rw [← hind]
    let g : Z × A → ℝ≥0∞ := fun x => (finiteKernelProduct Kfun J x : Measure _) s
    have hg : Measurable g := (Measure.measurable_coe hs).comp
      (measurable_subtype_coe.comp (measurableFiniteProduct hK J))
    have hgL (x : A) : L x (cylinder J s) = ∫⁻ z, g (z, x) ∂H := by
      rw [show L x (cylinder J s) = ((H ⊗ₘ residueFibre K x).map Prod.snd) (cylinder J s) from rfl,
        mixture_apply K x _ hc]
      exact lintegral_congr fun z => productPathKernel_cylinder hK (z, x) J s hs
    simp_rw [hgL]
    have ht : MeasurableSet (univ ×ˢ b : Set (Z × A)) := MeasurableSet.univ.prod hb
    have hd : @MeasurableSet _
        (completedField Q (MeasurableSpace.comap Prod.fst (residueInvariantField P)))
        (R ⁻¹' (univ ×ˢ b)) :=
      le_eventuallyMeasurableSpace _
        ⟨(residueInvariantData P) ⁻¹' (univ ×ˢ b), ⟨_, ht, rfl⟩, rfl⟩
    let Rc : NullMeasurableSpace (BackgroundSpec.Point I × Path E) Q → Z × A := R
    have hRc : Measurable Rc := fun _ ht => (hR ht).nullMeasurableSet
    calc
      (∫⁻ x in b, ∫⁻ z, g (z, x) ∂H ∂η) =
          ∫⁻ y in univ ×ˢ b, g y ∂H.prod η := by
        rw [setLIntegral_prod_symm _ hg.aemeasurable, Measure.restrict_univ]
      _ = ∫⁻ y in univ ×ˢ b, g y ∂Q.completion.map Rc := by
        rw [map_completion Q hR, hRP]
      _ = ∫⁻ y in Rc ⁻¹' (univ ×ˢ b), g (Rc y) ∂Q.completion :=
        setLIntegral_map ht hg hRc
      _ = _ := by
        have h := (hblocks J).2 s hs _ hd
        refine h.trans ((Q.completion_apply _).trans (congrArg Q ?_))
        ext x
        change ((x.1.1 ∈ (univ : Set Z) ∧ a x ∈ b) ∧ J.restrict x.2 ∈ s) ↔
          (a x ∈ b ∧ J.restrict x.2 ∈ s)
        simp
  have hcomp : η ⊗ₘ L = η.prod ν := by
    let C := {s : Set A | MeasurableSet s}
    let D := measurableCylinders (fun _ : ℤ => E)
    refine ext_of_generate_finite (image2 (· ×ˢ ·) C D) ?_
      (isPiSystem_measurableSet.prod isPiSystem_measurableCylinders) ?_ (by simp)
    · exact (generateFrom_eq_prod generateFrom_measurableSet
        generateFrom_measurableCylinders isCountablySpanning_measurableSet
        (⟨fun _ => univ, fun _ => by
          exact (mem_measurableCylinders _).2 ⟨∅, univ, .univ, (cylinder_univ _).symm⟩,
          iUnion_const _⟩ : IsCountablySpanning D)).symm
    · rintro _ ⟨b, hb, t, ht, rfl⟩
      obtain ⟨J, s, hs, rfl⟩ := (mem_measurableCylinders t).1 ht
      exact hrectangle b hb J s hs
  have hae : L =ᵐ[η] Kernel.const A ν :=
    Kernel.ae_eq_of_compProd_eq (hcomp.trans Measure.compProd_const.symm)
  obtain ⟨a₀, ha₀⟩ := hae.exists
  obtain ⟨j, hj, hjlaw⟩ := realizedResidueJoint hk a₀ Kfun rfl hK
  exact ⟨_, j, hj, ProbabilityMeasure.toMeasure_injective
    (hjlaw.trans (ha₀.trans (Kernel.const_apply _ _)))⟩

end

end ArithmeticShiftLaws
