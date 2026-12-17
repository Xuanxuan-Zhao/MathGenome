import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ModelSampling
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Model
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelSampling
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundEntropy
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open OrdinaryV89.ApDisintegration.Specs (UniformDomain uniform)
open scoped ENNReal

namespace ArithmeticShiftLaws.ModelSampling

noncomputable section

open private conditionalLaw_map map_completion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private observed_all transportLaw measurableFiniteProduct from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private backgroundMarked circlePolish from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TaylorPaths

private theorem conditionalLaw_iff_rectangles
    {B X Y : Type*} [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (B × X)) {f : X → Y}
    {k : B → ProbabilityMeasure Y} (hk : Measurable k) :
    @IsConditionalLaw (B × X) Y Prod.instMeasurableSpace _ P
      (completedField P (MeasurableSpace.comap Prod.fst inferInstance))
      (f ∘ Prod.snd) (k ∘ Prod.fst) ↔
      ∀ (a : Set B) (s : Set Y), MeasurableSet a → MeasurableSet s →
        P (a ×ˢ (f ⁻¹' s)) = ∫⁻ b in a, (k b : Measure Y) s ∂P.map Prod.fst := by
  let Fc : NullMeasurableSpace (B × X) P → B := Prod.fst
  have hFc : Measurable Fc := fun _ hs => (measurable_fst hs).nullMeasurableSet
  have hint (a : Set B) (s : Set Y) (ha : MeasurableSet a) (hs : MeasurableSet s) :
      (∫⁻ x in Fc ⁻¹' a, (k (Fc x) : Measure Y) s ∂P.completion) =
        ∫⁻ b in a, (k b : Measure Y) s ∂P.map Prod.fst := by
    calc
      _ = ∫⁻ b in a, (k b : Measure Y) s ∂P.completion.map Fc :=
        (setLIntegral_map ha
          ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hk)) hFc).symm
      _ = _ := by rw [show P.completion.map Fc = P.map Prod.fst from
        map_completion P measurable_fst]
  constructor
  · intro h a s ha hs
    have hcond := h.2 s hs (Prod.fst ⁻¹' a)
      (le_eventuallyMeasurableSpace _ ⟨a, ha, rfl⟩)
    calc
      _ = ∫⁻ x in Fc ⁻¹' a, (k (Fc x) : Measure Y) s ∂P.completion := hcond.symm
      _ = _ := hint a s ha hs
  · intro h
    refine ⟨(hk.comp (measurable_iff_comap_le.mpr le_rfl :
      Measurable[MeasurableSpace.comap Prod.fst inferInstance] (Prod.fst : B × X → B))).mono
      le_eventuallyMeasurableSpace le_rfl, ?_⟩
    intro s hs t ht
    obtain ⟨u, ⟨a, ha, rfl⟩, he⟩ := ht
    have he' : t =ᵐ[P.completion] Prod.fst ⁻¹' a := he
    calc
      _ = ∫⁻ x in Fc ⁻¹' a, (k (Fc x) : Measure Y) s ∂P.completion :=
        congrArg (fun N => ∫⁻ x, (k (Fc x) : Measure Y) s ∂N)
          (Measure.restrict_congr_set he')
      _ = _ := hint a s ha hs
      _ = P.completion (Fc ⁻¹' a ∩ (f ∘ Prod.snd) ⁻¹' s) := (h a s ha hs).symm
      _ = _ := (measure_congr (he'.inter (EventuallyEq.rfl (f := (f ∘ Prod.snd) ⁻¹' s)))).symm

private theorem measurableSiteLaws {I E : Type*} [MeasurableSpace E]
    {κ : BackgroundSite I → ProbabilityMeasure E} (hk : Measurable κ) :
    Measurable (modelSiteLaws κ) :=
  Measurable.of_eval fun h => hk.comp ((measurable_pi_apply h).comp measurableExpandBackground)

theorem realization : ModelSamplingSpec.realizationStatement := by
  intro I E _ _ _ μ κ hμ hk
  let ν := κ (0, 0, fun _ => 1)
  let : Nonempty E := nonempty_of_isProbabilityMeasure (ν : Measure E)
  let kernel := ComplexShiftLimits.ProbabilitySampler.Specs.evaluationKernel.comap κ hk
  obtain ⟨huniform, D, hD, hlaw, _, _⟩ := KernelSampling.kernelSampling.{0, _, _} kernel
  let noise : Measure (Path UniformDomain) := Measure.infinitePi fun _ : ℤ => uniform
  let P := (μ : Measure (BackgroundPoint I)).prod noise
  let F (x : BackgroundPoint I × Path UniformDomain) : BackgroundPoint I × Path E :=
    (x.1, fun h => D (expandBackground x.1 h, x.2 h))
  have hF : Measurable F := measurable_fst.prodMk <| Measurable.of_eval fun h =>
    hD.comp ((((measurable_pi_apply h).comp measurableExpandBackground).comp measurable_fst).prodMk
      ((measurable_pi_apply h).comp measurable_snd))
  let joint := ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure _) F
  have hj : (joint : Measure (BackgroundPoint I × Path E)) = P.map F := rfl
  have hm : joint.map Prod.fst = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, hj, Measure.map_map measurable_fst hF]
    change P.map Prod.fst = _
    rw [show P = (μ : Measure (BackgroundPoint I)).prod noise from rfl,
      Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨D, joint, hD, hlaw, rfl, hμ, hk, hm, ?_⟩
  intro J
  let f : Path E → J → E := J.restrict
  have hf : Measurable f := Measurable.of_eval fun i : J => measurable_pi_apply (i : ℤ)
  let k := finiteKernelProduct (modelSiteLaws κ) J
  have hkm : Measurable k := measurableFiniteProduct (measurableSiteLaws hk) J
  apply (conditionalLaw_iff_rectangles joint.toMeasure (f := f) hkm).mpr
  intro a s ha hs
  have hjm : Measure.map Prod.fst joint.toMeasure = μ.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure hm
  rw [hjm, hj, Measure.map_apply hF (ha.prod (hf hs)), Measure.prod_apply (hF (ha.prod (hf hs)))]
  rw [← lintegral_indicator ha]
  apply lintegral_congr
  intro b
  let read (r : J → UniformDomain) (i : J) := D (expandBackground b i, r i)
  have hread : Measurable read := Measurable.of_eval fun i : J =>
    hD.comp (measurable_const.prodMk (measurable_pi_apply i))
  have hproj : Measurable (J.restrict : Path UniformDomain → J → UniformDomain) :=
    Finset.measurable_restrict J
  have hmaps : noise.map (fun r (i : J) => D (expandBackground b i, r i)) =
      (k b : Measure _) := by
    change noise.map (read ∘ J.restrict) = _
    rw [← Measure.map_map hread hproj]
    rw [Measure.infinitePi_map_restrict]
    calc
      _ = Measure.pi (fun i : J => uniform.map (fun r => D (expandBackground b i, r))) :=
        Measure.pi_map_pi (fun i : J => (hD.comp (measurable_const.prodMk measurable_id) :
          Measurable (fun r => D (expandBackground b i, r))).aemeasurable)
      _ = _ := congrArg Measure.pi (funext fun i => hlaw (expandBackground b i))
  by_cases hb : b ∈ a
  · rw [indicator_of_mem hb]
    have he : Prod.mk b ⁻¹' (F ⁻¹' (a ×ˢ (f ⁻¹' s))) =
        (fun r (i : J) => D (expandBackground b i, r i)) ⁻¹' s := by
      ext r
      simp only [F, f, mem_preimage, mem_prod, hb, true_and]
      rfl
    have hslice : Measurable (fun (r : Path UniformDomain) (i : J) =>
        D (expandBackground b i, r i)) := hread.comp hproj
    rw [he, ← Measure.map_apply hslice hs, hmaps]
  · rw [indicator_of_notMem hb]
    have he : Prod.mk b ⁻¹' (F ⁻¹' (a ×ˢ (f ⁻¹' s))) = ∅ := by
      ext r
      simp [F, hb]
    rw [he, measure_empty]

theorem uniqueness : ModelSamplingSpec.uniquenessStatement := by
  intro I E _ _ _ μ κ joint₁ joint₂ h₁ h₂
  apply ProbabilityMeasure.toMeasure_injective
  let C := {s : Set (BackgroundPoint I) | MeasurableSet s}
  let D := measurableCylinders (fun _ : ℤ => E)
  refine ext_of_generate_finite (image2 (· ×ˢ ·) C D) ?_
    (isPiSystem_measurableSet.prod isPiSystem_measurableCylinders) ?_ (by simp)
  · exact (generateFrom_eq_prod generateFrom_measurableSet
      generateFrom_measurableCylinders isCountablySpanning_measurableSet
      (⟨fun _ => univ, fun _ => by
        exact (mem_measurableCylinders _).2 ⟨∅, univ, .univ, (cylinder_univ _).symm⟩,
        iUnion_const _⟩ : IsCountablySpanning D)).symm
  · rintro _ ⟨a, ha, v, hv, rfl⟩
    obtain ⟨J, s, hs, rfl⟩ := (mem_measurableCylinders v).1 hv
    have he (j : ModelJointLaw I E) (hj : IsModelJoint μ κ j) :
        j.toMeasure (a ×ˢ cylinder J s) =
          ∫⁻ b in a, (finiteKernelProduct (modelSiteLaws κ) J b : Measure _) s ∂μ.toMeasure := by
      have h := (conditionalLaw_iff_rectangles j.toMeasure (f := J.restrict)
        (measurableFiniteProduct (measurableSiteLaws hj.2.1) J)).mp (hj.2.2.2 J)
          a s ha hs
      rw [show Measure.map Prod.fst j.toMeasure = μ.toMeasure from
        congrArg ProbabilityMeasure.toMeasure hj.2.2.1] at h
      exact h
    exact (he joint₁ h₁).trans (he joint₂ h₂).symm

private theorem siteConditional {I E : Type*} [MeasurableSpace E]
    {joint : ModelJointLaw I E} {κ : BackgroundSite I → ProbabilityMeasure E}
    (h : HasSamplingProducts joint (modelSiteLaws κ)) (i : ℤ) :
    @IsConditionalLaw _ E Prod.instMeasurableSpace _ joint.toMeasure
      (completedField joint.toMeasure (MeasurableSpace.comap Prod.fst inferInstance))
      (fun x => x.2 i) (fun x => modelSiteLaws κ x.1 i) := by
  let J : Finset ℤ := {i}
  let j : J := ⟨i, Finset.mem_singleton_self i⟩
  have hc := conditionalLaw_map (h J) (measurable_pi_apply (X := fun _ : J => E) j)
  have he : (fun x : BackgroundPoint I × Path E =>
        (finiteKernelProduct (modelSiteLaws κ ∘ Prod.fst) J x).map (Function.eval j)) =
      (fun x => modelSiteLaws κ x.1 i) := by
    funext x
    apply ProbabilityMeasure.toMeasure_injective
    exact (measurePreserving_eval (fun l : J => (modelSiteLaws κ x.1 l : Measure E)) j).map_eq
  rwa [he] at hc

theorem conditionalProbabilities : ModelSamplingSpec.conditionalProbabilitiesStatement := by
  intro I E _ _ _ μ κ joint h
  refine ⟨siteConditional h.2.2.2, ?_⟩
  intro J s hs t ht
  have he : (fun (x : BackgroundPoint I × Path E) (i : J) => x.2 i) ⁻¹' univ.pi s =
      {x | ∀ i : J, x.2 i ∈ s i} := by
    ext x
    simp
  have hc := (h.2.2.2 J).2 (univ.pi s) (MeasurableSet.univ_pi hs) t ht
  simp only [finiteKernelProduct, ProbabilityMeasure.coe_mk, Measure.pi_pi] at hc
  exact hc.trans (congrArg (fun u => joint.toMeasure.completion (t ∩ u)) he)

open private uniform_probability from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDisintegration
open private map_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract

theorem stationarity : ModelSamplingSpec.stationarityStatement := by
  intro I E _ _ _ μ κ joint h
  let g : BackgroundPoint I → BackgroundPoint I := backgroundShift
  have hg : Measurable g :=
    ((continuous_fst.add continuous_const).prodMk
      (continuous_snd.fst.prodMk
        ((continuous_pi fun i => continuous_apply (i + 1)).comp continuous_snd.snd))).measurable
  have hμg : μ.map g = μ := by
    obtain ⟨N, t, ht⟩ := h.1
    let : PolishSpace Circle := circlePolish
    exact Extract.markedStationary _ _ _ _ (backgroundMarked N t μ ht.2)
  obtain ⟨D, j, hD, _, hj, hjModel⟩ := realization μ κ h.1 h.2.1
  have eqj := uniqueness μ κ joint j h hjModel
  subst joint
  let : IsProbabilityMeasure uniform := uniform_probability
  let noise := iid (⟨uniform, inferInstance⟩ : ProbabilityMeasure UniformDomain)
  let P : ProbabilityMeasure (BackgroundPoint I × Path UniformDomain) :=
    ⟨μ.toMeasure.prod noise.toMeasure, inferInstance⟩
  let F (x : BackgroundPoint I × Path UniformDomain) : BackgroundPoint I × Path E :=
    (x.1, fun h => D (expandBackground x.1 h, x.2 h))
  have hF : Measurable F := measurable_fst.prodMk <| Measurable.of_eval fun i =>
    hD.comp ((((measurable_pi_apply i).comp measurableExpandBackground).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hj' : j = P.map F := ProbabilityMeasure.toMeasure_injective hj
  let T := Prod.map g (shift (E := E))
  let T₀ := Prod.map g (shift (E := UniformDomain))
  have hT : Measurable T := hg.prodMap ShiftLimits.measurable_shift
  have hT₀ : Measurable T₀ := hg.prodMap ShiftLimits.measurable_shift
  have hP : P.map T₀ = P := by
    apply ProbabilityMeasure.toMeasure_injective
    exact (MeasurePreserving.prod
      (⟨hg, congrArg ProbabilityMeasure.toMeasure hμg⟩ :
        MeasurePreserving g μ.toMeasure μ.toMeasure)
      ((ShiftLimits.stationary_iff_measurePreserving noise).mp (ShiftLimits.stationary_iid _))).map_eq
  have hcomm : T ∘ F = F ∘ T₀ := by
    funext x
    refine Prod.ext rfl (funext fun i => ?_)
    change D (expandBackground x.1 (i + 1), x.2 (i + 1)) =
      D (expandBackground (backgroundShift x.1) i, x.2 (i + 1))
    exact congrArg (fun a => D (a, x.2 (i + 1)))
      (congrFun (expandBackgroundShift x.1) i).symm
  have hstat : j.map T = j := by
    rw [hj', map_map P hF hT, hcomm, ← map_map P hT₀ hF, hP]
  refine ⟨hstat, ?_, ?_⟩
  · let G (x : BackgroundPoint I × Path E) : Path (BackgroundSite I × E) :=
      fun i => (expandBackground x.1 i, x.2 i)
    have hG : Measurable G := Measurable.of_eval fun i =>
      (((measurable_pi_apply i).comp measurableExpandBackground).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    have hGT : shift ∘ G = G ∘ T := by
      funext x i
      change (expandBackground x.1 (i + 1), x.2 (i + 1)) =
        (expandBackground (backgroundShift x.1) i, x.2 (i + 1))
      exact Prod.ext (congrFun (expandBackgroundShift x.1) i).symm rfl
    change (j.map G).map shift = j.map G
    rw [map_map j hG ShiftLimits.measurable_shift, hGT, ← map_map j hT hG, hstat]
  · change (j.map Prod.snd).map shift = j.map Prod.snd
    rw [map_map j measurable_snd ShiftLimits.measurable_shift,
      show shift ∘ Prod.snd = Prod.snd ∘ T from rfl, ← map_map j hT measurable_snd, hstat]

theorem recovery : ModelSamplingSpec.recoveryStatement := by
  intro I E _ _ _ μ κ joint h
  let F (x : BackgroundPoint I × Path E) : Path (BackgroundSite I × E) :=
    fun i => (expandBackground x.1 i, x.2 i)
  let B (x : Path (BackgroundSite I × E)) : Path (BackgroundSite I) := fun i => (x i).1
  let Q := expandedModelJointLaw joint
  let P := joint.toMeasure
  have hF : Measurable F := Measurable.of_eval fun i =>
    (((measurable_pi_apply i).comp measurableExpandBackground).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hB : Measurable B := Measurable.of_eval fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  have hFP : MeasurePreserving F P Q.toMeasure := ⟨hF, rfl⟩
  have hField : observedField P (B ∘ F) univ =
      completedField P (MeasurableSpace.comap Prod.fst inferInstance) := by
    rw [observed_all]
    exact backgroundFieldExpand P Prod.fst
  let K (x : Path (BackgroundSite I × E)) : Path (ProbabilityMeasure E) := fun i => κ (x i).1
  have hK : Measurable[observedField Q.toMeasure B univ] K := by
    rw [observed_all]
    have hκpath : Measurable (fun z : Path (BackgroundSite I) => fun i => κ (z i)) :=
      Measurable.of_eval fun i => h.2.1.comp (measurable_pi_apply i)
    exact (hκpath.comp (measurable_iff_comap_le.mpr le_rfl :
      Measurable[MeasurableSpace.comap B inferInstance] B)).mono
      le_eventuallyMeasurableSpace le_rfl
  refine ⟨(stationarity μ κ joint h).2.1, ?_, hK, ae_of_all _ (fun _ => rfl), ?_⟩
  · rw [(expandedJointMarginals joint).1, h.2.2.1]
    exact BackgroundEntropy.entropyZero μ h.1
  · intro J
    let Y (x : Path (BackgroundSite I × E)) (i : J) := (x i).2
    have hY : Measurable Y := Measurable.of_eval fun i : J =>
      measurable_snd.comp (measurable_pi_apply (i : ℤ))
    apply (transportLaw hFP hB hY
      (@measurableFiniteProduct _ E (observedField Q.toMeasure B univ) _ K hK J)).mp
    rw [hField]
    exact h.2.2.2 J

end

end ArithmeticShiftLaws.ModelSampling
