import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ShiftLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Disjoint
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WeakCompact
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.BackgroundJoining

open BackgroundJoiningSpec (Marks)
open ShiftLimits.ProcessSpec (Path ProcessLaw Stationary shift iid pairPaths
  firstProcessMarginal secondProcessMarginal shiftedRow uniformPrefix)
open ShiftSpec (Positive MarkedLaw IsMarkedShiftLimitAlong markedEmpiricalLaw)
open ResidueSpec (ProfiniteInt translate diagonal)
open ZeroBackgroundSpec (profiniteResiduePath)
open EntropySpec (processEntropy)
open private tendsto_of_prefix_test_bound from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

noncomputable section

abbrev markedShift := @BackgroundJoiningSpec.markedShift
abbrev expand := @BackgroundJoiningSpec.expand
abbrev collect := @BackgroundJoiningSpec.collect
abbrev expandedLaw := @BackgroundJoiningSpec.expandedLaw
abbrev expandedEmpiricalLaw := @BackgroundJoiningSpec.expandedEmpiricalLaw

private theorem map_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private theorem continuous_translate (h : ℤ) : Continuous (translate h) :=
  continuous_id.add continuous_const

private theorem continuous_markedShift {A : Type*} [TopologicalSpace A] :
    Continuous (markedShift (A := A)) :=
  ((continuous_translate 1).comp continuous_fst).prodMk
    (continuous_snd.fst.prodMk (ShiftLimits.continuous_shift.comp continuous_snd.snd))

private theorem continuous_expand {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] :
    Continuous (expand (E := E) (F := F)) := by
  apply continuous_pi fun h => ?_
  exact (((continuous_apply h).comp continuous_snd.snd).fst).prodMk
    ((((continuous_apply h).comp continuous_snd.snd).snd).prodMk
    (((continuous_translate h).comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd.fst)))

private theorem continuous_collect {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] :
    Continuous (collect (E := E) (F := F)) :=
  (continuous_apply (0 : ℤ)).snd.snd.fst.prodMk
    ((continuous_subtype_val.comp (continuous_apply (0 : ℤ)).snd.snd.snd).prodMk
      (continuous_pi fun h => (continuous_apply h).fst.prodMk (continuous_apply h).snd.fst))

private theorem expand_markedShift {E F : Type*} (x : ProfiniteInt × ℝ × Path (E × F)) :
    expand (markedShift x) = shift (expand x) := by
  funext h
  have hz : translate h (translate 1 x.1) = translate (h + 1) x.1 := by
    simp [ResidueSpec.translate, ResidueSpec.diagonal, add_assoc, add_comm (1 : ProfiniteInt)]
  simp only [expand, BackgroundJoiningSpec.expand, markedShift, BackgroundJoiningSpec.markedShift,
    ShiftLimits.ProcessSpec.shift, ZeroBackgroundSpec.profiniteResiduePath, hz]

private def sample {A : Type*} (a : Path A) (N : Positive) (n : ℤ) :
    ProfiniteInt × ℝ × Path A :=
  (diagonal n, (n : ℝ) / ((N : ℕ) : ℝ), fun h => a (n + h))

private theorem markedEmpiricalLaw_eq {A : Type*} [MeasurableSpace A]
    (a : Path A) (N : Positive) :
    markedEmpiricalLaw a N = (uniformPrefix N).map (fun n : ℕ => sample a N n) := by
  change (uniformPrefix N).map (fun n : ℕ => ((n : ProfiniteInt),
      (n : ℝ) / ((N : ℕ) : ℝ), shiftedRow a n)) = _
  congr 1

private def advance {A : Type*} (x : ℝ × (ProfiniteInt × ℝ × Path A)) :
    ProfiniteInt × ℝ × Path A :=
  (translate 1 x.2.1, x.2.2.1 + x.1, shift x.2.2.2)

private theorem continuous_advance {A : Type*} [TopologicalSpace A] :
    Continuous (advance (A := A)) :=
  ((continuous_translate 1).comp continuous_snd.fst).prodMk
    ((continuous_snd.snd.fst.add continuous_fst).prodMk
      (ShiftLimits.continuous_shift.comp continuous_snd.snd.snd))

private theorem advance_sample {A : Type*} (a : Path A) (N : Positive) (n : ℕ) :
    advance (1 / ((N : ℕ) : ℝ), sample a N n) = sample a N ((n : ℤ) + 1) := by
  have hz : translate 1 (diagonal n) = diagonal ((n : ℤ) + 1) := by
    simp [ResidueSpec.translate, ResidueSpec.diagonal]
  have hu : ((n : ℝ) / ((N : ℕ) : ℝ)) + 1 / ((N : ℕ) : ℝ) =
      (((n : ℤ) + 1 : ℤ) : ℝ) / ((N : ℕ) : ℝ) := by
    rw [← add_div]
    push_cast
    rfl
  change (translate 1 (diagonal n), (n : ℝ) / ((N : ℕ) : ℝ) + 1 / ((N : ℕ) : ℝ),
    fun h => a ((n : ℤ) + (h + 1))) =
    (diagonal ((n : ℤ) + 1), (((n : ℤ) + 1 : ℤ) : ℝ) / ((N : ℕ) : ℝ),
      fun h => a (((n : ℤ) + 1) + h))
  rw [hz, hu]
  simp only [← add_assoc, add_right_comm (n : ℤ)]

private theorem advancedLaw_eq {A : Type*} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] (a : Path A) (N : Positive) :
    ((diracProba (1 / ((N : ℕ) : ℝ))).prod (markedEmpiricalLaw a N)).map advance =
      (uniformPrefix N).map (fun n : ℕ => sample a N ((n : ℤ) + 1)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  change Measure.map advance ((Measure.dirac _).prod _) = _
  rw [Measure.dirac_prod, markedEmpiricalLaw_eq, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_prodMk_left (measurable_of_countable _),
    Measure.map_map continuous_advance.measurable (measurable_of_countable _),
    ProbabilityMeasure.toMeasure_map]
  exact congrArg (fun f => Measure.map f (uniformPrefix N : Measure ℕ))
    (funext (advance_sample a N))

theorem markedStationary : BackgroundJoiningSpec.markedStationaryStatement := by
  intro A _ _ _ _ a N μ h
  let law j := markedEmpiricalLaw (a j) (N j)
  -- Add the deterministic position increment by adjoining its Dirac law.
  have hstep : Tendsto (fun j => 1 / ((N j : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp h.1
  have hprod := (ProbabilityMeasure.continuous_prod.tendsto (diracProba (0 : ℝ), μ)).comp
    (((continuous_diracProba.tendsto (0 : ℝ)).comp hstep).prodMk_nhds h.2)
  have hshift := (ProbabilityMeasure.continuous_map (continuous_advance (A := A))).tendsto
    ((diracProba (0 : ℝ)).prod μ) |>.comp hprod
  have hzero : ((diracProba (0 : ℝ)).prod μ).map advance = μ.map markedShift := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change Measure.map advance ((Measure.dirac 0).prod _) = _
    rw [Measure.dirac_prod, Measure.map_map continuous_advance.measurable measurable_prodMk_left,
      ProbabilityMeasure.toMeasure_map]
    congr 1
    funext x
    simp [advance, markedShift, BackgroundJoiningSpec.markedShift]
  rw [hzero] at hshift
  apply tendsto_nhds_unique hshift
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.2) g
  apply (tendsto_of_prefix_test_bound h.1 hg (C := 2 * ‖g‖))
  intro j
  change ‖(∫ x, g x ∂(((diracProba (1 / ((N j : ℕ) : ℝ))).prod (law j)).map advance :
      Measure (ProfiniteInt × ℝ × Path A))) - (∫ x, g x ∂(law j : Measure _))‖ ≤ _
  rw [advancedLaw_eq, show law j = _ from markedEmpiricalLaw_eq (a j) (N j),
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_countable _).aemeasurable
      g.continuous.aestronglyMeasurable,
    integral_map (measurable_of_countable _).aemeasurable
      g.continuous.aestronglyMeasurable]
  simpa using ShiftLimits.uniformPrefix_translation_bound (N j) 1
    (fun n => g (sample (a j) (N j) n)) ‖g‖ (fun _ => g.norm_coe_le_norm _)

private theorem collect_expandedEmpiricalLaw {E F : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
    (a : Path (E × F)) (N : Positive) :
    (expandedEmpiricalLaw a N).map collect = markedEmpiricalLaw a N := by
  change ((markedEmpiricalLaw a N).map expand).map collect = markedEmpiricalLaw a N
  rw [markedEmpiricalLaw_eq a N,
    map_comp _ (measurable_of_countable _) continuous_expand.measurable,
    map_comp _ (measurable_of_countable _) continuous_collect.measurable]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  apply ProbabilityTheory.ae_cond_of_forall_mem (measurableSet_Icc (a := (1 : ℕ)) (b := (N : ℕ)))
  intro n hn
  have hn' : (n : ℝ) / ((N : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by exact_mod_cast N.pos)).2 (by exact_mod_cast hn.2)⟩
  simp [Function.comp_def, expand, BackgroundJoiningSpec.expand, collect,
    BackgroundJoiningSpec.collect, ZeroBackgroundSpec.profiniteResiduePath, sample,
    ResidueSpec.translate, ResidueSpec.diagonal,
    Set.projIcc_of_mem _ hn']

theorem expandedStationary : BackgroundJoiningSpec.expandedStationaryStatement := by
  intro E F _ _ _ _ _ _ _ _ a N μ h
  refine ⟨?_, ?_⟩
  · have hs := markedStationary a N μ h
    change (μ.map expand).map shift = μ.map expand
    rw [map_comp _ continuous_expand.measurable ShiftLimits.continuous_shift.measurable,
      ← hs]
    -- Replace the composition by expansion after the marked shift.
    conv_rhs => rw [map_comp _ continuous_markedShift.measurable continuous_expand.measurable]
    congr 1
    exact funext fun x => (expand_markedShift x).symm
  · have he := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 continuous_expand
    have hc := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ he continuous_collect
    change Tendsto _ atTop (𝓝 ((expandedLaw μ).map collect)) at hc
    have htest : Tendsto (fun j => markedEmpiricalLaw (a j) (N j)) atTop
        (𝓝 ((expandedLaw μ).map collect)) := by
      simpa only [show ∀ j, ((markedEmpiricalLaw (a j) (N j)).map expand).map collect =
        markedEmpiricalLaw (a j) (N j) from fun j => collect_expandedEmpiricalLaw (a j) (N j)]
        using hc
    exact tendsto_nhds_unique htest h.2

private theorem stationary_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProcessLaw A) (hμ : Stationary μ) (f : Path A → Path B) (hf : Measurable f)
    (he : ∀ x, f (shift x) = shift (f x)) : Stationary (μ.map f) := by
  change (μ.map f).map shift = μ.map f
  calc
    (μ.map f).map shift = μ.map (shift ∘ f) := map_comp _ hf ShiftLimits.measurable_shift
    _ = μ.map (f ∘ shift) := congrArg (fun g => μ.map g) (funext fun x => (he x).symm)
    _ = (μ.map shift).map f := (map_comp _ ShiftLimits.measurable_shift hf).symm
    _ = μ.map f := congrArg (fun z : ProcessLaw A => z.map f) hμ

private theorem residueMarginal_eq_haar {A : Type*} [MeasurableSpace A]
    (μ : MarkedLaw A) (hμ : μ.map markedShift = μ) :
    μ.map Prod.fst = (⟨ResidueSpec.residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt) := by
  let residueLaw := μ.map Prod.fst
  have ht : Measurable (markedShift (A := A)) :=
    ((continuous_translate 1).measurable.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (ShiftLimits.measurable_shift.comp (measurable_snd.comp measurable_snd)))
  have he : residueLaw.map (translate 1) = residueLaw := by
    calc
      (μ.map Prod.fst).map (translate 1) = μ.map (translate 1 ∘ Prod.fst) :=
        map_comp _ measurable_fst (continuous_translate 1).measurable
      _ = (μ.map markedShift).map Prod.fst := (map_comp _ ht measurable_fst).symm
      _ = μ.map Prod.fst := congrArg (fun z : MarkedLaw A => z.map Prod.fst) hμ
  refine ProbabilityMeasure.toMeasure_injective (ResidueHaar.translationOneUnique (residueLaw : Measure ProfiniteInt)
    inferInstance ⟨(continuous_translate 1).measurable, ?_⟩)
  exact congrArg (fun m : ProbabilityMeasure ProfiniteInt => (m : Measure ProfiniteInt)) he

private def fstPath {A B : Type*} (x : Path (A × B)) : Path A := fun i => (x i).1
private def sndPath {A B : Type*} (x : Path (A × B)) : Path B := fun i => (x i).2

private theorem measurable_fstPath {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] :
    Measurable (fstPath (A := A) (B := B)) :=
  measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)

private theorem measurable_sndPath {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] :
    Measurable (sndPath (A := A) (B := B)) :=
  measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)

/-- The iid marginal of the expanded sampling law uses the same uniform prefix
as the ordinary empirical law of the first row. -/
theorem firstExpandedEmpiricalLaw {E F : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
    (a : Path (E × F)) (N : Positive) :
    firstProcessMarginal (expandedEmpiricalLaw a N) =
      ShiftLimits.ProcessSpec.empiricalLaw (fun i => (a i).1) N := by
  change ((markedEmpiricalLaw a N).map expand).map fstPath = _
  rw [map_comp _ continuous_expand.measurable measurable_fstPath, markedEmpiricalLaw_eq,
    map_comp _ (measurable_of_countable _) (measurable_fstPath.comp continuous_expand.measurable)]
  rfl

/-- Test a marked limit on any fixed word window, with the position tested on
the unit interval and the full starting residue retained. -/
theorem markedWindowTests {E F : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
    (a : ℕ → Path (E × F)) (N : ℕ → Positive) (μ : MarkedLaw (E × F))
    (h : IsMarkedShiftLimitAlong a N μ) (H : Finset ℤ)
    (g : BoundedContinuousFunction (ProfiniteInt × unitInterval × (H → E × F)) ℝ) :
    let test (x : Path (E × (F × Marks))) :=
      ((x 0).2.2.1, (x 0).2.2.2, fun i : H => ((x i).1, (x i).2.1))
    Tendsto (fun j => ∫ x, g (test x) ∂(expandedEmpiricalLaw (a j) (N j) : Measure _))
      atTop (𝓝 (∫ x, g (test x) ∂(expandedLaw μ : Measure _))) := by
  intro test
  have ht : Continuous test :=
    (continuous_apply (0 : ℤ)).snd.snd.fst.prodMk
      ((continuous_apply (0 : ℤ)).snd.snd.snd.prodMk
        (continuous_pi fun i : H => (continuous_apply (i : ℤ)).fst.prodMk
          (continuous_apply (i : ℤ)).snd.fst))
  have he := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 continuous_expand
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp he)
    (g.compContinuous ⟨test, ht⟩)

theorem backgroundEntropyZero : BackgroundJoiningSpec.backgroundEntropyZeroStatement := by
  intro E F _ _ _ _ _ _ _ _ a N μ h ρ hρ
  have hm := (expandedStationary a N μ h).1
  have hs : Stationary ρ := stationary_map _ hm sndPath measurable_sndPath (fun _ => rfl)
  let η := secondProcessMarginal ρ
  have hη : Stationary η := stationary_map _ hs sndPath measurable_sndPath (fun _ => rfl)
  have hηmap : η = μ.map (sndPath ∘ sndPath ∘ expand) := by
    change (((μ.map expand).map sndPath).map sndPath) = _
    rw [map_comp _ continuous_expand.measurable measurable_sndPath,
      map_comp _ (measurable_sndPath.comp continuous_expand.measurable) measurable_sndPath]
  have hηmeas : Measurable (sndPath ∘ sndPath ∘ (expand (E := E) (F := F))) :=
    measurable_sndPath.comp (measurable_sndPath.comp continuous_expand.measurable)
  apply ComplexShiftLimits.processEntropyPairZero ρ hs hρ
  apply ComplexShiftLimits.processEntropyPairZero η hη
  · have hp : Measurable profiniteResiduePath :=
      measurable_pi_iff.mpr fun i => (continuous_translate i).measurable
    have hr : firstProcessMarginal η = ZeroBackgroundSpec.profiniteResidueLaw := by
      change η.map fstPath = _
      rw [hηmap, map_comp _ hηmeas measurable_fstPath]
      change μ.map (profiniteResiduePath ∘ Prod.fst) = _
      rw [← map_comp _ measurable_fst hp, residueMarginal_eq_haar μ (markedStationary a N μ h)]
      rfl
    rw [hr]
    exact profiniteResidueEntropyZero
  · let pos (x : ProfiniteInt × ℝ × Path (E × F)) : unitInterval :=
      Set.projIcc 0 1 (by norm_num) x.2.1
    have hp : Measurable pos := (continuous_projIcc.comp continuous_snd.fst).measurable
    have hc : Measurable (fun z : unitInterval => fun _ : ℤ => z) :=
      measurable_pi_iff.mpr fun _ => measurable_id
    have hpos : secondProcessMarginal η = (μ.map pos).map (fun z => fun _ : ℤ => z) := by
      change η.map sndPath = _
      rw [hηmap, map_comp _ hηmeas measurable_sndPath, map_comp _ hp hc]
      rfl
    rw [hpos]
    exact constantPathEntropyZero (μ.map pos)

private theorem continuous_pairPaths {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] :
    Continuous (fun p : Path E × Path F => pairPaths p.1 p.2) :=
  continuous_pi fun i => ((continuous_apply i).comp continuous_fst).prodMk
    ((continuous_apply i).comp continuous_snd)

theorem iidLimit : BackgroundJoiningSpec.iidLimitStatement := by
  intro E F _ _ _ _ _ _ _ _ a N μ ν ρ h hfst hsnd hρ
  obtain ⟨hstat, hcollect⟩ := expandedStationary a N μ h
  have he := iidZeroEntropyJoining (expandedLaw μ) ν ρ ⟨hstat, hfst, hsnd⟩ hρ
  let split (x : Path (E × (F × Marks))) : Path E × Path (F × Marks) :=
    (fun i => (x i).1, fun i => (x i).2)
  have hs : Measurable split :=
    (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i))
  change Measure.map split (expandedLaw μ : Measure _) = _ at he
  have he' := congrArg (Measure.map (fun p : Path E × Path (F × Marks) =>
    collect (pairPaths p.1 p.2))) he
  have hp : Measurable (fun p : Path E × Path (F × Marks) => collect (pairPaths p.1 p.2)) :=
    (continuous_collect.comp continuous_pairPaths).measurable
  rw [Measure.map_map hp hs] at he'
  change Measure.map (collect (E := E) (F := F))
    (expandedLaw μ : Measure (Path (E × (F × Marks)))) = _ at he'
  rw [← ProbabilityMeasure.toMeasure_map, hcollect] at he'
  exact he'

theorem iidConvergence : BackgroundJoiningSpec.iidConvergenceStatement := by
  intro E F _ _ _ _ _ _ _ _ _ _ a N ν ρ hN hfst hsnd hρ product
  let : BorelSpace Marks := Prod.borelSpace
  let : BorelSpace (F × Marks) := Prod.borelSpace
  let : BorelSpace (E × (F × Marks)) := Prod.borelSpace
  let : BorelSpace (Path (F × Marks)) := Pi.borelSpace
  let : BorelSpace (Path (E × (F × Marks))) := Pi.borelSpace
  let : TopologicalSpace.MetrizableSpace (Path (F × Marks)) := inferInstance
  let : TopologicalSpace.MetrizableSpace (Path (E × (F × Marks))) := inferInstance
  let : OpensMeasurableSpace (Path (E × (F × Marks))) := BorelSpace.opensMeasurable
  let : OpensMeasurableSpace (Path (F × Marks)) := BorelSpace.opensMeasurable
  refine ⟨hN, ?_⟩
  let joint j := expandedEmpiricalLaw (a j) (N j)
  -- Every subsequence has a marked cluster point with the same product law.
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨σ, ms, hms, hσ⟩ := probabilityMeasureSubsequence (joint ∘ ns)
  let μ := σ.map collect
  have hsub : Tendsto (fun j => ns (ms j)) atTop atTop := hns.comp hms.tendsto_atTop
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hσ continuous_collect
  have hmarked : IsMarkedShiftLimitAlong (fun j => a (ns (ms j))) (fun j => N (ns (ms j))) μ :=
    ⟨hN.comp hsub, by simpa only [Function.comp_apply, joint, collect_expandedEmpiricalLaw] using hm⟩
  have hex : Tendsto (fun j => joint (ns (ms j))) atTop (𝓝 (expandedLaw μ)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmarked.2 continuous_expand
  have hrecover : expandedLaw μ = σ := tendsto_nhds_unique hex hσ
  have hfirst : firstProcessMarginal (expandedLaw μ) = iid ν := by
    rw [hrecover]
    exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hσ
      (continuous_pi fun i => (continuous_apply i).fst)) (hfst.comp hsub)
  have hsecond : secondProcessMarginal (expandedLaw μ) = ρ := by
    rw [hrecover]
    have hproj : Tendsto (fun j => secondProcessMarginal (joint (ns (ms j)))) atTop
        (𝓝 (secondProcessMarginal σ)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hσ
        (continuous_pi fun i => (continuous_apply i).snd)
    exact tendsto_nhds_unique hproj (hsnd.comp hsub)
  have hμ : μ = product.map (fun p => collect (pairPaths p.1 p.2)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact iidLimit _ _ μ ν ρ hmarked hfirst hsecond hρ
  exact ⟨ms, hμ ▸ hmarked.2⟩

end
end ComplexShiftLimits.BackgroundJoining
