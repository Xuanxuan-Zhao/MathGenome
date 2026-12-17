import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueErgodic
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BlockProjection
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Model
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory MeasurableSpace ProbabilityTheory Set ShiftLimits.ProcessSpec
open ComplexShiftLimits.EntropySpec
open ArithmeticShiftLaws.ResidueLimits
open scoped Topology ENNReal ProbabilityTheory

namespace ArithmeticShiftLaws

noncomputable section

universe u v

private abbrev Z := OrdinaryV89.ProfiniteInt
private abbrev haar := ResidueSpecs.haarValue
private abbrev tr := ResidueSpecs.translateValue

private def addEmpty (x : Z × ℝ) : BackgroundSpec.Point PEmpty.{v + 1} :=
  (x.1, x.2, fun _ i => PEmpty.elim i)

private theorem continuous_addEmpty : Continuous (@addEmpty.{v}) :=
  continuous_fst.prodMk (continuous_snd.prodMk continuous_const)

theorem emptyFrequencyBackground :
    ResidueErgodicSpec.emptyFrequencyBackgroundStatement.{v} := by
  let N : ℕ → ℕ+ := fun n => ⟨n + 1, Nat.succ_pos n⟩
  have hN : Tendsto (fun j => (N j : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  refine ⟨N, (fun _ i => PEmpty.elim i), (fun i => PEmpty.elim i), hN, ?_⟩
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (residuePosition N hN) continuous_addEmpty
  convert h using 1 <;> try rfl
  funext j
  apply ProbabilityMeasure.toMeasure_injective
  simp only [BackgroundSpec.backgroundEmpiricalLaw, ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw,
    ProbabilityMeasure.toMeasure_map, CoreSpec.uniformPrefix]
  rw [Measure.map_map continuous_addEmpty.measurable (measurable_of_countable _)]
  congr 1
  funext n
  exact Prod.ext rfl (Prod.ext rfl (funext fun _ => funext fun i => i.elim))

open private map_completion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private theorem lintegral_completion_set
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) {f : Ω → ℝ≥0∞}
    (hf : Measurable f) {s : Set Ω} (hs : MeasurableSet s) :
    (∫⁻ x in s, f x ∂P.completion) = ∫⁻ x in s, f x ∂P := by
  have hid : @Measurable (NullMeasurableSpace Ω P) Ω _ mΩ id :=
    le_eventuallyMeasurableSpace
  have hm : @Measure.map (NullMeasurableSpace Ω P) Ω _ mΩ id P.completion = P :=
    (@map_completion Ω Ω mΩ mΩ P id measurable_id).trans Measure.map_id
  have he := (setLIntegral_map (μ := P.completion) hs hf hid).symm
  rw [hm] at he
  exact he

/-- Testing a conditional law against events in the conditioning variable suffices
also for the null-saturated field. -/
private theorem conditionalLaw_iff
    {Ω B D : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace D]
    (P : Measure Ω) {b : Ω → B} {y : Ω → D} {K : B → ProbabilityMeasure D}
    (hb : Measurable b) (_hy : Measurable y) (hK : Measurable K) :
    IsConditionalLaw P (completedField P (MeasurableSpace.comap b inferInstance)) y (K ∘ b) ↔
      ∀ (s : Set B), MeasurableSet s → ∀ (t : Set D), MeasurableSet t →
        (∫⁻ z in s, (K z : Measure D) t ∂P.map b) =
          P (b ⁻¹' s ∩ y ⁻¹' t) := by
  have htest (s : Set B) (hs : MeasurableSet s) (t : Set D) (ht : MeasurableSet t) :
      (∫⁻ z in s, (K z : Measure D) t ∂P.map b) =
        ∫⁻ x in b ⁻¹' s, (K (b x) : Measure D) t ∂P.completion := by
    have hf : Measurable (fun z => (K z : Measure D) t) :=
      (Measure.measurable_coe ht).comp (measurable_subtype_coe.comp hK)
    exact (setLIntegral_map hs hf hb).trans
      (lintegral_completion_set P (hf.comp hb) (hb hs)).symm
  constructor
  · intro h s hs t ht
    exact (htest s hs t ht).trans (h.2 t ht (b ⁻¹' s) (le_eventuallyMeasurableSpace _ <|
      measurableSet_comap.mpr ⟨s, hs, rfl⟩))
  · intro h
    refine ⟨(hK.comp (comap_measurable b)).mono le_eventuallyMeasurableSpace le_rfl, ?_⟩
    intro t ht U hU
    obtain ⟨V, hV, he⟩ := hU
    obtain ⟨s, hs, rfl⟩ := measurableSet_comap.mp hV
    calc
      _ = ∫⁻ x in b ⁻¹' s, (K (b x) : Measure D) t ∂P.completion :=
        setLIntegral_congr (show U =ᵐ[P.completion] b ⁻¹' s from he)
      _ = P (b ⁻¹' s ∩ y ⁻¹' t) := (htest s hs t ht).symm.trans (h s hs t ht)
      _ = _ := measure_congr (he.inter (ae_eq_refl (y ⁻¹' t))).symm

variable {B E : Type*} [MeasurableSpace B] [MeasurableSpace E]

private theorem measurable_finiteProduct {K : B → Path (ProbabilityMeasure E)}
    (hK : ∀ i, Measurable (fun b => K b i)) (J : Finset ℤ) :
    Measurable (finiteKernelProduct K J) := by
  apply Measurable.subtype_mk
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  change Measurable fun b => Measure.pi (fun i : J => (K b i : Measure E)) (Set.pi univ s)
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ =>
    (Measure.measurable_coe (hs i (mem_univ i))).comp (measurable_subtype_coe.comp (hK i))

private def pathKernel (K : B → Path (ProbabilityMeasure E))
    (hK : ∀ i, Measurable (fun b => K b i)) : Kernel B (Path E) :=
  ⟨fun b => Measure.infinitePi (fun i => (K b i : Measure E)), by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
    intro s hs
    obtain ⟨J, t, ht, rfl⟩ := (mem_measurableCylinders _).mp hs
    simp only [Measure.infinitePi_cylinder (fun i : ℤ => (K _ i : Measure E)) ht]
    exact (Measure.measurable_coe ht).comp
      (measurable_subtype_coe.comp (measurable_finiteProduct hK J))⟩

private instance (K : B → Path (ProbabilityMeasure E))
    (hK : ∀ i, Measurable (fun b => K b i)) : IsMarkovKernel (pathKernel K hK) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩

private def sampledJoint (μ : ProbabilityMeasure B) (K : B → Path (ProbabilityMeasure E))
    (hK : ∀ i, Measurable (fun b => K b i)) : ProbabilityMeasure (B × Path E) :=
  ⟨(μ : Measure B) ⊗ₘ pathKernel K hK, inferInstance⟩

private theorem sampledJoint_fst (μ : ProbabilityMeasure B) (K : B → Path (ProbabilityMeasure E))
    (hK : ∀ i, Measurable (fun b => K b i)) : (sampledJoint μ K hK).map Prod.fst = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.fst_compProd _ _

private theorem measurable_sndBlock (J : Finset ℤ) :
    Measurable (fun (x : B × Path E) (i : J) => x.2 i) :=
  Measurable.of_eval fun i => (measurable_pi_apply (i : ℤ)).comp measurable_snd

private theorem measurable_cylinder {J : Finset ℤ} {t : Set (J → E)}
    (ht : MeasurableSet t) : MeasurableSet (cylinder (α := fun _ : ℤ => E) J t) := by
  have hm : Measurable (fun (x : Path E) (i : J) => x i) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℤ)
  exact hm ht

private theorem sampledJoint_products (μ : ProbabilityMeasure B) (K : B → Path (ProbabilityMeasure E))
    (hK : ∀ i, Measurable (fun b => K b i)) :
    ModelSpec.hasSamplingProducts (sampledJoint μ K hK) K := by
  intro J
  change IsConditionalLaw (sampledJoint μ K hK : Measure _) _
    (fun (x : B × Path E) (i : J) => x.2 i) (finiteKernelProduct K J ∘ Prod.fst)
  refine (conditionalLaw_iff _ measurable_fst
    (measurable_sndBlock J) (measurable_finiteProduct hK J)).2 ?_
  intro s hs t ht
  have hm : Measure.map Prod.fst (sampledJoint μ K hK : Measure (B × Path E)) = μ :=
    Measure.fst_compProd _ _
  rw [hm]
  change _ = ((μ : Measure B) ⊗ₘ pathKernel K hK) (s ×ˢ cylinder J t)
  rw [Measure.compProd_apply_prod hs (measurable_cylinder ht)]
  simp only [pathKernel, Kernel.coe_mk,
    Measure.infinitePi_cylinder (fun i : ℤ => (K _ i : Measure E)) ht, finiteKernelProduct]
  rfl

private theorem joint_ext_cylinders {P Q : Measure (B × Path E)} [IsFiniteMeasure P]
    (h : ∀ (s : Set B), MeasurableSet s → ∀ (J : Finset ℤ)
      (t : Set (J → E)), MeasurableSet t → P (s ×ˢ cylinder J t) = Q (s ×ˢ cylinder J t)) :
    P = Q := by
  apply Measure.ext_prod
  intro s t hs ht
  let R (M : Measure (B × Path E)) := (M.restrict (Prod.fst ⁻¹' s)).map Prod.snd
  have happ (M : Measure (B × Path E)) (w : Set (Path E)) (hw : MeasurableSet w) :
      R M w = M (s ×ˢ w) := by
    rw [Measure.map_apply measurable_snd hw, Measure.restrict_apply (measurable_snd hw)]
    exact congrArg M (inter_comm _ _)
  have hR : R P = R Q := by
    apply ext_of_generate_finite _ generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · intro w hw
      obtain ⟨J, U, hU, rfl⟩ := (mem_measurableCylinders _).mp hw
      have hc : MeasurableSet (cylinder (α := fun _ : ℤ => E) J U) := measurable_cylinder hU
      rw [happ _ _ hc, happ _ _ hc]
      exact h s hs J U hU
    · rw [happ _ _ MeasurableSet.univ, happ _ _ MeasurableSet.univ]
      simpa only [cylinder, preimage_univ] using h s hs ∅ univ MeasurableSet.univ
  rw [← happ _ _ ht, ← happ _ _ ht, hR]

private theorem sampledJoint_unique {P : ProbabilityMeasure (B × Path E)}
    {K : B → Path (ProbabilityMeasure E)} (hK : ∀ i, Measurable (fun b => K b i))
    (hP : ModelSpec.hasSamplingProducts P K) :
    P = sampledJoint (P.map Prod.fst) K hK := by
  let Q := sampledJoint (P.map Prod.fst) K hK
  have hQ := sampledJoint_products (P.map Prod.fst) K hK
  have hfst : (Q : Measure (B × Path E)).map Prod.fst = (P : Measure (B × Path E)).map Prod.fst := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg (fun (ν : ProbabilityMeasure B) => (ν : Measure B))
        (sampledJoint_fst (P.map Prod.fst) K hK)
  apply ProbabilityMeasure.toMeasure_injective
  apply joint_ext_cylinders
  intro s hs J t ht
  have hp := (conditionalLaw_iff (P : Measure (B × Path E)) measurable_fst
    (measurable_sndBlock J) (measurable_finiteProduct hK J)).mp (hP J) s hs t ht
  have hq := (conditionalLaw_iff (Q : Measure (B × Path E)) measurable_fst
    (measurable_sndBlock J) (measurable_finiteProduct hK J)).mp (hQ J) s hs t ht
  rw [hfst] at hq
  exact hp.symm.trans hq

private def haarProb : ProbabilityMeasure Z :=
  ⟨haar, uniformResidues.1⟩

private abbrev shiftedK (k : Z → ProbabilityMeasure E) (z : Z) (i : ℤ) :=
  k (tr i z)

private theorem measurable_tr (i : ℤ) : Measurable (tr i) :=
  measurable_id.add_const _

private theorem measurable_shiftedK {k : Z → ProbabilityMeasure E} (hk : Measurable k) (i : ℤ) :
    Measurable (fun z => shiftedK k z i) :=
  hk.comp (measurable_tr i)

theorem residueSamplingExists : ResidueErgodicSpec.residueSamplingExistsStatement.{u} := by
  intro E _ _ k hk
  exact ⟨sampledJoint haarProb (shiftedK k) (measurable_shiftedK hk), hk,
    congrArg (fun (ν : ProbabilityMeasure Z) => (ν : Measure Z)) (sampledJoint_fst _ _ _),
    sampledJoint_products _ _ _⟩

private theorem tr_succ (i : ℤ) (z : Z) : tr i (tr 1 z) = tr (i + 1) z := by
  change z + ((1 : ℤ) : Z) + (i : Z) = z + ((i + 1 : ℤ) : Z)
  rw [Int.cast_add, add_assoc, add_comm ((1 : ℤ) : Z)]

private theorem tr_zero (z : Z) : tr 0 z = z := by
  change z + ((0 : ℤ) : Z) = z
  simp

private theorem measurable_pathShift {D : Type*} [MeasurableSpace D] :
    Measurable (shift : Path D → Path D) :=
  Measurable.of_eval fun i => measurable_pi_apply (i + 1)

private theorem pathKernel_shift {k : Z → ProbabilityMeasure E} (hk : Measurable k) (z : Z) :
    (pathKernel (shiftedK k) (measurable_shiftedK hk) z).map shift =
      pathKernel (shiftedK k) (measurable_shiftedK hk) (tr 1 z) := by
  let e : ℤ ≃ ℤ := (Equiv.addRight (1 : ℤ)).symm
  have he : (Equiv.piCongrLeft (fun _ : ℤ => E) e : Path E → Path E) = shift := by
    funext x i
    have h := Equiv.piCongrLeft_apply_apply (fun _ => E) e x (i + 1)
    have hi : e (i + 1) = i := by
      change i + 1 - 1 = i
      omega
    rwa [hi] at h
  change (Measure.infinitePi (fun i => (k (tr i z) : Measure E))).map shift =
    Measure.infinitePi (fun i => (k (tr i (tr 1 z)) : Measure E))
  rw [← he, ← Measure.infinitePi_map_piCongrLeft (fun i => (k (tr i (tr 1 z)) : Measure E)) e]
  congr 2
  funext i
  rw [tr_succ]
  have hi : e i + 1 = i := by
    change i - 1 + 1 = i
    omega
  rw [hi]

private def residuePath (z : Z) : Path Z := fun i => tr i z

private theorem measurable_residuePath : Measurable residuePath :=
  Measurable.of_eval measurable_tr

private def jointPath {E : Type*} (x : Z × Path E) : Path (Z × E) :=
  fun i => (tr i x.1, x.2 i)

private theorem measurable_jointPath : Measurable (jointPath (E := E)) :=
  Measurable.of_eval fun i => ((measurable_tr i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

private theorem sampledJoint_shift {k : Z → ProbabilityMeasure E} (hk : Measurable k) :
    MeasurePreserving (fun x : Z × Path E => (tr 1 x.1, shift x.2))
      (sampledJoint haarProb (shiftedK k) (measurable_shiftedK hk))
      (sampledJoint haarProb (shiftedK k) (measurable_shiftedK hk)) := by
  let K := pathKernel (shiftedK k) (measurable_shiftedK hk)
  let : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (pathKernel _ _))
  have hF : Measurable (fun x : Z × Path E => (tr 1 x.1, shift x.2)) :=
    ((measurable_tr 1).comp (measurable_fst : Measurable (Prod.fst : Z × Path E → Z))).prodMk
    (measurable_pathShift.comp measurable_snd)
  refine ⟨hF, Measure.ext_prod fun {s t} hs ht => ?_⟩
  change Measure.map _ (haar ⊗ₘ K) (s ×ˢ t) = (haar ⊗ₘ K) (s ×ˢ t)
  rw [Measure.map_apply hF (hs.prod ht)]
  change (haar ⊗ₘ K) ((tr 1 ⁻¹' s) ×ˢ (shift ⁻¹' t)) = _
  rw [Measure.compProd_apply_prod (measurable_tr 1 hs) (measurable_pathShift ht),
      Measure.compProd_apply_prod hs ht]
  have hcov (z : Z) : K z (shift ⁻¹' t) = K (tr 1 z) t := by
    rw [← Measure.map_apply measurable_pathShift ht, pathKernel_shift hk z]
  simp only [hcov]
  rw [← setLIntegral_map hs (K.measurable_coe ht) (measurable_tr 1),
      translationErgodic.toMeasurePreserving.map_eq]

open private observed_background_eq from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BlockProjection

private theorem residue_joint_ergodic {P : ProbabilityMeasure (Z × Path E)}
    {k : Z → ProbabilityMeasure E} [StandardBorelSpace E]
    (h : ModelSpec.isResidueModelJoint k P) :
    ConditionalLawSpec.isErgodicValue (ModelSpec.observationLaw P) := by
  let Q := P.map jointPath
  have hk := h.1
  have hbase : P.map Prod.fst = haarProb := ProbabilityMeasure.toMeasure_injective h.2.1
  have hcanonical : P = sampledJoint haarProb (shiftedK k) (measurable_shiftedK hk) :=
    (sampledJoint_unique (measurable_shiftedK hk) h.2.2).trans
      (congrArg (fun ν => sampledJoint ν (shiftedK k) (measurable_shiftedK hk)) hbase)
  have hP : MeasurePreserving (fun x : Z × Path E => (tr 1 x.1, shift x.2))
      (P : Measure _) P := by
    rw [hcanonical]
    exact sampledJoint_shift h.1
  have hmap : MeasurePreserving jointPath (P : Measure (Z × Path E)) (Q : Measure (Path (Z × E))) :=
    ⟨measurable_jointPath, (ProbabilityMeasure.toMeasure_map P).symm⟩
  have hshift : MeasurePreserving (shift : Path (Z × E) → Path (Z × E))
      (Q : Measure (Path (Z × E))) (Q : Measure (Path (Z × E))) :=
    hmap.of_semiconj hP (fun x => funext fun i => by
      change (tr i (tr 1 x.1), x.2 (i + 1)) = (tr (i + 1) x.1, x.2 (i + 1))
      rw [tr_succ]) measurable_pathShift
  let f := BlockProjection.Specs.background (A := Z) (E := E)
  have hf : Measurable f := Measurable.of_eval fun i => (measurable_pi_apply i).fst
  let L : Path Z → Path (ProbabilityMeasure E) := fun z => shiftedK k (z 0)
  have hQ : BlockProjection.Specs.ProductSampling Q (L ∘ f) := by
    refine ⟨ProbabilityMeasure.toMeasure_injective hshift.map_eq, ?_⟩
    intro J
    rw [observed_background_eq]
    let proj : Path (Z × E) → (J → E) := fun x i => (x i).2
    have hproj : Measurable proj := Measurable.of_eval fun i => (measurable_pi_apply (i : ℤ)).snd
    have hL : Measurable (finiteKernelProduct L J) :=
      measurable_finiteProduct (fun i => (measurable_shiftedK h.1 i).comp (measurable_pi_apply 0)) J
    change IsConditionalLaw (Q : Measure _) (completedField (Q : Measure _) (MeasurableSpace.comap f _))
      proj (finiteKernelProduct L J ∘ f)
    apply (conditionalLaw_iff _ hf hproj hL).2
    intro s hs t ht
    have hfst : (Q : Measure _).map f = ((P : Measure (Z × Path E)).map Prod.fst).map residuePath := by
      rw [← hmap.map_eq, Measure.map_map hf measurable_jointPath,
        Measure.map_map measurable_residuePath measurable_fst]
      rfl
    have hm : Measurable (fun b => (finiteKernelProduct L J b : Measure (J → E)) t) :=
      (Measure.measurable_coe ht).comp (measurable_subtype_coe.comp hL)
    rw [hfst, setLIntegral_map hs hm measurable_residuePath, ← hmap.map_eq,
      Measure.map_apply measurable_jointPath ((hf hs).inter (hproj ht))]
    convert (conditionalLaw_iff (P : Measure (Z × Path E)) measurable_fst
      (measurable_sndBlock J)
      (measurable_finiteProduct (measurable_shiftedK h.1) J)).mp
      (h.2.2 J) (residuePath ⁻¹' s) (measurable_residuePath hs) t ht using 1
    · simp only [L, residuePath, finiteKernelProduct, tr_zero]
    · rfl
  have hBg : MeasurePreserving residuePath haar (firstProcessMarginal Q : Measure _) := by
    refine ⟨measurable_residuePath, ?_⟩
    change _ = (Q : Measure _).map f
    rw [← hmap.map_eq, Measure.map_map hf measurable_jointPath]
    change _ = (P : Measure (Z × Path E)).map (residuePath ∘ Prod.fst)
    rw [← Measure.map_map measurable_residuePath measurable_fst]
    rw [← ProbabilityMeasure.toMeasure_map, hbase]
    rfl
  have heg := hBg.ergodic_of_ergodic_semiconj translationErgodic measurable_pathShift
    (fun z => funext fun i => tr_succ i z)
  have hQerg := BlockProjection.ergodicProductSampling Q (L ∘ f) hQ heg
  let obs : Path (Z × E) → Path E := fun x i => (x i).2
  have hobs : Measurable obs := Measurable.of_eval fun i => (measurable_pi_apply i).snd
  have hfactor : MeasurePreserving obs (Q : Measure _) (ModelSpec.observationLaw P : Measure _) := by
    refine ⟨hobs, ?_⟩
    rw [← hmap.map_eq, Measure.map_map hobs measurable_jointPath]
    rfl
  exact hfactor.ergodic_of_ergodic_semiconj hQerg measurable_pathShift (fun _ => rfl)

private theorem sampledJoint_snd_apply (μ : ProbabilityMeasure B) (K : B → Path (ProbabilityMeasure E))
    (hK : ∀ i, Measurable (fun b => K b i)) {s : Set (Path E)} (hs : MeasurableSet s) :
    (ModelSpec.observationLaw (sampledJoint μ K hK) : Measure _) s =
      ∫⁻ b, pathKernel K hK b s ∂(μ : Measure B) := by
  change Measure.map Prod.snd ((μ : Measure B) ⊗ₘ pathKernel K hK) s = _
  rw [Measure.map_apply measurable_snd hs]
  rw [← univ_prod]
  rw [Measure.compProd_apply_prod MeasurableSet.univ hs, Measure.restrict_univ]

private theorem residue_joint_in_model {P : ProbabilityMeasure (Z × Path E)}
    {k : Z → ProbabilityMeasure E} [StandardBorelSpace E]
    (h : ModelSpec.isResidueModelJoint k P) :
    ModelSpec.isModelLaw.{_, v} (ModelSpec.observationLaw P) := by
  let I := PEmpty.{v + 1}
  let μ := ResidueSpecs.residuePositionLawValue.map (@addEmpty.{v})
  let κ : BackgroundSpec.Site I → ProbabilityMeasure E := ModelSpec.residueKernel k
  have hκ : Measurable κ := h.1.comp measurable_fst
  let K := ModelSpec.siteLaws κ
  have hK (i : ℤ) : Measurable fun b => K b i :=
    (measurable_shiftedK h.1 i).comp measurable_fst
  refine ⟨I, inferInstance, μ, κ, sampledJoint μ K hK,
    ⟨emptyFrequencyBackground, hκ, sampledJoint_fst _ _ _, sampledJoint_products _ _ _⟩, ?_⟩
  have hk := h.1
  have hbase : P.map Prod.fst = haarProb := ProbabilityMeasure.toMeasure_injective h.2.1
  have hcanonical : P = sampledJoint haarProb (shiftedK k) (measurable_shiftedK hk) :=
    (sampledJoint_unique (measurable_shiftedK hk) h.2.2).trans
      (congrArg (fun ν => sampledJoint ν (shiftedK k) (measurable_shiftedK hk)) hbase)
  have hμ : (μ : Measure (BackgroundSpec.Point I)).map Prod.fst = haar := by
    change ((ResidueSpecs.haarValue.prod ResidueSpecs.positionMeasureValue).map addEmpty).map
      Prod.fst = _
    rw [Measure.map_map measurable_fst continuous_addEmpty.measurable]
    change (haar.prod ResidueSpecs.positionMeasureValue).map Prod.fst = haar
    have : IsProbabilityMeasure ResidueSpecs.positionMeasureValue :=
      ⟨by simp [ResidueSpecs.positionMeasureValue]⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [hcanonical]
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [sampledJoint_snd_apply _ _ _ hs, sampledJoint_snd_apply _ _ _ hs]
  change _ = ∫⁻ b, pathKernel (shiftedK k) (measurable_shiftedK hk) b s ∂haar
  rw [← hμ, lintegral_map ((pathKernel _ _).measurable_coe hs) measurable_fst]
  rfl

theorem residueSamplingErgodic : ResidueErgodicSpec.residueSamplingErgodicStatement.{u, v} := by
  intro E _ _ law hlaw
  obtain ⟨k, joint, hjoint, rfl⟩ := hlaw
  exact ⟨residue_joint_ergodic hjoint, residue_joint_in_model hjoint⟩

end

end ArithmeticShiftLaws
