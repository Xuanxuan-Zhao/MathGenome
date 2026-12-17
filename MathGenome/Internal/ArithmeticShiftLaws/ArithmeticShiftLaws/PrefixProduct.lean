import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrefixProduct
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelFields
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EntropyFactors
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open scoped ENNReal

namespace ArithmeticShiftLaws.PrefixProduct

open PrefixProductSpecs
open private completed_mono completed_idem observed_le_completion measurable_probEval
  conditionalLaw_map map_completion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private observed_all conditionalCongr measurableFiniteProduct from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private pullbackLaw lift_kernel lift_observed from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelFields
open private stationary_map probMap_comp measurable_pairPaths from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

open private observed_mono from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPast

set_option linter.style.haveILetI false

universe u

noncomputable section

private theorem measurablePiFrom {Ω ι : Type*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    (G : MeasurableSpace Ω) {f : Ω → (i : ι) → A i}
    (h : ∀ i, Measurable[G] (fun x => f x i)) : Measurable[G] f := by
  letI := G
  exact measurable_pi_iff.mpr h

private theorem measurableMap {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    {f : A → D} (hf : Measurable f) :
    Measurable (fun p : ProbabilityMeasure A => p.map f) :=
  ((Measure.measurable_map f hf).comp measurable_subtype_coe).subtype_mk

private theorem product_map {Ω A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (K : Ω → Path (ProbabilityMeasure A)) (J : Finset ℤ) {f : A → D} (hf : Measurable f)
    (x : Ω) :
    (finiteKernelProduct K J x).map (fun (a : J → A) i => f (a i)) =
      finiteKernelProduct (fun x j => (K x j).map f) J x := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.pi_map_pi (fun _ => hf.aemeasurable)

private theorem mapProduct {Ω A D F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace F]
    {P : Measure Ω} {B : Ω → Path A} {X : Ω → Path D}
    {K : Ω → Path (ProbabilityMeasure D)} {f : D → F} (hf : Measurable f)
    (h : RecoveryBridgeSpecs.RealizationProduct P B X K) :
    RecoveryBridgeSpecs.RealizationProduct P B (fun x j => f (X x j))
      (fun x j => (K x j).map f) := by
  refine ⟨fun j => conditionalLaw_map (h.1 j) hf, fun J => ?_⟩
  have hh := conditionalLaw_map (h.2 J) (f := fun (a : J → D) i => f (a i))
    (measurable_pi_iff.mpr fun i : J => hf.comp (measurable_pi_apply i))
  simpa only [product_map K J hf, Function.comp_def] using hh

private theorem measurableObservedKernel {A : Type*} [MeasurableSpace A] {ν : ProcessLaw A}
    {k : Path A → Path (ProbabilityMeasure A)} (h : KernelFieldsSpecs.ObservedKernel ν k) :
    Measurable k :=
  measurable_pi_iff.mpr fun j => (h.1 j).mono
    ((measurable_pi_iff.mpr fun i : {i : ℤ | i < j} => measurable_pi_apply (i : ℤ)).comap_le)
    le_rfl

private theorem ae_of_map {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} {Q : Measure D} {f : Ω → D} (hm : MeasurePreserving f P Q)
    {s : D → Prop} (hs : MeasurableSet {x | s x}) (h : ∀ᵐ x ∂P, s (f x)) : ∀ᵐ y ∂Q, s y := by
  rw [← hm.map_eq]
  exact (ae_map_iff hm.measurable.aemeasurable hs).2 h

private abbrev KernelTests (A : Type*) [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] :=
  generateSetAlgebra (MeasurableSpace.countableGeneratingSet A)

private theorem testCountable (A : Type*) [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] : (KernelTests A).Countable :=
  countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet

private theorem testGenerate (A : Type*) [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] :
    MeasurableSpace.generateFrom (KernelTests A) = (inferInstance : MeasurableSpace A) :=
  generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet

private theorem testPi (A : Type*) [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A] :
    IsPiSystem (KernelTests A) := fun _ hs _ ht _ =>
  isSetAlgebra_generateSetAlgebra.inter_mem hs ht

private theorem testMeasurable {A : Type*} [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (s : KernelTests A) : MeasurableSet (s : Set A) :=
  le_of_eq (testGenerate A) _ (MeasurableSpace.measurableSet_generateFrom s.property)

private def massVector {A : Type*} [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
    (p : ProbabilityMeasure A) (s : KernelTests A) : ℝ≥0∞ := (p : Measure A) s

private theorem measurable_massVector {A : Type*} [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] : Measurable (massVector (A := A)) :=
  measurable_pi_iff.mpr fun s => measurable_probEval measurable_id (testMeasurable s)

private theorem injective_massVector {A : Type*} [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] : Function.Injective (massVector (A := A)) := by
  intro p q he
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_generate_finite _ (testGenerate A).symm (testPi A)
    (fun s hs => congrFun he ⟨s, hs⟩) (by simp)

private theorem measurableSet_pathKernelEq {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] {f g : Ω → Path (ProbabilityMeasure A)}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} := by
  letI : Countable (KernelTests A) := (testCountable A).to_subtype
  let F (x : Ω) (j : ℤ) := massVector (f x j)
  let G (x : Ω) (j : ℤ) := massVector (g x j)
  have hF : Measurable F := measurable_pi_iff.mpr fun j =>
    measurable_massVector.comp ((measurable_pi_apply j).comp hf)
  have hG : Measurable G := measurable_pi_iff.mpr fun j =>
    measurable_massVector.comp ((measurable_pi_apply j).comp hg)
  convert measurableSet_eq_fun hF hG using 1
  ext x
  change f x = g x ↔ F x = G x
  exact ⟨fun h => congrArg (fun z j => massVector (z j)) h,
    fun h => funext fun j => injective_massVector (congrFun h j)⟩

private theorem intrinsicKernel {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : ConditionalLawSpec.isConditionalProductJoiningValue μ K)
    (k : Path E → Path (ProbabilityMeasure E))
    (hk : KernelFieldsSpecs.ObservedKernel (secondProcessMarginal μ) k) :
    let P : Measure (Path (A × E)) := μ
    let X : Path (A × E) → Path E := fun x j => (x j).2
    (K =ᵐ[P] k ∘ X) ∧
      (∀ᵐ x ∂(secondProcessMarginal μ : Measure (Path E)), k (shift x) = shift (k x)) ∧
      processEntropy ((secondProcessMarginal μ).map k) = 0 := by
  intro P X
  have hrec := (RecoveryBridge.joiningRecovery μ K).mp h
  obtain ⟨l, hl, hobs⟩ := KernelFields.observedRecovery μ K hrec
  have he := KernelFields.observedUniqueness _ l k hobs.2.2.2.2.2.1 hk.2.2.2.2.2.1
  have hX : Measurable X := measurable_pi_iff.mpr fun j =>
    measurable_snd.comp (measurable_pi_apply j)
  have hm : MeasurePreserving X P (secondProcessMarginal μ : Measure (Path E)) := ⟨hX, rfl⟩
  have hK : K =ᵐ[P] k ∘ X := hl.trans (hm.quasiMeasurePreserving.ae he)
  have hkm := measurableObservedKernel hk
  refine ⟨hK, ae_of_map hm
    (measurableSet_pathKernelEq (hkm.comp ShiftLimits.measurable_shift)
      (ShiftLimits.measurable_shift.comp hkm)) ?_, ?_⟩
  · have hs := (ShiftLimits.stationary_iff_measurePreserving μ).mp h.1
    filter_upwards [hK, hs.quasiMeasurePreserving.ae_eq_comp hK, hrec.2.2.2.1] with x hx hy hz
    change k (X (shift x)) = shift (k (X x))
    rw [← show K (shift x) = k (X (shift x)) from hy, hz, show K x = k (X x) from hx]
  · have hzero := (RecoveryBridge.kernelStationaryZero μ K hrec).2
    have heq : (completedLaw μ).map K = (secondProcessMarginal μ).map k := by
      apply ProbabilityMeasure.toMeasure_injective
      let Kc : NullMeasurableSpace (Path (A × E)) P → Path (ProbabilityMeasure E) := K
      let kc : NullMeasurableSpace (Path (A × E)) P → Path (ProbabilityMeasure E) := k ∘ X
      change P.completion.map Kc = (P.map X).map k
      rw [Measure.map_congr (show Kc =ᵐ[P.completion] kc from hK)]
      exact (map_completion P (hkm.comp hX)).trans (Measure.map_map hkm hX).symm
    exact heq ▸ hzero

private theorem projectObservedKernel {A D E : Type*}
    [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace D] [StandardBorelSpace E]
    (μ : ProcessLaw (A × D)) (K : Path (A × D) → Path (ProbabilityMeasure D))
    (h : ConditionalLawSpec.isConditionalProductJoiningValue μ K)
    {f : D → E} (hf : Measurable f)
    (l : Path D → Path (ProbabilityMeasure D))
    (k : Path E → Path (ProbabilityMeasure E))
    (hl : KernelFieldsSpecs.ObservedKernel (secondProcessMarginal μ) l)
    (hk : KernelFieldsSpecs.ObservedKernel
      ((secondProcessMarginal μ).map (fun x j => f (x j))) k) :
    ∀ᵐ x ∂(secondProcessMarginal μ : Measure (Path D)),
      k (fun j => f (x j)) = fun j => (l x j).map f := by
  let B (x : Path (A × D)) (j : ℤ) := (x j).1
  let X (x : Path (A × D)) (j : ℤ) := (x j).2
  let Z (x : Path D) (j : ℤ) := f (x j)
  let L (x : Path (A × D)) (j : ℤ) := (K x j).map f
  have hB : Measurable B := measurable_pi_iff.mpr fun j =>
    measurable_fst.comp (measurable_pi_apply j)
  have hX : Measurable X := measurable_pi_iff.mpr fun j =>
    measurable_snd.comp (measurable_pi_apply j)
  have hZ : Measurable Z := measurable_pi_iff.mpr fun j => hf.comp (measurable_pi_apply j)
  have hs := stationary_map h.1 (measurable_pairPaths hB (hZ.comp hX))
    (Eventually.of_forall fun _ => rfl)
  have hp : RecoveryBridgeSpecs.RealizationProduct (μ : Measure _) B (Z ∘ X) L :=
    mapProduct hf ⟨h.2.2.1, h.2.2.2⟩
  obtain ⟨k', he', hk', _⟩ :=
    KernelFields.realizedRecovery μ B (Z ∘ X) hB (hZ.comp hX) hs h.2.1 L hp
  rw [← probMap_comp μ hX hZ] at hk'
  have he := KernelFields.observedUniqueness _ k' k hk'.2.2.2.2.2.1 hk.2.2.2.2.2.1
  have hmp : MeasurePreserving (Z ∘ X) (μ : Measure _) (μ.map (Z ∘ X) : Measure _) :=
    ⟨hZ.comp hX, rfl⟩
  have he'' : L =ᵐ[(μ : Measure _)] k ∘ (Z ∘ X) := he'.trans
    (hmp.quasiMeasurePreserving.ae_eq_comp (by rw [← probMap_comp μ hX hZ]; exact he))
  have hL := (intrinsicKernel μ K h l hl).1.fun_comp
    (fun p : Path (ProbabilityMeasure D) => fun j => (p j).map f)
  have hme : MeasurePreserving X (μ : Measure _) (secondProcessMarginal μ : Measure _) :=
    ⟨hX, rfl⟩
  have hmap : Measurable (fun x : Path D => fun j => (l x j).map f) :=
    measurable_pi_iff.mpr fun j => (measurableMap hf).comp
      ((measurable_pi_apply j).comp (measurableObservedKernel hl))
  exact ae_of_map hme (measurableSet_pathKernelEq ((measurableObservedKernel hk).comp hZ) hmap)
    (he''.symm.trans hL)

private theorem restrictMeasurable {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)] (n : ℕ) :
    Measurable (restrictLetter (E := E) n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)

private theorem truncateMeasurable {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    {n m : ℕ} (h : n ≤ m) : Measurable (truncateLetter (E := E) h) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castLE h i)

private theorem prefixMeasurable {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)] (n : ℕ) :
    Measurable (prefixPath (E := E) n) :=
  measurable_pi_iff.mpr fun j => (restrictMeasurable n).comp (measurable_pi_apply j)

private theorem observedKernel_exists {D : Type*} [MeasurableSpace D] [StandardBorelSpace D]
    (ν : ProcessLaw D) (h : ConditionalLawSpec.hasConditionalProductValue ν) :
    ∃ k, KernelFieldsSpecs.ObservedKernel ν k := by
  obtain ⟨A, mA, hA, μ, K, rfl, h⟩ := h
  letI := mA
  letI := hA
  obtain ⟨k, _, hk⟩ :=
    KernelFields.observedRecovery μ K ((RecoveryBridge.joiningRecovery μ K).mp h)
  exact ⟨k, hk⟩

private theorem prefixIntrinsic {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)] (ν : ProcessLaw ((i : ℕ) → E i))
    (h : ∀ n, ConditionalLawSpec.hasConditionalProductValue (ν.map (prefixPath n)))
    (k : (n : ℕ) → Path (Prefix E n) → Path (ProbabilityMeasure (Prefix E n)))
    (hk : ∀ n, KernelFieldsSpecs.ObservedKernel (ν.map (prefixPath n)) (k n)) :
    let B := prefixKernels k
    (∀ n, ∀ᵐ x ∂(ν.map (prefixPath n) : Measure (Path (Prefix E n))),
      k n (shift x) = shift (k n x)) ∧
    (∀ n, processEntropy ((ν.map (prefixPath n)).map (k n)) = 0) ∧
    (∀ (n m : ℕ) (hnm : n ≤ m), ∀ᵐ x ∂(ν : Measure _),
      ∀ j, B x j n = (B x j m).map (truncateLetter hnm)) := by
  intro B
  have hstage (n : ℕ) :
      (∀ᵐ x ∂(ν.map (prefixPath n) : Measure (Path (Prefix E n))),
        k n (shift x) = shift (k n x)) ∧ processEntropy ((ν.map (prefixPath n)).map (k n)) = 0 := by
    obtain ⟨A, mA, hA, μ, K, he, hp⟩ := h n
    letI := mA
    letI := hA
    have hkn : KernelFieldsSpecs.ObservedKernel (secondProcessMarginal μ) (k n) := he.symm ▸ hk n
    exact he ▸ (intrinsicKernel μ K hp (k n) hkn).2
  refine ⟨fun n => (hstage n).1, fun n => (hstage n).2, ?_⟩
  intro n m hnm
  obtain ⟨A, mA, hA, μ, K, he, hp⟩ := h m
  letI := mA
  letI := hA
  have hkm : KernelFieldsSpecs.ObservedKernel (secondProcessMarginal μ) (k m) := he.symm ▸ hk m
  have hr : (secondProcessMarginal μ).map (fun x j => truncateLetter hnm (x j)) =
      ν.map (prefixPath n) := by
    have ht : Measurable (fun (x : Path (Prefix E m)) j => truncateLetter hnm (x j)) :=
      measurable_pi_iff.mpr fun j => (truncateMeasurable hnm).comp (measurable_pi_apply j)
    exact (congrArg (fun p : ProcessLaw (Prefix E m) =>
      p.map (fun x j => truncateLetter hnm (x j))) he).trans
      (probMap_comp ν (prefixMeasurable m) ht)
  have hpj := projectObservedKernel μ K hp (truncateMeasurable hnm) (k m) (k n) hkm
    (hr.symm ▸ hk n)
  rw [he] at hpj
  filter_upwards [ae_of_ae_map (prefixMeasurable (E := E) m).aemeasurable hpj] with x hx j
  exact congrFun hx j


private theorem measurableObservedAll {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (V : Ω → Path A) : Measurable[observedField P V univ] V := by
  rw [observed_all]
  exact (comap_measurable V).mono le_eventuallyMeasurableSpace le_rfl

private theorem observedAll_le {Ω A : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} {V : Ω → Path A} {G : MeasurableSpace Ω}
    (hc : @completedField Ω mΩ P G = G) (hV : Measurable[G] V) :
    @observedField Ω A mΩ _ P V univ ≤ G := by
  rw [@observed_all Ω A mΩ _ P V]
  exact (@completed_mono Ω mΩ P _ _ hV.comap_le).trans hc.le

private theorem smallerStage {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (P : Measure (Path ((i : ℕ) → E i)))
    (B : Path ((i : ℕ) → E i) → Path ((n : ℕ) → ProbabilityMeasure (Prefix E n)))
    {n m : ℕ} (hnm : n ≤ m)
    (h : ∀ᵐ x ∂P, ∀ j, B x j n = (B x j m).map (truncateLetter hnm)) :
    kernelField P (fun x j => B x j n) ≤ kernelField P (fun x j => B x j m) := by
  apply observedAll_le
  · rw [kernelField, observed_all]
    exact completed_idem P _
  · have hm := measurableObservedAll P (fun x j => B x j m)
    change Measurable[observedField P (fun x j => B x j m) univ] (fun x j => B x j n)
    rw [observed_all] at hm ⊢
    have hmap : Measurable[completedField P
        (MeasurableSpace.comap (fun x j => B x j m) inferInstance)]
        (fun x j => (B x j m).map (truncateLetter hnm)) :=
      measurablePiFrom _ fun j =>
        (measurableMap (truncateMeasurable hnm)).comp ((measurable_pi_apply j).comp hm)
    exact EventuallyMeasurable.congr hmap (h.mono fun _ hx => funext hx)

private theorem kernelJoin {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] (P : Measure Ω)
    (B : Ω → Path ((n : ℕ) → ProbabilityMeasure (Prefix E n))) :
    (⨆ n, kernelField P (fun x j => B x j n)) = observedField P B univ := by
  simp only [kernelField, observed_all]
  unfold completedField
  rw [Projections.completedJoin]
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro n
    exact (measurablePiFrom (MeasurableSpace.comap B MeasurableSpace.pi) fun j =>
      (measurable_pi_apply n).comp ((measurable_pi_apply j).comp
        (comap_measurable B))).comap_le
  · let S (n : ℕ) := MeasurableSpace.comap (fun x j => B x j n) MeasurableSpace.pi
    exact (measurablePiFrom (⨆ n, S n) fun j => measurablePiFrom (⨆ n, S n) fun n =>
      ((measurable_pi_apply j).comp (comap_measurable (fun x j => B x j n))).mono
        (le_iSup S n) le_rfl).comap_le

private theorem stageBlock {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (ν : ProcessLaw ((i : ℕ) → E i)) {m : ℕ}
    {k : Path (Prefix E m) → Path (ProbabilityMeasure (Prefix E m))}
    (hk : KernelFieldsSpecs.ObservedKernel (ν.map (prefixPath m)) k) (J : Finset ℤ) :
    let P : Measure (Path ((i : ℕ) → E i)) := ν
    let X := prefixPath (E := E) m
    IsConditionalLaw P (kernelField P (k ∘ X)) (fun x (j : J) => X x j)
      (finiteKernelProduct (k ∘ X) J) := by
  intro P X
  let Q : Measure (Path (Prefix E m)) := ν.map X
  have hX : MeasurePreserving X P Q := ⟨prefixMeasurable m, rfl⟩
  have hle : kernelField Q k ≤ observedField Q id (↑J : Set ℤ)ᶜ := by
    rw [hk.2.1]
    obtain ⟨b, hb⟩ := J.finite_toSet.bddBelow
    let r : ℕ+ := ⟨b.natAbs + 1, Nat.succ_pos _⟩
    refine (iInf_le _ r).trans (observed_mono ?_)
    intro i hi
    change i ≤ -((b.natAbs + 1 : ℕ) : ℤ) at hi
    exact fun hj => by have hh := hb hj; omega
  have hle' := MeasurableSpace.comap_mono (g := X) hle
  have hsub : kernelField P (k ∘ X) ≤ observedField P X (↑J : Set ℤ)ᶜ := by
    change _ ≤ observedField P (id ∘ X) _
    rw [← lift_kernel hX (EventuallyEq.rfl : k ∘ X =ᵐ[P] k ∘ X),
      ← lift_observed hX id]
    exact completed_mono hle'
  have hl := pullbackLaw hX (↑J : Set ℤ)ᶜ
    (measurable_pi_iff.mpr fun j : J => measurable_pi_apply (j : ℤ)) (hk.2.2.2.2.2.2.1 J)
  exact ⟨@measurableFiniteProduct _ _ (kernelField P (k ∘ X)) _ _
      (measurableObservedAll P (k ∘ X)) J,
    fun s hs t ht => hl.2 s hs t (hsub t ht)⟩


private theorem measuresAgreeOnJoin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P Q : @Measure Ω mΩ} [IsFiniteMeasure P] (G : ℕ → MeasurableSpace Ω)
    (hG : Monotone G) (hle : (⨆ n, G n) ≤ mΩ)
    (h : ∀ n t, MeasurableSet[G n] t → P t = Q t)
    {t : Set Ω} (ht : MeasurableSet[⨆ n, G n] t) : P t = Q t := by
  apply ext_on_measurableSpace_of_generate_finite mΩ
    (C := ⋃ n, {s | MeasurableSet[G n] s}) _ hle
    (MeasurableSpace.generateFrom_iUnion_measurableSet G).symm _ (h 0 univ .univ) ht
  · intro s hs
    obtain ⟨n, hn⟩ := mem_iUnion.mp hs
    exact h n s hn
  · exact isPiSystem_iUnion_of_monotone _
      (fun _ _ hs _ ht _ => hs.inter ht) (fun _ _ hij s hs => hG hij s hs)

private theorem joinedBlock {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (ν : ProcessLaw ((i : ℕ) → E i))
    (k : (n : ℕ) → Path (Prefix E n) → Path (ProbabilityMeasure (Prefix E n)))
    (hk : ∀ n, KernelFieldsSpecs.ObservedKernel (ν.map (prefixPath n)) (k n))
    (h : ∀ (n m : ℕ) (hnm : n ≤ m), ∀ᵐ x ∂(ν : Measure _), ∀ j,
      prefixKernels k x j n = (prefixKernels k x j m).map (truncateLetter hnm))
    (n : ℕ) (J : Finset ℤ) :
    IsConditionalLaw (ν : Measure _) (observedField (ν : Measure _) (prefixKernels k) univ)
      (fun x (j : J) => prefixPath n x j)
      (finiteKernelProduct (fun x j => prefixKernels k x j n) J) := by
  let P : Measure (Path ((i : ℕ) → E i)) := ν
  let B := prefixKernels k
  let F (m : ℕ) := kernelField P (fun x j => B x j m)
  let G := observedField P B univ
  letI : MeasurableSpace (Path ((i : ℕ) → E i)) := MeasurableSpace.pi
  let V (x : Path ((i : ℕ) → E i)) (j : J) := prefixPath n x j
  let L := finiteKernelProduct (fun x j => B x j n) J
  have hFG : (⨆ m, F m) = G := kernelJoin P B
  have hmono : Monotone F := fun _ _ hnm => smallerStage P B hnm (h _ _ hnm)
  have hB : @Measurable _ _ MeasurableSpace.pi _ B :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun m =>
      (measurable_pi_apply j).comp ((measurableObservedKernel (hk m)).comp (prefixMeasurable m))
  have hG : G ≤ @completedField _ MeasurableSpace.pi P MeasurableSpace.pi :=
    observed_le_completion hB univ
  have hL : Measurable[G] L :=
    @measurableFiniteProduct _ _ G _ _ (measurablePiFrom G fun j =>
      (measurable_pi_apply n).comp ((measurable_pi_apply j).comp (measurableObservedAll P B))) J
  change @IsConditionalLaw _ _ MeasurableSpace.pi _ P G V L
  refine ⟨hL, fun s hs t ht => ?_⟩
  let Ωc := NullMeasurableSpace (Path ((i : ℕ) → E i)) P
  let f (x : Ωc) := (L x : Measure (J → Prefix E n)) s
  let Vc : Ωc → J → Prefix E n := V
  let t₀ : Set Ωc := t
  let M := P.completion.withDensity f
  let N : Measure Ωc := P.completion.restrict (Vc ⁻¹' s)
  haveI : IsFiniteMeasure P.completion := ⟨by
    change P univ < ⊤
    exact measure_lt_top (ν : Measure (Path ((i : ℕ) → E i))) univ⟩
  haveI : IsFiniteMeasure M := isFiniteMeasure_withDensity <| ne_top_of_le_ne_top
    (measure_ne_top P.completion univ) (by
      simpa only [lintegral_const, one_mul] using
        (lintegral_mono fun x : Ωc => prob_le_one (μ := (L x : Measure _)) (s := s)))
  have hVs : MeasurableSet (Vc ⁻¹' s) :=
    (show Measurable V from measurable_pi_iff.mpr fun j : J => (restrictMeasurable n).comp
      (measurable_pi_apply (j : ℤ))) hs |>.nullMeasurableSet
  have hle : (⨆ m, F m) ≤ (inferInstance : MeasurableSpace Ωc) := hFG.trans_le hG
  have test (m : ℕ) (t : Set Ωc) (ht : MeasurableSet[F m] t) : M t = (N : Measure Ωc) t := by
    let a := max n m
    have hna := le_max_left n m
    have hma := le_max_right n m
    have hb := stageBlock ν (hk a) J
    have hmapped := conditionalLaw_map hb (f := fun (v : J → Prefix E a) j =>
      truncateLetter hna (v j)) (measurable_pi_iff.mpr fun j : J =>
        (truncateMeasurable hna).comp (measurable_pi_apply j))
    have hlaw : @IsConditionalLaw _ _ MeasurableSpace.pi _ P (F a) V L := by
      have hc := h n a hna
      have he : (fun x => (finiteKernelProduct (fun x j => B x j a) J x).map
          (fun (v : J → Prefix E a) j => truncateLetter hna (v j))) =ᵐ[P] L := by
        filter_upwards [hc] with x hx
        rw [product_map _ _ (truncateMeasurable hna)]
        unfold L finiteKernelProduct
        congr 2
        funext j
        exact congrArg ProbabilityMeasure.toMeasure (hx j).symm
      change @IsConditionalLaw _ _ MeasurableSpace.pi _ P (observedField P (k a ∘ prefixPath a) univ) V L
      rw [observed_all]
      rw [kernelField, observed_all] at hmapped
      exact conditionalCongr hmapped he
    calc
      M t = ∫⁻ x in t, f x ∂P.completion :=
        @withDensity_apply Ωc _ P.completion f t (hle _ (le_iSup F m _ ht))
      _ = P.completion (t ∩ Vc ⁻¹' s) := hlaw.2 s hs t (hmono hma t ht)
      _ = N t := (Measure.restrict_apply' hVs).symm
  have hm := @measuresAgreeOnJoin Ωc _ M N inferInstance F hmono hle test t₀ (hFG.ge t ht)
  change (∫⁻ x in t₀, f x ∂P.completion) = P.completion (t₀ ∩ Vc ⁻¹' s)
  exact (@withDensity_apply Ωc _ P.completion f t₀ (hG t ht)).symm.trans
    (hm.trans (Measure.restrict_apply' hVs))


private theorem conditionalLaw_eval {Ω A : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace A]
    {P : @Measure Ω mΩ} {G : MeasurableSpace Ω} {X : Ω → Path A}
    {K : Ω → Path (ProbabilityMeasure A)} (j : ℤ)
    (h : @IsConditionalLaw Ω _ mΩ _ P G (fun x (i : ({j} : Finset ℤ)) => X x i)
      (finiteKernelProduct K {j})) :
    @IsConditionalLaw Ω A mΩ _ P G (fun x => X x j) (fun x => K x j) := by
  classical
  letI := mΩ
  let i : ({j} : Finset ℤ) := ⟨j, Finset.mem_singleton_self j⟩
  have hh := conditionalLaw_map h (measurable_pi_apply i)
  have he (x : Ω) : (finiteKernelProduct K {j} x).map (Function.eval i) = K x j := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (Measure.pi fun l : ({j} : Finset ℤ) => (K x l : Measure A)).map
      (Function.eval i) = _
    rw [Measure.pi_map_eval]
    simp [i]
  simpa only [Function.comp_def, he] using hh

private theorem prefixBlockGenerates {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (J : Finset ℤ) :
    let R (n : ℕ) (x : J → (i : ℕ) → E i) (j : J) := restrictLetter n (x j)
    (⨆ n, MeasurableSpace.comap (R n) inferInstance) =
      (inferInstance : MeasurableSpace (J → (i : ℕ) → E i)) := by
  intro R
  apply le_antisymm
  · exact iSup_le fun n => (measurable_pi_iff.mpr fun j =>
      (restrictMeasurable n).comp (measurable_pi_apply j)).comap_le
  · let S (n : ℕ) := MeasurableSpace.comap (R n) MeasurableSpace.pi
    have hm : @Measurable (J → (i : ℕ) → E i) _ (⨆ n, S n) MeasurableSpace.pi id := by
      refine measurablePiFrom (⨆ n, S n) fun j => measurablePiFrom (⨆ n, S n) fun i => ?_
      let a : Fin (i + 1) := ⟨i, Nat.lt_succ_self _⟩
      have h := (measurable_pi_apply a).comp ((measurable_pi_apply j).comp
        (comap_measurable (R (i + 1))))
      exact h.mono (le_iSup S (i + 1)) le_rfl
    simpa only [MeasurableSpace.comap_id] using hm.comap_le

private theorem fullBlock {E : ℕ → Type*} [∀ i, MeasurableSpace (E i)]
    (ν : ProcessLaw ((i : ℕ) → E i)) {G : MeasurableSpace (Path ((i : ℕ) → E i))}
    (hG : G ≤ @completedField _ MeasurableSpace.pi (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi ν) MeasurableSpace.pi)
    {K : Path ((i : ℕ) → E i) → Path (ProbabilityMeasure ((i : ℕ) → E i))}
    (hK : Measurable[G] K)
    (J : Finset ℤ)
    (h : ∀ n, @IsConditionalLaw _ _ MeasurableSpace.pi _ (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi ν) G
      (fun x (j : J) => restrictLetter n (x j))
      (finiteKernelProduct (fun x j => (K x j).map (restrictLetter n)) J)) :
    @IsConditionalLaw _ _ MeasurableSpace.pi _ (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi ν) G
      (fun x (j : J) => x j) (finiteKernelProduct K J) := by
  letI : MeasurableSpace (Path ((i : ℕ) → E i)) := MeasurableSpace.pi
  let P : Measure (Path ((i : ℕ) → E i)) := ν
  let Ωc := NullMeasurableSpace (Path ((i : ℕ) → E i)) P
  let V (x : Ωc) (j : J) := x j
  let L := finiteKernelProduct K J
  have hL : Measurable[G] L := @measurableFiniteProduct _ _ G _ _ hK J
  refine ⟨hL, fun s hs t ht => ?_⟩
  let t₀ : Set Ωc := t
  let M : Measure Ωc := P.completion.restrict t₀
  let g (x : Ωc) : Measure (J → (i : ℕ) → E i) := L x
  have hg : AEMeasurable g M := (measurable_subtype_coe.comp (hL.mono hG le_rfl)).aemeasurable
  have hV : Measurable V := fun _ hs =>
    (measurable_pi_iff.mpr fun j : J => measurable_pi_apply (j : ℤ)) hs |>.nullMeasurableSet
  haveI : IsFiniteMeasure P.completion := ⟨by
    change P univ < ⊤
    exact measure_lt_top (ν : Measure (Path ((i : ℕ) → E i))) univ⟩
  haveI : IsFiniteMeasure M := inferInstanceAs (IsFiniteMeasure (P.completion.restrict t₀))
  haveI : IsFiniteMeasure (M.map V) := ⟨by
    rw [Measure.map_apply hV .univ, preimage_univ]
    exact measure_lt_top M _⟩
  have he : M.map V = M.bind g := by
    let R (n : ℕ) (x : J → (i : ℕ) → E i) (j : J) := restrictLetter n (x j)
    let F (n : ℕ) := MeasurableSpace.comap (R n) inferInstance
    have hgen : (⨆ n, F n) = (inferInstance : MeasurableSpace (J → (i : ℕ) → E i)) :=
      prefixBlockGenerates J
    have hmono : Monotone F := by
      intro n m hnm
      rintro s ⟨v, hv, rfl⟩
      have hf : Measurable (fun (x : J → Prefix E m) j => truncateLetter hnm (x j)) :=
        measurable_pi_iff.mpr fun j => (truncateMeasurable hnm).comp (measurable_pi_apply j)
      exact ⟨_, hf hv, rfl⟩
    have hRM (n : ℕ) : Measurable (R n) :=
      measurable_pi_iff.mpr fun j => (restrictMeasurable n).comp (measurable_pi_apply j)
    refine Measure.ext fun s hs => measuresAgreeOnJoin F hmono hgen.le
      (fun n t' ht' => ?_) (hgen.ge _ hs)
    obtain ⟨a, ha, rfl⟩ := ht'
    rw [Measure.map_apply hV (hRM n ha), Measure.bind_apply (hRM n ha) hg]
    dsimp only [M]
    rw [Measure.restrict_apply (hV (hRM n ha)), inter_comm]
    have hmass (x : Ωc) :
        g x (R n ⁻¹' a) = (finiteKernelProduct
          (fun (y : Ωc) j => (K y j).map (restrictLetter n)) J x : Measure _) a := by
      let y : Path ((i : ℕ) → E i) := x
      change (L y : Measure _) (R n ⁻¹' a) =
        (finiteKernelProduct (fun x j => (K x j).map (restrictLetter n)) J y : Measure _) a
      have he := product_map K J (restrictMeasurable n) y
      calc
        _ = ((L y).map (R n) : Measure _) a :=
          (Measure.map_apply (hRM n) ha).symm
        _ = _ := congrArg (fun p : ProbabilityMeasure (J → Prefix E n) =>
          (p : Measure _) a) he
    simp only [hmass]
    exact ((h n).2 a ha t ht).symm
  have he' := congrArg (fun m : Measure (J → (i : ℕ) → E i) => m s) he
  rw [Measure.map_apply hV hs, Measure.bind_apply hs hg] at he'
  dsimp only [M] at he'
  rw [Measure.restrict_apply (hV hs), inter_comm] at he'
  exact he'.symm

private theorem massBackground {E : ℕ → Type u} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)] (ν : ProcessLaw ((i : ℕ) → E i))
    (hν : Stationary ν)
    (B : Path ((i : ℕ) → E i) → Path ((n : ℕ) → ProbabilityMeasure (Prefix E n)))
    (hB : Measurable B)
    (he : ∀ᵐ x ∂(ν : Measure _), B (shift x) = shift (B x))
    (hz : processEntropy (ν.map B) = 0) :
    ∃ (A : Type u) (mA : MeasurableSpace A) (_ : @StandardBorelSpace A mA)
      (C : Path ((i : ℕ) → E i) → Path A),
      Measurable C ∧ Stationary (ν.map (fun x => pairPaths (C x) x)) ∧
      processEntropy (ν.map C) = 0 ∧
      observedField (ν : Measure _) C univ = observedField (ν : Measure _) B univ := by
  letI (n : ℕ) : Countable (KernelTests (Prefix E n)) := (testCountable _).to_subtype
  let A := (n : ℕ) → KernelTests (Prefix E n) → ℝ≥0∞
  let f (p : (n : ℕ) → ProbabilityMeasure (Prefix E n)) : A :=
    fun n => massVector (p n)
  have hf : Measurable f := measurable_pi_iff.mpr fun n =>
    measurable_massVector.comp (measurable_pi_apply n)
  let C (x : Path ((i : ℕ) → E i)) (j : ℤ) := f (B x j)
  have hC : Measurable C :=
    measurable_pi_iff.mpr fun j => hf.comp ((measurable_pi_apply j).comp hB)
  have hCe : ∀ᵐ x ∂(ν : Measure _), C (shift x) = shift (C x) := by
    filter_upwards [he] with x hx
    exact congrArg (fun z j => f (z j)) hx
  refine ⟨A, inferInstance, inferInstance, C, hC, stationary_map hν
    (measurable_pairPaths hC measurable_id) (hCe.mono fun x hx => ?_), ?_, ?_⟩
  · change pairPaths (C (shift x)) (shift x) = pairPaths (shift (C x)) (shift x)
    rw [hx]
  · have hg : Measurable (fun x : Path ((n : ℕ) → ProbabilityMeasure (Prefix E n)) =>
        fun j => f (x j)) := measurable_pi_iff.mpr fun j => hf.comp (measurable_pi_apply j)
    rw [← show (ν.map B).map (fun x j => f (x j)) = ν.map C from probMap_comp ν hB hg]
    exact le_antisymm ((ComplexShiftLimits.processEntropyFactorLe _ (stationary_map hν hB he)
      _ hg (Eventually.of_forall fun _ => rfl)).trans_eq hz) bot_le
  · have hc := measurableObservedAll (ν : Measure _) C
    have hb := measurableObservedAll (ν : Measure _) B
    apply le_antisymm
    · apply observedAll_le
      · rw [observed_all]
        exact completed_idem _ _
      · exact measurablePiFrom (observedField (ν : Measure _) B univ) fun j =>
          hf.comp ((measurable_pi_apply j).comp hb)
    · apply observedAll_le
      · rw [observed_all]
        exact completed_idem _ _
      · refine measurablePiFrom (observedField (ν : Measure _) C univ) (f := B) fun j =>
          measurablePiFrom (observedField (ν : Measure _) C univ)
            (f := fun x => B x j) fun n => ?_
        let M (x : Path ((i : ℕ) → E i)) : Measure (Prefix E n) := B x j n
        letI : ∀ x, IsProbabilityMeasure (M x) := fun x => (B x j n).prop
        apply Measurable.subtype_mk
        refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (μ := M)
          (testGenerate (Prefix E n)).symm (testPi _) ?_
        intro s hs
        exact (measurable_pi_apply (⟨s, hs⟩ : KernelTests (Prefix E n))).comp
          ((measurable_pi_apply n).comp ((measurable_pi_apply j).comp hc))


/-- Conditional products on all finite prefixes give a conditional product
representation of the full countable vector. -/
theorem prefixProduct : PrefixProduct := by
  classical
  intro E _ _ ν hν h
  choose k hk using fun n => observedKernel_exists (ν.map (prefixPath n)) (h n)
  let P : Measure (Path ((i : ℕ) → E i)) := ν
  let B := prefixKernels k
  have hB : Measurable B :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun n =>
      (measurable_pi_apply j).comp ((measurableObservedKernel (hk n)).comp (prefixMeasurable n))
  obtain ⟨he, hz, hc⟩ := prefixIntrinsic ν h k hk
  have heB : ∀ᵐ x ∂P, B (shift x) = shift (B x) := by
    have hh (n : ℕ) : ∀ᵐ x ∂P, k n (shift (prefixPath n x)) = shift (k n (prefixPath n x)) :=
      ae_of_ae_map (prefixMeasurable (E := E) n).aemeasurable (he n)
    filter_upwards [ae_all_iff.mpr hh] with x hx
    exact funext fun j => funext fun n => congrFun (hx n) j
  have hBJ := stationary_map hν (measurable_pairPaths hB measurable_id)
    (heB.mono fun x hx => by
      change pairPaths (B (shift x)) (shift x) = pairPaths (shift (B x)) (shift x)
      rw [hx])
  have hzB : processEntropy (ν.map B) = 0 := by
    apply ComplexShiftLimits.processEntropyJoiningZero _ (stationary_map hν hB heB)
    intro n
    have hf : Measurable (componentPath (E := fun n => ProbabilityMeasure (Prefix E n)) n) :=
      measurable_pi_iff.mpr fun j => (measurable_pi_apply n).comp (measurable_pi_apply j)
    change processEntropy ((ν.map B).map (componentPath n)) = 0
    rw [probMap_comp ν hB hf]
    exact (congrArg processEntropy (probMap_comp ν (prefixMeasurable n)
      (measurableObservedKernel (hk n)))).symm ▸ hz n
  obtain ⟨A, mA, hA, C, hC, hCJ, hzC, hCG⟩ := massBackground ν hν B hB heB hzB
  letI := mA
  letI := hA
  obtain ⟨l, _, hl⟩ := RecoveryBridge.siteVersions ν C id hC measurable_id
  let K := l ∘ C
  have hsite (j : ℤ) : IsConditionalLaw P (observedField P B univ)
      (fun x => x j) (fun x => K x j) := by
    rw [← hCG]
    exact hl j
  have hjoined (n : ℕ) (J : Finset ℤ) := joinedBlock ν k hk hc n J
  have hpj (n : ℕ) : ∀ᵐ x ∂P, ∀ j, (K x j).map (restrictLetter n) = B x j n := by
    refine ae_all_iff.mpr fun j => ?_
    exact RecoveryBridge.conditionalLawUnique ν _ (observed_le_completion hB univ) _ _ _
      (conditionalLaw_map (hsite j) (restrictMeasurable n)) (conditionalLaw_eval j (hjoined n {j}))
  have hprod : RecoveryBridgeSpecs.RealizationProduct P B id K := by
    refine ⟨hsite, fun J => fullBlock ν (observed_le_completion hB univ)
      (measurablePiFrom (observedField P B univ) fun j => (hsite j).1) J fun n => ?_⟩
    have ha : finiteKernelProduct (fun x j => B x j n) J =ᵐ[P]
        finiteKernelProduct (fun x j => (K x j).map (restrictLetter n)) J := by
      filter_upwards [hpj n] with x hx
      unfold finiteKernelProduct
      congr 2
      funext j
      exact congrArg ProbabilityMeasure.toMeasure (hx j).symm
    change IsConditionalLaw P (observedField P B univ) _ _
    rw [observed_all]
    have hj := hjoined n J
    rw [observed_all] at hj
    exact conditionalCongr hj ha
  have hprodC : RecoveryBridgeSpecs.RealizationProduct P C id K := by
    unfold RecoveryBridgeSpecs.RealizationProduct
    rw [hCG]
    exact hprod
  have hfull : ConditionalLawSpec.hasConditionalProductValue ν := by
    let μ := ν.map (fun x => pairPaths (C x) (id x))
    obtain ⟨a, _, _, ha⟩ :=
      (RecoveryBridge.realizationRecovery ν C id hC measurable_id K).mp ⟨hCJ, hzC, hprodC⟩
    refine ⟨A, mA, hA, μ, fun x => a (fun i => (x i).1), ?_, ?_⟩
    · have hm := probMap_comp ν (measurable_pairPaths hC measurable_id)
          (measurable_pi_iff.mpr fun j => measurable_snd.comp (measurable_pi_apply j))
      exact hm.trans (ProbabilityMeasure.toMeasure_injective Measure.map_id)
    · exact (RecoveryBridge.joiningRecovery μ _).mpr ha
  refine ⟨k, K, hk, hB, hc, hBJ, hzB, hjoined, hprod, hpj, ?_, hfull⟩
  intro n j ι _ F _ g hg hp
  filter_upwards [hpj n, hp] with x hx hy
  have hgm : Measurable (fun (a : Prefix E n) (i : ι) => g i a) :=
    measurable_pi_iff.mpr hg
  have hl := probMap_comp (K x j) (restrictMeasurable n) hgm
  rw [hx j] at hl
  change ((((K x j).map ((fun a i => g i a) ∘ restrictLetter n)) :
    ProbabilityMeasure ((i : ι) → F i)) : Measure ((i : ι) → F i)) = _
  rw [← hl, hy]
  congr 1
  funext i
  rw [← probMap_comp (K x j) (restrictMeasurable n) (hg i), hx j]


end

end ArithmeticShiftLaws.PrefixProduct
