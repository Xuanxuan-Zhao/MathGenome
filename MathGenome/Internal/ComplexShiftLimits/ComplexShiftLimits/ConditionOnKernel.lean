import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionOnKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EntropyFactors
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.WithDensity

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

namespace ComplexShiftLimits.ConditionOnKernel

open EntropySpec
open ComplexShiftLimits.ConditionOnKernel.Specs (pathProduct subfamilyProduct)
open ShiftLimits.ProcessSpec (Path ProcessLaw Stationary firstProcessMarginal)
open ShiftLimits.EntropySpec (symbolCoding pathCoding shiftEntropy)

noncomputable section

open private translate measurePreserving_translate
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

private theorem completed_mono {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {G H : MeasurableSpace Ω} (h : G ≤ H) : @completedField Ω mΩ P G ≤ @completedField Ω mΩ P H :=
  fun _ ⟨t, ht, he⟩ => ⟨t, h t ht, he⟩

private theorem completed_idem {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (G : MeasurableSpace Ω) :
    @completedField Ω mΩ P (@completedField Ω mΩ P G) = @completedField Ω mΩ P G :=
  le_antisymm (fun _ ⟨_, ⟨v, hv, ev⟩, et⟩ => ⟨v, hv, et.trans ev⟩)
    le_eventuallyMeasurableSpace

private theorem measurable_probEval {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {K : Ω → ProbabilityMeasure E} (hK : Measurable K) {s : Set E} (hs : MeasurableSet s) :
    Measurable (fun x => (K x : Measure E) s) :=
  (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hK)

private theorem measurable_infiniteProduct {Ω ι : Type*} {D : ι → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (D i)] {k : ∀ i, Ω → ProbabilityMeasure (D i)}
    (hk : ∀ i, Measurable (k i)) :
    Measurable (fun x => (⟨Measure.infinitePi (fun i => (k i x : Measure (D i))),
      inferInstance⟩ : ProbabilityMeasure (∀ i, D i))) := by
  apply Measurable.subtype_mk
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro s hs
  obtain ⟨J, t, ht, rfl⟩ := (mem_measurableCylinders s).1 hs
  simp only [Measure.infinitePi_cylinder _ ht]
  suffices hm : Measurable (fun x => Measure.pi (fun i : J => (k i x : Measure (D i)))) from
    (Measure.measurable_coe ht).comp hm
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨v, hv, rfl⟩
    have hm : ∀ i, MeasurableSet (v i) := fun i => hv i (mem_univ i)
    simp only [Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ => measurable_probEval (hk i) (hm i)

variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]

private abbrev background (x : Path (A × E)) : Path A := fun i => (x i).1
private abbrev observation (x : Path (A × E)) : Path E := fun i => (x i).2

private theorem measurable_observation : Measurable (observation : Path (A × E) → Path E) :=
  ShiftLimits.measurable_symbolCoding measurable_snd

private theorem measurable_background : Measurable (background : Path (A × E) → Path A) :=
  ShiftLimits.measurable_symbolCoding measurable_fst

private theorem observed_le_completion {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} {X : Ω → Path D} (hX : Measurable X) (I : Set ℤ) :
    observedField P X I ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
  completed_mono ((measurable_pi_iff.2 fun i : I => (measurable_pi_apply (i : ℤ)).comp hX).comap_le)

private theorem measurable_kernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K : Ω → Path (ProbabilityMeasure E)) :
    Measurable[kernelField P K] K := by
  let F (x : Ω) (i : (univ : Set ℤ)) : ProbabilityMeasure E := K x i
  have hF : Measurable[MeasurableSpace.comap F MeasurableSpace.pi] F :=
    Measurable.of_comap_le le_rfl
  refine (@measurable_pi_iff Ω ℤ (fun _ => ProbabilityMeasure E) (kernelField P K) _ K).2 ?_
  intro i
  exact
    ((measurable_pi_apply (⟨i, mem_univ i⟩ : (univ : Set ℤ))).comp hF).mono
      le_eventuallyMeasurableSpace le_rfl

variable [StandardBorelSpace A] [StandardBorelSpace E]

private theorem kernel_le_background (μ : ProcessLaw (A × E))
    (K : Path (A × E) → Path (ProbabilityMeasure E)) (h : RecoveryHypotheses μ K) :
    kernelField (μ : Measure _) K ≤ observedField (μ : Measure _) background univ := by
  refine (completed_mono ?_).trans (le_of_eq (completed_idem _ _))
  have hm : Measurable[observedField (μ : Measure (Path (A × E))) background univ]
      (fun x (i : (univ : Set ℤ)) => K x i) := by
    refine (@measurable_pi_iff (Path (A × E)) (univ : Set ℤ) _
      (observedField (μ : Measure (Path (A × E))) background univ) _ _).2 ?_
    intro i
    exact (measurable_pi_apply (i : ℤ)).comp h.2.2.1
  exact hm.comap_le

theorem conditionalPath : Specs.conditionalPath := by
  intro A E _ _ _ _ μ K h
  let P : Measure (Path (A × E)) := μ
  have hG : kernelField P K ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace _ P)) :=
    (kernel_le_background μ K h).trans (observed_le_completion measurable_background univ)
  have hp : Measurable[kernelField P K] (pathProduct K) :=
    @measurable_infiniteProduct _ ℤ (fun _ => E) (kernelField P K) _ _
      fun i => (measurable_pi_apply i).comp (measurable_kernel P K)
  refine ⟨hp, fun s hs t ht => ?_⟩
  let t₀ : Set (NullMeasurableSpace (Path (A × E)) P) := t
  let Q : Measure (NullMeasurableSpace (Path (A × E)) P) := P.completion.restrict t₀
  have hrestrict {u : Set (NullMeasurableSpace (Path (A × E)) P)}
      (hu : MeasurableSet u) : Q u = P.completion (t₀ ∩ u) :=
    (Measure.restrict_apply hu).trans (congrArg _ (inter_comm _ _))
  let g : NullMeasurableSpace (Path (A × E)) P → Measure (Path E) :=
    fun x => pathProduct K x
  let X : NullMeasurableSpace (Path (A × E)) P → Path E := observation
  have hX : @Measurable (NullMeasurableSpace (Path (A × E)) P) (Path E)
      (NullMeasurableSpace.instMeasurableSpace (μ := P)) _ X :=
    fun _ hs => (measurable_observation hs).nullMeasurableSet (μ := P)
  have hk : AEMeasurable g Q :=
    (Measurable.comp measurable_subtype_coe
      (hp.mono hG le_rfl : @Measurable (NullMeasurableSpace (Path (A × E)) P) _
        (NullMeasurableSpace.instMeasurableSpace (μ := P)) _ (pathProduct K))).aemeasurable
  have hQfin : IsFiniteMeasure Q :=
    ⟨(Measure.restrict_le_self (μ := P.completion) (s := t₀) univ).trans_lt
      ((Measure.completion_apply P univ).trans_lt (measure_lt_top P univ))⟩
  have hmeas : Q.bind g = Q.map X := by
    symm
    have hmapfin : IsFiniteMeasure (Q.map X) := ⟨by
      rw [Measure.map_apply hX .univ, preimage_univ]
      exact measure_lt_top Q _⟩
    refine ext_of_generate_finite (measurableCylinders fun _ : ℤ => E)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
    · intro c hc
      obtain ⟨J, v, hv, rfl⟩ := (mem_measurableCylinders c).1 hc
      rw [Measure.bind_apply hv.cylinder hk, Measure.map_apply hX hv.cylinder,
        hrestrict (hX hv.cylinder)]
      symm
      have hcyl (x : NullMeasurableSpace (Path (A × E)) P) :
          g x (cylinder J v) = (finiteKernelProduct K J x : Measure (J → E)) v :=
        Measure.infinitePi_cylinder (fun i : ℤ => (K x i : Measure E)) (s := J) hv
      simp only [hcyl]
      exact (h.2.2.2.2 J).2 v hv t (kernel_le_background μ K h t ht)
    · rw [Measure.bind_apply MeasurableSet.univ hk, Measure.map_apply hX MeasurableSet.univ]
      simp [g]
  have heq := congrArg (fun m : Measure (Path E) => m s) hmeas
  rwa [Measure.bind_apply hs hk, Measure.map_apply hX hs,
    hrestrict (hX hs)] at heq

private theorem conditionalLaw_map {Ω D F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace F] {P : Measure Ω} {G : MeasurableSpace Ω} {Y : Ω → D}
    {k : Ω → ProbabilityMeasure D} (h : @IsConditionalLaw Ω D mΩ _ P G Y k)
    {f : D → F} (hf : Measurable f) :
    @IsConditionalLaw Ω F mΩ _ P G (f ∘ Y) (fun x => (k x).map f) := by
  refine ⟨?_, fun s hs t ht => ?_⟩
  · apply Measurable.subtype_mk
    exact (Measure.measurable_map f hf).comp (measurable_subtype_coe.comp h.1)
  · change (∫⁻ x in t, (((k x).map f : ProbabilityMeasure F) : Measure F) s ∂P.completion) =
      P.completion (t ∩ Y ⁻¹' (f ⁻¹' s))
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hs]
      using h.2 (f ⁻¹' s) (hf hs) t ht

theorem conditionalDisjoint : Specs.conditionalDisjoint := by
  intro A E _ _ _ _ μ K h I J hIJ
  let f : Path E → (I → E) × (J → E) := fun x => (I.domRestrict x, J.domRestrict x)
  have hI : Measurable (I.domRestrict : Path E → I → E) := by fun_prop
  have hJ : Measurable (J.domRestrict : Path E → J → E) := by fun_prop
  have heq : (fun x => (pathProduct K x).map f) =
      (fun x => (⟨(subfamilyProduct K I x : Measure _).prod (subfamilyProduct K J x),
        inferInstance⟩ : ProbabilityMeasure _)) := by
    funext x
    apply Subtype.ext
    let q : ℤ → Measure E := fun i => K x i
    change (Measure.infinitePi q).map f = _
    have hind := (iIndepFun_infinitePi (P := q) (X := fun _ y => y) (fun _ => measurable_id))
      |>.indepFun_set I J hIJ (fun i => measurable_pi_apply i)
    rw [hind.map_prod_eq_prod_map_map hI.aemeasurable hJ.aemeasurable, Measure.infinitePi_map_restrict',
      Measure.infinitePi_map_restrict']
    rfl
  change IsConditionalLaw (μ : Measure (Path (A × E))) _ (f ∘ observation) _
  rw [← heq]
  exact conditionalLaw_map (conditionalPath μ K h) (hI.prodMk hJ)

private theorem sup_eq_generate_inter {Ω : Type*} (G H : MeasurableSpace Ω) :
    G ⊔ H = MeasurableSpace.generateFrom
      {t : Set Ω | ∃ u v, MeasurableSet[G] u ∧ MeasurableSet[H] v ∧ t = u ∩ v} := by
  apply le_antisymm
  · exact sup_le (fun u hu => MeasurableSpace.measurableSet_generateFrom
      ⟨u, univ, hu, MeasurableSet.univ, (inter_univ _).symm⟩)
      (fun v hv => MeasurableSpace.measurableSet_generateFrom
        ⟨univ, v, MeasurableSet.univ, hv, (univ_inter _).symm⟩)
  · exact MeasurableSpace.generateFrom_le (by
      rintro _ ⟨u, v, hu, hv, rfl⟩
      exact (show MeasurableSet[G ⊔ H] u from (le_sup_left : G ≤ G ⊔ H) u hu).inter
        (show MeasurableSet[G ⊔ H] v from (le_sup_right : H ≤ G ⊔ H) v hv))

/-- An integral identity on the smaller field allows multiplication by
any nonnegative test measurable in that field. -/
private theorem weighted_restriction {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Measure Ω) {G : MeasurableSpace Ω} (hG : G ≤ m)
    {q p : Ω → ℝ≥0∞} (hq : @Measurable Ω ℝ≥0∞ m _ q) (hp : Measurable[G] p)
    {B : Set Ω} (heq : ∀ u, MeasurableSet[G] u →
      (∫⁻ x in u, q x ∂M) = M (u ∩ B))
    {u : Set Ω} (hu : MeasurableSet[G] u) :
    (∫⁻ x in u, q x * p x ∂M) = ∫⁻ x in u ∩ B, p x ∂M := by
  have htrim : (M.withDensity q).trim hG = (M.restrict B).trim hG := by
    apply Measure.ext
    intro v hv
    rw [trim_measurableSet_eq _ hv, trim_measurableSet_eq _ hv,
      withDensity_apply _ (hG v hv), Measure.restrict_apply (hG v hv), heq v hv]
  calc
    (∫⁻ x in u, q x * p x ∂M) = ∫⁻ x in u, p x ∂M.withDensity q :=
      (setLIntegral_withDensity_eq_setLIntegral_mul M hq (hp.mono hG le_rfl) (hG u hu)).symm
    _ = ∫⁻ x in u, p x ∂(M.withDensity q).trim hG := (setLIntegral_trim hG hp hu).symm
    _ = ∫⁻ x in u, p x ∂(M.restrict B).trim hG := by rw [htrim]
    _ = ∫⁻ x in u, p x ∂M.restrict B := setLIntegral_trim hG hp hu
    _ = ∫⁻ x in u ∩ B, p x ∂M := by rw [Measure.restrict_restrict (hG u hu)]

private theorem conditionalProduct_outside {Ω D F : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace D] [MeasurableSpace F] (M : Measure Ω) [IsFiniteMeasure M]
    {G H : MeasurableSpace Ω} (hG : G ≤ m) (hH : H ≤ m)
    {Y : Ω → D} {V : Ω → F} (hV : @Measurable Ω F m _ V)
    {k : Ω → ProbabilityMeasure D} {l : Ω → ProbabilityMeasure F}
    (hk : Measurable[G] k) (hl : Measurable[G] l)
    (hrepr : ∀ v, MeasurableSet[H] v → ∃ b, MeasurableSet b ∧ v =ᵐ[M] V ⁻¹' b)
    (hprod : ∀ s, MeasurableSet s → ∀ b, MeasurableSet b → ∀ u, MeasurableSet[G] u →
      (∫⁻ x in u, (k x : Measure D) s * (l x : Measure F) b ∂M) =
        M (u ∩ (Y ⁻¹' s ∩ V ⁻¹' b))) :
    ∀ s, MeasurableSet s → ∀ t, MeasurableSet[G ⊔ H] t →
      (∫⁻ x in t, (k x : Measure D) s ∂M) = M (t ∩ Y ⁻¹' s) := by
  intro s hs t ht
  let p (x : Ω) := (k x : Measure D) s
  have hp : Measurable[G] p := @measurable_probEval Ω D G _ k hk s hs
  have hfin : IsFiniteMeasure (M.withDensity p) :=
    isFiniteMeasure_withDensity <| ne_top_of_le_ne_top (by simp)
      (lintegral_mono (g := fun _ => 1) fun x => prob_le_one)
  have heq (u v : Set Ω) (hu : MeasurableSet[G] u) (hv : MeasurableSet[H] v) :
      (M.withDensity p) (u ∩ v) = (M.restrict (Y ⁻¹' s)) (u ∩ v) := by
    obtain ⟨b, hb, heb⟩ := hrepr v hv
    let B := V ⁻¹' b
    have huB : MeasurableSet[m] (u ∩ B) := (hG u hu).inter (hV hb)
    have huv : u ∩ v =ᵐ[M] u ∩ B := EventuallyEqSet.inter .rfl heb
    have hq : @Measurable Ω ℝ≥0∞ m _ (fun x => (l x : Measure F) b) :=
      (@measurable_probEval Ω F G _ l hl b hb).mono hG le_rfl
    rw [measure_congr (huv.filter_mono (withDensity_absolutelyContinuous M p).ae_le),
      measure_congr (huv.filter_mono (Measure.restrict_le_self.absolutelyContinuous).ae_le),
      withDensity_apply _ huB, Measure.restrict_apply huB]
    rw [← weighted_restriction (m := m) M hG hq hp (B := B) (fun w hw => by
      simpa using hprod univ MeasurableSet.univ b hb w hw) hu]
    simpa only [p, mul_comm, inter_comm (Y ⁻¹' s) B, B, inter_assoc] using hprod s hs b hb u hu
  let C := {t : Set Ω | ∃ u v, MeasurableSet[G] u ∧ MeasurableSet[H] v ∧ t = u ∩ v}
  have hC : IsPiSystem C := by
    rintro _ ⟨u, v, hu, hv, rfl⟩ _ ⟨u', v', hu', hv', rfl⟩ _
    exact ⟨u ∩ u', v ∩ v', hu.inter hu', hv.inter hv', by ac_rfl⟩
  have ht' : @MeasurableSet Ω m t := sup_le hG hH t ht
  rw [← withDensity_apply p ht', ← Measure.restrict_apply ht']
  exact ext_on_measurableSpace_of_generate_finite m C
    (fun _ ⟨u, v, hu, hv, h⟩ => h ▸ heq u v hu hv) (sup_le hG hH)
    (sup_eq_generate_inter G H) hC (by simpa using heq univ univ .univ .univ) ht

theorem conditionalBlockOutside : Specs.conditionalBlockOutside := by
  intro A E _ _ _ _ μ K h J I hJI
  let P : Measure (Path (A × E)) := μ
  have hg : kernelField P K ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace _ P)) :=
    (kernel_le_background μ K h).trans (observed_le_completion measurable_background univ)
  have hi := observed_le_completion (P := P) measurable_observation I
  have hd := conditionalDisjoint μ K h (↑J) I hJI
  have heq (x : Path (A × E)) : subfamilyProduct K (↑J) x = finiteKernelProduct K J x :=
    Subtype.ext (Measure.infinitePi_eq_pi _)
  have hK := measurable_kernel P K
  have hJ : Measurable[kernelField P K] (finiteKernelProduct K J) := by
    rw [← funext heq]
    exact @measurable_infiniteProduct _ (↑J : Set ℤ) (fun _ => E) (kernelField P K) _ _
      (fun i => (measurable_pi_apply (i : ℤ)).comp hK)
  have hI : Measurable[kernelField P K] (subfamilyProduct K I) :=
    @measurable_infiniteProduct _ I (fun _ => E) (kernelField P K) _ _
      (fun i => (measurable_pi_apply (i : ℤ)).comp hK)
  refine ⟨hJ.mono le_sup_left le_rfl, ?_⟩
  let M : Measure (NullMeasurableSpace (Path (A × E)) P) := completedLaw μ
  have hoc : @Measurable (NullMeasurableSpace (Path (A × E)) P) (Path E)
      (NullMeasurableSpace.instMeasurableSpace (μ := P)) _ observation :=
    fun _ hs => (measurable_observation hs).nullMeasurableSet (μ := P)
  have hobsI : Measurable (I.domRestrict : Path E → I → E) := by fun_prop
  refine @conditionalProduct_outside (NullMeasurableSpace (Path (A × E)) P) _ _
    (NullMeasurableSpace.instMeasurableSpace (μ := P)) _ _ M _ _ _ hg hi
    _ _ (hobsI.comp hoc) _ _ hJ hI ?_ ?_
  · rintro v ⟨t, ht, hvt⟩
    obtain ⟨b, hb, rfl⟩ := ht
    exact ⟨b, hb, hvt⟩
  · intro s hs b hb u hu
    have hh := hd.2 (s ×ˢ b) (hs.prod hb) u hu
    change (∫⁻ x in u, ((subfamilyProduct K (↑J) x : Measure _).prod
      (subfamilyProduct K I x : Measure _)) (s ×ˢ b) ∂M) =
      M (u ∩ ((↑J : Set ℤ).domRestrict ∘ observation ⁻¹' s ∩ I.domRestrict ∘ observation ⁻¹' b)) at hh
    have heqc (x : NullMeasurableSpace (Path (A × E)) P) :
        subfamilyProduct K (↑J) x = finiteKernelProduct K J x := heq x
    change _ = M (u ∩
      ((↑J : Set ℤ).domRestrict ∘ observation ⁻¹' s ∩ I.domRestrict ∘ observation ⁻¹' b))
    simpa only [Measure.prod_prod, heqc] using hh

private theorem preserving_completion {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T P P) :
    @MeasurePreserving (NullMeasurableSpace Ω P) (NullMeasurableSpace Ω P)
      _ _ T P.completion P.completion := by
  have hTc : @Measurable (NullMeasurableSpace Ω P) (NullMeasurableSpace Ω P)
      _ _ T := fun _ hs => NullMeasurableSet.preimage hs hT.quasiMeasurePreserving
  refine ⟨hTc, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hTc hs]
  exact hT.measure_preimage hs

private theorem map_completion {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) {f : Ω → D} (hf : Measurable f) :
    @Measure.map (NullMeasurableSpace Ω P) D _ _ f P.completion = P.map f := by
  have hfc : @Measurable (NullMeasurableSpace Ω P) D _ _ f :=
    fun _ hs => (hf hs).nullMeasurableSet (μ := P)
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hfc hs, Measure.map_apply hf hs]
  rfl

omit [StandardBorelSpace A] [StandardBorelSpace E] in
private theorem finite_background_version {b : ℕ+} (μ : ProcessLaw (A × E))
    {f : Path (A × E) → Fin (b : ℕ)}
    (hf : Measurable[observedField (μ : Measure (Path (A × E))) background univ] f) :
    ∃ R : Path A → Fin (b : ℕ), Measurable R ∧
      f =ᵐ[(μ : Measure (Path (A × E)))] R ∘ background := by
  classical
  let B := Fin (b : ℕ)
  have : Nonempty B := ⟨⟨0, b.pos⟩⟩
  have hsets (i : B) : ∃ S : Set ((↑(univ : Set ℤ)) → A), MeasurableSet S ∧
      f ⁻¹' {i} =ᵐ[(μ : Measure (Path (A × E)))] (fun x (j : (univ : Set ℤ)) =>
        background x j) ⁻¹' S := by
    obtain ⟨t, ⟨S, hS, rfl⟩, heq⟩ := hf (measurableSet_singleton i)
    exact ⟨S, hS, heq⟩
  choose S hS hEq using hsets
  let code (i : B) (j : B) := decide (i = j)
  have hcode : Function.Injective code := by
    intro i j he
    simpa [code, eq_comm] using (congrFun he i).symm
  let R (x : Path A) := Function.invFun code (fun j => decide ((fun i : (univ : Set ℤ) =>
    x i) ∈ S j))
  have hm : Measurable R := (measurable_of_finite (Function.invFun code)).comp
    (measurable_pi_iff.2 fun j => measurable_to_bool (by
      have hres : Measurable (fun (x : Path A) (i : (univ : Set ℤ)) => x i) :=
        measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℤ)
      convert (hS j).preimage hres using 1
      ext x
      simp))
  refine ⟨R, hm, ?_⟩
  filter_upwards [ae_all_iff.2 hEq] with x hx
  change f x = R (background x)
  have he : (fun j => decide ((fun i : (univ : Set ℤ) => background x i) ∈ S j)) = code (f x) := by
    funext j
    simp only [code, decide_eq_decide]
    exact (Iff.of_eq (hx j)).symm
  exact (congrArg (Function.invFun code) he |>.trans
    (Function.leftInverse_invFun hcode (f x))).symm

private theorem kernel_equivariant_translate (μ : ProcessLaw (A × E))
    (K : Path (A × E) → Path (ProbabilityMeasure E)) (h : RecoveryHypotheses μ K) :
    ∀ᵐ x ∂(μ : Measure (Path (A × E))), ∀ i : ℤ, K (translate i x) = translate i (K x) := by
  have hshift : ∀ᵐ x ∂(μ : Measure (Path (A × E))), ∀ i : ℤ,
      K (ShiftSpec.shift (translate i x)) = ShiftSpec.shift (K (translate i x)) :=
    ae_all_iff.2 fun i => (measurePreserving_translate μ h.1 i).quasiMeasurePreserving.ae h.2.2.2.1
  filter_upwards [hshift] with x hx i
  have hstep (j : ℤ) : K (translate (j + 1) x) = ShiftSpec.shift (K (translate j x)) := by
    have eq : ShiftSpec.shift (translate j x) = translate (j + 1) x := by
      funext l
      change x (l + 1 + j) = x (l + (j + 1))
      congr 1
      omega
    rw [← eq, hx]
  induction i using Int.induction_on with
  | zero =>
    have hid (y : Path (A × E)) : translate 0 y = y := by funext j; exact congrArg y (add_zero j)
    rw [hid]
    funext j
    exact congrArg (K x) (add_zero j).symm
  | succ n ih =>
    rw [hstep, ih]
    funext j
    change K x (j + 1 + n) = K x (j + (n + 1))
    congr 1
    omega
  | pred n ih =>
    funext j
    have he := congrFun (hstep (-(n : ℤ) - 1)) (j - 1)
    have h₁ : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
    have h₂ : j - 1 + 1 = j := by omega
    change K (translate (-(n : ℤ) - 1 + 1) x) (j - 1) =
      K (translate (-(n : ℤ) - 1) x) (j - 1 + 1) at he
    rw [h₁, h₂, ih] at he
    exact he.symm.trans (congrArg (K x) (by omega))

theorem stationaryZero : Specs.stationaryZero := by
  intro A E _ _ _ _ μ K h
  let P : Measure (Path (A × E)) := μ
  let M := completedLaw μ
  let Kc : NullMeasurableSpace (Path (A × E)) P → Path (ProbabilityMeasure E) := K
  let T : NullMeasurableSpace (Path (A × E)) P → NullMeasurableSpace (Path (A × E)) P :=
    ShiftSpec.shift
  let ν := M.map Kc
  have hK : @Measurable (NullMeasurableSpace (Path (A × E)) P) _ _ _ Kc :=
    h.2.2.1.mono (observed_le_completion measurable_background univ) le_rfl
  have ht : @MeasurePreserving (NullMeasurableSpace (Path (A × E)) P)
      (NullMeasurableSpace (Path (A × E)) P) _ _ T P.completion P.completion :=
    @preserving_completion (Path (A × E)) _ P ShiftSpec.shift
      ((ShiftLimits.stationary_iff_measurePreserving μ).1 h.1)
  change Stationary ν ∧ processEntropy ν = 0
  constructor
  · apply Subtype.ext
    change Measure.map ShiftSpec.shift (Measure.map Kc P.completion) =
      Measure.map Kc P.completion
    rw [Measure.map_map ShiftLimits.measurable_shift hK,
      Measure.map_congr (show (ShiftSpec.shift ∘ Kc) =ᵐ[P.completion] Kc ∘ T from
        EventuallyEq.symm (show Kc ∘ T =ᵐ[P.completion] ShiftSpec.shift ∘ Kc from h.2.2.2.1)), ← Measure.map_map hK ht.measurable, ht.map_eq]
  · refine le_antisymm ?_ zero_le
    change (⨆ b : ℕ+, ⨆ Q : {Q : ProbabilityMeasure E → Fin (b : ℕ) // Measurable Q},
      ENNReal.ofReal (entropyRate (ν.map (symbolCoding Q.val)))) ≤ 0
    refine iSup_le fun b => iSup_le fun Q => ?_
    have hf : Measurable[observedField P background univ] (fun x => Q.val (K x 0)) :=
      Q.property.comp ((measurable_pi_apply (0 : ℤ)).comp h.2.2.1)
    obtain ⟨R, hR, hRae⟩ := finite_background_version μ hf
    have hpath :
        symbolCoding Q.val ∘ K =ᵐ[P] pathCoding R ∘ background := by
      have hRall : ∀ᵐ x ∂P, ∀ i : ℤ,
          Q.val (K (translate i x) 0) = R (background (translate i x)) :=
        ae_all_iff.2 fun i =>
          (measurePreserving_translate μ h.1 i).quasiMeasurePreserving.ae hRae
      filter_upwards [hRall, kernel_equivariant_translate μ K h] with x hx he
      funext i
      have hh := hx i
      rw [he i] at hh
      change Q.val (K x i) = R (background (translate i x))
      simpa only [translate, zero_add] using hh
    let Rc : NullMeasurableSpace (Path (A × E)) P → Path (Fin (b : ℕ)) :=
      pathCoding R ∘ background
    have hpathc : symbolCoding Q.val ∘ Kc =ᵐ[P.completion] Rc := hpath
    have hmap : ν.map (symbolCoding Q.val) = (firstProcessMarginal μ).map (pathCoding R) := by
      apply Subtype.ext
      change Measure.map (symbolCoding Q.val) (Measure.map Kc P.completion) =
        Measure.map (pathCoding R) (P.map background)
      rw [Measure.map_map (ShiftLimits.measurable_symbolCoding Q.property) hK,
        Measure.map_congr hpathc]
      exact (map_completion P ((ShiftLimits.measurable_pathCoding hR).comp
        measurable_background)).trans
        (Measure.map_map (ShiftLimits.measurable_pathCoding hR) measurable_background).symm
    rw [hmap]
    have hb : ENNReal.ofReal (entropyRate ((firstProcessMarginal μ).map (pathCoding R))) ≤
        shiftEntropy (firstProcessMarginal μ) := by
      unfold shiftEntropy
      exact le_iSup_of_le b (le_iSup_of_le ⟨R, hR⟩ le_rfl)
    have hs : Stationary (firstProcessMarginal μ) :=
      ShiftLimits.stationary_symbolCoding h.1 (measurable_fst (β := E))
    rw [ComplexShiftLimits.shiftEntropyEqProcessEntropy (firstProcessMarginal μ) hs] at hb
    exact hb.trans_eq h.2.1

end
end ComplexShiftLimits.ConditionOnKernel
