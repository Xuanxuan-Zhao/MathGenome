import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Observer
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Recovery
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EntropyFactors
import Mathlib.Probability.Kernel.CondDistrib
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory
open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec (symbolCoding pathCoding)
open ComplexShiftLimits.EntropySpec
open OrdinaryV89.ApEntropyDefsSpec (conditionalLaw)

namespace ComplexShiftLimits.Observer

noncomputable section

open private translate measurePreserving_translate from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private tail_le_outside from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverTail
open private observed_le_completion measurable_kernel measurable_probEval
  map_completion kernel_equivariant_translate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private conditionalEntropy_pullback posterior_of_setLIntegral entropy_eq_of_posterior
  sitePosterior sampleSpace sampleMeasure siteField siteField_le kernelField_le
  labels probMap_comp preserving_probMap
  stationary_map measurable_pairPaths from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

private theorem completion_test {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    {G : MeasurableSpace Ω} {f : Ω → ℝ≥0∞} (hf : @Measurable Ω ℝ≥0∞ m _ f)
    {u : Set Ω} (hG : G ≤ m)
    (h : ∀ t, @MeasurableSet Ω G t → ∫⁻ x in t, f x ∂P = P (t ∩ u)) :
    ∀ t, @MeasurableSet Ω (@completedField Ω m P G) t →
      ∫⁻ x in t, f x ∂P.completion = P.completion (t ∩ u) := by
  rintro t ⟨r, hr, he⟩
  let _ : MeasurableSpace Ω := m
  let Ωc := NullMeasurableSpace Ω P
  let mc : MeasurableSpace Ωc := NullMeasurableSpace.instMeasurableSpace (μ := P)
  let M : @Measure Ωc mc := P.completion
  let j : Ωc → Ω := fun x => x
  have hmap : @Measure.map Ωc Ω mc m j M = P := by
    have hh := @map_completion Ω Ω m m P id (@measurable_id Ω m)
    exact hh.trans (@Measure.map_id Ω m P)
  have hj : @MeasurePreserving Ωc Ω mc m j M P :=
    ⟨fun _ hs => MeasurableSet.nullMeasurableSet (μ := P) hs, hmap⟩
  have he' : (t : Set Ωc) =ᵐ[M] (r : Set Ωc) := he
  calc
    _ = ∫⁻ x in r, f x ∂M := by rw [Measure.restrict_congr_set he']
    _ = ∫⁻ x in r, f x ∂P := hj.setLIntegral_comp_preimage (hG r hr) hf
    _ = P (r ∩ u) := h r hr
    _ = _ := (measure_congr (he.inter (EventuallyEq.rfl (f := u)))).symm

private theorem ae_probability_ext {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] (P : Measure Ω) {p q : Ω → ProbabilityMeasure E}
    (h : ∀ s, MeasurableSet s → (fun x => (p x : Measure E) s) =ᵐ[P]
      (fun x => (q x : Measure E) s)) : p =ᵐ[P] q := by
  let f := embeddingReal E
  have hf : MeasurableEmbedding f := measurableEmbedding_embeddingReal E
  let p' (x : Ω) := (p x : Measure E).map f
  let q' (x : Ω) := (q x : Measure E).map f
  have hu (x : Ω) : p' x univ = q' x univ := by
    simp [p', q']
  suffices he : ∀ᵐ x ∂P, ∀ ⦃t : Set ℝ⦄, MeasurableSet t → p' x t = q' x t by
    filter_upwards [he] with x hx
    apply Subtype.ext
    apply Measure.ext
    intro s hs
    have heq := hx (hf.measurableSet_image.mpr hs)
    change (p x : Measure E).map f (f '' s) = (q x : Measure E).map f (f '' s) at heq
    rw [Measure.map_apply hf.measurable (hf.measurableSet_image.mpr hs),
      Measure.map_apply hf.measurable (hf.measurableSet_image.mpr hs),
      preimage_image_eq s hf.injective] at heq
    exact heq
  apply MeasurableSpace.ae_induction_on_inter Real.borel_eq_generateFrom_Iic_rat
    Real.isPiSystem_Iic_rat
  · simp
  · simp only [iUnion_singleton_eq_range, mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    apply ae_all_iff.mpr
    intro r
    filter_upwards [h (f ⁻¹' Iic (r : ℝ)) (hf.measurable measurableSet_Iic)] with x hx
    change (p x : Measure E).map f (Iic (r : ℝ)) = (q x : Measure E).map f (Iic (r : ℝ))
    rw [Measure.map_apply hf.measurable measurableSet_Iic,
      Measure.map_apply hf.measurable measurableSet_Iic]
    exact hx
  · exact Eventually.of_forall fun x t ht he => by
      let : IsProbabilityMeasure (p' x) := (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
      let : IsProbabilityMeasure (q' x) := (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
      rw [measure_compl ht (measure_ne_top _ _), measure_compl ht (measure_ne_top _ _), he, hu]
  · exact Eventually.of_forall fun x s hd hm he => by
      rw [measure_iUnion hd hm, measure_iUnion hd hm]
      exact tsum_congr he

private theorem recoveredKernel {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : RecoveryHypotheses μ K) :
    ∃ k : Path E → Path (ProbabilityMeasure E), Measurable k ∧
      (fun x => k (fun i => (x i).2)) =ᵐ[(μ : Measure _)] K ∧
      (∀ z, k (shift z) = shift (k z)) := by
  let P : Measure (Path (A × E)) := μ
  let X (x : Path (A × E)) (i : ℤ) := (x i).2
  let : Nonempty E := ⟨X (nonempty_of_isProbabilityMeasure P).some 0⟩
  have hsite (i : ℤ) : ∃ k : Path E → ProbabilityMeasure E, Measurable k ∧
      k ∘ X =ᵐ[P] fun x => K x i := by
    let J : Finset ℤ := {i}
    let j : J := ⟨i, Finset.mem_singleton_self i⟩
    let I : Set ℤ := (↑J : Set ℤ)ᶜ
    let R (z : Path E) (l : I) := z l
    let U := R ∘ X
    let Y (x : Path (A × E)) := X x i
    have hU : Measurable U := measurable_pi_iff.mpr fun l =>
      measurable_snd.comp (measurable_pi_apply (l : ℤ))
    have hY : Measurable Y := measurable_snd.comp (measurable_pi_apply i)
    let κ := condDistrib Y U P
    let k (z : Path E) : ProbabilityMeasure E := ⟨κ (R z), inferInstance⟩
    refine ⟨k, (κ.measurable.comp (measurable_pi_iff.mpr fun l => measurable_pi_apply (l : ℤ))).subtype_mk, ?_⟩
    let G := observedField P X I
    let _ : MeasurableSpace (Path (A × E)) := MeasurableSpace.pi
    let M : Measure (NullMeasurableSpace (Path (A × E)) P) := P.completion
    let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (μ : Measure (Path (A × E))))
    have hG : G ≤ (inferInstance : MeasurableSpace (@NullMeasurableSpace (Path (A × E)) MeasurableSpace.pi P)) :=
      observed_le_completion (measurable_pi_iff.mpr fun l => measurable_snd.comp (measurable_pi_apply l)) I
    have hrec := ComplexShiftLimits.Recovery.recovery μ K h
    have hKG : kernelField P K ≤ G := hrec.2.2.1.le.trans (tail_le_outside P X J)
    have hKi : Measurable[G] (fun x => K x i) :=
      ((measurable_pi_apply i).comp (measurable_kernel P K)).mono hKG le_rfl
    have hraw : Measurable[MeasurableSpace.comap U inferInstance] U :=
      measurable_iff_comap_le.mpr le_rfl
    change (fun x => k (X x)) =ᵐ[P.completion] fun x => K x i
    apply ae_probability_ext P.completion
    intro s hs
    have hκm : Measurable[MeasurableSpace.comap U inferInstance] (fun x => κ (U x) s) :=
      (Kernel.measurable_coe κ hs).comp hraw
    have hκG : Measurable[G] (fun x => κ (U x) s) :=
      hκm.mono le_eventuallyMeasurableSpace le_rfl
    have hκtest := completion_test (m := MeasurableSpace.pi) P (G := MeasurableSpace.comap U inferInstance)
      ((Kernel.measurable_coe κ hs).comp hU) (u := Y ⁻¹' s) hU.comap_le
      (fun t ht => setLIntegral_condDistrib_of_measurableSet hU hY.aemeasurable hs ht)
    have hKtest (t : Set (Path (A × E))) (ht : MeasurableSet[G] t) :
        ∫⁻ x in t, (K x i : Measure E) s ∂P.completion =
          P.completion (t ∩ Y ⁻¹' s) := by
      have he := (hrec.2.2.2.2.1 J).2 ((Function.eval j) ⁻¹' s)
        ((measurable_pi_apply j) hs) t ht
      have hpi (x : Path (A × E)) :
          (finiteKernelProduct K J x : Measure (J → E)) ((Function.eval j) ⁻¹' s) =
            (K x i : Measure E) s :=
        (measurePreserving_eval (fun l : J => (K x l : Measure E)) j).measure_preimage hs.nullMeasurableSet
      change (∫⁻ x in t, (finiteKernelProduct K J x : Measure (J → E)) ((Function.eval j : (J → E) → E) ⁻¹' s) ∂M)
        = M (t ∩ Y ⁻¹' s) at he
      rw [show (fun x : NullMeasurableSpace (Path (A × E)) P =>
        (finiteKernelProduct K J x : Measure (J → E)) ((Function.eval j : (J → E) → E) ⁻¹' s)) =
        (fun x => (K x i : Measure E) s) from funext hpi] at he
      exact he
    let Ω := NullMeasurableSpace (Path (A × E)) P
    let S : Set Ω := Y ⁻¹' s
    let W : Ω → ℝ≥0∞ := S.indicator 1
    have hW (t : Set Ω) : ∫⁻ x in t, W x ∂M = M (t ∩ S) := by
      have hs' : MeasurableSet S := (hY hs).nullMeasurableSet
      calc
        _ = (M.restrict t) S := lintegral_indicator_one hs'
        _ = _ := (Measure.restrict_apply hs').trans (congrArg (fun r : Set Ω => M r) (inter_comm S t))
    let m : MeasurableSpace Ω := NullMeasurableSpace.instMeasurableSpace (μ := P)
    have hfin : @IsFiniteMeasure Ω m M := ⟨by
      change P univ < ⊤
      exact measure_lt_top P univ⟩
    have hσ : @SigmaFinite Ω G (M.trim hG) :=
      @IsFiniteMeasure.toSigmaFinite Ω G _ (@isFiniteMeasure_trim Ω G m M hG hfin)
    exact (ae_eq_condLExp hG M (hσ := hσ) W hκG (fun t ht => (hκtest t ht).trans (hW t).symm)).trans
      (ae_eq_condLExp hG M (hσ := hσ) W
        (@measurable_probEval Ω E G _ (fun x => K x i) hKi s hs)
        (fun t ht => (hKtest t ht).trans (hW t).symm)).symm
  obtain ⟨k, hk, he⟩ := hsite 0
  refine ⟨pathCoding k, ShiftLimits.measurable_pathCoding hk, ?_, ?_⟩
  · have hi (i : ℤ) := (measurePreserving_translate μ h.1 i).quasiMeasurePreserving.ae he
    filter_upwards [ae_all_iff.mpr hi, kernel_equivariant_translate μ K h] with x hx hK
    funext i
    have h0 := hx i
    change k (X (translate i x)) = K (translate i x) 0 at h0
    rw [hK i] at h0
    simpa only [pathCoding, translate, zero_add, X] using h0
  · intro z
    funext i
    change k (fun j => z (j + i + 1)) = k (fun j => z (j + (i + 1)))
    simp only [add_assoc]

private def masses {E B : Type*} [MeasurableSpace E] (b : E → B)
    (p : ProbabilityMeasure E) (a : B) : ℝ :=
  ((p : Measure E) (b ⁻¹' {a})).toReal

private theorem measurable_masses {E B : Type*} [MeasurableSpace E]
    [MeasurableSpace B] [MeasurableSingletonClass B] {b : E → B} (hb : Measurable b) :
    Measurable (masses b) :=
  measurable_pi_iff.mpr fun a => (measurable_probEval measurable_id
    (hb (measurableSet_singleton a))).ennreal_toReal

private theorem observationTests {A E B : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Finite B]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (h : RecoveryHypotheses μ K) {k : Path E → Path (ProbabilityMeasure E)}
    (hk : Measurable k) (he : (fun x => k (fun i => (x i).2)) =ᵐ[(μ : Measure _)] K)
    {b : E → B} (hb : Measurable b) :
    let Q := secondProcessMarginal μ
    let y (x : Path E) := b (x 0)
    let q (x : Path E) := masses b (k x 0)
    let F := MeasurableSpace.comap q inferInstance
    let _ : MeasurableSpace (Path E) := MeasurableSpace.pi
    entropyRate (Q.map (symbolCoding b)) = conditionalEntropyBits (Q : Measure (Path E)) F y ∧
      ∀ a : B, ∀ t : Set (Path E), MeasurableSet[F] t →
        (∫⁻ x in t, ENNReal.ofReal (q x a) ∂(Q : Measure (Path E))) =
          (Q : Measure (Path E)) (t ∩ y ⁻¹' {a}) := by
  let Q := secondProcessMarginal μ
  let P : Measure (Path (A × E)) := μ
  let Ω := NullMeasurableSpace (Path (A × E)) P
  let M : ProbabilityMeasure Ω := completedLaw μ
  let X (x : Ω) (i : ℤ) : E := (x i).2
  have hX₀ : Measurable (fun (x : Path (A × E)) i => (x i).2 : Path (A × E) → Path E) :=
    ShiftLimits.measurable_symbolCoding measurable_snd
  have hX : Measurable X := fun _ hs => (hX₀ hs).nullMeasurableSet
  have hmap : M.map X = Q := Subtype.ext (map_completion P hX₀)
  have hpres : MeasurePreserving X (M : Measure Ω) (Q : Measure (Path E)) :=
    hmap ▸ preserving_probMap M hX
  let y (x : Path E) := b (x 0)
  let q (x : Path E) := masses b (k x 0)
  let F := MeasurableSpace.comap q inferInstance
  let f := F.comap X
  let S := siteField μ K 0
  let _ : MeasurableSpace (Path E) := MeasurableSpace.pi
  let _ : MeasurableSpace Ω := sampleSpace μ
  have hy : Measurable y := hb.comp (measurable_pi_apply 0)
  have hq : Measurable q := (measurable_masses hb).comp ((measurable_pi_apply 0).comp hk)
  have hF : F ≤ (inferInstance : MeasurableSpace (Path E)) := hq.comap_le
  have hfS : f ≤ S := by
    change (MeasurableSpace.comap q inferInstance).comap X ≤ S
    rw [MeasurableSpace.comap_comp]
    intro t ht
    obtain ⟨u, hu, rfl⟩ := ht
    have hm : Measurable (masses b) := measurable_masses hb
    refine ⟨(fun x : Path (A × E) => K x 0) ⁻¹' ((masses b) ⁻¹' u),
      ⟨_, hm hu, rfl⟩, ?_⟩
    exact he.mono fun x hx => by
      change k (fun i => (x i).2) = K x at hx
      change (masses b (k (fun i => (x i).2) 0) ∈ u) = (masses b (K x 0) ∈ u)
      rw [hx]
  have hS := (siteField_le μ K 0).trans (kernelField_le μ K h)
  have hf := hfS.trans hS
  have hp := sitePosterior μ K b h hb 0 ∅ (notMem_empty 0) le_rfl
    ((siteField_le μ K 0).trans le_sup_left)
  have ht (a : B) (t : Set Ω) (ht : MeasurableSet[f] t) :
      ∫⁻ x in t, ENNReal.ofReal (q (X x) a) ∂(M : Measure Ω) =
        (M : Measure Ω) (t ∩ (y ∘ X) ⁻¹' {a}) := by
    have hmass : (fun x : Ω => ENNReal.ofReal (q (X x) a)) =ᵐ[(M : Measure Ω)]
        fun x => ENNReal.ofReal (conditionalLaw (M : Measure Ω) S (y ∘ X) x a) := by
      have he' : (fun x : Ω => k (X x)) =ᵐ[(M : Measure Ω)] K := he
      filter_upwards [he', hp] with x hx hx'
      change ENNReal.ofReal (masses b (k (X x) 0) a) =
        ENNReal.ofReal (conditionalLaw (sampleMeasure μ) S (fun x => labels μ b x 0) x a)
      rw [hx, congrFun hx' a]
      rfl
    rw [lintegral_congr_ae (ae_restrict_of_ae hmass)]
    exact OrdinaryV89.conditionalLaw_setLIntegral (M : Measure Ω) hS
      (hy.comp hX) a (hfS t ht)
  have hpost : conditionalLaw (M : Measure Ω) f (y ∘ X) =ᵐ[(M : Measure Ω)]
      fun x a => q (X x) a := by
    have hqx : Measurable[f] (q ∘ X) := by
      change Measurable[(MeasurableSpace.comap q inferInstance).comap X] (q ∘ X)
      rw [MeasurableSpace.comap_comp]
      exact measurable_iff_comap_le.mpr le_rfl
    refine (posterior_of_setLIntegral hf (hy.comp hX)
      (p := fun x a => ENNReal.ofReal (q (X x) a))
      (fun a => ((measurable_pi_apply a).comp hqx).ennreal_ofReal) ht).mono ?_
    intro x hx
    refine hx.trans (funext fun a => ?_)
    exact ENNReal.toReal_ofReal ENNReal.toReal_nonneg
  have hpostS : conditionalLaw (M : Measure Ω) S (y ∘ X) =ᵐ[(M : Measure Ω)]
      fun x a => q (X x) a := by
    have he' : (fun x : Ω => k (X x)) =ᵐ[(M : Measure Ω)] K := he
    filter_upwards [he', hp] with x hx hx'
    change _ = fun a => masses b (k (X x) 0) a
    rw [hx]
    exact hx'
  have hnet := (KernelEntropy.finiteEntropyIdentity μ K h b hb).2.1
  have hY : M.map (symbolCoding b ∘ X) = Q.map (symbolCoding b) := by
    rw [← probMap_comp M hX (ShiftLimits.measurable_symbolCoding hb), hmap]
  change entropyRate (Q.map (symbolCoding b)) = conditionalEntropyBits (Q : Measure (Path E)) F y ∧ _
  refine ⟨?_, ?_⟩
  · calc
      _ = entropyRate (M.map (symbolCoding b ∘ X)) := congrArg entropyRate hY.symm
      _ = conditionalEntropyBits (M : Measure Ω) S (y ∘ X) := hnet
      _ = conditionalEntropyBits (M : Measure Ω) f (y ∘ X) :=
        entropy_eq_of_posterior hpostS hpost
      _ = _ := conditionalEntropy_pullback hpres hF hy
  · intro a t ht'
    have ht₁ := hF t ht'
    have ht₂ : MeasurableSet[f] (X ⁻¹' t) := ⟨t, ht', rfl⟩
    calc
      _ = ∫⁻ x in X ⁻¹' t, ENNReal.ofReal (q (X x) a) ∂(M : Measure Ω) :=
        (hpres.setLIntegral_comp_preimage ht₁
          (((measurable_pi_apply a).comp hq).ennreal_ofReal)).symm
      _ = (M : Measure Ω) (X ⁻¹' t ∩ (y ∘ X) ⁻¹' {a}) := ht a _ ht₂
      _ = _ := hpres.measure_preimage (ht₁.inter (hy (measurableSet_singleton a))).nullMeasurableSet

/-- Stability of the recovered conditional law under stationary zero-entropy joinings. -/
theorem stability : ObserverSpec.stability := by
  intro A E _ _ _ _ μ K h
  obtain ⟨k, hk, he, hke⟩ := recoveredKernel μ K h
  refine ⟨k, hk, he, ?_⟩
  intro D _ ν hν hm hV0
  classical
  let P : Measure (Path (E × D)) := ν
  let Q := secondProcessMarginal μ
  let X (x : Path (E × D)) (i : ℤ) := (x i).1
  let V (x : Path (E × D)) (i : ℤ) := (x i).2
  let κ := k ∘ X
  let U (x : Path (E × D)) := (κ x, V x)
  let C := MeasurableSpace.comap U inferInstance
  let _ : MeasurableSpace (Path (E × D)) := MeasurableSpace.pi
  have hX : Measurable X := ShiftLimits.measurable_symbolCoding measurable_fst
  have hV : Measurable V := ShiftLimits.measurable_symbolCoding measurable_snd
  have hκ : Measurable κ := hk.comp hX
  have hU : Measurable U := hκ.prodMk hV
  have hκ0 : Measurable (fun x => κ x 0) := (measurable_pi_apply 0).comp hκ
  have hobs : Measurable (fun x : Path (E × D) => X x 0) :=
    (measurable_pi_apply 0).comp hX
  change ν.map X = Q at hm
  have hpres : MeasurePreserving X P (Q : Measure (Path E)) := hm ▸ preserving_probMap ν hX
  change IsConditionalLaw P (completedField P C) (fun x => X x 0) (fun x => κ x 0)
  refine ⟨?_, ?_⟩
  · have hU' : Measurable[C] U := measurable_iff_comap_le.mpr le_rfl
    exact ((measurable_pi_apply 0).comp (measurable_fst.comp hU')).mono
      le_eventuallyMeasurableSpace le_rfl
  intro s hs
  apply completion_test (m := MeasurableSpace.pi) P (G := C) (measurable_probEval hκ0 hs) (u := (fun x => X x 0) ⁻¹' s) hU.comap_le
  intro t ht
  obtain ⟨T, hT, rfl⟩ := ht
  let b (e : E) : Bool := decide (e ∈ s)
  have hbs : b ⁻¹' {true} = s := by ext e; simp [b]
  have hb : Measurable b := measurable_to_bool (hbs.symm ▸ hs)
  let y (x : Path E) := b (x 0)
  let q (x : Path E) := masses b (k x 0)
  let F₀ := MeasurableSpace.comap q inferInstance
  let F := F₀.comap X
  let _ : MeasurableSpace (Path E) := MeasurableSpace.pi
  let _ : MeasurableSpace (Path (E × D)) := MeasurableSpace.pi
  let Y := symbolCoding b ∘ X
  have hY : Measurable Y := (ShiftLimits.measurable_symbolCoding hb).comp hX
  have hy : Measurable y := hb.comp (measurable_pi_apply 0)
  have hq : Measurable q := (measurable_masses hb).comp ((measurable_pi_apply 0).comp hk)
  have hF₀ : F₀ ≤ (inferInstance : MeasurableSpace (Path E)) := hq.comap_le
  have hF : F ≤ (inferInstance : MeasurableSpace (Path (E × D))) :=
    (MeasurableSpace.comap_mono hF₀).trans hX.comap_le
  have hYmap : ν.map Y = Q.map (symbolCoding b) := by
    rw [show Y = symbolCoding b ∘ X from rfl,
      ← probMap_comp ν hX (ShiftLimits.measurable_symbolCoding hb), hm]
  obtain ⟨hrate, htest⟩ := observationTests μ K h hk he hb
  have hrateF : entropyRate (ν.map Y) = conditionalEntropyBits P F (y ∘ X) := by
    exact (congrArg entropyRate hYmap).trans
      (hrate.trans (conditionalEntropy_pullback hpres hF₀ hy).symm)
  have hpostF : conditionalLaw P F (y ∘ X) =ᵐ[P] fun x a => q (X x) a := by
    have hqx : Measurable[F] (q ∘ X) := by
      change Measurable[(MeasurableSpace.comap q inferInstance).comap X] (q ∘ X)
      rw [MeasurableSpace.comap_comp]
      exact measurable_iff_comap_le.mpr le_rfl
    refine (posterior_of_setLIntegral hF (hy.comp hX)
      (p := fun x a => ENNReal.ofReal (q (X x) a))
      (fun a => ((measurable_pi_apply a).comp hqx).ennreal_ofReal) ?_).mono ?_
    · rintro a _ ⟨r, hr, rfl⟩
      calc
        _ = ∫⁻ x in r, ENNReal.ofReal (q x a) ∂(Q : Measure (Path E)) :=
          hpres.setLIntegral_comp_preimage (hF₀ r hr)
            (((measurable_pi_apply a).comp hq).ennreal_ofReal)
        _ = (Q : Measure (Path E)) (r ∩ y ⁻¹' {a}) := htest a r hr
        _ = _ := (hpres.measure_preimage ((hF₀ r hr).inter
          (hy (measurableSet_singleton a))).nullMeasurableSet).symm
    · intro x hx
      refine hx.trans (funext fun a => ?_)
      exact ENNReal.toReal_ofReal ENNReal.toReal_nonneg
  -- The kernel and observer have zero entropy jointly.
  let W (x : Path (E × D)) := pairPaths (κ x) (V x)
  have hW : Measurable W := measurable_pairPaths hκ hV
  have hWe (x) : W (shift x) = shift (W x) := by
    change pairPaths (k (shift (X x))) (shift (V x)) = shift (W x)
    rw [hke]
    rfl
  have hWS := stationary_map hν hW (Eventually.of_forall hWe)
  let P₀ : Measure (Path (A × E)) := μ
  let Ω₀ := NullMeasurableSpace (Path (A × E)) P₀
  let M : ProbabilityMeasure Ω₀ := completedLaw μ
  let Kc (x : Ω₀) := K x
  have hκmap : ν.map κ = M.map Kc := by
    let X₀ (x : Ω₀) (i : ℤ) := (x i).2
    have hX₀ : Measurable (fun (x : Path (A × E)) i => (x i).2 : Path (A × E) → Path E) :=
      ShiftLimits.measurable_symbolCoding measurable_snd
    have hXc : Measurable X₀ := fun _ hr => (hX₀ hr).nullMeasurableSet
    have hmap : M.map X₀ = Q := Subtype.ext (map_completion P₀ hX₀)
    rw [show κ = k ∘ X from rfl, ← probMap_comp ν hX hk, hm, ← hmap, probMap_comp M hXc hk]
    apply Subtype.ext
    exact Measure.map_congr (show k ∘ X₀ =ᵐ[(M : Measure Ω₀)] Kc from he)
  have hW0 : processEntropy (ν.map W) = 0 := by
    apply ComplexShiftLimits.processEntropyPairZero _ hWS
    · change processEntropy ((ν.map W).map (symbolCoding Prod.fst)) = 0
      rw [probMap_comp ν hW (ShiftLimits.measurable_symbolCoding measurable_fst)]
      change processEntropy (ν.map κ) = 0
      exact hκmap ▸ (ConditionOnKernel.stationaryZero μ K h).2
    · change processEntropy ((ν.map W).map (symbolCoding Prod.snd)) = 0
      rw [probMap_comp ν hW (ShiftLimits.measurable_symbolCoding measurable_snd)]
      exact hV0
  -- The mass vector and this one event suffice to test the conditional law.
  let c (w : Path (ProbabilityMeasure E × D)) : (Bool → ℝ) × Bool :=
    (masses b (w 0).1, decide (((fun i => (w i).1), (fun i => (w i).2)) ∈ T))
  have hc : Measurable c := by
    apply Measurable.prodMk
    · exact (measurable_masses hb).comp (measurable_fst.comp (measurable_pi_apply 0))
    · apply measurable_to_bool
      have hpre : (fun w : Path (ProbabilityMeasure E × D) =>
          decide (((fun i => (w i).1), (fun i => (w i).2)) ∈ T)) ⁻¹' {true} =
          (fun w : Path (ProbabilityMeasure E × D) =>
            ((fun i => (w i).1), (fun i => (w i).2))) ⁻¹' T := by
        ext w
        simp
      rw [hpre]
      exact ((ShiftLimits.measurable_symbolCoding measurable_fst).prodMk
        (ShiftLimits.measurable_symbolCoding measurable_snd)) hT
  let Z := pathCoding c ∘ W
  have hZ : Measurable Z := (ShiftLimits.measurable_pathCoding hc).comp hW
  have hpath (w : Path (ProbabilityMeasure E × D)) :
      pathCoding c (shift w) = shift (pathCoding c w) := by
    funext i
    change c (fun j => w (j + i + 1)) = c (fun j => w (j + (i + 1)))
    simp only [add_assoc]
  have hZe (x) : Z (shift x) = shift (Z x) := by
    change pathCoding c (W (shift x)) = shift (pathCoding c (W x))
    rw [hWe, hpath]
  have hZ0 : processEntropy (ν.map Z) = 0 := by
    change processEntropy (ν.map (pathCoding c ∘ W)) = 0
    rw [← probMap_comp ν hW (ShiftLimits.measurable_pathCoding hc)]
    exact le_antisymm ((ComplexShiftLimits.processEntropyFactorLe _ hWS _
      (ShiftLimits.measurable_pathCoding hc) (Eventually.of_forall hpath)).trans_eq hW0) bot_le
  have hJ := stationary_map hν (measurable_pairPaths hY hZ)
    (Eventually.of_forall (fun x => by
      change pairPaths (shift (Y x)) (Z (shift x)) = shift (pairPaths (Y x) (Z x))
      rw [hZe]
      rfl))
  let G := MeasurableSpace.comap (fun x => Z x 0) inferInstance
  let _ : MeasurableSpace (Path (E × D)) := MeasurableSpace.pi
  have hG : G ≤ (inferInstance : MeasurableSpace (Path (E × D))) :=
    ((measurable_pi_apply 0).comp hZ).comap_le
  have hZzero (x) : Z x 0 = (q (X x), decide (U x ∈ T)) := by
    simp [Z, pathCoding, W, q, κ, U, c, pairPaths]
  have hFG : F ≤ G := by
    have hz : Prod.fst ∘ (fun x => Z x 0) = q ∘ X := by
      funext x
      exact congrArg Prod.fst (hZzero x)
    change (MeasurableSpace.comap q inferInstance).comap X ≤ G
    rw [MeasurableSpace.comap_comp, ← hz, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hbound := KernelEntropy.rateLeObserver ν Y Z hY hZ hJ hZ0
  change entropyRate (ν.map Y) ≤ conditionalEntropyBits P G (y ∘ X) at hbound
  have heq := le_antisymm (EntropyFacts.conditioningDecreases P hFG hG (hy.comp hX))
    (hrateF.symm.le.trans hbound)
  have hpostG := ((EntropyFacts.conditioningEquality P hFG hG (hy.comp hX)).mp heq).trans hpostF
  have htG : MeasurableSet[G] (U ⁻¹' T) := by
    refine ⟨Prod.snd ⁻¹' {true}, measurable_snd (measurableSet_singleton _), ?_⟩
    ext x
    simp [hZzero]
  have htestG := OrdinaryV89.conditionalLaw_setLIntegral P hG (hy.comp hX) true htG
  have hmass : (fun x => ENNReal.ofReal (conditionalLaw P G (y ∘ X) x true)) =ᵐ[P]
      fun x => (κ x 0 : Measure E) s := by
    filter_upwards [hpostG] with x hx
    rw [congrFun hx true]
    rw [show q (X x) true = ((κ x 0 : Measure E) s).toReal by simp [q, masses, κ, hbs]]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [lintegral_congr_ae (ae_restrict_of_ae hmass)] at htestG
  have hsets : (y ∘ X) ⁻¹' {true} = (fun x => X x 0) ⁻¹' s := by
    change (fun x => X x 0) ⁻¹' (b ⁻¹' {true}) = _
    rw [hbs]
  rw [hsets] at htestG
  exact htestG

end
end ComplexShiftLimits.Observer
