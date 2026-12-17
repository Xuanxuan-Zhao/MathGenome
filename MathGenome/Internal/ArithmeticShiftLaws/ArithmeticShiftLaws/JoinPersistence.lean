import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.JoinPersistence
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelFields
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Joining
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Disjoint
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StationaryCoupling

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory
open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec (symbolCoding)
open ShiftLimits.PastRateSpec (window)
open ComplexShiftLimits.EntropySpec
open ComplexShiftLimits.ConditionOnKernel.Specs (pathProduct)
open OrdinaryV89.ApEntropyDefsSpec (conditionalLaw)

namespace ArithmeticShiftLaws.JoinPersistence

open JoinPersistenceSpecs

set_option maxHeartbeats 700000
noncomputable section

open private observed_all transportLaw conditionalCongr
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge
open private lift_kernel liftField lift_complete lift_observed from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelFields
open private completionConditionalEntropy from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EntropyRates
open private translate_background background_le from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Joining
open private measurable_pairPaths stationary_map probMap_comp conditionalEntropy_pullback
  preserving_probMap posterior_of_setLIntegral
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
open private completed_mono completed_idem measurable_kernel observed_le_completion
  measurable_probEval measurable_infiniteProduct conditionalLaw_map map_completion
  kernel_equivariant_translate
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private translate measurePreserving_translate measurable_window
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

private theorem pathMeasurable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (X : Ω → Path A) : Measurable[observedField P X univ] X := by
  rw [observed_all]
  exact (Measurable.of_comap_le le_rfl).mono le_eventuallyMeasurableSpace le_rfl

private theorem fieldLe {Ω A E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace E] (P : Measure Ω)
    {U : Ω → Path A} {V : Ω → Path E} (h : Measurable[observedField P V univ] U) :
    observedField P U univ ≤ observedField P V univ := by
  rw [observed_all P U]
  exact (completed_mono h.comap_le).trans (by rw [observed_all, completed_idem])

private theorem restrictLaw {Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {G H : MeasurableSpace Ω} {X : Ω → E} {k : Ω → ProbabilityMeasure E}
    (h : @IsConditionalLaw Ω E m _ P H X k) (hle : G ≤ H) (hk : Measurable[G] k) :
    @IsConditionalLaw Ω E m _ P G X k :=
  ⟨hk, fun s hs t ht => h.2 s hs t (hle t ht)⟩

private theorem measurablePathProduct {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {K : Ω → Path (ProbabilityMeasure E)} (hK : Measurable K) :
    Measurable (pathProduct K) :=
  measurable_infiniteProduct fun i => (measurable_pi_apply i).comp hK

private abbrev conditionalBitsOnCompletion {Ω F : Type*} [m : MeasurableSpace Ω]
    [Finite F] (P : Measure Ω) (G : MeasurableSpace Ω) (Z : Ω → F) : ℝ :=
  @conditionalEntropyBits (@NullMeasurableSpace Ω m P) F
    (NullMeasurableSpace.instMeasurableSpace (m0 := m) (μ := P)) _
    (@Measure.completion Ω m P) G Z

private theorem conditionalEntropyCompletedPullback {Ω Δ F : Type*}
    [mΩ : MeasurableSpace Ω] [mΔ : MeasurableSpace Δ] [MeasurableSpace F]
    [Finite F] [MeasurableSingletonClass F] {P : Measure Ω} {Q : Measure Δ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → Δ}
    (hf : MeasurePreserving f P Q) {G : MeasurableSpace Δ} (hG : G ≤ mΔ)
    {Z : Δ → F} (hZ : Measurable[mΔ] Z) :
    @conditionalBitsOnCompletion Ω F mΩ _ P (@completedField Ω mΩ P (G.comap f)) (Z ∘ f) =
      @conditionalBitsOnCompletion Δ F mΔ _ Q (@completedField Δ mΔ Q G) Z :=
  by
    let : MeasurableSpace Δ := mΔ
    exact (completionConditionalEntropy P (MeasurableSpace.comap_mono hG |>.trans hf.measurable.comap_le)
      _ (hZ.comp hf.measurable)).symm.trans
      ((conditionalEntropy_pullback hf hG hZ).trans (completionConditionalEntropy Q hG Z hZ))

private theorem windowEntropyLower {Ω D C : Type*} [MeasurableSpace Ω]
    [MeasurableSpace D] [MeasurableSpace.CountablyGenerated D]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
    (p : ProbabilityMeasure Ω) {Y : Ω → Path C} {D₀ : Ω → Path D}
    (hY : Measurable Y) (hD : Measurable D₀)
    (hs : Stationary (p.map (fun x => pairPaths (Y x) (D₀ x))))
    (hz : processEntropy (p.map D₀) = 0) (a : ℤ) (n : ℕ) :
    (n : ℝ) * entropyRate (p.map Y) ≤
      conditionalBitsOnCompletion p.toMeasure
        (observedField (p : Measure Ω) D₀ univ) (window a n ∘ Y) := by
  let F (x : Ω) := pairPaths (Y x) (D₀ x)
  let ν := p.map F
  let L : Path (C × D) → Path C := symbolCoding Prod.fst
  let R : Path (C × D) → Path D := symbolCoding Prod.snd
  have hF : Measurable F := measurable_pairPaths hY hD
  have hL : Measurable L := ShiftLimits.measurable_symbolCoding measurable_fst
  have hR : Measurable R := ShiftLimits.measurable_symbolCoding measurable_snd
  have hzero : processEntropy (secondProcessMarginal ν) = 0 := by
    rw [show secondProcessMarginal ν = (p.map F).map R from rfl, probMap_comp p hF hR]
    exact hz
  have hmarg : firstProcessMarginal ν = p.map Y := probMap_comp p hF hL
  have hwin : Measurable (window 1 n ∘ L) := (measurable_window 1 n).comp hL
  have ht := measurePreserving_translate ν hs (a - 1)
  have hT := conditionalEntropy_pullback ht (background_le (B := C) (A := D)) hwin
  rw [translate_background] at hT
  have hEq : (window 1 n ∘ L) ∘ translate (a - 1) = window a n ∘ L := by
    funext x i
    change (x (1 + (i : ℕ) + (a - 1))).1 = (x (a + (i : ℕ))).1
    congr 2
    omega
  rw [hEq] at hT
  have hV : Measurable (window a n ∘ L) := (measurable_window a n).comp hL
  have hP := conditionalEntropyCompletedPullback (preserving_probMap p hF)
    (G := ArithmeticShiftLaws.JoiningSpecs.backgroundField) background_le hV
  rw [show ArithmeticShiftLaws.JoiningSpecs.backgroundField.comap F =
    MeasurableSpace.comap D₀ inferInstance from
      MeasurableSpace.comap_comp] at hP
  rw [observed_all]
  exact (hmarg ▸ ArithmeticShiftLaws.Joining.blockGivenBackground ν hs hzero n).trans_eq
    (hT.symm.trans ((completionConditionalEntropy (ν : Measure _) background_le _
      hV).trans hP.symm))

private theorem kernelField_translate {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) {K : Path (A × E) → Path (ProbabilityMeasure E)}
    (h : RecoveryHypotheses μ K) (a : ℤ) :
    kernelField (μ : Measure _) (K ∘ translate a) = kernelField (μ : Measure _) K := by
  let Q : Measure (Path (A × E)) := μ
  let L : Path (A × E) → Path (ProbabilityMeasure E) := translate a ∘ K
  have he : K ∘ translate a =ᵐ[Q] L :=
    (kernel_equivariant_translate μ K h).mono fun x hx => hx a
  have hid : MeasurePreserving (id : Path (A × E) → Path (A × E)) Q Q :=
    ⟨measurable_id, Measure.map_id⟩
  have hc := (lift_kernel hid (k := L) he).symm
  have hsat : completedField Q (kernelField Q L) = kernelField Q L := by
    unfold kernelField observedField
    exact completed_idem Q _
  rw [liftField, MeasurableSpace.comap_id, hsat] at hc
  change kernelField Q (K ∘ translate a) = kernelField Q K
  rw [hc]
  apply le_antisymm
  · exact fieldLe Q ((measurable_pi_iff.mpr fun i => measurable_pi_apply (i + a)).comp
      (measurable_kernel Q K))
  · have hinv : K = translate (-a) ∘ L := by
      funext x i
      change K x i = K x (i + -a + a)
      rw [neg_add_cancel_right]
    exact fieldLe Q (hinv ▸
      ((measurable_pi_iff.mpr fun i => measurable_pi_apply (i + -a)).comp
        (measurable_kernel Q L)))

private theorem windowEntropyExact {Ω A E C : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace E] [StandardBorelSpace A] [StandardBorelSpace E]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
    (p : ProbabilityMeasure Ω) {F : Ω → Path (A × E)} (hF : Measurable F)
    {K : Path (A × E) → Path (ProbabilityMeasure E)} (hK : Measurable K)
    (hr : RecoveryHypotheses (p.map F) K) {L : Ω → Path (ProbabilityMeasure E)}
    (he : L =ᵐ[(p : Measure Ω)] K ∘ F)
    {b : E → C} (hb : Measurable b) (a : ℤ) (n : ℕ) :
    conditionalBitsOnCompletion p.toMeasure (kernelField (p : Measure Ω) L)
      (fun x => window a n (fun i => b (F x i).2)) =
      (n : ℝ) * entropyRate (p.map (fun x i => b (F x i).2)) := by
  let μ := p.map F
  let P : Measure Ω := p
  let Q : Measure (Path (A × E)) := μ
  let V : Path (A × E) → Path C := symbolCoding (b ∘ Prod.snd)
  have hV : Measurable V := ShiftLimits.measurable_symbolCoding (hb.comp measurable_snd)
  have hFQ : MeasurePreserving F P Q := preserving_probMap p hF
  have htransport := conditionalEntropyCompletedPullback hFQ hK.comap_le
    ((measurable_window a n).comp hV)
  have hfield : completedField P ((MeasurableSpace.comap K inferInstance).comap F) =
      kernelField P L := by
    rw [← lift_kernel hFQ he]
    unfold kernelField
    rw [observed_all, lift_complete hFQ]
  rw [hfield] at htransport
  have hshift := conditionalEntropyCompletedPullback (measurePreserving_translate μ hr.1 (a - 1))
    hK.comap_le ((measurable_window 1 n).comp hV)
  have hshiftField :
      completedField Q ((MeasurableSpace.comap K inferInstance).comap (translate (a - 1))) =
        kernelField Q K := by
    rw [MeasurableSpace.comap_comp, ← observed_all]
    exact kernelField_translate μ hr (a - 1)
  have hshiftWindow : (window 1 n ∘ V) ∘ translate (a - 1) = window a n ∘ V := by
    funext x i
    change b (x (1 + (i : ℕ) + (a - 1))).2 = b (x (a + (i : ℕ))).2
    congr 3
    omega
  rw [hshiftField, hshiftWindow] at hshift
  rw [← observed_all] at htransport hshift
  change _ = conditionalBitsOnCompletion Q (kernelField Q K) _ at htransport
  change _ = conditionalBitsOnCompletion Q (kernelField Q K) _ at hshift
  have hadd := ComplexShiftLimits.KernelEntropy.blockAdditivity μ K hr b hb n
  have hrate := (ComplexShiftLimits.KernelEntropy.finiteEntropyIdentity μ K hr b hb).2.1
  change entropyRate ((completedLaw μ).map V) = _ at hrate
  have hmap : (completedLaw μ).map V = μ.map V :=
    ProbabilityMeasure.toMeasure_injective (map_completion Q hV)
  have hwindow : ComplexShiftLimits.KernelEntropy.Specs.block n ∘ V = window 1 n ∘ V := by
    funext x i
    simp only [Function.comp_apply, ComplexShiftLimits.KernelEntropy.Specs.block, window, add_comm]
  let S := completedField Q (MeasurableSpace.comap (fun x => K x 0) inferInstance)
  let _ : MeasurableSpace (Path (A × E)) := MeasurableSpace.pi
  change conditionalBitsOnCompletion Q (kernelField Q K)
    (ComplexShiftLimits.KernelEntropy.Specs.block n ∘ V) =
      (n : ℝ) * conditionalBitsOnCompletion Q S (fun x => V x 0) at hadd
  change entropyRate ((completedLaw μ).map V) =
    conditionalBitsOnCompletion Q S (fun x => V x 0) at hrate
  rw [hwindow, ← hrate, hmap, probMap_comp p hF hV] at hadd
  exact htransport.trans (hshift.trans hadd)

private theorem lawOfTests {Ω E : Type*} [m : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : MeasurableSpace Ω}
    (hG : G ≤ @completedField Ω m P m)
    {X : Ω → E} (hX : Measurable[m] X) {k : Ω → ProbabilityMeasure E}
    (hk : Measurable[G] k) (C : Set (Set E))
    (hC : mE = MeasurableSpace.generateFrom C) (hp : IsPiSystem C)
    (htest : ∀ s ∈ C, ∀ t, MeasurableSet[G] t →
      (∫⁻ x in t, (k x : Measure E) s ∂P.completion) = P.completion (t ∩ X ⁻¹' s)) :
    @IsConditionalLaw Ω E m mE P G X k := by
  refine ⟨hk, fun s hs t ht => ?_⟩
  let Ωc := @NullMeasurableSpace Ω m P
  let mc : MeasurableSpace Ωc := NullMeasurableSpace.instMeasurableSpace (m0 := m) (μ := P)
  let M : @Measure Ωc mc := @Measure.completion Ω m P
  let _ : MeasurableSpace Ω := m
  have ht' : @MeasurableSet Ωc mc t := hG t ht
  have hX' : @Measurable Ωc E mc _ X := hX.mono le_eventuallyMeasurableSpace le_rfl
  let q : Ωc → Measure E := fun x => k x
  have hq : @Measurable Ωc (Measure E) mc _ q := measurable_subtype_coe.comp (hk.mono hG le_rfl)
  let Mc := @Measure.restrict Ωc mc M t
  let U := @Measure.bind Ωc E mc mE Mc q
  let V := @Measure.map Ωc E mc mE X Mc
  have : IsProbabilityMeasure M := ⟨measure_univ (μ := P)⟩
  have hMc : IsFiniteMeasure Mc := ⟨lt_of_le_of_lt (Measure.restrict_le_self _) (measure_lt_top M _)⟩
  have : IsFiniteMeasure V := @Measure.isFiniteMeasure_map Ωc E mE mc Mc hMc X
  have hu (s : Set E) (hs : MeasurableSet s) : U s = ∫⁻ x in t, q x s ∂M :=
    Measure.bind_apply hs hq.aemeasurable
  have hv (s : Set E) (hs : MeasurableSet s) : V s = M (t ∩ X ⁻¹' s) := by
    change (@Measure.map Ωc E mc mE X (@Measure.restrict Ωc mc M t)) s = _
    exact (Measure.map_apply hX' hs).trans
      ((Measure.restrict_apply (μ := M) (s := t) (hX' hs)).trans
        (congrArg M (inter_comm _ _)))
  have hUV : V = U := by
    apply ext_of_generate_finite C hC hp
    · intro u hu'
      have hum : MeasurableSet u := hC.symm ▸ MeasurableSpace.measurableSet_generateFrom hu'
      rw [hv u hum, hu u hum]
      exact (htest u hu' t ht).symm
    · rw [hv univ .univ, hu univ .univ]
      simp only [q, measure_univ, lintegral_const, one_mul]
      have hx : t ∩ X ⁻¹' (univ : Set E) = t := by ext x; simp
      exact (congrArg M hx).trans (Measure.restrict_apply_univ (μ := M) t).symm
  exact (hu s hs).symm.trans ((congrArg (fun N : Measure E => N s) hUV.symm).trans (hv s hs))

private theorem finiteLawEnlarge {Ω F : Type*} [m : MeasurableSpace Ω]
    [mF : MeasurableSpace F] [MeasurableSingletonClass F] [Finite F]
    {P : Measure Ω} [IsProbabilityMeasure P] {G H : MeasurableSpace Ω} (hGH : G ≤ H)
    (hH : H ≤ @completedField Ω m P m)
    {X : Ω → F} (hX : Measurable[m] X) {k : Ω → ProbabilityMeasure F}
    (hk : @IsConditionalLaw Ω F m mF P G X k)
    (he : @conditionalBitsOnCompletion Ω F m _ P H X = @conditionalBitsOnCompletion Ω F m _ P G X) :
    @IsConditionalLaw Ω F m mF P H X k := by
  let Ωc := @NullMeasurableSpace Ω m P
  let mc : MeasurableSpace Ωc := NullMeasurableSpace.instMeasurableSpace (m0 := m) (μ := P)
  let M : @Measure Ωc mc := @Measure.completion Ω m P
  let _ : MeasurableSpace Ω := m
  have hX' : @Measurable Ωc F mc _ X := hX.mono le_eventuallyMeasurableSpace le_rfl
  have : IsProbabilityMeasure M := ⟨measure_univ (μ := P)⟩
  have h₁ := posterior_of_setLIntegral (m := mc) (P := M) (hGH.trans hH) hX'
    (p := fun x a => (k x : Measure F) {a})
    (fun a => @measurable_probEval Ω F G mF k hk.1 {a} (measurableSet_singleton a))
    (fun a t ht => hk.2 {a} (measurableSet_singleton a) t ht)
  have h₂ := (ComplexShiftLimits.EntropyFacts.conditioningEquality (m := mc) M hGH hH hX').mp he
  have h₃ := h₂.trans h₁
  apply lawOfTests hH hX (hk.1.mono hGH le_rfl) (Set.range (fun a : F => ({a} : Set F)))
  · apply le_antisymm
    · intro u _
      let : MeasurableSpace F := MeasurableSpace.generateFrom (Set.range (fun a : F => ({a} : Set F)))
      let : MeasurableSingletonClass F :=
        ⟨fun a => MeasurableSpace.measurableSet_generateFrom ⟨a, rfl⟩⟩
      exact (Set.toFinite u).measurableSet
    · exact MeasurableSpace.generateFrom_le (by rintro _ ⟨a, rfl⟩; exact measurableSet_singleton a)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hn
    have hab : a = b := by
      obtain ⟨x, hx, hy⟩ := hn
      exact (mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy)
    subst b
    exact ⟨a, by simp⟩
  · rintro _ ⟨a, rfl⟩ t ht
    have heval : (fun x : Ωc => (k x : Measure F) {a}) =ᵐ[M]
        fun x => ENNReal.ofReal (conditionalLaw M H X x a) := by
      filter_upwards [h₃] with x hx
      rw [congrFun hx a, ENNReal.ofReal_toReal (measure_ne_top (k x : Measure F) _)]
    exact (lintegral_congr_ae (ae_restrict_of_ae heval)).trans
      (OrdinaryV89.conditionalLaw_setLIntegral M hH hX' a ht)

private theorem pathLawEnlarge {Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {G H : MeasurableSpace Ω}
    (hGH : G ≤ H) (hH : H ≤ @completedField Ω m P m)
    {X : Ω → Path E} (hX : Measurable[m] X) {k : Ω → ProbabilityMeasure (Path E)}
    (hk : @IsConditionalLaw Ω (Path E) m _ P G X k)
    (he : ∀ {C : Type} [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
      (b : E → C), Measurable b → ∀ (a : ℤ) (n : ℕ),
      @conditionalBitsOnCompletion Ω (Fin n → C) m _ P H (window a n ∘ symbolCoding b ∘ X) =
        @conditionalBitsOnCompletion Ω (Fin n → C) m _ P G (window a n ∘ symbolCoding b ∘ X)) :
    @IsConditionalLaw Ω (Path E) m _ P H X k := by
  classical
  let _ : MeasurableSpace Ω := m
  have hkH : Measurable[H] k := hk.1.mono hGH le_rfl
  refine lawOfTests hH hX hkH (measurableCylinders (fun _ : ℤ => E))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
  intro s hs
  obtain ⟨J, u, hu, rfl⟩ := (mem_measurableCylinders s).mp hs
  let R : Path E → J → E := fun z j => z j
  have hR : Measurable R := measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℤ)
  have hpi := lawOfTests hH (hR.comp hX)
    ((conditionalLaw_map hk hR).1.mono hGH le_rfl)
    (Set.pi univ '' {v : J → Set E | ∀ i ∈ (univ : Set J), MeasurableSet (v i)})
    generateFrom_pi.symm isPiSystem_pi
    (htest := ?_)
  · exact fun t ht => by
      have htst := hpi.2 u hu t ht
      change (∫⁻ x in t, ((k x).map R : Measure (J → E)) u ∂P.completion) =
        P.completion (t ∩ X ⁻¹' (R ⁻¹' u)) at htst
      simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hR hu] at htst
      exact htst
  rintro _ ⟨v, hv, rfl⟩ t ht
  have hJ : ∃ N : ℕ, ∀ j : J, -(N : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (N : ℤ) := by
    refine ⟨J.sup Int.natAbs, fun j => ?_⟩
    have hb := Finset.le_sup (f := Int.natAbs) j.property
    omega
  obtain ⟨N, hN⟩ := hJ
  let I (j : J) : Fin (2 * N + 1) := ⟨((j : ℤ) + N).toNat, by have := hN j; omega⟩
  have hI (j : J) : -(N : ℤ) + ((I j : ℕ) : ℤ) = (j : ℤ) := by
    have := hN j
    dsimp [I]
    omega
  let b (e : E) (j : J) : Bool := decide (e ∈ v j)
  have hb : Measurable b := measurable_pi_iff.mpr fun j =>
    measurable_to_bool (by
      have hpre : (fun e => b e j) ⁻¹' {true} = v j := by ext e; simp [b]
      rw [hpre]
      exact hv j (mem_univ j))
  let T := window (-(N : ℤ)) (2 * N + 1) ∘ symbolCoding b
  have hT : Measurable T :=
    (measurable_window _ _).comp (ShiftLimits.measurable_symbolCoding hb)
  have hcond := finiteLawEnlarge hGH hH (hT.comp hX) (conditionalLaw_map hk hT)
    (he b hb _ _)
  let test : Set (Fin (2 * N + 1) → J → Bool) := {z | ∀ j : J, z (I j) j = true}
  have htest : MeasurableSet test := (Set.toFinite test).measurableSet
  have hpre : T ⁻¹' test = R ⁻¹' (univ.pi v) := by
    ext z
    simp [T, test, window, symbolCoding, b, R, hI]
  have htst := hcond.2 test htest t ht
  change (∫⁻ x in t, ((k x).map T : Measure _) test ∂P.completion) =
    P.completion (t ∩ X ⁻¹' (T ⁻¹' test)) at htst
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hT htest, hpre] at htst
  change (∫⁻ x in t, ((k x).map R : Measure _) (univ.pi v) ∂P.completion) =
    P.completion (t ∩ X ⁻¹' (R ⁻¹' (univ.pi v)))
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hR (MeasurableSet.pi countable_univ hv)]
    using htst

private theorem mapStationary {Ω A D : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace D] (p : ProbabilityMeasure Ω) {f : Ω → Path A}
    (hf : Measurable f) (hs : Stationary (p.map f)) {g : A → D} (hg : Measurable g) :
    Stationary (p.map (symbolCoding g ∘ f)) := by
  rw [← probMap_comp p hf (ShiftLimits.measurable_symbolCoding hg)]
  exact stationary_map hs (ShiftLimits.measurable_symbolCoding hg) (Eventually.of_forall fun _ => rfl)

private theorem jointZero {Ω A W E : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace W] [MeasurableSpace E] (p : ProbabilityMeasure Ω)
    {B : Ω → Path A} {Y : Ω → Path W} {X : Ω → Path E}
    (hB : Measurable B) (hY : Measurable Y) (hX : Measurable X)
    (hs : Stationary (p.map (fun x => pairPaths (pairPaths (B x) (Y x)) (X x))))
    (hzB : processEntropy (p.map B) = 0) (hzY : processEntropy (p.map Y) = 0) :
    processEntropy (p.map (fun x => pairPaths (B x) (Y x))) = 0 := by
  let D := fun x => pairPaths (B x) (Y x)
  have hD := measurable_pairPaths hB hY
  have hS : Stationary (p.map D) := mapStationary p
    (measurable_pairPaths hD hX) hs measurable_fst
  apply ComplexShiftLimits.processEntropyPairZero _ hS
  · change processEntropy ((p.map D).map (symbolCoding Prod.fst)) = 0
    rwa [probMap_comp p hD (ShiftLimits.measurable_symbolCoding measurable_fst)]
  · change processEntropy ((p.map D).map (symbolCoding Prod.snd)) = 0
    rwa [probMap_comp p hD (ShiftLimits.measurable_symbolCoding measurable_snd)]

private theorem pathToBlock {Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {G : MeasurableSpace Ω} {X : Ω → Path E}
    {K : Ω → Path (ProbabilityMeasure E)} (h : @IsConditionalLaw Ω _ m _ P G X (pathProduct K))
    (J : Finset ℤ) :
    @IsConditionalLaw Ω _ m _ P G (fun x (j : J) => X x j) (finiteKernelProduct K J) := by
  let R : Path E → J → E := fun z j => z j
  have hR : Measurable R := measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℤ)
  have he (x : Ω) : (pathProduct K x).map R = finiteKernelProduct K J x :=
    ProbabilityMeasure.toMeasure_injective
      (Measure.infinitePi_map_restrict (I := J) (fun j => (K x j : Measure E)))
  simpa only [he, R, Function.comp_def] using @conditionalLaw_map Ω _ _ m _ _ P G X _ h R hR

theorem persistence : Persistence := by
  intro Ω A E W m _ _ _ _ _ _ p B X Y hB hX hY D hs hzB hzY K P hprod
  let G := @kernelField Ω E m _ P K
  let H := @observedField Ω (A × W) m _ P D univ
  let L := @kernelAndBackground Ω E W m _ _ P K Y
  let _ : MeasurableSpace Ω := m
  let F (x : Ω) := pairPaths (B x) (X x)
  let μ := p.map F
  let U : Path (A × E) → Path E := symbolCoding Prod.snd
  let V : Path (A × E) → Path A := symbolCoding Prod.fst
  have hD : Measurable D := measurable_pairPaths hB hY
  have hF : Measurable F := measurable_pairPaths hB hX
  have hU : Measurable U := ShiftLimits.measurable_symbolCoding measurable_snd
  have hV : Measurable V := ShiftLimits.measurable_symbolCoding measurable_fst
  have hFQ : MeasurePreserving F P (μ : Measure _) := preserving_probMap p hF
  have hstat : Stationary μ := mapStationary p (measurable_pairPaths hD hX) hs
    (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)
  have hzero : processEntropy (p.map D) = 0 := jointZero p hB hY hX hs hzB hzY
  obtain ⟨kA, hkA, he, hr⟩ :=
    (RecoveryBridge.realizationRecovery p B X hB hX K).mp ⟨hstat, hzB, hprod⟩
  obtain ⟨k, hek, hobs⟩ := KernelFields.observedRecovery μ (kA ∘ V) hr
  have hk : Measurable k := measurable_pi_iff.mpr fun i =>
    (hobs.1 i).mono (measurable_pi_iff.mpr fun j : {j : ℤ | j < i} => measurable_pi_apply (j : ℤ)).comap_le le_rfl
  have hki : K =ᵐ[P] k ∘ X := he.trans (hFQ.quasiMeasurePreserving.ae hek)
  have hB_H : Measurable[H] B :=
    (ShiftLimits.measurable_symbolCoding measurable_fst).comp (pathMeasurable P D)
  have hY_H : Measurable[H] Y :=
    (ShiftLimits.measurable_symbolCoding measurable_snd).comp (pathMeasurable P D)
  have hK_H : Measurable[H] K := by
    intro s hs'
    obtain ⟨u, hu, hut⟩ := (observed_all P D).le _ ((hkA.comp hB_H) hs')
    exact (observed_all P D).ge _ ⟨u, hu, (he.preimage s).trans hut⟩
  have hGH : G ≤ H := fieldLe P hK_H
  have hH : H ≤ @completedField Ω m P m := observed_le_completion hD univ
  have hKL : Measurable[L] K := (ShiftLimits.measurable_symbolCoding measurable_fst).comp
    (pathMeasurable P (fun x => pairPaths (K x) (Y x)))
  have hLH : L ≤ H := fieldLe P (@measurable_pairPaths Ω _ _ H _ _ _ _ hK_H hY_H)
  have hsmall₀ := ComplexShiftLimits.ConditionOnKernel.conditionalPath μ (kA ∘ V) hr
  have hsmall : @IsConditionalLaw Ω _ m _ P G X (pathProduct K) := by
    have h := (transportLaw hFQ (hkA.comp hV) hU hsmall₀.1).mpr hsmall₀
    have heG := (lift_observed hFQ (kA ∘ V) univ).symm.trans (lift_kernel hFQ he)
    change IsConditionalLaw P (observedField P ((kA ∘ V) ∘ F) univ) X _ at h
    rw [heG] at h
    change IsConditionalLaw P G X _ at h
    rw [show G = completedField P (MeasurableSpace.comap K inferInstance) from observed_all P K] at h ⊢
    exact conditionalCongr h (he.symm.fun_comp (pathProduct (id : Path (ProbabilityMeasure E) → _)))
  have hlarge : @IsConditionalLaw Ω _ m _ P H X (pathProduct K) := by
    apply pathLawEnlarge hGH hH hX hsmall
    intro C _ _ _ b hb a n
    let f : ((A × W) × E) → C × (A × W) := fun z => (b z.2, z.1)
    have hf : Measurable f := (hb.comp measurable_snd).prodMk measurable_fst
    have hj := mapStationary p (measurable_pairPaths hD hX) hs hf
    have hlo := windowEntropyLower p ((ShiftLimits.measurable_symbolCoding hb).comp hX)
      hD hj hzero a n
    have hup := windowEntropyExact p hF (hkA.comp hV) hr he hb a n
    have hx : Measurable[m] (window a n ∘ symbolCoding b ∘ X) :=
      (measurable_window a n).comp ((ShiftLimits.measurable_symbolCoding hb).comp hX)
    have hmass : P univ = 1 := measure_univ (μ := p.toMeasure)
    let mc : MeasurableSpace Ω := @completedField Ω m P m
    let M : @Measure Ω mc := @Measure.completion Ω m P
    have : @IsProbabilityMeasure Ω mc M := ⟨hmass⟩
    have hx' : Measurable[mc] (window a n ∘ symbolCoding b ∘ X) :=
      hx.mono le_eventuallyMeasurableSpace le_rfl
    exact le_antisymm (ComplexShiftLimits.EntropyFacts.conditioningDecreases (m := mc) M hGH hH hx')
      (hup.le.trans hlo)
  have hmiddle := restrictLaw hlarge hLH (@measurablePathProduct Ω E L _ K hKL)
  exact ⟨⟨k, hk, hki⟩, hsmall, hmiddle, hlarge, pathToBlock hmiddle⟩

open private stationary_of_sample
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

private theorem observedCongr {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} {U V : Ω → Path D} (h : U =ᵐ[P] V) :
    observedField P U univ = observedField P V univ := by
  rw [observed_all, observed_all]
  apply le_antisymm
  · rintro s ⟨_, ⟨t, ht, rfl⟩, hst⟩
    exact ⟨V ⁻¹' t, ⟨t, ht, rfl⟩, hst.trans (h.preimage t)⟩
  · rintro s ⟨_, ⟨t, ht, rfl⟩, hst⟩
    exact ⟨U ⁻¹' t, ⟨t, ht, rfl⟩, hst.trans (h.symm.preimage t)⟩

theorem pathFactor : PathFactor := by
  intro Ω A E W m _ _ _ _ _ _ p B X Y hB hX hY D hs hzB hzY K P hprod hYX
  classical
  obtain ⟨⟨k, hk, he⟩, hsmall, hmid, _, _⟩ :=
    persistence p B X Y hB hX hY hs hzB hzY K hprod
  let G := @kernelField Ω E m _ P K
  let H := @kernelAndBackground Ω E W m _ _ P K Y
  let _ : MeasurableSpace Ω := m
  let T := fun x => pairPaths (K x) (Y x)
  have hYH : Measurable[H] Y := (ShiftLimits.measurable_symbolCoding measurable_snd).comp
    (pathMeasurable P T)
  have hH : H ≤ @completedField Ω m P m := by
    have hKc : Measurable[@completedField Ω m P m] K :=
      (hk.comp hX).eventuallyMeasurable_of_eventuallyEq he
    have hT0 : Measurable[@completedField Ω m P m] T :=
      @measurable_pairPaths Ω _ _ (@completedField Ω m P m) _ _ _ _ hKc
        (hY.mono le_eventuallyMeasurableSpace le_rfl)
    rw [show H = completedField P (MeasurableSpace.comap T inferInstance) from observed_all P T]
    exact (completed_mono hT0.comap_le).trans (completed_idem P m).le
  intro s hs'
  let t := Y ⁻¹' s
  have htH : MeasurableSet[H] t := hYH hs'
  obtain ⟨_, ⟨u, hu, rfl⟩, htu⟩ :=
    (observed_all P X).le _ (hYX hs')
  let mc : MeasurableSpace Ω := @completedField Ω m P m
  let M : @Measure Ω mc := @Measure.completion Ω m P
  let r (x : Ω) : ℝ≥0∞ := (pathProduct K x : Measure (Path E)) u
  let v : Ω → ℝ≥0∞ := t.indicator 1
  have hv : Measurable[H] v := measurable_const.indicator htH
  have hrH : Measurable[H] r := @measurable_probEval Ω (Path E) H _ _ hmid.1 u hu
  have : @IsProbabilityMeasure Ω mc M := ⟨measure_univ (μ := P)⟩
  have hσ : SigmaFinite (M.trim hH) := (isFiniteMeasure_trim (μ := M) hH).toSigmaFinite
  have hr : r =ᵐ[M] v := by
    refine (ae_eq_condLExp hH M (hσ := hσ) v hrH ?_).trans ?_
    · intro w hw
      have hit : (∫⁻ x in w, v x ∂M) = M (w ∩ t) :=
        (@setLIntegral_indicator Ω mc M t w (hH t htH) 1).trans
          ((@lintegral_const Ω mc (@Measure.restrict Ω mc M (t ∩ w)) 1).trans
            ((one_mul _).trans
              ((Measure.restrict_apply_univ (μ := M) _).trans (congrArg M (inter_comm t w)))))
      exact (hmid.2 u hu w hw).trans
        ((measure_congr (EventuallyEqSet.inter (EventuallyEq.rfl (f := w)) htu.symm)).trans hit.symm)
    · rw [condLExp_eq_self hH M (hσ := hσ) hv]
  have hrG : Measurable[G] r := @measurable_probEval Ω (Path E) G _ _ hsmall.1 u hu
  have hsat : @completedField Ω m P G = G := by
    unfold G kernelField observedField
    exact @completed_idem Ω m P _
  apply hsat.le
  refine ⟨r ⁻¹' {1}, hrG (measurableSet_singleton 1), ?_⟩
  filter_upwards [hr] with x hx
  change (x ∈ t) = (r x ∈ ({1} : Set ℝ≥0∞))
  rw [hx]
  by_cases h : x ∈ t <;> simp [v, h]

private theorem lawWithParameter {Ω E W : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace W] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : MeasurableSpace Ω} (hG : G ≤ @completedField Ω m P m)
    {X : Ω → E} {Y : Ω → W} (hX : Measurable[m] X) (hY : Measurable[m] Y)
    (hYG : Measurable[G] Y) {k : Ω → ProbabilityMeasure E}
    (h : @IsConditionalLaw Ω E m _ P G X k) :
    @IsConditionalLaw Ω (E × W) m _ P G (fun x => (X x, Y x))
      (fun x => (k x).map (fun e => (e, Y x))) := by
  classical
  let _ : MeasurableSpace Ω := m
  let q (x : Ω) := (k x).map (fun e => (e, Y x))
  have he (s : Set E) (hs : MeasurableSet s) (t : Set W) (ht : MeasurableSet t) :
      (fun x => (q x : Measure (E × W)) (s ×ˢ t)) =
        (Y ⁻¹' t).indicator (fun x => (k x : Measure E) s) := by
    funext x
    rw [show (q x : Measure (E × W)) = Measure.map (fun e => (e, Y x)) (k x : Measure E) from rfl,
      Measure.map_apply measurable_prodMk_right (hs.prod ht)]
    by_cases hy : Y x ∈ t
    · rw [Set.indicator_of_mem (show x ∈ Y ⁻¹' t from hy)]
      congr 1
      ext e
      simp [hy]
    · rw [Set.indicator_of_notMem (show x ∉ Y ⁻¹' t from hy)]
      have hz : (fun e : E => (e, Y x)) ⁻¹' (s ×ˢ t) = ∅ := by ext e; simp [hy]
      rw [hz, measure_empty]
  have hq : Measurable[G] q := by
    apply Measurable.subtype_mk
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_prod.symm isPiSystem_prod
    rintro _ ⟨s, hs, t, ht, rfl⟩
    change Measurable[G] (fun x => (q x : Measure (E × W)) (s ×ˢ t))
    rw [he s hs t ht]
    exact (@measurable_probEval Ω E G _ k h.1 s hs).indicator (hYG ht)
  refine lawOfTests hG (hX.prodMk hY) hq _ generateFrom_prod.symm isPiSystem_prod ?_
  rintro _ ⟨s, hs, t, ht, rfl⟩ w hw
  let mc : MeasurableSpace Ω := @completedField Ω m P m
  let M : @Measure Ω mc := @Measure.completion Ω m P
  let u := Y ⁻¹' t
  change (∫⁻ x in w, (q x : Measure (E × W)) (s ×ˢ t) ∂M) =
    M (w ∩ (fun a => (X a, Y a)) ⁻¹' (s ×ˢ t))
  calc
    _ = ∫⁻ x in w, u.indicator (fun x => (k x : Measure E) s) x ∂M :=
      lintegral_congr_ae (Eventually.of_forall (congrFun (he s hs t ht)))
    _ = ∫⁻ x in u ∩ w, (k x : Measure E) s ∂M :=
      @setLIntegral_indicator Ω mc M u w (hG _ (hYG ht)) _
    _ = M ((u ∩ w) ∩ X ⁻¹' s) := h.2 s hs (u ∩ w) ((hYG ht).inter hw)
    _ = _ := by
      congr 1
      ext x
      simp [u, and_left_comm, and_comm]

theorem adjoinAndCode : AdjoinAndCode := by
  intro Ω A E W F m _ _ _ _ _ _ _ _ p B X Y hB hX hY D hs hzB hzY K P hprod b hb Z
  have hlarge := (persistence p B X Y hB hX hY hs hzB hzY K hprod).2.2.2.1
  let H := @observedField Ω (A × W) m _ P D univ
  let _ : MeasurableSpace Ω := m
  have hD : Measurable D := measurable_pairPaths hB hY
  have hH : H ≤ @completedField Ω m P m := observed_le_completion hD univ
  have hYH : Measurable[H] Y := (ShiftLimits.measurable_symbolCoding measurable_snd).comp
    (pathMeasurable P D)
  have hstat : Stationary (p.map (fun x => pairPaths (D x) (Z x))) :=
    mapStationary p (measurable_pairPaths hD hX) hs
      (measurable_fst.prodMk (hb.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  refine ⟨jointZero p hB hY hX hs hzB hzY, hstat, ?_⟩
  constructor
  · intro i
    have hsite : @IsConditionalLaw Ω E m _ P H (fun x => X x i) (fun x => K x i) := by
      have he (x : Ω) : (pathProduct K x).map (fun z => z i) = K x i :=
        ProbabilityMeasure.toMeasure_injective (Measure.infinitePi_map_eval (fun j => (K x j : Measure E)) i)
      simpa only [he, Function.comp_def] using conditionalLaw_map hlarge (measurable_pi_apply i)
    have hi := lawWithParameter hH ((measurable_pi_apply i).comp hX)
      ((measurable_pi_apply i).comp hY) ((measurable_pi_apply i).comp hYH) hsite
    have he (x : Ω) : ((K x i).map (fun e => (e, Y x i))).map b =
        (K x i).map (fun e => b (e, Y x i)) :=
      probMap_comp _ measurable_prodMk_right hb
    simpa only [he, Function.comp_def] using conditionalLaw_map hi hb
  · intro J
    let R : Path E → J → E := fun z j => z j
    let S : Path W → J → W := fun z j => z j
    have hR : Measurable R := measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℤ)
    have hS : Measurable S := measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℤ)
    let f (q : (J → E) × (J → W)) (j : J) := b (q.1 j, q.2 j)
    have hf : Measurable f := measurable_pi_iff.mpr fun j =>
      hb.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
    have hblock := lawWithParameter hH (hR.comp hX) (hS.comp hY)
      (hS.comp hYH) (pathToBlock hlarge J)
    have he (x : Ω) : ((finiteKernelProduct K J x).map (fun z => (z, S (Y x)))).map f =
        finiteKernelProduct (fun x i => (K x i).map (fun e => b (e, Y x i))) J x := by
      rw [probMap_comp _ measurable_prodMk_right hf]
      apply ProbabilityMeasure.toMeasure_injective
      let g (j : J) (e : E) := b (e, Y x j)
      have hg (j : J) : Measurable (g j) := hb.comp measurable_prodMk_right
      let (j : J) : IsProbabilityMeasure (Measure.map (g j) (K x j : Measure E)) :=
        inferInstanceAs (IsProbabilityMeasure (((K x j).map (g j)) : Measure F))
      exact Measure.pi_map_pi (fun j => (hg j).aemeasurable)
    simpa only [he, Function.comp_def, R, S, f] using conditionalLaw_map hblock hf

theorem stationaryJoiningPersistence : StationaryJoiningPersistence := by
  intro A E _ _ _ _ μ K h
  let U : Path (A × E) → Path E := symbolCoding Prod.snd
  let V : Path (A × E) → Path A := symbolCoding Prod.fst
  have hU : Measurable U := ShiftLimits.measurable_symbolCoding measurable_snd
  have hV : Measurable V := ShiftLimits.measurable_symbolCoding measurable_fst
  obtain ⟨k, he, hobs⟩ := KernelFields.observedRecovery μ K h
  have hk : Measurable k := measurable_pi_iff.mpr fun i =>
    (hobs.1 i).mono
      (measurable_pi_iff.mpr fun j : {j : ℤ | j < i} => measurable_pi_apply (j : ℤ)).comap_le le_rfl
  refine ⟨k, hk, he, ?_⟩
  intro W _ _ ν hν hm hzero Q X Y L
  have hX : Measurable X := ShiftLimits.measurable_symbolCoding measurable_fst
  have hY : Measurable Y := ShiftLimits.measurable_symbolCoding measurable_snd
  let R : Measure (Path (A × E)) := μ
  have hmap : R.map U = Q.map X :=
    congrArg ProbabilityMeasure.toMeasure hm.symm
  have hMP := (ShiftLimits.stationary_iff_measurePreserving μ).mp h.1
  have hMQ := (ShiftLimits.stationary_iff_measurePreserving ν).mp hν
  have hMU : MeasurePreserving shift (R.map U) (R.map U) := by
    change MeasurePreserving shift ((secondProcessMarginal μ : ProcessLaw E) : Measure (Path E)) _
    exact (ShiftLimits.stationary_iff_measurePreserving _).mp
      (stationary_map h.1 hU (Eventually.of_forall fun _ => rfl))
  have hinv : Measurable (translate (-1) : Path E → Path E) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (i + -1)
  have hleft : translate (-1) ∘ shift =ᵐ[R.map U] (id : Path E → Path E) :=
    Eventually.of_forall fun z => by funext i; change z (i + -1 + 1) = z i; rw [neg_add_cancel_right]
  obtain ⟨κ, η, _, _, _, _, hπ, hT⟩ :=
    ComplexShiftLimits.StationaryCoupling.stationaryCoupling R Q U X shift shift shift
      (translate (-1)) hU.aemeasurable hX.aemeasurable hmap hMP hMQ hMU hinv hleft
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  let Ω := Path (A × E) × Path (E × W)
  let P : Measure Ω := ComplexShiftLimits.StationaryCoupling.Specs.relativeProduct (R.map U) κ η
  let p : ProbabilityMeasure Ω := ⟨P, hπ.1⟩
  have hF : MeasurePreserving (Prod.fst : Ω → Path (A × E)) P R := ⟨measurable_fst, hπ.2.1⟩
  have hS : MeasurePreserving (Prod.snd : Ω → Path (E × W)) P Q := ⟨measurable_snd, hπ.2.2.1⟩
  have heX : U ∘ (Prod.fst : Ω → Path (A × E)) =ᵐ[P] X ∘ Prod.snd := hπ.2.2.2.1
  let B := V ∘ (Prod.fst : Ω → Path (A × E))
  let Z := U ∘ (Prod.fst : Ω → Path (A × E))
  let C := Y ∘ (Prod.snd : Ω → Path (E × W))
  have hB : Measurable B := hV.comp measurable_fst
  have hZ : Measurable Z := hU.comp measurable_fst
  have hC : Measurable C := hY.comp measurable_snd
  have hstat : Stationary (p.map (fun x => pairPaths (pairPaths (B x) (C x)) (Z x))) :=
    stationary_of_sample hT (measurable_pairPaths (measurable_pairPaths hB hC) hZ)
      (Eventually.of_forall fun _ => rfl)
  have hzB : processEntropy (p.map B) = 0 := by
    have hBmap : p.map B = firstProcessMarginal μ :=
      ProbabilityMeasure.toMeasure_injective
        ((Measure.map_map hV measurable_fst).symm.trans (congrArg (Measure.map V) hF.map_eq))
    exact hBmap.symm ▸ h.2.1
  have hzC : processEntropy (p.map C) = 0 := by
    have hCmap : p.map C = secondProcessMarginal ν :=
      ProbabilityMeasure.toMeasure_injective
        ((Measure.map_map hY measurable_snd).symm.trans (congrArg (Measure.map Y) hS.map_eq))
    exact hCmap.symm ▸ hzero
  have hprod : RecoveryBridgeSpecs.RealizationProduct P B Z (K ∘ Prod.fst) := by
    obtain ⟨_, _, hi, hj⟩ := (RecoveryBridge.joiningRecovery μ K).mpr h
    refine ⟨fun i => ?_, fun J => ?_⟩
    · exact (transportLaw hF hV ((measurable_pi_apply i).comp hU) (hi i).1).mpr (hi i)
    · exact (transportLaw hF hV
        (measurable_pi_iff.mpr fun j : J => (measurable_pi_apply (j : ℤ)).comp hU)
        (hj J).1).mpr (hj J)
  have h₀ := (persistence p B Z C hB hZ hC hstat hzB hzC (K ∘ Prod.fst) hprod).2.2.1
  have he' : K ∘ (Prod.fst : Ω → Path (A × E)) =ᵐ[P] k ∘ Z :=
    hF.quasiMeasurePreserving.ae he
  have heK : K ∘ (Prod.fst : Ω → Path (A × E)) =ᵐ[P] L ∘ Prod.snd :=
    he'.trans (heX.fun_comp k)
  let D (x : Path (E × W)) := pairPaths (L x) (Y x)
  have hd : Measurable D := measurable_pairPaths (hk.comp hX) hY
  have hfield : kernelAndBackground P (K ∘ Prod.fst) C = observedField P (D ∘ Prod.snd) univ :=
    observedCongr (heK.mono fun x hx => congrArg (fun z => pairPaths z (C x)) hx)
  change IsConditionalLaw P (kernelAndBackground P (K ∘ Prod.fst) C) Z _ at h₀
  rw [hfield] at h₀
  have h₁ : IsConditionalLaw P (observedField P (D ∘ Prod.snd) univ)
      (X ∘ Prod.snd) (pathProduct L ∘ Prod.snd) := by
    rw [observed_all] at h₀ ⊢
    have ht := conditionalCongr h₀
      (heK.fun_comp (pathProduct (id : Path (ProbabilityMeasure E) → _)))
    refine ⟨ht.1, fun s hs t htm => (ht.2 s hs t htm).trans ?_⟩
    exact measure_congr (EventuallyEqSet.inter (EventuallyEq.rfl (f := t)) (heX.preimage s))
  have hkD : Measurable[observedField Q D univ] L :=
    (ShiftLimits.measurable_symbolCoding measurable_fst).comp (pathMeasurable Q D)
  have hpD : Measurable[observedField Q D univ] (pathProduct L) :=
    @measurablePathProduct _ _ (observedField Q D univ) _ L hkD
  have hpath := (transportLaw hS hd hX hpD).mp h₁
  refine ⟨hpath, pathToBlock hpath, ?_⟩
  intro F _ _ b hb
  let B₀ (x : Ω) := pairPaths (B x) (C x)
  let Z₀ (x : Ω) (i : ℤ) := b (Z x i, C x i)
  let k₀ (x : Ω) (i : ℤ) := (K x.1 i).map (fun e => b (e, C x i))
  have hB₀ : Measurable B₀ := measurable_pairPaths hB hC
  have hZ₀ : Measurable Z₀ :=
    (ShiftLimits.measurable_symbolCoding hb).comp (measurable_pairPaths hZ hC)
  obtain ⟨hz₀, hs₀, hp₀⟩ := adjoinAndCode p B Z C hB hZ hC hstat hzB hzC
    (K ∘ Prod.fst) hprod b hb
  obtain ⟨l, _, _, hrec⟩ :=
    (RecoveryBridge.realizationRecovery p B₀ Z₀ hB₀ hZ₀ k₀).mp ⟨hs₀, hz₀, hp₀⟩
  let ρ := p.map (fun x => pairPaths (B₀ x) (Z₀ x))
  have hobsρ : secondProcessMarginal ρ = p.map Z₀ :=
    probMap_comp p (measurable_pairPaths hB₀ hZ₀)
      (ShiftLimits.measurable_symbolCoding measurable_snd)
  have hZν : Z₀ =ᵐ[P] symbolCoding b ∘ Prod.snd :=
    heX.mono fun x hx => by
      funext i
      change b (Z x i, C x i) = b (X x.2 i, Y x.2 i)
      exact congrArg (fun z => b (z, C x i)) (congrFun hx i)
  have hmapν : p.map Z₀ = ν.map (symbolCoding b) :=
    ProbabilityMeasure.toMeasure_injective ((Measure.map_congr hZν).trans
      ((Measure.map_map (ShiftLimits.measurable_symbolCoding hb) measurable_snd).symm.trans
        (congrArg (Measure.map (symbolCoding b)) hS.map_eq)))
  exact ⟨ρ, l ∘ symbolCoding Prod.fst, hobsρ.trans hmapν,
    (RecoveryBridge.joiningRecovery ρ _).mpr hrec⟩

theorem iidJoiningIndependent : IidJoiningIndependent :=
  ComplexShiftLimits.iidZeroEntropyJoining

end
end ArithmeticShiftLaws.JoinPersistence
