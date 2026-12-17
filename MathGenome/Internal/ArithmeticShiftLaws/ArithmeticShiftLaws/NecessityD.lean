import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.NecessityD
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ArithmeticExtraction
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterMoments
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Model
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal ProbabilityTheory

namespace ArithmeticShiftLaws

open ArithmeticExtractionSpec (HasExtraction Joining PhaseIndex observation)
open NecessityDSpec ShiftLawSpec CharacterDataSpec StabilizeSpec
open ComplexShiftLimits.EntropySpec (IsConditionalLaw completedField finiteKernelProduct)
open private measurableBlockProduct from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterMoments
open private continuous_translate from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseCorrections
open private map_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
open private setLIntegral_completion_congr from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CompletedLaws

noncomputable section

set_option synthInstance.maxSize 1024

/-- The stabilized index set can be used after further restriction of the cutoffs. -/
private theorem conditionalPhaseKernel {I E : Type} [Countable I] [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase)
    (S : Set (CharacterExponent I)) (hS : S = admissibleExponents N f)
    (d : S → CharacterComparison) (c : S → Circle) (m : S → ℂ)
    (obs : ℕ → ℕ → E) (μ : ProbabilityMeasure (JointPoint I S E))
    (hInv : APhaseEstimatesSpec.PhaseInverseEstimate)
    (hL : APhaseEstimatesSpec.PhaseResidualFactorization)
    (hStable : StabilizedComparisonTests N f)
    (hd : IsCharacterComparisonFamily N f Subtype.val d)
    (hm : ∀ i, HasCharacterCentreLimit N (d i) (c i) ∧
      HasResidualMeanLimit N (d i) (fun j => characterMonomial (f j) i.val) (m i))
    (hμ : IsPrefixLimitAlong N
      (fun j => StabilizeSpec.jointSampleLaw (N j) (f j) Subtype.val d j (obs j)) μ) :
    ∃ K : BackgroundSpec.Site S → ProbabilityMeasure (I → Circle),
      Measurable K ∧
      (∀ h : ℤ, @IsConditionalLaw _ _ Prod.instMeasurableSpace MeasurableSpace.pi
        (μ : Measure (JointPoint I S E))
        (completedField (μ : Measure (JointPoint I S E))
          (MeasurableSpace.comap Prod.fst inferInstance))
        (fun x => x.2.1.1 h) (fun x => K (BackgroundSpec.expandBackground x.1 h))) ∧
      ∀ H : Finset ℤ, @IsConditionalLaw _ _ Prod.instMeasurableSpace MeasurableSpace.pi
        (μ : Measure (JointPoint I S E))
        (completedField (μ : Measure (JointPoint I S E))
          (MeasurableSpace.comap Prod.fst inferInstance))
        (fun x (h : H) => x.2.1.1 h)
        (finiteKernelProduct (fun x h => K (BackgroundSpec.expandBackground x.1 h)) H) := by
  subst S
  exact (characterMoments N f d c m obs μ hInv hL hStable hd hm hμ).2

private theorem ae_agree_of_tendsto {A E : Type*}
    [MeasurableSpace A] [TopologicalSpace A] [HasOuterApproxClosed A] [BorelSpace A]
    [TopologicalSpace E] [T2Space E] {a b : A → E}
    (ha : Continuous a) (hb : Continuous b) {μ : ProbabilityMeasure A}
    {μs : ℕ → ProbabilityMeasure A} (ht : Tendsto μs atTop (𝓝 μ))
    (he : ∀ j, ∀ᵐ x ∂(μs j : Measure A), a x = b x) :
    ∀ᵐ x ∂(μ : Measure A), a x = b x := by
  let s := {x | a x = b x}
  have hs : IsClosed s := isClosed_eq ha hb
  have hmass (j : ℕ) : (μs j : Measure A) s = 1 :=
    (mem_ae_iff_prob_eq_one hs.measurableSet).1 (he j)
  exact (mem_ae_iff_prob_eq_one hs.measurableSet).2
    (le_antisymm (prob_le_one) (by
      simpa only [hmass, limsup_const] using ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hs))

/-- Push a conditional law through a Borel map that may depend on the conditioning parameter. -/
private theorem pushConditionalLaw {W B O A D : Type*}
    [MeasurableSpace W] [MeasurableSpace B] [MeasurableSpace O]
    [MeasurableSpace A] [MeasurableSpace D]
    (μ : ProbabilityMeasure W) (p : W → B × O) (hp : Measurable p)
    (F : W → A) (hFm : Measurable F) (Y : B × O → D) (hY : Measurable Y)
    (g : B → A → D) (hg : Measurable (Function.uncurry g))
    (K : B → ProbabilityMeasure A) (hK : Measurable K)
    (k : B → ProbabilityMeasure D) (hk : Measurable k)
    (hkMap : ∀ b, (K b).map (g b) = k b)
    (hYF : ∀ᵐ x ∂(μ : Measure W), Y (p x) = g (p x).1 (F x))
    (hF : IsConditionalLaw (μ : Measure W)
      (completedField (μ : Measure W) (MeasurableSpace.comap (Prod.fst ∘ p) inferInstance)) F (K ∘ Prod.fst ∘ p)) :
    IsConditionalLaw (μ.map p : Measure (B × O))
      (completedField (μ.map p : Measure (B × O)) (MeasurableSpace.comap Prod.fst inferInstance))
      Y (k ∘ Prod.fst) := by
  let b : W → B := Prod.fst ∘ p
  have hb : Measurable b := measurable_fst.comp hp
  let η : Kernel B A := ⟨fun z => (K z : Measure A), measurable_subtype_coe.comp hK⟩
  let : IsMarkovKernel η := ⟨fun z => (K z).prop⟩
  have hdis : (μ : Measure W).map (fun x => (b x, F x)) =
      ((μ : Measure W).map b) ⊗ₘ η := by
    apply Measure.ext_prod
    intro e s he hs
    have hBe : @MeasurableSet W (MeasurableSpace.comap b inferInstance) (b ⁻¹' e) :=
      ⟨e, he, rfl⟩
    have ht := hF.2 s hs (b ⁻¹' e) (MeasurableSet.eventuallyMeasurableSet hBe)
    have htest : Measurable (fun x => (K (b x) : Measure A) s) :=
      (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (hK.comp hb))
    have ht' : (∫⁻ x in b ⁻¹' e, (K (b x) : Measure A) s ∂(μ : Measure W)) =
        (μ : Measure W) (b ⁻¹' e ∩ F ⁻¹' s) :=
      (setLIntegral_completion_congr (μ : Measure W) (hb he) (EventuallyEq.rfl)
        htest (EventuallyEq.rfl)).symm.trans ht
    rw [Measure.map_apply (hb.prodMk hFm) (he.prod hs),
      Measure.compProd_apply_prod he hs, Measure.restrict_map hb he,
      lintegral_map (η.measurable_coe hs) hb]
    exact ht'.symm
  let P : Measure (B × O) := μ.map p
  have hP : P = (μ : Measure W).map p := ProbabilityMeasure.toMeasure_map _
  refine ⟨?_, ?_⟩
  · exact (hk.comp (Measurable.of_comap_le le_rfl)).mono
      le_eventuallyMeasurableSpace le_rfl
  intro s hs t ht
  obtain ⟨t₀, ⟨e, he, rfl⟩, hte⟩ := ht
  have hkEval : Measurable (fun z => (k z : Measure D) s) :=
    (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hk)
  refine (setLIntegral_completion_congr P (measurable_fst he) hte
    (hkEval.comp measurable_fst) (EventuallyEq.rfl)).trans ?_
  have hrepl : P.completion (t ∩ Y ⁻¹' s) = P ((Prod.fst ⁻¹' e) ∩ Y ⁻¹' s) :=
    measure_congr (ae_eq_set_inter hte (EventuallyEq.rfl))
  rw [hrepl, hP, Measure.restrict_map hp (measurable_fst he),
    lintegral_map (hkEval.comp measurable_fst) hp,
    Measure.map_apply hp ((measurable_fst he).inter (hY hs))]
  let T : Set (B × A) := (Prod.fst ⁻¹' e) ∩ Function.uncurry g ⁻¹' s
  have hT : MeasurableSet T := (measurable_fst he).inter (hg hs)
  calc
    _ = ∫⁻ z in e, (k z : Measure D) s ∂((μ : Measure W).map b) := by
      rw [Measure.restrict_map hb he, lintegral_map hkEval hb]
      rfl
    _ = (((μ : Measure W).map b) ⊗ₘ η) T := by
      rw [Measure.compProd_apply hT, ← lintegral_indicator he]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ e
      · rw [indicator_of_mem hz]
        have hsec : (Prod.mk z) ⁻¹' T = g z ⁻¹' s := by ext a; simp [T, hz]
        have hg' : Measurable (g z) :=
          hg.comp (measurable_const.prodMk measurable_id)
        rw [hsec, ← hkMap z, ProbabilityMeasure.toMeasure_map, Measure.map_apply hg' hs]
        rfl
      · have hsec : (Prod.mk z) ⁻¹' T = ∅ := by ext a; simp [T, hz]
        rw [indicator_of_notMem hz, hsec, measure_empty]
    _ = (μ : Measure W) ((fun x => (b x, F x)) ⁻¹' T) := by
      rw [← hdis, Measure.map_apply (hb.prodMk hFm) hT]
    _ = _ := by
      apply measure_congr
      filter_upwards [hYF] with x hx
      simp [T, b, hx]

/-- Sitewise pushforward carries the phase block product to the observation block product. -/
private theorem conditionalObservation {I J : Type} [Countable I] [Countable J]
    {r : ℕ} {E : Type} [MeasurableSpace E]
    (μ : ProbabilityMeasure (JointPoint I J E))
    (y : E → Path (Fin r → ℂ)) (hy : Measurable y)
    (Ψ : ResidueSpecs.profiniteIntValue × (I → Circle) → (Fin r → ℂ))
    (hΨ : Measurable Ψ)
    (hread : ∀ᵐ x ∂(μ : Measure (JointPoint I J E)), ∀ h,
      y x.2.2 h = Ψ (ResidueSpecs.translateValue h x.1.1, x.2.1.1 h))
    (K : BackgroundSpec.Site J → ProbabilityMeasure (I → Circle)) (hK : Measurable K)
    (hsite : ∀ h : ℤ, @IsConditionalLaw _ _ Prod.instMeasurableSpace MeasurableSpace.pi
        (μ : Measure (JointPoint I J E))
        (completedField (μ : Measure (JointPoint I J E))
          (MeasurableSpace.comap Prod.fst inferInstance))
        (fun x => x.2.1.1 h) (fun x => K (BackgroundSpec.expandBackground x.1 h)))
    (hblock : ∀ H : Finset ℤ, @IsConditionalLaw _ _ Prod.instMeasurableSpace MeasurableSpace.pi
        (μ : Measure (JointPoint I J E))
        (completedField (μ : Measure (JointPoint I J E))
          (MeasurableSpace.comap Prod.fst inferInstance))
        (fun x (h : H) => x.2.1.1 h)
        (finiteKernelProduct (fun x h => K (BackgroundSpec.expandBackground x.1 h)) H)) :
    let p := fun (x : JointPoint I J E) => (x.1, y x.2.2)
    let joint := μ.map p
    ∃ κ : BackgroundSpec.Site J → ProbabilityMeasure (Fin r → ℂ),
      Measurable κ ∧ ModelSpec.hasSamplingProducts joint (ModelSpec.siteLaws κ) ∧
      ∀ h : ℤ, @IsConditionalLaw _ _ Prod.instMeasurableSpace MeasurableSpace.pi
        (joint : Measure (BackgroundSpec.Point J × Path (Fin r → ℂ)))
        (completedField (joint : Measure (BackgroundSpec.Point J × Path (Fin r → ℂ)))
          (MeasurableSpace.comap Prod.fst inferInstance))
        (fun x => x.2 h) (fun x => ModelSpec.siteLaws κ x.1 h) := by
  intro p joint
  let site (h : ℤ) (b : BackgroundSpec.Point J) := BackgroundSpec.expandBackground b h
  have hs (h : ℤ) : Measurable (site h) :=
    (measurable_pi_apply h).comp measurableExpandBackground
  let g (h : ℤ) (b : BackgroundSpec.Point J) (a : I → Circle) :=
    Ψ ((site h b).1, a)
  have hg (h : ℤ) : Measurable (Function.uncurry (g h)) :=
    hΨ.comp (((hs h).fst.comp measurable_fst).prodMk measurable_snd)
  let κ (s : BackgroundSpec.Site J) := (K s).map (fun a => Ψ (s.1, a))
  have hκ : Measurable κ := by
    apply (measurableKernelIff (B := BackgroundSpec.Site J) (E := Fin r → ℂ) κ).mpr
    intro s hs'
    let η : Kernel (BackgroundSpec.Site J) (I → Circle) :=
      ⟨fun z => (K z : Measure (I → Circle)), measurable_subtype_coe.comp hK⟩
    let : IsMarkovKernel η := ⟨fun z => (K z).prop⟩
    have hset : MeasurableSet {v : BackgroundSpec.Site J × (I → Circle) |
        Ψ (v.1.1, v.2) ∈ s} := (hΨ.comp (measurable_fst.fst.prodMk measurable_snd)) hs'
    convert Kernel.measurable_kernel_prodMk_left (κ := η) hset using 1
    funext z
    exact Measure.map_apply (hΨ.comp (measurable_const.prodMk measurable_id)) hs'
  have hp : Measurable p := measurable_fst.prodMk (hy.comp measurable_snd.snd)
  refine ⟨κ, hκ, ?_, ?_⟩
  · intro H
    let kA (b : BackgroundSpec.Point J) :=
      finiteKernelProduct (fun w h => K (site h w)) H b
    let kD (b : BackgroundSpec.Point J) :=
      finiteKernelProduct (ModelSpec.siteLaws κ) H b
    have hA : Measurable kA := measurableBlockProduct fun i : H => hK.comp (hs i)
    have hD : Measurable kD := measurableBlockProduct fun i : H => hκ.comp (hs i)
    let gH (b : BackgroundSpec.Point J) (a : H → I → Circle) (i : H) := g i b (a i)
    have hgH : Measurable (Function.uncurry gH) := Measurable.of_eval fun i =>
      (hg i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hmap (b : BackgroundSpec.Point J) : (kA b).map (gH b) = kD b := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      change (Measure.pi (fun i : H => (K (site i b) : Measure (I → Circle)))).map
        (fun a (i : H) => g i b (a i)) = Measure.pi (fun i : H => (κ (site i b) : Measure (Fin r → ℂ)))
      have hg' (i : H) : Measurable (g i b) :=
        (hg i).comp (measurable_const.prodMk measurable_id)
      simpa only [κ, ProbabilityMeasure.toMeasure_map] using
        (Measure.pi_map_pi (μ := fun i : H => (K (site i b) : Measure (I → Circle)))
          (f := fun i : H => g i b) (fun i => (hg' i).aemeasurable))
    exact pushConditionalLaw μ p hp (fun x (i : H) => x.2.1.1 i)
      (Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_snd.fst.fst)
      (fun x (i : H) => x.2 i)
      (Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_snd)
      gH hgH kA hA kD hD hmap (hread.mono fun x hx => funext fun i => hx i) (hblock H)
  · intro h
    exact pushConditionalLaw μ p hp (fun x => x.2.1.1 h)
      ((measurable_pi_apply h).comp measurable_snd.fst.fst)
      (fun x => x.2 h) ((measurable_pi_apply h).comp measurable_snd)
      (g h) (hg h) (K ∘ site h) (hK.comp (hs h)) (κ ∘ site h) (hκ.comp (hs h))
      (fun _ => rfl) (hread.mono fun x hx => hx h) (hsite h)

private theorem necessity_of_extraction
    (hInv : APhaseEstimatesSpec.PhaseInverseEstimate)
    (hL : APhaseEstimatesSpec.PhaseResidualFactorization)
    {r : ℕ} {d₀ : Fin r → ℂ} {X : ℕ → ℕ → Fin r → ℂ} {N : ℕ → ℕ+}
    {ν : MarkedLaw (Fin r → ℂ)} {θ : ℕ → ℕ} (hθ : StrictMono θ)
    (hN : Tendsto (fun j => (N (θ j) : ℕ)) atTop atTop)
    (hex : HasExtraction d₀ (X ∘ θ) (N ∘ θ) ν) :
    sampledExtension d₀ X N ν := by
  classical
  let : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  obtain ⟨M, v, coeff, φ, V, C, ρ, Ψ, hφ, _, _, _, _, _, _, hρ, hmarks, _, _, _, _, hΨ, hread⟩ := hex
  let N₁ := N ∘ θ ∘ φ
  let f₁ (j : ℕ) (i : PhaseIndex M) : CoreSpec.CompletePhase :=
    ShiftLimits.Phase.ofPrimeValues (v (φ j) i)
  let obs₁ (j n : ℕ) : Joining M :=
    (((observation d₀ (X (θ (φ j))) (N₁ j) n, (n : ResidueSpecs.profiniteIntValue)),
        PhaseCorrectionsSpec.phaseReadings (v (φ j)) n), coeff (φ j))
  obtain ⟨α, hα, hStable⟩ := stabilizeComparisonTests N₁ f₁
  let N₂ := N₁ ∘ α
  let f₂ := f₁ ∘ α
  let S := admissibleExponents N₂ f₂
  obtain ⟨β, d, c, m, μ, hβ, hd, hm, hμ, hObs, hBack, _⟩ :=
    extractCharacterComparisons N₂ f₂ (J := S) Subtype.val (obs₁ ∘ α) ρ
      (hN.comp (hφ.comp hα).tendsto_atTop) hStable Subtype.prop
      (hρ.comp hα.tendsto_atTop)
  obtain ⟨hStable', hS⟩ := stabilizedTestsSubsequence N₂ f₂ β hStable hβ
  obtain ⟨K, hK, hsite, hblock⟩ := conditionalPhaseKernel (N₂ ∘ β) (f₂ ∘ β) S hS.symm
    d c m (obs₁ ∘ α ∘ β) μ hInv hL hStable' hd
    (fun i => ⟨(hm i).1, (hm i).2.1⟩) ⟨hBack.2.1, hμ⟩
  let q : ℕ → ℕ := θ ∘ φ ∘ α ∘ β
  let t (j : ℕ) (i : S) := (d i).frequency j
  let y (z : Joining M) : Path (Fin r → ℂ) := z.1.1.1.2
  let p (x : JointPoint (PhaseIndex M) S (Joining M)) := (x.1, y x.2.2)
  let joint := μ.map p
  have hy : Continuous y := by unfold y; fun_prop
  have hp : Continuous p := continuous_fst.prodMk (hy.comp continuous_snd.snd)
  have hZ : ∀ᵐ x ∂(μ : Measure (JointPoint (PhaseIndex M) S (Joining M))), x.1.1 = x.2.2.1.1.2 := by
    apply ae_agree_of_tendsto continuous_fst.fst continuous_snd.snd.fst.fst.snd hμ
    intro j
    rw [StabilizeSpec.jointSampleLaw, ProbabilityMeasure.toMeasure_map,
      ae_map_iff (measurable_of_countable _).aemeasurable (isClosed_eq
        continuous_fst.fst continuous_snd.snd.fst.fst.snd).measurableSet]
    exact Eventually.of_forall fun _ => rfl
  have hU : ∀ᵐ x ∂(μ : Measure (JointPoint (PhaseIndex M) S (Joining M))), x.1.2.1 = x.2.2.1.1.1.1 := by
    apply ae_agree_of_tendsto continuous_fst.snd.fst continuous_snd.snd.fst.fst.fst.fst hμ
    intro j
    rw [StabilizeSpec.jointSampleLaw, ProbabilityMeasure.toMeasure_map,
      ae_map_iff (measurable_of_countable _).aemeasurable (isClosed_eq
        continuous_fst.snd.fst continuous_snd.snd.fst.fst.fst.fst).measurableSet]
    exact Eventually.of_forall fun _ => rfl
  have hPhase (h : ℤ) : ∀ᵐ x ∂(μ : Measure (JointPoint (PhaseIndex M) S (Joining M))),
      x.2.1.1 h = fun i => x.2.2.1.2.1 i h := by
    apply ae_agree_of_tendsto ((continuous_apply h).comp continuous_snd.fst.fst)
      (continuous_pi fun i => (continuous_apply h).comp ((continuous_apply i).comp
        continuous_snd.snd.fst.snd.fst)) hμ
    intro j
    rw [StabilizeSpec.jointSampleLaw, ProbabilityMeasure.toMeasure_map,
      ae_map_iff (measurable_of_countable _).aemeasurable]
    · exact Eventually.of_forall fun _ => rfl
    · exact (isClosed_eq ((continuous_apply h).comp continuous_snd.fst.fst)
        (continuous_pi fun i => (continuous_apply h).comp ((continuous_apply i).comp
          continuous_snd.snd.fst.snd.fst))).measurableSet
  have hlift : ∀ᵐ x ∂(μ : Measure (JointPoint (PhaseIndex M) S (Joining M))), ∀ h,
      y x.2.2 h = Ψ (ResidueSpecs.translateValue h x.2.2.1.1.2, fun i => x.2.2.1.2.1 i h) := by
    rw [← hObs, ProbabilityMeasure.toMeasure_map,
      ae_map_iff (measurable_snd.snd.aemeasurable)] at hread
    · exact hread
    · have hmeas (h : ℤ) : MeasurableSet {z : Joining M |
          y z h = Ψ (ResidueSpecs.translateValue h z.1.1.2, fun i => z.1.2.1 i h)} := by
        refine measurableSet_eq_fun ((measurable_pi_apply h).comp hy.measurable) (hΨ.comp ?_)
        have hcoordinates : Measurable (fun z : Joining M => fun i : PhaseIndex M =>
            z.1.2.1 i h) := by
          apply Measurable.of_eval
          intro i
          exact (measurable_pi_apply h).comp ((measurable_pi_apply i).comp
            measurable_fst.snd.fst)
        exact ((continuous_translate h).measurable.comp measurable_fst.fst.snd).prodMk hcoordinates
      convert MeasurableSet.iInter hmeas using 1
      ext z
      simp [y]
  have hread' : ∀ᵐ x ∂(μ : Measure (JointPoint (PhaseIndex M) S (Joining M))), ∀ h,
      y x.2.2 h = Ψ (ResidueSpecs.translateValue h x.1.1, x.2.1.1 h) := by
    filter_upwards [hZ, ae_all_iff.2 hPhase, hlift] with x hz hf hx h
    rw [hz, hf h]
    exact hx h
  obtain ⟨κ, hκ, hproducts, hsingle⟩ :=
    conditionalObservation μ y hy.measurable Ψ hΨ hread' K hK hsite hblock
  have hbackEq : joint.map Prod.fst = μ.map Prod.fst :=
    map_map μ hp.measurable measurable_fst
  have hjoint : IsPrefixLimitAlong (N ∘ q)
      (fun j => empiricalJoint d₀ (X (q j)) (N (q j)) (t j)) joint := by
    refine ⟨hBack.2.1, ?_⟩
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hp
    convert ht using 1
    funext j
    unfold StabilizeSpec.jointSampleLaw empiricalJoint
    symm
    exact map_map _ (measurable_of_countable _) hp.measurable
  refine ⟨S, inferInstance, q, t, κ, joint, hθ.comp (hφ.comp (hα.comp hβ)),
    hBack.1, hjoint, ?_, ⟨?_, hκ, rfl, hproducts⟩, hsingle⟩
  · rw [map_map μ hp.measurable (by fun_prop), ← hmarks, ← hObs,
      map_map μ measurable_snd.snd (by fun_prop)]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    apply Measure.map_congr
    filter_upwards [hZ, hU] with x hz hu
    exact Prod.ext hz (Prod.ext hu rfl)
  · exact ⟨N ∘ q, t, hbackEq ▸ hBack⟩

theorem markedNecessity : markedNecessityStatement := by
  intro hInv hL r d X N hN ν hphase hν
  obtain ⟨θ, hθ, halong, hex⟩ := ArithmeticExtraction.markedExtraction r d X N hN ν hphase hν
  exact necessity_of_extraction hInv hL hθ halong.1 hex

theorem ordinaryNecessity : ordinaryNecessityStatement := by
  intro hInv hL r d X N hN ν hphase hν
  obtain ⟨ν', θ, hθ, halong, hproj, hex⟩ :=
    ArithmeticExtraction.ordinaryExtraction r d X N hN ν hphase hν
  exact ⟨ν', hproj, necessity_of_extraction hInv hL hθ halong.1 hex⟩

end
end ArithmeticShiftLaws
