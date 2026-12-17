import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Rescaling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RescalePrefix
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExtendZero
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalLaws
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal

namespace ComplexShiftLimits

open RescalingSpec RescalePrefixSpec EndpointActionSpec ComplexModelSpec
open PolynomialSpec PhaseModelSpec
open private tendsto_cutoff_of_ratio prefix_at_one positionSet unitIntervalScale from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RescalePrefix

noncomputable section

theorem positivePrefix : positivePrefixStatement := by
  intro f N M X c hf h hc hr
  by_cases hs : c ≤ 1
  · exact shorterPrefix f N M X c hf h hc hs hr
  by_cases hz : X = zeroComplexLaw
  · subst X
    let K : ℕ → Positive := fun j => (⌊c * (N j : ℝ)⌋₊).toPNat'
    have hK := extendZero f N c (lt_of_not_ge hs) hf h
    have hKr : Tendsto (fun j => (K j : ℝ) / (N j : ℝ)) atTop (𝓝 c) :=
      floorPrefix_ratio hc h.1
    have hratio : Tendsto (fun j => (M j : ℝ) / (K j : ℝ)) atTop (𝓝 1) := by
      have ht := hr.div hKr hc.ne'
      rw [div_self hc.ne'] at ht
      apply ht.congr
      intro j
      change ((M j : ℝ) / (N j : ℝ)) / ((K j : ℝ) / (N j : ℝ)) = _
      field_simp
    let hz : zeroComplexLaw ∈ ComplexModelLaws := ⟨.zero, trivial, rfl⟩
    have hz' : (endpointAction c ⟨zeroComplexLaw, hz⟩).val = zeroComplexLaw :=
      endpointActionModel c hc .zero trivial
    refine ⟨hz, tendsto_cutoff_of_ratio h.1 hc hr, ?_⟩
    change Tendsto (fun j => empiricalLaw (extend f) (M j)) atTop
      (𝓝 (endpointAction c ⟨zeroComplexLaw, hz⟩).val)
    rw [hz']
    exact prefix_at_one hK.2 hratio
  exact longerPrefix f N M X c hf h hz (lt_of_not_ge hs) hr

theorem fixedPrefix : fixedPrefixStatement := by
  intro f N X c hf h hc
  exact positivePrefix f N _ X c hf h hc (floorPrefix_ratio hc h.1)

open ResidueSpec (ProfiniteInt residueHaar ModelCharacter)
open ShiftLimits.ProcessSpec (iid circleHaar)
open private PoweredInput poweredInputMeasure rootedComplexSample poweredSample measurable_rootedComplexSample
  complexLaw_eq_rootSample from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
open private tagMeasure from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftWithResidues

private theorem map_map_prob {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (q : ProbabilityMeasure A) {F : A → B} {G : B → C}
    (hF : Measurable F) (hG : Measurable G) :
    (q.map F).map G = q.map (G ∘ F) :=
  Subtype.ext (Measure.map_map hG hF)

private theorem unitModel_phase (p : PhaseModelData) :
    modelPhaseWithPosition unitIntervalUniform p = phaseModelMarkedLaw p := by
  cases p <;> rfl

private theorem unitModel_path (m : ComplexModelData) :
    (modelWithPosition unitIntervalUniform m).map Prod.snd = complexModelLaw m := by
  cases m with
  | zero =>
    apply Subtype.ext
    change Measure.map Prod.snd (Measure.map (fun u : ℝ => (u, (0 : Path ℂ)))
      (unitIntervalUniform : Measure ℝ)) = Measure.dirac 0
    have hg : Measurable (fun u : ℝ => (u, (0 : Path ℂ))) := measurable_id.prodMk measurable_const
    rw [Measure.map_map measurable_snd hg]
    simp [Function.comp_def]
  | nonzero B a ℓ phase =>
    rw [modelWithPosition, unitModel_phase, map_map_prob _ measurable_snd measurable_snd]
    rfl

private theorem move_position {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (q : ProbabilityMeasure ℝ) (α : ProbabilityMeasure A) (ζ : ProbabilityMeasure Z) :
    MeasurePreserving (fun p : ℝ × (A × Z) => (p.2.2, (p.1, p.2.1)))
      ((q : Measure ℝ).prod ((α : Measure A).prod ζ))
      ((ζ : Measure Z).prod ((q : Measure ℝ).prod α)) := by
  have h := measurePreserving_prodAssoc (q : Measure ℝ) (α : Measure A) (ζ : Measure Z)
  exact (Measure.measurePreserving_swap (μ := (q : Measure ℝ).prod α) (ν := (ζ : Measure Z))).comp
    (MeasurePreserving.symm (MeasurableEquiv.prodAssoc : (ℝ × A) × Z ≃ᵐ ℝ × A × Z) h)

private theorem rooted_sampler {A : Type} [MeasurableSpace A] (α : ProbabilityMeasure A)
    (B : Set Nat.Primes) (a : RadialSpec.RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w : Phase) (ρ : ProbabilityMeasure Circle)
    (P : ℝ × A → Path Circle) (hP : Measurable P) :
    ∃ (ω : ProbabilityMeasure (((A × ProfiniteInt) × Path Circle) × Path Circle))
      (F : ℝ × (((A × ProfiniteInt) × Path Circle) × Path Circle) → Path ℂ),
      Measurable F ∧
      (∀ u v x, P (u, x.1.1.1) = P (v, x.1.1.1) → F (u, x) = F (v, x)) ∧
      ∀ q : ProbabilityMeasure ℝ,
        let ν := (q.prod α).map (fun x => (x.1, P x))
        ((radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r (poweredPhaseMarkedLaw χ w ν ρ))).map
          Prod.snd : Measure PositionPath) =
          ((q : Measure ℝ).prod ω).map (fun x => (x.1, F x)) := by
  let ζ : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let τ : ProbabilityMeasure (Path Circle) := ⟨tagMeasure r, inferInstance⟩
  let γ := iid ρ
  let ω := ((α.prod ζ).prod γ).prod τ
  let pack (x : ℝ × (((A × ProfiniteInt) × Path Circle) × Path Circle)) :
      PoweredInput × Path Circle :=
    ((x.2.1.1.2, ((x.1, P (x.1, x.2.1.1.1)), x.2.1.2)), x.2.2)
  have hp : Measurable pack := by unfold pack; fun_prop
  let F := Prod.snd ∘ Prod.snd ∘ rootedComplexSample B a ℓ r χ w ∘ pack
  refine ⟨ω, F, measurable_snd.comp (measurable_snd.comp
    ((measurable_rootedComplexSample B a ℓ r χ w).comp hp)), ?_, ?_⟩
  · intro u v x he
    simp only [F, pack, Function.comp_apply, rootedComplexSample, poweredSample, he]
    rfl
  · intro q
    dsimp only
    rw [ProbabilityMeasure.toMeasure_map, complexLaw_eq_rootSample,
      Measure.map_map measurable_snd (measurable_rootedComplexSample B a ℓ r χ w)]
    have hpack : MeasurePreserving pack ((q : Measure ℝ).prod ω)
        ((poweredInputMeasure ((q.prod α).map (fun x => (x.1, P x))) ρ).prod (tagMeasure r)) := by
      let Q := (q : Measure ℝ)
      let D := ((α : Measure A).prod (ζ : Measure ProfiniteInt))
      let G := (γ : Measure (Path Circle))
      let T := (τ : Measure (Path Circle))
      have h₁ := MeasurePreserving.symm MeasurableEquiv.prodAssoc
        (measurePreserving_prodAssoc Q (D.prod G) T)
      have h₂ := (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc Q D G)).prod
        (MeasurePreserving.id T)
      have h₃ := ((move_position q α ζ).prod (MeasurePreserving.id G)).prod
        (MeasurePreserving.id T)
      have h₄ := (measurePreserving_prodAssoc (ζ : Measure ProfiniteInt)
        (Q.prod (α : Measure A)) G).prod (MeasurePreserving.id T)
      have h₅ : MeasurePreserving (fun x : ℝ × A => (x.1, P x)) (Q.prod (α : Measure A))
          (((q.prod α).map (fun x => (x.1, P x))) : Measure (ℝ × Path Circle)) :=
        ⟨measurable_fst.prodMk hP, rfl⟩
      exact (((MeasurePreserving.id (ζ : Measure ProfiniteInt)).prod
        (h₅.prod (MeasurePreserving.id G))).prod (MeasurePreserving.id T)).comp
        (h₄.comp (h₃.comp (h₂.comp h₁)))
    rw [← hpack.map_eq, Measure.map_map
      (measurable_snd.comp (measurable_rootedComplexSample B a ℓ r χ w)) hp]
    rfl

private theorem model_sampler (m : ComplexModelData) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ω : ProbabilityMeasure Ω) (F : ℝ × Ω → Path ℂ),
      Measurable F ∧ ∀ q : ProbabilityMeasure ℝ,
        (modelWithPosition q m : Measure PositionPath) =
          ((q : Measure ℝ).prod ω).map (fun x => (x.1, F x)) := by
  cases m with
  | zero =>
    let ω : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩
    refine ⟨Unit, inferInstance, ω, fun _ => 0, measurable_const, fun q => ?_⟩
    let G : ℝ → PositionPath := fun u => (u, 0)
    let H : ℝ → ℝ × Unit := fun u => (u, ())
    have hG : Measurable G := measurable_id.prodMk measurable_const
    have hH : Measurable H := measurable_id.prodMk measurable_const
    change (q : Measure ℝ).map G =
      ((q : Measure ℝ).prod (Measure.dirac ())).map (G ∘ Prod.fst)
    rw [Measure.prod_dirac, Measure.map_map (hG.comp measurable_fst) hH]
    rfl
  | nonzero B a ℓ phase =>
    cases phase with
    | moving r χ w d β ρ =>
      obtain ⟨ω, F, hF, _, h⟩ := rooted_sampler (lowerAngleLaw d) B a ℓ r χ w ρ
        (fun x => polynomialPhasePath d β x.1 x.2) (measurable_polynomialPhasePath d β)
      exact ⟨_, inferInstance, ω, F, hF, h⟩
    | fixed r χ w t η =>
      let α : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩
      obtain ⟨ω, F, hF, _, h⟩ := rooted_sampler α B a ℓ r χ w ⟨Measure.dirac 1, inferInstance⟩
        (fun x => fixedPhasePath t η x.1) ((measurable_fixedPhasePath t η).comp measurable_fst)
      refine ⟨_, inferInstance, ω, F, hF, fun q => ?_⟩
      have he : (q.prod α).map (fun x => (x.1, fixedPhasePath t η x.1)) =
          q.map (fun u => (u, fixedPhasePath t η u)) := by
        apply Subtype.ext
        let G : ℝ → ℝ × Path Circle := fun u => (u, fixedPhasePath t η u)
        let H : ℝ → ℝ × Unit := fun u => (u, ())
        have hG : Measurable G := measurable_id.prodMk (measurable_fixedPhasePath t η)
        have hH : Measurable H := measurable_id.prodMk measurable_const
        change (((q : Measure ℝ).prod (Measure.dirac ())).map (G ∘ Prod.fst)) = (q : Measure ℝ).map G
        rw [Measure.prod_dirac, Measure.map_map (hG.comp measurable_fst) hH]
        rfl
      simpa only [he, modelWithPosition, modelPhaseWithPosition] using h q
    | haar =>
      let γ := iid circleHaar
      let ζ : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
      let F (x : ℝ × (Path Circle × ProfiniteInt)) := complexWord B a ℓ x.2.2 x.2.1
      let pack (x : ℝ × (Path Circle × ProfiniteInt)) := (x.2.2, x.1, x.2.1)
      have hp : Measurable pack := by unfold pack; fun_prop
      have hg := (measurableComplexMarkedWord B a ℓ).comp hp
      refine ⟨_, inferInstance, γ.prod ζ, F, measurable_snd.comp (measurable_snd.comp hg), ?_⟩
      intro q
      change Measure.map Prod.snd (Measure.map (complexMarkedWord B a ℓ)
        ((ζ : Measure ProfiniteInt).prod ((q : Measure ℝ).prod γ))) = _
      rw [← (move_position q γ ζ).map_eq, Measure.map_map (measurableComplexMarkedWord B a ℓ) hp,
        Measure.map_map measurable_snd hg]
      rfl

theorem freePositionIndependent : freePositionIndependentStatement := by
  intro q B a ℓ r χ w d ρ
  dsimp only
  let m := ComplexModelData.nonzero B a ℓ (.moving r χ w d 0 ρ)
  obtain ⟨ω, F, hF, hind, h⟩ := rooted_sampler (lowerAngleLaw d) B a ℓ r χ w ρ
    (fun x => polynomialPhasePath d 0 x.1 x.2) (measurable_polynomialPhasePath d 0)
  let G := fun x => F (0, x)
  have hG : Measurable G := hF.comp measurable_prodMk_left
  have hG' : ∀ x, F x = G x.2 := by
    rintro ⟨u, x⟩
    apply hind
    funext i
    simp [PolynomialSpec.polynomialPhasePath, PolynomialSpec.leadingPhaseCoefficient]
  have hprod (Q : ProbabilityMeasure ℝ) : modelWithPosition Q m = Q.prod (ω.map G) := by
    apply Subtype.ext
    change (modelWithPosition Q m : Measure PositionPath) = (Q.prod (ω.map G) : Measure PositionPath)
    rw [show (modelWithPosition Q m : Measure PositionPath) =
      ((Q : Measure ℝ).prod ω).map (fun x => (x.1, F x)) from h Q]
    simp_rw [hG']
    change ((Q : Measure ℝ).prod (ω : Measure _)).map (Prod.map id G) =
      (Q : Measure ℝ).prod ((ω : Measure _).map G)
    rw [← Measure.map_prod_map _ _ measurable_id hG, Measure.map_id]
  have he : complexModelLaw m = ω.map G := by
    rw [← unitModel_path, hprod]
    apply Subtype.ext
    exact (measurePreserving_snd
      (μ := (unitIntervalUniform : Measure ℝ)) (ν := ((ω.map G) : Measure (Path ℂ)))).map_eq
  change modelWithPosition q m = q.prod (complexModelLaw m)
  rw [he]
  exact hprod q

private def dilate {E : Type*} (c : ℝ) (x : ℝ × E) : ℝ × E := (c * x.1, x.2)

private theorem measurable_dilate {E : Type*} [MeasurableSpace E] (c : ℝ) :
    Measurable (dilate (E := E) c) :=
  (measurable_fst.const_mul c).prodMk measurable_snd

private theorem rooted_dilate (B : Set Nat.Primes) (a : RadialSpec.RadialLogWeights B)
    (ℓ : ℝ) (r : Positive) (χ : ModelCharacter) (w : Phase)
    (ρ : ProbabilityMeasure Circle) (ν : ProbabilityMeasure (ℝ × Path Circle)) (c : ℝ) :
    (radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r
      (poweredPhaseMarkedLaw χ w (ν.map (dilate c)) ρ))).map Prod.snd =
    ((radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r
      (poweredPhaseMarkedLaw χ w ν ρ))).map Prod.snd).map (dilate c) := by
  apply Subtype.ext
  let sample := fun ν => radialPhaseMarkedLaw B a ℓ
    (liftMarkedPhase r (poweredPhaseMarkedLaw χ w ν ρ))
  change Measure.map Prod.snd (sample (ν.map (dilate c)) : Measure (ProfiniteInt × ℝ × Path ℂ)) =
    Measure.map (dilate c) (Measure.map Prod.snd (sample ν : Measure (ProfiniteInt × ℝ × Path ℂ)))
  unfold sample
  rw [complexLaw_eq_rootSample, complexLaw_eq_rootSample]
  let D : PoweredInput × Path Circle → PoweredInput × Path Circle :=
    Prod.map (Prod.map id (Prod.map (dilate c) id)) id
  have hD : Measurable D :=
    (measurable_id.prodMap ((measurable_dilate c).prodMap measurable_id)).prodMap measurable_id
  have hF := measurable_rootedComplexSample B a ℓ r χ w
  have hm :
      ((poweredInputMeasure (ν.map (dilate c)) ρ).prod (tagMeasure r)) =
        ((poweredInputMeasure ν ρ).prod (tagMeasure r)).map D := by
    let G := (iid ρ : Measure (Path Circle))
    let T := tagMeasure r
    let F := dilate (E := Path Circle) c
    change (residueHaar.prod ((Measure.map F (ν : Measure (ℝ × Path Circle))).prod G)).prod T =
      Measure.map (Prod.map (Prod.map id (Prod.map F id)) id)
        ((residueHaar.prod ((ν : Measure (ℝ × Path Circle)).prod G)).prod T)
    rw [← Measure.map_prod_map _ _
      (measurable_id.prodMap ((measurable_dilate c).prodMap measurable_id)) measurable_id,
      ← Measure.map_prod_map _ _ measurable_id ((measurable_dilate c).prodMap measurable_id),
      ← Measure.map_prod_map _ _ (measurable_dilate c) measurable_id]
    simp only [Measure.map_id]
    rfl
  rw [hm, Measure.map_map hF hD, Measure.map_map measurable_snd (hF.comp hD),
    Measure.map_map measurable_snd hF, Measure.map_map (measurable_dilate c)
      (measurable_snd.comp hF)]
  rfl

private theorem model_dilate (q : ProbabilityMeasure ℝ) (hq : ∀ᵐ u ∂(q : Measure ℝ), 0 < u)
    {c : ℝ} (hc : 0 < c) (m : ComplexModelData) :
    modelWithPosition (q.map (c * ·)) m =
      (modelWithPosition q (rescaleModelData c m)).map (dilate c) := by
  cases m with
  | zero =>
    change (q.map (c * ·)).map (fun u => (u, (0 : Path ℂ))) =
      (q.map (fun u => (u, (0 : Path ℂ)))).map (dilate c)
    have hG : Measurable (fun u : ℝ => (u, (0 : Path ℂ))) :=
      measurable_id.prodMk measurable_const
    rw [map_map_prob _ (measurable_const_mul c) hG, map_map_prob _ hG (measurable_dilate c)]
    rfl
  | nonzero B a ℓ phase =>
    cases phase with
    | fixed r χ w t η =>
      let ρ : ProbabilityMeasure Circle := ⟨Measure.dirac 1, inferInstance⟩
      let G := fun u : ℝ => (u, fixedPhasePath t η u)
      let H := fun u : ℝ => (u, fixedPhasePath t (η * Circle.exp (t * Real.log c)) u)
      have hG : Measurable G := measurable_id.prodMk (measurable_fixedPhasePath _ _)
      have hH : Measurable H := measurable_id.prodMk (measurable_fixedPhasePath _ _)
      have he : (q.map (c * ·)).map G = (q.map H).map (dilate c) := by
        apply Subtype.ext
        change Measure.map G ((q : Measure ℝ).map (c * ·)) =
          Measure.map (dilate c) ((q : Measure ℝ).map H)
        rw [Measure.map_map hG (measurable_const_mul c), Measure.map_map (measurable_dilate c) hH]
        apply Measure.map_congr
        filter_upwards [hq] with u hu
        refine Prod.ext rfl ?_
        funext i
        simp only [G, H, Function.comp_apply, dilate, PolynomialSpec.fixedPhasePath]
        rw [Real.log_mul hc.ne' hu.ne', mul_add, Circle.exp_add, mul_assoc]
      change (radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r
        (poweredPhaseMarkedLaw χ w ((q.map (c * ·)).map G) ρ))).map Prod.snd =
          ((radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r
            (poweredPhaseMarkedLaw χ w (q.map H) ρ))).map Prod.snd).map (dilate c)
      rw [he]
      exact rooted_dilate B a ℓ r χ w ρ (q.map H) c
    | moving r χ w d β ρ =>
      let G : ℝ × (Fin (d : ℕ) → ℝ) → ℝ × Path Circle :=
        fun x => (x.1, polynomialPhasePath d β x.1 x.2)
      let H : ℝ × (Fin (d : ℕ) → ℝ) → ℝ × Path Circle :=
        fun x => (x.1, polynomialPhasePath d ((c ^ (d : ℕ))⁻¹ * β) x.1 x.2)
      let α := lowerAngleLaw d
      have hG : Measurable G := measurable_fst.prodMk (measurable_polynomialPhasePath _ _)
      have hH : Measurable H := measurable_fst.prodMk (measurable_polynomialPhasePath _ _)
      have he : ((q.map (c * ·)).prod α).map G = ((q.prod α).map H).map (dilate c) := by
        apply Subtype.ext
        change Measure.map G (((q : Measure ℝ).map (c * ·)).prod (α : Measure (Fin (d : ℕ) → ℝ))) =
          Measure.map (dilate c) (Measure.map H ((q : Measure ℝ).prod (α : Measure (Fin (d : ℕ) → ℝ))))
        have hh := Measure.map_prod_map (q : Measure ℝ) (α : Measure (Fin (d : ℕ) → ℝ))
          (measurable_const_mul c) measurable_id
        rw [Measure.map_id] at hh
        rw [hh, Measure.map_map hG ((measurable_const_mul c).prodMap measurable_id),
          Measure.map_map (measurable_dilate c) hH]
        apply Measure.map_congr
        have hpos := (measurePreserving_fst (μ := (q : Measure ℝ))
          (ν := (α : Measure (Fin (d : ℕ) → ℝ)))).quasiMeasurePreserving.ae hq
        filter_upwards [hpos] with x hx
        refine Prod.ext rfl ?_
        funext i
        have he : PolynomialSpec.leadingPhaseCoefficient d β (c * x.1) =
            PolynomialSpec.leadingPhaseCoefficient d ((c ^ (d : ℕ))⁻¹ * β) x.1 := by
          unfold PolynomialSpec.leadingPhaseCoefficient
          rw [mul_pow]
          field_simp
        simp [G, H, dilate, PolynomialSpec.polynomialPhasePath, he]
      change (radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r
        (poweredPhaseMarkedLaw χ w (((q.map (c * ·)).prod α).map G) ρ))).map Prod.snd =
          ((radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r
            (poweredPhaseMarkedLaw χ w ((q.prod α).map H) ρ))).map Prod.snd).map (dilate c)
      rw [he]
      exact rooted_dilate B a ℓ r χ w ρ ((q.prod α).map H) c
    | haar =>
      apply Subtype.ext
      let D : ProfiniteInt × ℝ × Path Circle → ProfiniteInt × ℝ × Path Circle :=
        Prod.map id (dilate c)
      have hd : Measurable D := measurable_id.prodMap (measurable_dilate c)
      let γ := (iid circleHaar : Measure (Path Circle))
      let G := complexMarkedWord B a ℓ
      have hG : Measurable G := measurableComplexMarkedWord B a ℓ
      have he : residueHaar.prod (((q : Measure ℝ).map (c * ·)).prod γ) =
          (residueHaar.prod ((q : Measure ℝ).prod γ)).map D := by
        have hh := Measure.map_prod_map (q : Measure ℝ) γ (measurable_const_mul c) measurable_id
        rw [Measure.map_id] at hh
        have hd' : Prod.map (c * ·) (id : Path Circle → Path Circle) = dilate c := rfl
        rw [hd'] at hh
        rw [hh]
        unfold D
        rw [← Measure.map_prod_map _ _ measurable_id (measurable_dilate c), Measure.map_id]
      change Measure.map Prod.snd (Measure.map G (residueHaar.prod
          (((q : Measure ℝ).map (c * ·)).prod γ))) =
        Measure.map (dilate c) (Measure.map Prod.snd
          (Measure.map G (residueHaar.prod ((q : Measure ℝ).prod γ))))
      rw [he, Measure.map_map hG hd, Measure.map_map measurable_snd (hG.comp hd),
        Measure.map_map measurable_snd hG,
        Measure.map_map (measurable_dilate c) (measurable_snd.comp hG)]
      rfl

private theorem model_position_marginal (q : ProbabilityMeasure ℝ) (m : ComplexModelData) :
    (modelWithPosition q m).map Prod.fst = q := by
  obtain ⟨Ω, inst, ω, F, hF, h⟩ := model_sampler m
  apply Subtype.ext
  change ((modelWithPosition q m).map Prod.fst : Measure ℝ) = (q : Measure ℝ)
  rw [ProbabilityMeasure.toMeasure_map, h q, Measure.map_map measurable_fst
    (measurable_fst.prodMk hF)]
  exact (measurePreserving_fst (μ := (q : Measure ℝ)) (ν := (ω : Measure Ω))).map_eq

theorem positionConditional : positionConditionalStatement := by
  intro q m
  obtain ⟨Ω, inst, ω, F, hF, h⟩ := model_sampler m
  let κ : Kernel ℝ (Path ℂ) :=
    ⟨fun u => (ω : Measure Ω).map (fun v => F (u, v)), by
      apply Measure.measurable_of_measurable_coe
      intro s hs
      have hslice (u : ℝ) : Measurable (fun v : Ω => F (u, v)) :=
        hF.comp measurable_prodMk_left
      simp_rw [Measure.map_apply (hslice _) hs]
      exact measurable_measure_prodMk_left (hF hs)⟩
  have : IsMarkovKernel κ := ⟨fun u =>
    by dsimp [κ]; infer_instance⟩
  refine ⟨κ, inferInstance, ?_, fun x => ?_⟩
  · rw [h q]
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply (measurable_fst.prodMk hF) hs,
      Measure.prod_apply ((measurable_fst.prodMk hF) hs)]
    congr 1
    funext u
    change (ω : Measure Ω).map (fun v => F (u, v)) (Prod.mk u ⁻¹' s) = _
    have hslice : Measurable (fun v : Ω => F (u, v)) := hF.comp measurable_prodMk_left
    rw [Measure.map_apply hslice (measurable_prodMk_left hs)]
    rfl
  · rw [ProbabilityMeasure.toMeasure_map, h ⟨Measure.dirac x, inferInstance⟩,
      Measure.map_map measurable_snd (measurable_fst.prodMk hF)]
    change (ω : Measure Ω).map (fun v => F (x, v)) =
      ((Measure.dirac x).prod (ω : Measure Ω)).map F
    rw [Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left]
    rfl

open private restrict_product_left uniform_positive from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RescalePrefix

private theorem model_cut_joint {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (m : ComplexModelData) :
    (modelWithPosition unitIntervalUniform m : Measure PositionPath).restrict (Prod.fst ⁻¹' Iic c) =
      ENNReal.ofReal c • ((modelWithPosition unitIntervalUniform (rescaleModelData c m)).map
        (dilate c) : Measure PositionPath) := by
  obtain ⟨Ω, inst, ω, F, hF, h⟩ := model_sampler m
  rw [← model_dilate unitIntervalUniform uniform_positive hc,
    h unitIntervalUniform, h (unitIntervalUniform.map (c * ·))]
  rw [Measure.restrict_map (measurable_fst.prodMk hF) (measurable_fst measurableSet_Iic)]
  change (((unitIntervalUniform : Measure ℝ).prod (ω : Measure Ω)).restrict
    (Prod.fst ⁻¹' Iic c)).map (fun x => (x.1, F x)) = _
  rw [restrict_product_left, unitIntervalScale hc hc₁, Measure.prod_smul_left,
    Measure.map_smul _ (measurable_fst.prodMk hF).aemeasurable]
  rfl

private theorem model_rectangle {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (m : ComplexModelData) {S : Set (Path ℂ)} (hS : MeasurableSet S) :
    (modelWithPosition unitIntervalUniform m : Measure PositionPath) (Iic c ×ˢ S) =
      ENNReal.ofReal c * (complexModelLaw (rescaleModelData c m) : Measure (Path ℂ)) S := by
  have h := congrArg (fun μ : Measure PositionPath => μ (Prod.snd ⁻¹' S)) (model_cut_joint hc hc₁ m)
  rw [Measure.restrict_apply (measurable_snd hS), Measure.smul_apply, smul_eq_mul,
    ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_dilate c) (measurable_snd hS)] at h
  change (modelWithPosition unitIntervalUniform m : Measure PositionPath)
      (Prod.snd ⁻¹' S ∩ Prod.fst ⁻¹' Iic c) =
    ENNReal.ofReal c * (modelWithPosition unitIntervalUniform (rescaleModelData c m) :
      Measure PositionPath) (Prod.snd ⁻¹' S) at h
  rw [← Measure.map_apply measurable_snd hS, ← ProbabilityMeasure.toMeasure_map, unitModel_path] at h
  simpa only [Set.prod_eq, inter_comm] using h

open private prefix_measure limsup_mul_bound from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RescalePrefix
open private tendsto_map_parameter from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift

private theorem ext_position_path {μ ν : ProbabilityMeasure PositionPath}
    (h : ∀ (c : ℝ) (S : Set (Path ℂ)), MeasurableSet S →
      (μ : Measure PositionPath) (Iic c ×ˢ S) = (ν : Measure PositionPath) (Iic c ×ˢ S)) :
    μ = ν := by
  apply Subtype.ext
  change (μ : Measure PositionPath) = (ν : Measure PositionPath)
  let C : Set (Set ℝ) := range Iic
  let D : Set (Set (Path ℂ)) := {s | MeasurableSet s}
  let E := image2 (· ×ˢ ·) C D
  have hCgen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Iic (α := ℝ)).symm
  have hcov : ⋃ j : ℕ, (Iic (j : ℝ) ×ˢ (univ : Set (Path ℂ))) = univ := by
    ext x
    simp only [mem_iUnion, mem_prod, mem_Iic, mem_univ, and_true, iff_true]
    exact exists_nat_ge x.1
  have hspan : IsCountablySpanning C :=
    ⟨fun j => Iic (j : ℝ), fun j => mem_range_self _, by
      ext x
      simpa only [mem_iUnion, mem_Iic, mem_univ, iff_true] using exists_nat_ge x⟩
  apply Measure.ext_of_generateFrom_of_iUnion E _ (generateFrom_eq_prod hCgen
    MeasurableSpace.generateFrom_measurableSet hspan
    isCountablySpanning_measurableSet).symm
    (isPiSystem_Iic.prod MeasurableSpace.isPiSystem_measurableSet) hcov
  · intro j
    exact ⟨Iic (j : ℝ), mem_range_self _, univ, (show MeasurableSet (univ : Set (Path ℂ)) from MeasurableSet.univ), rfl⟩
  · intro j
    exact measure_ne_top (μ : Measure PositionPath) _
  · rintro _ ⟨_, ⟨c, rfl⟩, S, hS, rfl⟩
    exact h c S hS

private theorem rectangle_zero {μ : ProbabilityMeasure PositionPath}
    (hμ : μ.map Prod.fst = unitIntervalUniform) {c : ℝ} (hc : c ≤ 0) (S : Set (Path ℂ)) :
    (μ : Measure PositionPath) (Iic c ×ˢ S) = 0 := by
  have h : (μ : Measure PositionPath) (Prod.fst ⁻¹' Iic c) = 0 := by
    rw [← Measure.map_apply measurable_fst measurableSet_Iic, ← ProbabilityMeasure.toMeasure_map, hμ]
    change (volume.restrict (Ioo (0 : ℝ) 1)) (Iic c) = 0
    rw [Measure.restrict_apply measurableSet_Iic, show Iic c ∩ Ioo 0 1 = ∅ from by
      ext u
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      exact fun hu => (not_lt_of_ge (hu.1.trans hc)) hu.2.1, measure_empty]
  exact measure_mono_null (fun _ hx => hx.1) h

private theorem rectangle_full {μ : ProbabilityMeasure PositionPath}
    (hμ : μ.map Prod.fst = unitIntervalUniform) {c : ℝ} (hc : 1 ≤ c)
    {S : Set (Path ℂ)} (hS : MeasurableSet S) :
    (μ : Measure PositionPath) (Iic c ×ˢ S) = (μ.map Prod.snd : Measure (Path ℂ)) S := by
  have hpos : ∀ᵐ p ∂(μ : Measure PositionPath), p.1 ≤ c := by
    have hmp : (μ : Measure PositionPath).map Prod.fst = (unitIntervalUniform : Measure ℝ) :=
      congrArg Subtype.val hμ
    refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Iic).mp ?_
    rw [hmp]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun u hu => hu.2.le.trans hc
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_snd hS]
  apply measure_congr
  filter_upwards [hpos] with p hp
  simp [hp]

theorem positionDetermined : positionDeterminedStatement := by
  intro m m' hm hm' he
  apply ext_position_path
  intro c S hS
  by_cases h₀ : 0 < c
  · by_cases h₁ : c ≤ 1
    · rw [model_rectangle h₀ h₁ m hS, model_rectangle h₀ h₁ m' hS]
      exact congrArg (fun q : ProcessLaw ℂ => ENNReal.ofReal c * (q : Measure (Path ℂ)) S)
        (rescaleModelsLawEq c h₀ m m' hm hm' he)
    · rw [rectangle_full (model_position_marginal _ _) (le_of_not_ge h₁) hS,
        rectangle_full (model_position_marginal _ _) (le_of_not_ge h₁) hS,
        unitModel_path, unitModel_path]
      exact congrArg (fun q : ProcessLaw ℂ => (q : Measure (Path ℂ)) S) he
  · rw [rectangle_zero (model_position_marginal _ _) (le_of_not_gt h₀),
      rectangle_zero (model_position_marginal _ _) (le_of_not_gt h₀)]

open private limsup_empirical_cut from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RescalePrefix
open private positionMeasure_eq from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits
open ResidueSamplingSpec (residuePositionLaw residuePositionEmpirical)

private theorem empirical_mark_marginal (f : Positive → ℂ) (N : Positive) :
    (markedEmpiricalLaw (extend f) N).map (fun x => (x.1, x.2.1)) = residuePositionEmpirical N := by
  apply Subtype.ext
  exact Measure.map_map (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (measurable_of_countable _)

private theorem residuePosition_snd :
    residuePositionLaw.map Prod.snd = unitIntervalUniform := by
  apply Subtype.ext
  simp only [residuePositionLaw, positionMeasure_eq]
  exact (measurePreserving_snd (μ := residueHaar) (ν := (unitIntervalUniform : Measure ℝ))).map_eq

private theorem cut_mass {W : MarkedLaw ℂ}
    (hW : W.map (fun x => x.2.1) = unitIntervalUniform) {c : ℝ} (hc : 0 < c)
    (hc₁ : c ≤ 1) :
    ((W : Measure (ProfiniteInt × ℝ × Path ℂ)).restrict (positionSet c)) univ =
      ENNReal.ofReal c := by
  rw [Measure.restrict_apply_univ]
  have h := congrArg (fun q : ProbabilityMeasure ℝ => (q : Measure ℝ) (Iic c)) hW
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (show Measurable (fun x : ProfiniteInt × ℝ × Path ℂ => x.2.1) from
      measurable_fst.comp measurable_snd) measurableSet_Iic] at h
  rw [show (W : Measure (ProfiniteInt × ℝ × Path ℂ)) (positionSet c) =
      (unitIntervalUniform : Measure ℝ) (Iic c) from h,
    ← Measure.restrict_apply_univ, unitIntervalScale hc hc₁, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_const_mul c) MeasurableSet.univ, preimage_univ, measure_univ,
    mul_one]

private theorem marked_cluster_projection {f : Positive → ℂ} {N : ℕ → Positive}
    {m : ComplexModelData} (hm : IsAdmissibleComplexModel m) (hf : IsCompletelyMultiplicative f)
    (h : IsOrdinaryShiftLimitAlong f N (complexModelLaw m)) {W : MarkedLaw ℂ}
    (hW : Tendsto (fun j => markedEmpiricalLaw (extend f) (N j)) atTop (𝓝 W)) :
    W.map Prod.snd = modelWithPosition unitIntervalUniform m := by
  let U := W.map Prod.snd
  have hu : U.map Prod.fst = unitIntervalUniform := by
    have h₁ := ((ProbabilityMeasure.continuous_map
      (continuous_fst.prodMk continuous_snd.fst)).continuousAt.tendsto.comp hW).congr
      (fun j => empirical_mark_marginal f (N j))
    have he := tendsto_nhds_unique h₁ (ResidueSampling.residuePosition N h.1)
    rw [← residuePosition_snd, ← he, map_map_prob _ _ measurable_snd,
      map_map_prob _ measurable_snd measurable_fst]
    · rfl
    · exact measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hv : U.map Prod.snd = complexModelLaw m := by
    rw [map_map_prob _ measurable_snd measurable_snd]
    have hh := ((ProbabilityMeasure.continuous_map continuous_snd.snd).continuousAt.tendsto.comp
      hW).congr (fun j => markedMarginal (extend f) (N j))
    exact tendsto_nhds_unique hh h.2
  apply ext_position_path
  intro c S hS
  by_cases hc : 0 < c
  · by_cases hc₁ : c < 1
    · let M : ℕ → Positive := fun j => (⌊c * (N j : ℝ)⌋₊).toPNat'
      let k := ENNReal.ofReal c
      have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
      have hWpos : W.map (fun x => x.2.1) = unitIntervalUniform :=
        (map_map_prob W measurable_snd measurable_fst).symm.trans hu
      let Z := ((W : Measure (ProfiniteInt × ℝ × Path ℂ)).restrict (positionSet c)).map
        (fun x => x.2.2)
      have hZ : Z univ = k := by
        rw [Measure.map_apply measurable_snd.snd MeasurableSet.univ, preimage_univ]
        exact cut_mass hWpos hc hc₁.le
      let Y : ProcessLaw ℂ := ⟨k⁻¹ • Z, ⟨by
        rw [Measure.smul_apply, smul_eq_mul, hZ, ENNReal.inv_mul_cancel hk ENNReal.ofReal_ne_top]⟩⟩
      have hcut : Z = k • (Y : Measure (Path ℂ)) := by
        change Z = k • k⁻¹ • Z
        rw [smul_smul, ENNReal.mul_inv_cancel hk ENNReal.ofReal_ne_top, one_smul]
      have hY := limsup_empirical_cut hc hc₁ (floorPrefix_ratio hc h.1) hW hcut
      obtain ⟨hh, hM⟩ := fixedPrefix f N (complexModelLaw m) c hf h hc
      have he : Y = complexModelLaw (rescaleModelData c m) :=
        (tendsto_nhds_unique hY hM.2).trans (endpointActionModel c hc m hm)
      rw [model_rectangle hc hc₁.le m hS, ← he]
      have hZS := congrArg (fun μ : Measure (Path ℂ) => μ S) hcut
      dsimp only [Z] at hZS
      let g : ProfiniteInt × ℝ × Path ℂ → Path ℂ := fun x => x.2.2
      have hg : Measurable g := measurable_snd.comp measurable_snd
      rw [Measure.map_apply hg hS, Measure.restrict_apply (hg hS),
        Measure.smul_apply, smul_eq_mul] at hZS
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_snd (measurableSet_Iic.prod hS)]
      have hset : g ⁻¹' S ∩ positionSet c = Prod.snd ⁻¹' (Iic c ×ˢ S) := by
        ext x
        exact and_comm
      rwa [hset] at hZS
    · rw [rectangle_full hu (le_of_not_gt hc₁) hS,
        rectangle_full (model_position_marginal _ _) (le_of_not_gt hc₁) hS, hv, unitModel_path]
  · rw [rectangle_zero hu (le_of_not_gt hc),
      rectangle_zero (model_position_marginal _ _) (le_of_not_gt hc)]

theorem prefixPositionLimit : prefixPositionLimitStatement := by
  intro f N m hf hm h
  let A := ProfiniteInt × ℝ
  let E := Path ℂ
  let P := fun j => markedEmpiricalLaw (extend f) (N j)
  let e : A × E ≃ₜ ProfiniteInt × ℝ × E := Homeomorph.prodAssoc _ _ _
  let Q := fun j => (P j).map e.symm
  have hfst (j : ℕ) : (Q j).map Prod.fst = residuePositionEmpirical (N j) :=
    (map_map_prob _ e.symm.continuous.measurable measurable_fst).trans (empirical_mark_marginal f _)
  have hsnd (j : ℕ) : (Q j).map Prod.snd = empiricalLaw (extend f) (N j) :=
    (map_map_prob _ e.symm.continuous.measurable measurable_snd).trans (markedMarginal (extend f) _)
  let := upgradeIsCompletelyMetrizable (A × E)
  let := upgradeIsCompletelyMetrizable A
  let := upgradeIsCompletelyMetrizable E
  have hcompact : IsCompact (closure (range Q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply IsTightMeasureSet.prodMk
    · have ht := (ResidueSampling.residuePosition N h.1).isCompact_insert_range.closure_of_subset
        (subset_insert _ _)
      have ht' := isTightMeasureSet_of_isCompact_closure ht
      apply ht'.subset
      rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, congrArg Subtype.val (hfst j).symm⟩
    · have ht := h.2.isCompact_insert_range.closure_of_subset (subset_insert _ _)
      have ht' := isTightMeasureSet_of_isCompact_closure ht
      apply ht'.subset
      rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, congrArg Subtype.val (hsnd j).symm⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨W₀, _, hW₀⟩ := hcompact.exists_mapClusterPt (u := Q ∘ ns) (f := atTop)
    (by
      rw [Filter.le_principal_iff]
      change ∀ᶠ j : ℕ in atTop, (Q ∘ ns) j ∈ closure (range Q)
      exact Eventually.of_forall fun j => subset_closure (mem_range_self (ns j)))
  obtain ⟨σ, hσ, hlim₀⟩ := hW₀.tendsto_subseq
  have hlim : Tendsto (fun j => P (ns (σ j))) atTop (𝓝 (W₀.map e)) :=
    ((ProbabilityMeasure.continuous_map e.continuous).continuousAt.tendsto.comp
      hlim₀).congr (fun j => by
      change ((P (ns (σ j))).map e.symm).map e = _
      rw [map_map_prob _ e.symm.continuous.measurable e.continuous.measurable]
      apply Subtype.ext
      change Measure.map ((e : A × E → _) ∘ e.symm) (P (ns (σ j)) : Measure _) = _
      rw [show (e : A × E → _) ∘ e.symm = id from
        funext e.apply_symm_apply, Measure.map_id]
      rfl)
  have h' : IsOrdinaryShiftLimitAlong f (N ∘ ns ∘ σ) (complexModelLaw m) :=
    ⟨h.1.comp (hns.comp hσ.tendsto_atTop), h.2.comp (hns.comp hσ.tendsto_atTop)⟩
  refine ⟨σ, ?_⟩
  have he := marked_cluster_projection hm hf h' hlim
  rw [← he]
  exact (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hlim

private theorem scaled_unit_volume {b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal b • (unitIntervalUniform : Measure ℝ).map (b * ·) =
      volume.restrict (Ioo 0 b) := by
  have hpre : (b * ·) ⁻¹' Ioo 0 b = Ioo 0 1 := by
    ext u
    change (0 < b * u ∧ b * u < b) ↔ (0 < u ∧ u < 1)
    rw [mul_pos_iff_of_pos_left hb]
    simpa only [mul_one] using
      and_congr_right (fun _ => (mul_lt_mul_iff_right₀ hb : b * u < b * 1 ↔ u < 1))
  change ENNReal.ofReal b • (volume.restrict (Ioo 0 1)).map (b * ·) = _
  rw [← hpre, ← Measure.restrict_map (measurable_const_mul b) measurableSet_Ioo,
    ← Measure.restrict_smul]
  rw [show ENNReal.ofReal b • Measure.map (b * ·) volume = volume from by
    simpa only [abs_of_pos hb] using Real.smul_map_volume_mul_left hb.ne']

private theorem model_interval_restrict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (m : ComplexModelData) :
    ENNReal.ofReal (b - a) • (modelWithPosition (uniformInterval a b hab) m : Measure PositionPath) =
      (ENNReal.ofReal b • ((modelWithPosition unitIntervalUniform (rescaleModelData b m)).map
        (dilate b) : Measure PositionPath)).restrict (Prod.fst ⁻¹' Ioi a) := by
  obtain ⟨Ω, inst, ω, F, hF, h⟩ := model_sampler m
  let G : ℝ × Ω → PositionPath := fun x => (x.1, F x)
  have hg : Measurable G := measurable_fst.prodMk hF
  have hb := ha.trans_lt hab
  rw [← model_dilate unitIntervalUniform uniform_positive hb, h _, h _,
    ← Measure.map_smul _ hg.aemeasurable, ← Measure.map_smul _ hg.aemeasurable,
    ← Measure.prod_smul_left, ← Measure.prod_smul_left,
    ProbabilityMeasure.toMeasure_map, scaled_unit_volume hb,
    Measure.restrict_map hg (measurable_fst measurableSet_Ioi)]
  change _ = (((volume.restrict (Ioo (0 : ℝ) b)).prod (ω : Measure Ω)).restrict
    (Prod.fst ⁻¹' Ioi a)).map G
  rw [restrict_product_left, Measure.restrict_restrict measurableSet_Ioi]
  have hs : Ioi a ∩ Ioo 0 b = Ioo a b := by
    ext u
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha.trans_lt h.1, h.2⟩⟩
  rw [hs]
  change (((ENNReal.ofReal (b - a)) • ((ENNReal.ofReal (b - a))⁻¹ •
    volume.restrict (Ioo a b))).prod (ω : Measure Ω)).map G = _
  rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    ENNReal.ofReal_ne_top, one_smul]

theorem intervalFormula : intervalFormulaStatement := by
  intro m a b hab hm ha
  obtain ⟨Ω, inst, ω, F, hF, h⟩ := model_sampler m
  let V (s : Set ℝ) : Measure (Path ℂ) :=
    ((volume.restrict s).prod (ω : Measure Ω)).map F
  have pref (c : ℝ) (hc : 0 < c) :
      ENNReal.ofReal c • (complexModelLaw (rescaleModelData c m) : Measure (Path ℂ)) =
        V (Ioo 0 c) := by
    have he := congrArg (fun p : ProbabilityMeasure PositionPath =>
      (p.map Prod.snd : Measure (Path ℂ))) (model_dilate unitIntervalUniform uniform_positive hc m)
    rw [map_map_prob _ (measurable_dilate c) measurable_snd,
      show Prod.snd ∘ dilate c = (Prod.snd : PositionPath → Path ℂ) from rfl,
      unitModel_path, ProbabilityMeasure.toMeasure_map, h _,
      Measure.map_map measurable_snd (measurable_fst.prodMk hF)] at he
    rw [← he]
    change ENNReal.ofReal c • (((((unitIntervalUniform : ProbabilityMeasure ℝ).map (c * ·) : Measure ℝ).prod (ω : Measure Ω))).map F) = V _
    unfold V
    rw [← Measure.map_smul _ hF.aemeasurable, ← Measure.prod_smul_left,
      ProbabilityMeasure.toMeasure_map, scaled_unit_volume hc]
  rw [pref b (ha.trans_lt hab), ProbabilityMeasure.toMeasure_map, h _,
    Measure.map_map measurable_snd (measurable_fst.prodMk hF)]
  have hI : ENNReal.ofReal (b - a) •
      (((uniformInterval a b hab : ProbabilityMeasure ℝ) : Measure ℝ).prod (ω : Measure Ω)).map F =
        V (Ioo a b) := by
    rw [← Measure.map_smul _ hF.aemeasurable, ← Measure.prod_smul_left]
    change (((ENNReal.ofReal (b - a)) • ((ENNReal.ofReal (b - a))⁻¹ •
      volume.restrict (Ioo a b))).prod (ω : Measure Ω)).map F = _
    rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
      ENNReal.ofReal_ne_top, one_smul]
  change ENNReal.ofReal (b - a) •
      ((((uniformInterval a b hab : ProbabilityMeasure ℝ) : Measure ℝ).prod (ω : Measure Ω)).map F) + _ = _
  rw [hI]
  by_cases hz : a = 0
  · simp [hz]
  rw [ite_eq_right hz, pref a (lt_of_le_of_ne ha (Ne.symm hz))]
  unfold V
  rw [← Measure.map_add _ _ hF, ← Measure.add_prod]
  congr 2
  rw [restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc]
  have he : Ioc a b ∪ Ioc 0 a = Ioc 0 b := by
    ext u
    simp only [mem_union, mem_Ioc]
    constructor
    · rintro (h | h)
      · exact ⟨ha.trans_lt h.1, h.2⟩
      · exact ⟨h.1, h.2.trans hab.le⟩
    · intro h
      by_cases hu : u ≤ a
      · exact Or.inr ⟨h.1, hu⟩
      · exact Or.inl ⟨lt_of_not_ge hu, h.2⟩
  rw [← Measure.restrict_union (by
    exact Set.disjoint_left.mpr fun u hu hv => (not_lt_of_ge hv.2) hu.1)
    measurableSet_Ioc, he]

private theorem interval_empirical_restrict {f : Positive → ℂ} {N M : Positive} {L : ℕ}
    (hLM : L < (M : ℕ)) :
    (ENNReal.ofReal (((M : ℝ) - (L : ℝ)) / (M : ℝ))) •
      (intervalEmpirical f N L M : Measure PositionPath) =
    (((prefixPosition f M).map (dilate ((M : ℝ) / (N : ℝ)))) : Measure PositionPath).restrict
      (Prod.fst ⁻¹' Ioi ((L : ℝ) / (N : ℝ))) := by
  let g : ℕ → PositionPath := fun n => ((n : ℝ) / (N : ℝ),
    ShiftLimits.ProcessSpec.shiftedRow (extend f) n)
  have hg : Measurable g := measurable_of_countable _
  have he : ((prefixPosition f M).map (dilate ((M : ℝ) / (N : ℝ)))) = (uniformPrefix M).map g := by
    unfold prefixPosition ShiftSpec.markedEmpiricalLaw
    rw [map_map_prob _ (measurable_of_countable _) measurable_snd,
      map_map_prob _ (measurable_of_countable _) (measurable_dilate _)]
    congr 1
    funext n
    refine Prod.ext ?_ ?_
    · dsimp [g, dilate, Function.comp_def]
      field_simp
    · rfl
  rw [he, ProbabilityMeasure.toMeasure_map, Measure.restrict_map hg (measurable_fst measurableSet_Ioi)]
  have hp : g ⁻¹' (Prod.fst ⁻¹' Ioi ((L : ℝ) / (N : ℝ))) = Ioi L := by
    ext n
    change ((L : ℝ) / (N : ℝ) < (n : ℝ) / (N : ℝ)) ↔ L < n
    rw [div_lt_div_iff_of_pos_right (by positivity : 0 < (N : ℝ))]
    norm_cast
  have hi : Ioi L ∩ Icc 1 (M : ℕ) = Ioc L M := by
    ext n
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    omega
  rw [hp, prefix_measure M, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ioi, hi,
    Measure.map_smul _ hg.aemeasurable, intervalEmpirical, dite_eq_left hLM]
  change _ • Measure.map g (uniformOn (Ioc L (M : ℕ))) = _
  have hm₀ : (M.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast M.ne_zero
  have hd₀ : ((M.val - L : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt hLM
  have hn : ENNReal.ofReal (((M : ℝ) - (L : ℝ)) / (M : ℝ)) =
      ((M.val - L : ℕ) : ℝ≥0∞) / (M.val : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ← Nat.cast_sub hLM.le,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [uniformOn, ProbabilityTheory.cond, ← Finset.coe_Ioc, Measure.count_apply_finset,
    Nat.card_Ioc, Measure.map_smul _ hg.aemeasurable, hn, smul_smul, div_eq_mul_inv]
  congr 1
  rw [mul_right_comm, ENNReal.mul_inv_cancel hd₀ (by simp), one_mul]

/-- The closed-set estimate for a varying lower endpoint. -/
private theorem limsup_interval_closed {P : ℕ → ProbabilityMeasure PositionPath}
    {μ : ProbabilityMeasure PositionPath} (hP : Tendsto P atTop (𝓝 μ))
    {t : ℕ → ℝ} {a : ℝ} (ht : Tendsto t atTop (𝓝 a))
    {F : Set PositionPath} (hF : IsClosed F)
    (hnull : (μ : Measure PositionPath) (Prod.fst ⁻¹' {a}) = 0) :
    limsup (fun j => (P j : Measure PositionPath) (F ∩ Prod.fst ⁻¹' Ioi (t j))) atTop ≤
      (μ : Measure PositionPath) (F ∩ Prod.fst ⁻¹' Ioi a) := by
  let s (k : ℕ) : ℝ := a - ((k : ℝ) + 1)⁻¹
  have hs : Tendsto s atTop (𝓝 a) := by
    have htop : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa only [s, sub_zero, Function.comp_apply] using
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp htop)
  have hsa (k : ℕ) : s k < a := sub_lt_self _ (by positivity)
  let D (k : ℕ) := F ∩ Prod.fst ⁻¹' Ici (s k)
  have hD (k) : IsClosed (D k) := hF.inter (isClosed_Ici.preimage continuous_fst)
  have hanti : Antitone D := by
    intro i j hij x hx
    refine ⟨hx.1, ?_⟩
    change s i ≤ x.1
    have hx' : s j ≤ x.1 := hx.2
    refine le_trans ?_ hx'
    exact sub_le_sub_left (inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)) a
  have hI : (⋂ k, D k) = F ∩ Prod.fst ⁻¹' Ici a := by
    ext x
    simp only [mem_iInter]
    exact ⟨fun hx => ⟨(hx 0).1, le_of_tendsto' hs (fun k => (hx k).2)⟩,
      fun hx k => ⟨hx.1, (hsa k).le.trans hx.2⟩⟩
  have hbound := tendsto_measure_iInter_atTop (μ := (μ : Measure PositionPath))
    (fun k => (hD k).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hI] at hbound
  have hsame : (μ : Measure PositionPath) (F ∩ Prod.fst ⁻¹' Ici a) =
      (μ : Measure PositionPath) (F ∩ Prod.fst ⁻¹' Ioi a) := by
    apply measure_congr
    have hne : ∀ᵐ x ∂(μ : Measure PositionPath), x.1 ≠ a := by
      apply ae_iff.mpr
      rw [show {x : PositionPath | ¬ x.1 ≠ a} = Prod.fst ⁻¹' {a} from by
        ext x
        simp]
      exact hnull
    filter_upwards [hne] with x hx
    apply propext
    exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne h (Ne.symm hx), fun h => (show a < x.1 from h).le⟩
  rw [← hsame]
  apply ge_of_tendsto' hbound
  intro k
  have hmono : ∀ᶠ j in atTop, (P j : Measure PositionPath)
      (F ∩ Prod.fst ⁻¹' Ioi (t j)) ≤ (P j : Measure PositionPath) (D k) := by
    filter_upwards [ht.eventually_const_lt (hsa k)] with j hj
    apply measure_mono
    intro x hx
    refine ⟨hx.1, ?_⟩
    exact hj.le.trans (show t j < x.1 from hx.2).le
  refine (limsup_le_limsup hmono (by isBoundedDefault) (by isBoundedDefault)).trans ?_
  exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP (hD k)

theorem intervalLimit : intervalLimitStatement := by
  intro f N L R m a b hab hf hm ha h hL hR
  have hb := ha.trans_lt hab
  let M : ℕ → Positive := fun j => (R j).toPNat'
  have hLM : ∀ᶠ j in atTop, L j < R j := by
    filter_upwards [hL.eventually_lt_const (show a < (a + b) / 2 by linarith),
      hR.eventually_const_lt (show (a + b) / 2 < b by linarith)] with j hj hk
    exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : 0 < (N j : ℝ))).mp (hj.trans hk)
  have hMR : ∀ᶠ j in atTop, (M j : ℕ) = R j :=
    hLM.mono (fun j hj => PNat.toPNat'_coe (Nat.zero_lt_of_lt hj))
  have hr : Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 b) :=
    hR.congr' (hMR.mono fun j hj => by exact_mod_cast congrArg (fun x : ℕ => (x : ℝ) / (N j : ℝ)) hj.symm)
  obtain ⟨hX, hM⟩ := positivePrefix f N M (complexModelLaw m) b hf h hb hr
  have hM' : IsOrdinaryShiftLimitAlong f M (complexModelLaw (rescaleModelData b m)) := by
    rwa [endpointActionModel b hb m hm] at hM
  have hp := prefixPositionLimit f M (rescaleModelData b m) hf
    (rescaleModelAdmissible b hb m hm) hM'
  let P j := (prefixPosition f (M j)).map (dilate ((M j : ℝ) / (N j : ℝ)))
  let μ := (modelWithPosition unitIntervalUniform (rescaleModelData b m)).map (dilate b)
  have hP : Tendsto P atTop (𝓝 μ) :=
    tendsto_map_parameter hp hr
      (F := fun p : ℝ × PositionPath => dilate p.1 p.2)
      (by unfold dilate; fun_prop)
  have hnull : (μ : Measure PositionPath) (Prod.fst ⁻¹' {a}) = 0 := by
    have he := model_dilate unitIntervalUniform uniform_positive hb m
    dsimp only [μ]
    rw [← he, ← Measure.map_apply measurable_fst (measurableSet_singleton a),
      ← ProbabilityMeasure.toMeasure_map, model_position_marginal, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_const_mul b) (measurableSet_singleton a)]
    have hpre : (b * ·) ⁻¹' ({a} : Set ℝ) = {a / b} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      rw [eq_div_iff hb.ne', mul_comm]
    rw [hpre]
    change (volume.restrict (Ioo (0 : ℝ) 1)) {a / b} = 0
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (by simp)
  let k := ENNReal.ofReal ((b - a) / b)
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hab) hb)).ne'
  have hk' : k ≠ ∞ := ENNReal.ofReal_ne_top
  let g j := ENNReal.ofReal (((M j : ℝ) - (L j : ℝ)) / (M j : ℝ))
  have hg : Tendsto g atTop (𝓝 k) := by
    have h₁ := (hr.sub hL).div hr hb.ne'
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₁).congr
    intro j
    change ENNReal.ofReal (((M j : ℝ) / (N j : ℝ) - (L j : ℝ) / (N j : ℝ)) /
      ((M j : ℝ) / (N j : ℝ))) = ENNReal.ofReal (((M j : ℝ) - (L j : ℝ)) / (M j : ℝ))
    congr 1
    field_simp
  let Y := modelWithPosition (uniformInterval a b hab) m
  have hcut : (μ : Measure PositionPath).restrict (Prod.fst ⁻¹' Ioi a) =
      k • (Y : Measure PositionPath) := by
    have he := model_interval_restrict ha hab m
    rw [Measure.restrict_smul] at he
    have hh := congrArg (fun X : Measure PositionPath => (ENNReal.ofReal b)⁻¹ • X) he.symm
    rw [smul_smul, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hb).ne'
      ENNReal.ofReal_ne_top, one_smul, ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos hb] at hh
    exact hh
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  have H := limsup_interval_closed hP hL hF hnull
  have hμF : (μ : Measure PositionPath) (F ∩ Prod.fst ⁻¹' Ioi a) =
      k * (Y : Measure PositionPath) F := by
    have he := congrArg (fun X : Measure PositionPath => X F) hcut
    rwa [Measure.restrict_apply hF.measurableSet, Measure.smul_apply, smul_eq_mul] at he
  refine (limsup_le_limsup (v := fun j => (g j)⁻¹ *
    (P j : Measure PositionPath) (F ∩ Prod.fst ⁻¹' Ioi ((L j : ℝ) / (N j : ℝ))))
    ?_ (by isBoundedDefault) (by isBoundedDefault)).trans ?_
  · filter_upwards [hLM, hMR] with j hj hje
    have hj' : L j < (M j : ℕ) := by rwa [hje]
    have he := congrArg (fun X : Measure PositionPath => X F)
      (interval_empirical_restrict (f := f) (N := N j) hj')
    have he' : R j = (M j : ℕ) := hje.symm
    rw [he']
    rw [← Measure.restrict_apply hF.measurableSet]
    change _ ≤ (g j)⁻¹ * ((P j : Measure PositionPath).restrict
      (Prod.fst ⁻¹' Ioi ((L j : ℝ) / (N j : ℝ)))) F
    rw [← he, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel
      ((ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr (by exact_mod_cast hj')) (by positivity))).ne')
      ENNReal.ofReal_ne_top, one_mul]
  · refine (limsup_mul_bound hg.inv (by simp [hk]) H (measure_ne_top _ _)).trans_eq ?_
    rw [hμF, ← mul_assoc, ENNReal.inv_mul_cancel hk hk', one_mul]

open private ordinary_in_model from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RescalePrefix

theorem ordinaryInterval : ordinaryIntervalStatement := by
  intro f N L R X a b hab hf h ha hL hR
  obtain ⟨m, hm, he⟩ := ordinary_in_model hf h
  subst X
  let hX : complexModelLaw m ∈ ComplexModelLaws := ⟨m, hm, rfl⟩
  have hb : 0 < b := ha.trans_lt hab
  have hj := intervalLimit f N L R m a b hab hf hm ha h hL hR
  refine ⟨hX, m, hm, rfl, hj,
    (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hj, ?_⟩
  have heb : (endpointAction b ⟨complexModelLaw m, hX⟩).val =
      complexModelLaw (rescaleModelData b m) := endpointActionModel b hb m hm
  have hformula := intervalFormula m a b hab hm ha
  rw [heb]
  by_cases hz : a = 0
  · simpa only [ite_eq_left hz] using hformula
  · have hea : (endpointAction a ⟨complexModelLaw m, hX⟩).val =
        complexModelLaw (rescaleModelData a m) :=
      endpointActionModel a (lt_of_le_of_ne ha (Ne.symm hz)) m hm
    simpa only [ite_eq_right hz, hea] using hformula

theorem intervalPositionDetermined : intervalPositionDeterminedStatement := by
  intro m m' a b hab ha hm hm' he
  have hb := ha.trans_lt hab
  have h := positionDetermined (rescaleModelData b m) (rescaleModelData b m')
    (rescaleModelAdmissible b hb m hm) (rescaleModelAdmissible b hb m' hm')
    (rescaleModelsLawEq b hb m m' hm hm' he)
  let k := ENNReal.ofReal (b - a)
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have he' : k • (modelWithPosition (uniformInterval a b hab) m : Measure PositionPath) =
      k • (modelWithPosition (uniformInterval a b hab) m' : Measure PositionPath) := by
    dsimp only [k]
    rw [model_interval_restrict ha hab m, model_interval_restrict ha hab m', h]
  apply Subtype.ext
  change (modelWithPosition (uniformInterval a b hab) m : Measure PositionPath) =
    (modelWithPosition (uniformInterval a b hab) m' : Measure PositionPath)
  have hcancel := congrArg (fun X : Measure PositionPath => k⁻¹ • X) he'
  simpa only [smul_smul, ENNReal.inv_mul_cancel hk ENNReal.ofReal_ne_top, one_smul] using hcancel

end
end ComplexShiftLimits
