import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ZeroBackground
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EntropyFactors
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PolynomialStationary
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PolynomialEntropy

open MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits

open ZeroBackgroundSpec
open ShiftLimits.ProcessSpec (Stationary firstProcessMarginal secondProcessMarginal)
open EntropySpec (processEntropy)
open private exp_sum from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PolynomialStationary

noncomputable section

abbrev profiniteResiduePath := ZeroBackgroundSpec.profiniteResiduePath
abbrev profiniteResidueLaw := ZeroBackgroundSpec.profiniteResidueLaw

private theorem stationary_pushforward {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ν : ProbabilityMeasure Ω) {T : Ω → Ω} {p : Ω → Path E}
    (hT : MeasurePreserving T (ν : Measure Ω) (ν : Measure Ω))
    (hp : Measurable p) (he : ∀ z, p (T z) = shift (p z)) :
    Stationary (ν.map p) := by
  apply (ShiftLimits.stationary_iff_measurePreserving _).mpr
  refine ⟨ShiftLimits.measurable_shift, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_map ShiftLimits.measurable_shift hp,
    show shift ∘ p = p ∘ T from funext fun z => (he z).symm,
    ← Measure.map_map hp hT.measurable, hT.map_eq]

private theorem periodic_pushforward {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableEq E]
    (ν : ProbabilityMeasure Ω) {p : Ω → Path E} (hp : Measurable p)
    (hs : Stationary (ν.map p)) (m : Positive)
    (he : ∀ z, Function.Periodic (p z) ((m : ℕ) : ℤ)) :
    processEntropy (ν.map p) = 0 := by
  apply ShiftLimits.processEntropyPeriodic _ hs m
  rw [ProbabilityMeasure.toMeasure_map]
  refine (ae_map_iff hp.aemeasurable ?_).mpr (Filter.Eventually.of_forall he)
  simp only [Function.Periodic, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (measurable_pi_apply (i + ((m : ℕ) : ℤ))) (measurable_pi_apply i)

private theorem measurable_profiniteResiduePath :
    Measurable profiniteResiduePath :=
  measurable_pi_iff.mpr fun h =>
    (continuous_id.add continuous_const :
      Continuous (fun z : ProfiniteInt => z + diagonal h)).measurable

private theorem residueTranslationPreserving :
    MeasurePreserving (translate 1) residueHaar residueHaar := by
  change MeasurePreserving (fun z : ProfiniteInt => z + diagonal 1) residueHaar residueHaar
  have he : (fun z : ProfiniteInt => z + diagonal 1) = fun z => diagonal 1 + z :=
    funext fun z => add_comm _ _
  rw [he]
  exact ResidueHaar.translationInvariant (diagonal 1)

private theorem profiniteResiduePath_translate (z : ProfiniteInt) :
    profiniteResiduePath (translate 1 z) = shift (profiniteResiduePath z) := by
  funext h
  change z + diagonal 1 + diagonal h = z + diagonal (h + 1)
  simp [ResidueSpec.diagonal, add_assoc, add_comm (1 : ProfiniteInt)]

theorem profiniteResidueStationary : profiniteResidueStationaryStatement := by
  change Stationary profiniteResidueLaw
  unfold profiniteResidueLaw ZeroBackgroundSpec.profiniteResidueLaw
  exact stationary_pushforward _ residueTranslationPreserving measurable_profiniteResiduePath
    profiniteResiduePath_translate

private abbrev ResidueCoordinates := ∀ m : Positive, ZMod (m : ℕ)

private def finiteResidueCoordinates (z : ProfiniteInt) : ResidueCoordinates :=
  fun m => by
    letI : NeZero (m : ℕ) := ⟨m.ne_zero⟩
    exact residue m z

private theorem finiteResidueCoordinates_embedding :
    MeasurableEmbedding finiteResidueCoordinates := by
  have hc : Continuous finiteResidueCoordinates := by
    apply continuous_pi
    intro m
    let : NeZero (m : ℕ) := ⟨m.ne_zero⟩
    exact OrdinaryV89.ProfiniteInt.continuous_residue m
  apply (hc.isClosedEmbedding ?_).measurableEmbedding
  intro z w h
  apply OrdinaryV89.ProfiniteInt.ext_of_residue
  intro q hq
  exact congrFun h ⟨q, Nat.pos_of_ne_zero hq.out⟩

theorem profiniteResidueEntropyZero : profiniteResidueEntropyZeroStatement := by
  classical
  change processEntropy profiniteResidueLaw = 0
  let code (x : Path ProfiniteInt) : Path ResidueCoordinates :=
    fun h => finiteResidueCoordinates (x h)
  let decode (y : Path ResidueCoordinates) : Path ProfiniteInt :=
    fun h => finiteResidueCoordinates_embedding.invFun (y h)
  let ν := profiniteResidueLaw.map code
  have hc : Measurable code := measurable_pi_iff.mpr fun h =>
    finiteResidueCoordinates_embedding.measurable.comp (measurable_pi_apply h)
  have hd : Measurable decode := measurable_pi_iff.mpr fun h =>
    finiteResidueCoordinates_embedding.measurable_invFun.comp (measurable_pi_apply h)
  have hs : Stationary ν := stationary_pushforward _
    ((ShiftLimits.stationary_iff_measurePreserving _).mp profiniteResidueStationary)
    hc (fun _ => rfl)
  have hz : processEntropy ν = 0 := by
    apply processEntropyJoiningZero ν hs
    intro m
    let : NeZero (m : ℕ) := ⟨m.ne_zero⟩
    let p (z : ProfiniteInt) (h : ℤ) := residue (m : ℕ) (translate h z)
    have hproj := ShiftLimits.measurable_componentPath (E := fun m : Positive => ZMod (m : ℕ)) m
    have hp : Measurable p := (hproj.comp hc).comp measurable_profiniteResiduePath
    have hm : processMarginal m ν =
        ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ :
          ProbabilityMeasure ProfiniteInt) p := by
      apply Subtype.ext
      change Measure.map (componentPath m)
        (Measure.map code (Measure.map profiniteResiduePath residueHaar)) =
        Measure.map p residueHaar
      rw [Measure.map_map hproj hc, Measure.map_map (hproj.comp hc) measurable_profiniteResiduePath]
      rfl
    have hsm : Stationary (processMarginal m ν) :=
      stationary_pushforward ν ((ShiftLimits.stationary_iff_measurePreserving _).mp hs)
        hproj (fun _ => rfl)
    change processEntropy (processMarginal m ν) = 0
    rw [hm] at hsm ⊢
    apply periodic_pushforward _ hp hsm m
    intro z i
    change residue (m : ℕ) (z + diagonal (i + ((m : ℕ) : ℤ))) =
      residue (m : ℕ) (z + diagonal i)
    simp [ResidueSpec.diagonal]
  have hdecode : ν.map decode = profiniteResidueLaw := by
    apply Subtype.ext
    change Measure.map decode (Measure.map code (profiniteResidueLaw : Measure _)) =
      (profiniteResidueLaw : Measure _)
    rw [Measure.map_map hd hc]
    have hdc : decode ∘ code = id := by
      funext x h
      exact finiteResidueCoordinates_embedding.leftInverse_invFun (x h)
    rw [hdc, Measure.map_id]
  have hle := processEntropyFactorLe ν hs decode hd (Filter.Eventually.of_forall fun _ => rfl)
  change processEntropy (ν.map decode) ≤ processEntropy ν at hle
  rw [hdecode, hz] at hle
  exact le_antisymm hle bot_le

theorem constantPathEntropyZero : constantPathEntropyZeroStatement := by
  intro E _ ν
  let p (x : E) : Path E := fun _ => x
  have hp : Measurable p := measurable_pi_iff.mpr fun _ => measurable_id
  change processEntropy (ν.map p) = 0
  refine le_antisymm (iSup₂_le fun b Q => ?_) bot_le
  let q := ShiftLimits.EntropySpec.symbolCoding Q.val
  let pQ (x : E) : Path (Fin (b : ℕ)) := fun _ => Q.val x
  let L := ν.map pQ
  have hq : Measurable q := measurable_pi_iff.mpr fun i =>
    Q.property.comp (measurable_pi_apply i)
  have hpQ : Measurable pQ := measurable_pi_iff.mpr fun _ => Q.property
  have hm : (ν.map p).map q = L := by
    apply Subtype.ext
    exact Measure.map_map hq hp
  have hs : Stationary L :=
    stationary_pushforward ν (MeasurePreserving.id (ν : Measure E)) hpQ (fun _ => rfl)
  have hz : processEntropy L = 0 :=
    periodic_pushforward ν hpQ hs 1 (fun _ _ => rfl)
  change ENNReal.ofReal (EntropySpec.entropyRate ((ν.map p).map q)) ≤ 0
  rw [hm, ← hz]
  have hid : ShiftLimits.EntropySpec.symbolCoding (id : Fin (b : ℕ) → Fin (b : ℕ)) = id :=
    rfl
  refine le_iSup_of_le b (le_iSup_of_le ⟨id, measurable_id⟩ ?_)
  change ENNReal.ofReal (EntropySpec.entropyRate L) ≤
    ENNReal.ofReal (EntropySpec.entropyRate (L.map (ShiftLimits.EntropySpec.symbolCoding id)))
  rw [hid]
  have hmapid : L.map id = L := by
    apply Subtype.ext
    exact Measure.map_id
  rw [hmapid]

theorem polynomialRadiansEntropyZero : polynomialRadiansEntropyZeroStatement := by
  intro d μ hs hpoly
  apply ShiftLimits.polynomialPhaseEntropyZero d μ hs
  filter_upwards [hpoly] with x hx
  obtain ⟨c, hc⟩ := hx
  refine ⟨fun j => c j / (2 * Real.pi), fun h => ?_⟩
  have hπ : 2 * Real.pi ≠ 0 := ne_of_gt (by positivity)
  rw [hc, ShiftLimits.ProcessSpec.circleExp, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, mul_div_cancel₀ _ hπ]

theorem fixedPhaseEntropyZero : fixedPhaseEntropyZeroStatement := by
  intro t η
  let f (u : ℝ) := η * Circle.exp (t * Real.log u)
  have hf : Measurable f :=
    measurable_const.mul
      (Circle.exp.continuous.measurable.comp (measurable_const.mul Real.measurable_log))
  let p (z : Circle) : Path Circle := fun _ => z
  have hp : Measurable p := measurable_pi_iff.mpr fun _ => measurable_id
  have hm : (unitIntervalUniform.map f).map p = fixedPhaseLaw t η := by
    apply Subtype.ext
    exact Measure.map_map hp hf
  change processEntropy (fixedPhaseLaw t η) = 0
  rw [← hm]
  exact constantPathEntropyZero (unitIntervalUniform.map f)

private def polynomialFromCircle (d : ℕ) (b : Fin (d + 1) → Circle) : Path Circle :=
  fun h => ∏ j, b j ^ (h ^ (j : ℕ))

private theorem polynomialFromCircle_exp (d : ℕ) (c : Fin (d + 1) → ℝ) (h : ℤ) :
    polynomialFromCircle d (fun j => Circle.exp (c j)) h =
      Circle.exp (∑ j, c j * (h : ℝ) ^ (j : ℕ)) := by
  rw [exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_comm, ← Int.cast_pow, Circle.exp_intCast_mul]

theorem polynomialPhaseEntropyZero : polynomialPhaseEntropyZeroStatement := by
  intro d β
  have hs : Stationary (polynomialPhaseLaw d β) := by
    rw [← polynomialPhasePositionLaw_snd d β]
    exact stationary_pushforward _ (polynomialPhasePositionStationary d β 1) measurable_snd
      (fun _ => rfl)
  apply polynomialRadiansEntropyZero (d : ℕ) _ hs
  let R := Set.range (polynomialFromCircle (d : ℕ))
  have hR : MeasurableSet R := by
    have hc : Continuous (polynomialFromCircle (d : ℕ)) :=
      continuous_pi fun h => continuous_finsetProd _ fun j _ =>
        (continuous_apply j).zpow _
    exact (isCompact_range hc).isClosed.measurableSet
  let F (y : ℝ × (Fin (d : ℕ) → ℝ)) : Path Circle :=
    polynomialPhasePath d β y.1 y.2
  let ν : Measure (ℝ × (Fin (d : ℕ) → ℝ)) := polynomialInputLaw d
  have he : ∀ y, F y ∈ R := by
    intro y
    let c : Fin ((d : ℕ) + 1) → ℝ := Fin.snoc y.2 (leadingPhaseCoefficient d β y.1)
    refine ⟨fun j => Circle.exp (c j), funext fun h => ?_⟩
    rw [polynomialFromCircle_exp, Fin.sum_univ_castSucc]
    simp [c, F, PolynomialSpec.polynomialPhasePath, polynomialPhasePath]
  have hF : Measurable F := measurable_polynomialPhasePath d β
  have ha : ∀ᵐ x ∂Measure.map F ν, x ∈ R :=
    (ae_map_iff hF.aemeasurable hR).mpr (Filter.Eventually.of_forall he)
  change ∀ᵐ x ∂Measure.map F ν, _
  filter_upwards [ha] with x hx
  obtain ⟨b, rfl⟩ := hx
  exact ⟨fun j => Complex.arg (b j : ℂ), fun h => by
    simpa only [Circle.exp_arg] using polynomialFromCircle_exp _ (fun j => Complex.arg (b j : ℂ)) h⟩

theorem residuePhaseObservationEntropyZero : residuePhaseObservationEntropyZeroStatement := by
  intro E _ μ hs hr hphase f hf he
  have hsecond : processEntropy (secondProcessMarginal μ) = 0 := by
    rcases hphase with ⟨t, η, h⟩ | ⟨d, β, h⟩
    · rw [h]
      exact fixedPhaseEntropyZero t η
    · rw [h]
      exact polynomialPhaseEntropyZero d β
  have hfirst : processEntropy (firstProcessMarginal μ) = 0 := by
    rw [hr]
    exact profiniteResidueEntropyZero
  have hzero := processEntropyPairZero μ hs hfirst hsecond
  exact le_antisymm ((processEntropyFactorLe μ hs f hf he).trans_eq hzero) bot_le

private theorem probability_map_comp {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] (ν : ProbabilityMeasure Ω) {f : Ω → E} {g : E → F}
    (hf : Measurable f) (hg : Measurable g) : (ν.map f).map g = ν.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private def pairFstPath {E F : Type*} (x : Path (E × F)) : Path E := fun h => (x h).1

private def pairSndPath {E F : Type*} (x : Path (E × F)) : Path F := fun h => (x h).2

private theorem measurable_pairFstPath {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] :
    Measurable (pairFstPath : Path (E × F) → Path E) :=
  measurable_pi_iff.mpr fun h => measurable_fst.comp (measurable_pi_apply h)

private theorem measurable_pairSndPath {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] :
    Measurable (pairSndPath : Path (E × F) → Path F) :=
  measurable_pi_iff.mpr fun h => measurable_snd.comp (measurable_pi_apply h)

theorem markedResiduePhaseEntropyZero : markedResiduePhaseEntropyZeroStatement := by
  intro ν hν input μ
  let T (x : ℝ × Path Circle) := (x.1, shift x.2)
  have hT : MeasurePreserving T (ν : Measure _) (ν : Measure _) := by
    rcases hν with ⟨t, η, rfl⟩ | ⟨d, β, rfl⟩
    · let p (u : ℝ) := (u, fixedPhasePath t η u)
      have hp : Measurable p := measurable_id.prodMk (measurable_fixedPhasePath t η)
      have ht : Measurable T := measurable_fst.prodMk (ShiftLimits.measurable_shift.comp measurable_snd)
      refine ⟨ht, ?_⟩
      change Measure.map T (Measure.map p (unitIntervalUniform : Measure ℝ)) =
        Measure.map p (unitIntervalUniform : Measure ℝ)
      exact Measure.map_map ht hp
    · exact polynomialPhasePositionStationary d β 1
  let p (x : ProfiniteInt × (ℝ × Path Circle)) :
      Path ((ProfiniteInt × Circle) × ℝ) :=
    fun h => ((profiniteResiduePath x.1 h, x.2.2 h), x.2.1)
  change Stationary (input.map p) ∧ processEntropy (input.map p) = 0
  let μPair := firstProcessMarginal (input.map p)
  let ρ : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  have hp : Measurable p := measurable_pi_iff.mpr fun h =>
    ((((measurable_pi_apply h).comp measurable_profiniteResiduePath).comp measurable_fst).prodMk
      ((measurable_pi_apply h).comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.comp measurable_snd)
  have hs : Stationary (input.map p) := by
    refine stationary_pushforward input (residueTranslationPreserving.prod hT) hp ?_
    intro x
    funext h
    change ((profiniteResiduePath (translate 1 x.1) h, x.2.2 (h + 1)), x.2.1) = _
    rw [profiniteResiduePath_translate]
    rfl
  have hsPair : Stationary μPair :=
    stationary_pushforward _
      ((ShiftLimits.stationary_iff_measurePreserving _).mp hs) measurable_pairFstPath (fun _ => rfl)
  have hfstInput : input.map Prod.fst = ρ := by
    apply Subtype.ext
    change Measure.map Prod.fst (residueHaar.prod (ν : Measure (ℝ × Path Circle))) = residueHaar
    simp
  have hsndInput : input.map Prod.snd = ν := by
    apply Subtype.ext
    change Measure.map Prod.snd ((ρ : Measure ProfiniteInt).prod (ν : Measure (ℝ × Path Circle))) =
      (ν : Measure (ℝ × Path Circle))
    simp
  have hr : firstProcessMarginal μPair = profiniteResidueLaw := by
    change ((input.map p).map pairFstPath).map pairFstPath = _
    rw [probability_map_comp input hp measurable_pairFstPath, probability_map_comp input (measurable_pairFstPath.comp hp) measurable_pairFstPath]
    change input.map (profiniteResiduePath ∘ Prod.fst) = _
    rw [← probability_map_comp input measurable_fst measurable_profiniteResiduePath, hfstInput]
    rfl
  have hphase : secondProcessMarginal μPair = ν.map Prod.snd := by
    change ((input.map p).map pairFstPath).map pairSndPath = _
    rw [probability_map_comp input hp measurable_pairFstPath, probability_map_comp input (measurable_pairFstPath.comp hp) measurable_pairSndPath]
    change input.map (Prod.snd ∘ Prod.snd) = _
    rw [← probability_map_comp input measurable_snd measurable_snd, hsndInput]
  have hzPair : processEntropy μPair = 0 := by
    have hbranches :
        (∃ t η, secondProcessMarginal μPair = PolynomialSpec.fixedPhaseLaw t η) ∨
          (∃ d β, secondProcessMarginal μPair = PolynomialSpec.polynomialPhaseLaw d β) := by
      rw [hphase]
      rcases hν with ⟨t, η, rfl⟩ | ⟨d, β, rfl⟩
      · exact Or.inl ⟨t, η, fixedPhasePositionLaw_snd t η⟩
      · exact Or.inr ⟨d, β, polynomialPhasePositionLaw_snd d β⟩
    have hz := residuePhaseObservationEntropyZero μPair hsPair hr hbranches id measurable_id
      (Filter.Eventually.of_forall fun _ => rfl)
    have hi : μPair.map id = μPair := Subtype.ext Measure.map_id
    rwa [hi] at hz
  have hmark : secondProcessMarginal (input.map p) =
      (ν.map Prod.fst).map (fun u : ℝ => fun _ : ℤ => u) := by
    let const (u : ℝ) : Path ℝ := fun _ => u
    have hc : Measurable const := measurable_pi_iff.mpr fun _ => measurable_id
    change (input.map p).map pairSndPath = (ν.map Prod.fst).map const
    rw [probability_map_comp input hp measurable_pairSndPath]
    change input.map ((const ∘ Prod.fst) ∘ Prod.snd) = _
    rw [← probability_map_comp input measurable_snd (hc.comp measurable_fst),
      hsndInput, ← probability_map_comp ν measurable_fst hc]
  refine ⟨hs, processEntropyPairZero _ hs hzPair ?_⟩
  rw [hmark]
  exact constantPathEntropyZero (ν.map Prod.fst)

end
end ComplexShiftLimits
