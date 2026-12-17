import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointInvariants
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointErgodic
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorSupport
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalComparison
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteInvariant
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.JointInvariants

noncomputable section

open JointInvariantsSpec JointModelSpec JointErgodicSpec
open CharacterOrbitsSpec TopCoordinatesSpec NoiseSpec
open ErgodicComponents.Specs (GeneratesInvariant componentDistributionValue)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open ShiftLimits.ProcessSpec (Path ProcessLaw Stationary)
open StationaryCoupling.Specs (relativeProduct)

open private measurableFrozenFamily frozenWord_shift measurableTops rawProbability
  frozenEmbedding anglesOf anglesOf_preserves
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointErgodic
open private continuous_project from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueFourier
open private measurable_modelCoordinates from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopLaw
open private factor_completed from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorSupport
open private polynomialFromCircle polynomialFromCircle_exp measurable_profiniteResiduePath
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground

private theorem measurableShift {E : Type*} [MeasurableSpace E] :
    Measurable (ShiftSpec.shift (E := E)) :=
  Measurable.of_eval fun h => measurable_pi_apply (h + 1)

private theorem mapProbabilityComp {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) : (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private theorem preservingMap {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {R : A → A} {S : B → B} {f : A → B}
    (hR : MeasurePreserving R μ μ) (hS : Measurable S) (hf : Measurable f)
    (h : ∀ x, f (R x) = S (f x)) : MeasurePreserving S (μ.map f) (μ.map f) := by
  refine ⟨hS, ?_⟩
  rw [Measure.map_map hS hf, show S ∘ f = f ∘ R from (funext h).symm,
    ← Measure.map_map hf hR.measurable, hR.map_eq]

private theorem stationaryMap {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (μ : ProbabilityMeasure A) {R : A → A} {f : A → Path E}
    (hR : MeasurePreserving R (μ : Measure A) μ) (hf : Measurable f)
    (h : ∀ x, f (R x) = ShiftSpec.shift (f x)) : Stationary (μ.map f) :=
  Subtype.ext (preservingMap hR measurableShift hf h).map_eq

private theorem measurableProdFamily {T A : Type*} [MeasurableSpace T] [MeasurableSpace A]
    {R : T × A → A} (hR : Measurable R) (ν : Measure T) (μ : Measure A)
    [SFinite μ] [SFinite ν] (hp : ∀ t, MeasurePreserving (fun x => R (t, x)) μ μ) :
    MeasurePreserving (fun x => (x.1, R x)) (ν.prod μ) (ν.prod μ) := by
  have hm := measurable_fst.prodMk hR
  refine ⟨hm, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply hm hB, Measure.prod_apply (hm hB), Measure.prod_apply hB]
  congr 1
  funext t
  change μ ((fun x => R (t, x)) ⁻¹' (Prod.mk t ⁻¹' B)) = μ (Prod.mk t ⁻¹' B)
  rw [← Measure.map_apply (hp t).measurable (measurable_prodMk_left hB), (hp t).map_eq]

variable {s b l : ℕ} (a : JointModelData s b l)

private abbrev FrozenBase := Torus (b + l) × Base a
private abbrev Frozen := Torus (b + l) × Raw a

private def baseLaw : Measure (FrozenBase a) :=
  (topLaw a).prod (backgroundMeasure FullDepth (degrees a))

private def samplerLaw : Measure (Frozen a) := (topLaw a).prod (rawLaw a)

private instance : StandardBorelSpace (ResidueFourierSpec.Residues FullDepth) := by
  let : Countable (ResidueFourierSpec.Modulus FullDepth) :=
    inferInstanceAs (Countable {q : ℕ // _})
  let (q : ResidueFourierSpec.Modulus FullDepth) : PolishSpace (ZMod q.val) := by
    let : DiscreteTopology (ZMod q.val) := Finite.instDiscreteTopology
    infer_instance
  have hc : Continuous (ResidueFourierSpec.residueSystem FullDepth) :=
    continuous_subtype_val.comp (continuous_project FullDepth)
  let : PolishSpace (ResidueFourierSpec.Residues FullDepth) :=
    (isCompact_range hc).isClosed.polishSpace
  infer_instance

private instance : IsProbabilityMeasure (topLaw a) := by
  rw [topLaw]
  have : IsProbabilityMeasure (topSeeds a) := by unfold topSeeds; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (measurableTops a).aemeasurable).2 inferInstance

private instance : IsProbabilityMeasure (backgroundMeasure FullDepth (degrees a)) := by
  unfold backgroundMeasure
  infer_instance

private instance : IsProbabilityMeasure (baseLaw a) := by unfold baseLaw backgroundMeasure; infer_instance

private instance : IsProbabilityMeasure (samplerLaw a) := by
  let := rawProbability a
  unfold samplerLaw
  infer_instance

private def baseStep (x : FrozenBase a) : FrozenBase a :=
  (x.1, backgroundShift x.1 x.2)

private def samplerStep (x : Frozen a) : Frozen a :=
  (x.1, rawShift a x.1 x.2)

private theorem measurableBaseStep : Measurable (baseStep a) := by
  unfold baseStep backgroundShift
  refine measurable_fst.prodMk ?_
  refine (measurable_snd.fst.add_const _).prodMk (Measurable.of_eval fun j => ?_)
  refine ((measurable_pi_apply j).comp measurable_snd.snd).mul ?_
  unfold coefficients
  split
  · exact (measurable_pi_apply _).comp measurable_snd.snd
  · exact (measurable_pi_apply _).comp measurable_fst

private theorem basePreserving : MeasurePreserving (baseStep a) (baseLaw a) (baseLaw a) := by
  apply measurableProdFamily (measurableBaseStep a).snd
  intro t
  exact (CharacterOrbits.stationary FullDepth (b + l) (degrees a) t).1

private def rearrange (x : Frozen a) : FrozenBase a × Path (Torus (b + l)) :=
  ((x.1, x.2.1), x.2.2)

private theorem rearrangePreserving :
    MeasurePreserving (rearrange a) (samplerLaw a)
      (IidErgodicProduct.Specs.law (baseLaw a)
        (jointNoiseLaw a : Measure (Torus (b + l)))) := by
  exact (measurePreserving_prodAssoc (topLaw a) (backgroundMeasure FullDepth (degrees a))
    (ShiftLimits.ProcessSpec.iid (jointNoiseLaw a) : Measure (Path (Torus (b + l))))).symm
      MeasurableEquiv.prodAssoc

private theorem samplerPreserving :
    MeasurePreserving (samplerStep a) (samplerLaw a) (samplerLaw a) := by
  apply measurableProdFamily
  · exact ((measurableBaseStep a).snd.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (measurableShift.comp measurable_snd.snd)
  · intro t
    exact IidErgodicProduct.preserves
      (ν := (jointNoiseLaw a : Measure (Torus (b + l))))
      (CharacterOrbits.stationary FullDepth (b + l) (degrees a) t).1

variable (e : ResidueFourierSpec.Residues FullDepth ≃+ ResidueSpec.ProfiniteInt)

private def residue (x : FrozenBase a) := e x.2.1
private def polynomial (i : Fin (b + l)) (x : FrozenBase a) : Path Circle :=
  binomialPhase (coefficients x.1 x.2.2 i)

private def signal (x : FrozenBase a) : Path (Torus (b + l)) :=
  fun h i => ResidueSpec.localFactorPath (a.χ i) (a.w i) (residue a e x) h * polynomial a i x h

private def word (x : Frozen a) : Path (Torus (b + l)) := frozenWord a e x.1 x.2

private theorem residueStep (hei : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z)
    (x : FrozenBase a) : residue a e (baseStep a x) = ResidueSpec.translate 1 (residue a e x) := by
  change e (x.2.1 + ResidueFourierSpec.allOnes FullDepth) = e x.2.1 + _
  rw [map_add, ResidueFourierSpec.allOnes, hei]

private theorem polynomialStep (i : Fin (b + l)) (x : FrozenBase a) :
    polynomial a i (baseStep a x) = ShiftSpec.shift (polynomial a i x) :=
  ((CharacterOrbits.shiftFormula FullDepth (b + l) (degrees a) x.1 x.2).1 i).symm

private theorem polynomialDegree (i : Fin (b + l)) (x : FrozenBase a) :
    IsPhasePolynomial (degrees a i) (polynomial a i x) :=
  (binomialPhaseCoordinates _ _).1

private theorem polynomialTop (i : Fin (b + l)) (x : FrozenBase a) :
    leadingDifference (degrees a i) (polynomial a i x) = x.1 i := by
  change leadingDifference _ (binomialPhase _) = _
  rw [show leadingDifference (degrees a i) (binomialPhase (coefficients x.1 x.2.2 i)) =
      coefficients x.1 x.2.2 i (Fin.last (degrees a i)) from
    by simpa only [TopCoordinatesSpec.leadingDifference, Fin.val_last] using
      (binomialPhaseCoordinates (degrees a i) (coefficients x.1 x.2.2 i)).2 (Fin.last (degrees a i))]
  simp [coefficients]

private theorem measurablePolynomial (i : Fin (b + l)) : Measurable (polynomial a i) := by
  have hcoef (j : Fin (degrees a i + 1)) :
      Measurable (fun x : FrozenBase a => coefficients x.1 x.2.2 i j) := by
    classical
    unfold coefficients
    split
    · exact (measurable_pi_apply _).comp measurable_snd.snd
    · exact (measurable_pi_apply i).comp measurable_fst
  unfold polynomial binomialPhase
  exact Measurable.of_eval fun h =>
    Finset.measurable_prod Finset.univ fun j _ => (hcoef j).pow_const (signedBinomial h j.val)

private theorem measurableSignal (he : Measurable e) : Measurable (signal a e) := by
  refine Measurable.of_eval fun h => Measurable.of_eval fun i => ?_
  exact ((measurable_pi_apply h).comp
    ((measurableLocalFactorPath (a.χ i) (a.w i)).comp (he.comp measurable_snd.fst))).mul
      ((measurable_pi_apply h).comp (measurablePolynomial a i))

private theorem signalStep (hei : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z)
    (x : FrozenBase a) : signal a e (baseStep a x) = ShiftSpec.shift (signal a e x) := by
  funext h i
  unfold signal
  rw [polynomialStep, residueStep a e hei]
  change ResidueSpec.localFactorPath _ _ (ResidueSpec.translate 1 _) h * _ =
    ResidueSpec.localFactorPath _ _ _ (h + 1) * _
  have ht : ResidueSpec.translate h (ResidueSpec.translate 1 (residue a e x)) =
      ResidueSpec.translate (h + 1) (residue a e x) := by
    simp [ResidueSpec.translate, ResidueSpec.diagonal, Int.cast_add, add_left_comm, add_comm]
  unfold ResidueSpec.localFactorPath
  rw [ht]
  rfl

private theorem measurableWord (he : Measurable e) : Measurable (word a e) :=
  (measurableFrozenFamily a he).snd

private theorem wordPreserving (he : Measurable e)
    (hei : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z) :
    MeasurePreserving ShiftSpec.shift ((samplerLaw a).map (word a e))
      ((samplerLaw a).map (word a e)) :=
  preservingMap (samplerPreserving a) measurableShift (measurableWord a e he)
    (fun x => frozenWord_shift a e hei x.1 x.2)


private theorem residuePreserving
    (he : MeasurePreserving e (ResidueFourierSpec.haar FullDepth) ResidueSpec.residueHaar) :
    MeasurePreserving (residue a e) (baseLaw a) ResidueSpec.residueHaar :=
  he.comp (measurePreserving_fst.comp measurePreserving_snd)

private theorem phaseRadians (i : Fin (b + l)) (x : FrozenBase a) :
    ∃ c : Fin (degrees a i + 1) → ℝ, ∀ h : ℤ,
      polynomial a i x h = Circle.exp (∑ j, c j * (h : ℝ) ^ (j : ℕ)) := by
  obtain ⟨p, hp, hp'⟩ := phasePolynomialRealAngle _ _ (polynomialDegree a i x)
  refine ⟨fun j => p.coeff j, fun h => ?_⟩
  rw [hp']
  change Circle.exp (p.eval (h : ℝ)) = _
  congr 1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  exact (Fin.sum_univ_eq_sum_range (fun j => p.coeff j * (h : ℝ) ^ j) _).symm

/-- The signal is a factor of the residue path and a finite vector of polynomial paths. -/
private theorem signalEntropy
    (he : MeasurePreserving e (ResidueFourierSpec.haar FullDepth) ResidueSpec.residueHaar)
    (hei : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z) :
    let σ := ProbabilityMeasure.map (⟨baseLaw a, inferInstance⟩ : ProbabilityMeasure (FrozenBase a)) (signal a e)
    Stationary σ ∧ EntropySpec.processEntropy σ = 0 := by
  let base : ProbabilityMeasure (FrozenBase a) := ⟨baseLaw a, inferInstance⟩
  have hs := measurableSignal a e he.measurable
  refine ⟨stationaryMap base (basePreserving a) hs (signalStep a e hei), ?_⟩
  apply ComplexShiftLimits.processEntropyJoiningZero
  · exact stationaryMap base (basePreserving a) hs (signalStep a e hei)
  intro i
  let z (x : FrozenBase a) := ZeroBackgroundSpec.profiniteResiduePath (residue a e x)
  let p := polynomial a i
  let pair (x : FrozenBase a) : Path (ResidueSpec.ProfiniteInt × Circle) :=
    fun h => (z x h, p x h)
  let read (x : Path (ResidueSpec.ProfiniteInt × Circle)) : Path Circle :=
    fun h => ResidueSpec.localFactorPath (a.χ i) (a.w i) (x h).1 0 * (x h).2
  have hz : Measurable z := by
    exact measurable_profiniteResiduePath.comp (residuePreserving a e he).measurable
  have hp : Measurable p := measurablePolynomial a i
  have hpair : Measurable pair := Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp hz).prodMk ((measurable_pi_apply h).comp hp)
  have hread : Measurable read := Measurable.of_eval fun h =>
    ((measurable_pi_apply 0).comp ((measurableLocalFactorPath _ _).comp
      (measurable_fst.comp (measurable_pi_apply h)))).mul
        (measurable_snd.comp (measurable_pi_apply h))
  have hzs (x : FrozenBase a) (h : ℤ) : z (baseStep a x) h = z x (h + 1) := by
    unfold z ZeroBackgroundSpec.profiniteResiduePath
    rw [residueStep a e hei]
    simp [ResidueSpec.translate, ResidueSpec.diagonal, Int.cast_add, add_left_comm, add_comm]
  have hstat : Stationary (base.map pair) := stationaryMap base (basePreserving a) hpair (by
    intro x
    funext h
    exact Prod.ext (hzs x h) (congrFun (polynomialStep a i x) h))
  have hstatp : Stationary (base.map p) :=
    stationaryMap base (basePreserving a) hp (polynomialStep a i)
  have hpzero : EntropySpec.processEntropy (base.map p) = 0 := by
    apply ComplexShiftLimits.polynomialRadiansEntropyZero _ _ hstatp
    rw [ProbabilityMeasure.toMeasure_map]
    let R := Set.range (polynomialFromCircle (degrees a i))
    have hR : MeasurableSet R := by
      have hcont : Continuous (polynomialFromCircle (degrees a i)) :=
        continuous_pi fun h => continuous_finsetProd _ fun j _ => (continuous_apply j).zpow _
      exact (isCompact_range hcont).isClosed.measurableSet
    have hall : ∀ᵐ y ∂(baseLaw a).map p, y ∈ R :=
      (ae_map_iff hp.aemeasurable hR).2 (Eventually.of_forall fun x => by
        obtain ⟨c, hc⟩ := phaseRadians a i x
        exact ⟨fun j => Circle.exp (c j), funext fun h =>
          (polynomialFromCircle_exp _ c h).trans (hc h).symm⟩)
    filter_upwards [hall] with y hy
    obtain ⟨v, rfl⟩ := hy
    exact ⟨fun j => Complex.arg (v j : ℂ), fun h => by
      simpa only [Circle.exp_arg] using
        polynomialFromCircle_exp _ (fun j => Complex.arg (v j : ℂ)) h⟩
  have hzLaw : base.map z = ZeroBackgroundSpec.profiniteResidueLaw := by
    apply Subtype.ext
    change (baseLaw a).map (ZeroBackgroundSpec.profiniteResiduePath ∘ residue a e) = _
    rw [← Measure.map_map measurable_profiniteResiduePath
      (residuePreserving a e he).measurable, (residuePreserving a e he).map_eq]
    rfl
  have hzero := ComplexShiftLimits.processEntropyPairZero (base.map pair) hstat
  have hfst : ShiftLimits.ProcessSpec.firstProcessMarginal (base.map pair) = base.map z :=
    mapProbabilityComp base hpair (Measurable.of_eval fun h => measurable_fst.comp (measurable_pi_apply h))
  have hsnd : ShiftLimits.ProcessSpec.secondProcessMarginal (base.map pair) = base.map p :=
    mapProbabilityComp base hpair (Measurable.of_eval fun h => measurable_snd.comp (measurable_pi_apply h))
  rw [hfst, hsnd, hzLaw] at hzero
  have hh := ComplexShiftLimits.processEntropyFactorLe (base.map pair) hstat read hread
    (Filter.Eventually.of_forall fun _ => rfl)
  rw [hzero ComplexShiftLimits.profiniteResidueEntropyZero hpzero] at hh
  apply le_antisymm _ bot_le
  change EntropySpec.processEntropy ((base.map (signal a e)).map
    (ShiftLimits.ProcessSpec.componentPath i)) ≤ 0
  have hcomponent : Measurable (ShiftLimits.ProcessSpec.componentPath
      (E := fun _ : Fin (b + l) => Circle) i) :=
    Measurable.of_eval fun h => (measurable_pi_apply i).comp (measurable_pi_apply h)
  rw [mapProbabilityComp base hs hcomponent]
  rw [mapProbabilityComp base hpair hread] at hh
  convert hh using 2
  apply congrArg (ProbabilityMeasure.map base)
  funext x h
  simp [read, pair, z, signal, p, ResidueSpec.localFactorPath, ZeroBackgroundSpec.profiniteResiduePath,
    ResidueSpec.translate, ResidueSpec.diagonal, ShiftLimits.ProcessSpec.componentPath]

private theorem jointNoiseStabilizer (ha : IsAdmissibleJointModel a) :
    torusStabilizer (jointNoiseLaw a) = {1} := by
  ext v
  constructor
  · intro hv
    change rotateTorusLaw v (jointNoiseLaw a) = jointNoiseLaw a at hv
    have hmul : Measurable (fun z : Torus (b + l) => v * z) :=
      measurable_const.mul measurable_id
    have hemb := measurableJointNoiseEmbedding b l
    change (a.ρ.map (jointNoiseEmbedding b)).map (fun z => v * z) =
      a.ρ.map (jointNoiseEmbedding b) at hv
    rw [mapProbabilityComp _ hemb hmul] at hv
    have hleft (i : Fin b) : v (Fin.castAdd l i) = 1 := by
      let eval : Torus (b + l) → Circle := fun z => z (Fin.castAdd l i)
      have hm : Measurable eval := measurable_pi_apply _
      have h := congrArg (fun ν : ProbabilityMeasure (Torus (b + l)) => ν.map eval) hv
      rw [mapProbabilityComp _ (hmul.comp hemb) hm, mapProbabilityComp _ hemb hm] at h
      have h' : (a.ρ : Measure (Torus l)).map (fun _ => v (Fin.castAdd l i)) =
          (a.ρ : Measure (Torus l)).map (fun _ => (1 : Circle)) := by
        simpa [eval, JointModelSpec.jointNoiseEmbedding, Fin.append_left, Function.comp_def] using congrArg ProbabilityMeasure.toMeasure h
      exact dirac_eq_dirac_iff.mp (by simpa [Measure.map_const] using h')
    let right (z : Torus (b + l)) : Torus l := fun i => z (Fin.natAdd b i)
    have hright : Measurable right := Measurable.of_eval fun _ => measurable_pi_apply _
    have hr := congrArg (fun ν : ProbabilityMeasure (Torus (b + l)) => ν.map right) hv
    rw [mapProbabilityComp _ (hmul.comp hemb) hright, mapProbabilityComp _ hemb hright] at hr
    have hf : right ∘ jointNoiseEmbedding b = id := by
      funext x i
      simp [right, JointModelSpec.jointNoiseEmbedding, Fin.append_right]
    rw [hf] at hr
    have hid : a.ρ.map id = a.ρ := Subtype.ext Measure.map_id
    rw [hid] at hr
    have hvs : right v ∈ torusStabilizer a.ρ := by
      change a.ρ.map (fun z => right v * z) = a.ρ
      convert hr using 2
      funext x i
      simp [right, JointModelSpec.jointNoiseEmbedding, Fin.append_right]
    change right v ∈ NoiseSpec.torusStabilizer a.ρ at hvs
    rw [ha.2] at hvs
    have hvright : right v = 1 := hvs
    apply Set.mem_singleton_iff.mpr
    funext i
    refine Fin.addCases ?_ ?_ i
    · exact hleft
    · exact fun j => congrFun hvright j
  · rintro rfl
    change (jointNoiseLaw a).map (fun z => (1 : Torus (b + l)) * z) = _
    apply Subtype.ext
    simp

private theorem frozenRecovery
    (he : MeasurePreserving e (ResidueFourierSpec.haar FullDepth) ResidueSpec.residueHaar)
    (hei : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z) (ha : IsAdmissibleJointModel a) :
    ∃ g : Path (Torus (b + l)) → Path (Torus (b + l)), Measurable g ∧
      (fun x : Frozen a => signal a e (x.1, x.2.1)) =ᵐ[samplerLaw a] g ∘ word a e := by
  let base : ProbabilityMeasure (FrozenBase a) := ⟨baseLaw a, inferInstance⟩
  let σ := base.map (signal a e)
  let ν := jointNoiseLaw a
  let P : Measure (Path (Torus (b + l) × Torus (b + l))) :=
    VectorSupportSpec.signalObservationLaw σ ν
  let obs (x : Path (Torus (b + l) × Torus (b + l))) : Path (Torus (b + l)) :=
    fun h => (x h).2
  let sig (x : Path (Torus (b + l) × Torus (b + l))) : Path (Torus (b + l)) :=
    fun h => (x h).1
  obtain ⟨hstat, hz⟩ := signalEntropy a e he hei
  have hm : Measurable[EntropySpec.observedField P obs Set.univ] sig :=
    (VectorSupport.recoverSignalAndNoise σ ν hstat hz (jointNoiseStabilizer a ha)).2.1
  let obs' (x : Path (Torus (b + l) × Torus (b + l))) : Set.univ (α := ℤ) → Torus (b + l) :=
    fun h => obs x h
  obtain ⟨k, hk, haeq⟩ := factor_completed P (f := obs') hm
  let g (w : Path (Torus (b + l))) := k (fun h => w h)
  have hg : Measurable g := hk.comp (Measurable.of_eval fun h => measurable_pi_apply (h : ℤ))
  let pair (x : Path (Torus (b + l)) × Path (Torus (b + l))) :
      Path (Torus (b + l) × Torus (b + l)) := fun h => (x.1 h, x.1 h * x.2 h)
  have hp : Measurable pair := Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp measurable_fst).prodMk
      (((measurable_pi_apply h).comp measurable_fst).mul ((measurable_pi_apply h).comp measurable_snd))
  let sg := Prod.map (signal a e) (id : Path (Torus (b + l)) → _)
  have hsg : Measurable sg := (measurableSignal a e he.measurable).prodMap measurable_id
  have hf : MeasurePreserving (pair ∘ sg ∘ rearrange a) (samplerLaw a) P := by
    refine ⟨hp.comp (hsg.comp (rearrangePreserving a).measurable), ?_⟩
    rw [← Measure.map_map hp (hsg.comp (rearrangePreserving a).measurable),
      ← Measure.map_map hsg (rearrangePreserving a).measurable, (rearrangePreserving a).map_eq]
    change (((baseLaw a).prod (ShiftLimits.ProcessSpec.iid ν : Measure _)).map sg).map pair = P
    rw [← Measure.map_prod_map _ _ (measurableSignal a e he.measurable) measurable_id,
      Measure.map_id]
    rfl
  exact ⟨g, hg, hf.quasiMeasurePreserving.ae_eq_comp haeq⟩

/-- Stationary copies over the projected word agree in every leading coordinate. -/
private theorem frozenObservable
    (he : MeasurePreserving e (ResidueFourierSpec.haar FullDepth) ResidueSpec.residueHaar)
    (hei : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z) (ha : IsAdmissibleJointModel a) :
    ∃ g : Path (Torus (b + l)) → Torus (b + l), Measurable g ∧
      (Prod.fst : Frozen a → Torus (b + l)) =ᵐ[samplerLaw a] g ∘ word a e := by
  let μ := samplerLaw a
  let w := word a e
  let R := samplerStep a
  have hw := measurableWord a e he.measurable
  let inv (x : Path (Torus (b + l))) : Path (Torus (b + l)) := fun h => x (h - 1)
  have hinv : Measurable inv := Measurable.of_eval fun h => measurable_pi_apply (h - 1)
  have hleft : inv ∘ ShiftSpec.shift =ᵐ[μ.map w] id := Eventually.of_forall fun x => by
    funext h
    change x (h - 1 + 1) = x h
    rw [sub_add_cancel]
  have hcomm : w ∘ R =ᵐ[μ] ShiftSpec.shift ∘ w :=
    Eventually.of_forall fun x => frozenWord_shift a e hei x.1 x.2
  obtain ⟨κ, η, hκ, hη, hκd, hηd, hprod, hpres⟩ :=
    StationaryCoupling.stationaryCoupling μ μ w w R R ShiftSpec.shift inv
      hw.aemeasurable hw.aemeasurable rfl (samplerPreserving a) (samplerPreserving a)
      (wordPreserving a e he.measurable hei) hinv hleft hcomm hcomm
  let : IsMarkovKernel κ := hκ
  let : IsMarkovKernel η := hη
  have hηκ := ConditionalLaws.uniqueness μ w id η κ hw.aemeasurable aemeasurable_id hηd hκd
  have hprodEq : relativeProduct (μ.map w) κ η = relativeProduct (μ.map w) κ κ := by
    apply Measure.comp_congr
    filter_upwards [hηκ] with y hy
    simp only [Kernel.prod_apply, hy]
  obtain ⟨hprob, hfst, hsnd, hwEq, _⟩ := hprod
  let π := relativeProduct (μ.map w) κ η
  let : IsProbabilityMeasure π := hprob
  let F (x : Frozen a) : FrozenBase a := (x.1, x.2.1)
  have hF : Measurable F := measurable_fst.prodMk measurable_snd.fst
  let P₁ (i : Fin (b + l)) (x : Frozen a × Frozen a) := polynomial a i (F x.1)
  let P₂ (i : Fin (b + l)) (x : Frozen a × Frozen a) := polynomial a i (F x.2)
  let Z₁ (x : Frozen a × Frozen a) := residue a e (F x.1)
  let Z₂ (x : Frozen a × Frozen a) := residue a e (F x.2)
  have hZ := (residuePreserving a e he).measurable.comp hF
  obtain ⟨q, hq, hrec⟩ := frozenRecovery a e he hei ha
  have hrec' : ∀ᵐ x ∂μ, signal a e (F x) = q (w x) := hrec
  have hcopy₁ : ∀ᵐ x ∂π, signal a e (F x.1) = q (w x.1) := by
    exact ae_of_ae_map (μ := π) (p := fun x => signal a e (F x) = q (w x))
      measurable_fst.aemeasurable (by rw [hfst]; exact hrec')
  have hcopy₂ : ∀ᵐ x ∂π, signal a e (F x.2) = q (w x.2) := by
    exact ae_of_ae_map (μ := π) (p := fun x => signal a e (F x) = q (w x))
      measurable_snd.aemeasurable (by rw [hsnd]; exact hrec')
  have hsig : ∀ᵐ x ∂π, signal a e (F x.1) = signal a e (F x.2) := by
    filter_upwards [hcopy₁, hcopy₂, hwEq] with x h₁ h₂ h
    rw [h₁, h₂, h]
  have hrow (i : Fin (b + l)) : ∀ᵐ x ∂π, P₁ i x = P₂ i x := by
    have hempty : RadialSpec.radialLiveSet ∅ = Set.univ := by
      ext z
      simp [RadialSpec.radialLiveSet]
    have h := localComparison π (Prod.map R R) Z₁ Z₂ ∅ (a.χ i) (a.χ i) (a.w i) (a.w i)
      (degrees a i) (P₁ i) (P₂ i) hpres
      (hZ.comp measurable_fst).aemeasurable (hZ.comp measurable_snd).aemeasurable
      (Eventually.of_forall fun x => residueStep a e hei (F x.1))
      (Eventually.of_forall fun x => residueStep a e hei (F x.2))
      summable_empty (ha.1.1 i) (ha.1.1 i)
      (Eventually.of_forall fun x => ⟨polynomialDegree a i (F x.1), polynomialDegree a i (F x.2)⟩)
      (Eventually.of_forall fun x h => by simp [RadialSpec.radialMask, hempty])
      (hsig.mono fun x hx h _ => congrFun (congrFun hx h) i)
    exact h.mono fun x hx => (hx.2.2.2.2.2 rfl rfl rfl).2
  have ht : ∀ᵐ x ∂π, x.1.1 = x.2.1 := by
    filter_upwards [eventually_countable_forall.2 hrow] with x hx
    funext i
    exact (polynomialTop a i (F x.1)).symm.trans
      ((congrArg (leadingDifference (degrees a i)) (hx i)).trans (polynomialTop a i (F x.2)))
  exact StationaryCoupling.observableFactorization μ w Prod.fst κ hw.aemeasurable
    measurable_fst.aemeasurable hκd (hprodEq ▸ ht)

private theorem inputPairMeasurable
    (hei : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z) :
    Measurable (fun x : JointModelSample a => (inputTops a x, (jointProjectedSample a x).2.2)) := by
  have hphase : Measurable (fun x : JointModelSample a => inputTops a x) := by
    have heq (x : JointModelSample a) (i : Fin (b + l)) :
        inputTops a x i = ((row a i).coordinates x.2.1.1 (anglesOf a x.2.1.2 i)).1 :=
      congrFun (congrArg Prod.fst (frozenEmbedding a e hei x)) i
    apply Measurable.of_eval
    intro i
    simp_rw [heq]
    exact ((measurable_modelCoordinates (row a i)).comp
      (measurable_snd.fst.fst.prodMk
        ((measurable_pi_apply i).comp ((anglesOf_preserves a).measurable.comp
          measurable_snd.fst.snd)))).fst
  exact hphase.prodMk (measurableJointProjectedSample a).snd.snd

private theorem transferObservable
    (he : MeasurePreserving e (ResidueFourierSpec.haar FullDepth) ResidueSpec.residueHaar)
    (hei : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z)
    {g : Path (Torus (b + l)) → Torus (b + l)} (hg : Measurable g)
    (h : (Prod.fst : Frozen a → Torus (b + l)) =ᵐ[samplerLaw a] g ∘ word a e) :
    ∀ᵐ x ∂(jointModelInputLaw a : Measure (JointModelSample a)),
      g (jointProjectedSample a x).2.2 = inputTops a x := by
  let A := {y : Torus (b + l) × Path (Torus (b + l)) | g y.2 = y.1}
  have hA : MeasurableSet A := measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst
  have hh : ∀ᵐ y ∂(samplerLaw a).map (fun x => (x.1, word a e x)), y ∈ A :=
    (ae_map_iff (measurableFrozenFamily a he.measurable).aemeasurable hA).2 h.symm
  change ∀ᵐ y ∂((topLaw a).prod (rawLaw a)).map (fun x => (x.1, frozenWord a e x.1 x.2)), y ∈ A at hh
  rw [← JointErgodic.frozenWordLaw a e he hei] at hh
  exact ae_of_ae_map (inputPairMeasurable a e hei).aemeasurable hh

theorem observableTops : observableTopsStatement := by
  intro s b l a ha
  obtain ⟨e, _, _, he, hei⟩ := ResidueFourier.profiniteModel
  obtain ⟨g, hg, h⟩ := frozenObservable a e he hei ha
  exact ⟨g, hg, transferObservable a e he hei hg h⟩

private theorem mapFamily {T A B : Type*}
    [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace B]
    (ρ : Measure T) (μ : Measure A) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    {f : T × A → B} (hf : Measurable f) :
    ∃ (K : Kernel T B) (_ : IsMarkovKernel K),
      (∀ t, K t = μ.map (fun x => f (t, x))) ∧
      ρ ⊗ₘ K = (ρ.prod μ).map (fun x => (x.1, f x)) := by
  let K : Kernel T B :=
    ⟨fun t => μ.map (fun x => f (t, x)), by
      apply Measure.measurable_of_measurable_coe
      intro B hB
      change Measurable (fun t => (μ.map (fun x => f (t, x))) B)
      have hs (t : T) : (μ.map (fun x => f (t, x))) B =
          μ (Prod.mk t ⁻¹' (f ⁻¹' B)) := Measure.map_apply (hf.comp measurable_prodMk_left) hB
      simp_rw [hs]
      exact measurable_measure_prodMk_left (hf hB)⟩
  have hK : IsMarkovKernel K :=
    ⟨fun _ => (Measure.isProbabilityMeasure_map_iff
      (hf.comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩
  refine ⟨K, hK, fun _ => rfl, Measure.ext fun B hB => ?_⟩
  rw [Measure.compProd_apply hB, Measure.map_apply (measurable_fst.prodMk hf) hB,
    Measure.prod_apply ((measurable_fst.prodMk hf) hB)]
  congr 1
  funext t
  exact Measure.map_apply (hf.comp measurable_prodMk_left) (measurable_prodMk_left hB)

/-- A recoverable label with ergodic conditional laws generates the invariant field. -/
private theorem invariantMixture {T X : Type*}
    [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace X]
    (ρ : Measure T) [IsProbabilityMeasure ρ]
    (K : Kernel T X) [IsMarkovKernel K] (S : X → X) (hS : Measurable S)
    (hErg : ∀ᵐ t ∂ρ, Ergodic S (K t)) (g : X → T) (hg : Measurable g)
    (hlabel : ∀ᵐ y ∂ρ ⊗ₘ K, g y.2 = y.1) :
    let μ := (ρ ⊗ₘ K).map Prod.snd
    MeasurePreserving S μ μ ∧ GeneratesInvariant μ S g ∧
      μ.map g = ρ ∧ Disintegrates μ g id K := by
  let J := ρ ⊗ₘ K
  let μ := J.map Prod.snd
  have hρ : μ.map g = ρ := by
    rw [Measure.map_map hg measurable_snd]
    change J.map (fun x => g x.2) = ρ
    rw [Measure.map_congr (show (fun y : T × X => g y.2) =ᵐ[J] Prod.fst from hlabel)]
    exact Measure.fst_compProd ρ K
  have hd : Disintegrates μ g id K := by
    unfold Disintegrates
    rw [hρ, Measure.map_map (hg.prodMk measurable_id) measurable_snd]
    have he : ((fun x => (g x, id x)) ∘ Prod.snd : T × X → T × X) =ᵐ[J] id :=
      hlabel.mono fun y hy => Prod.ext hy rfl
    exact ((Measure.map_congr he).trans Measure.map_id).symm
  have hμ : MeasurePreserving S μ μ := by
    refine ⟨hS, Measure.ext fun B hB => ?_⟩
    rw [Measure.map_apply hS hB, Measure.map_apply measurable_snd (hS hB),
      Measure.map_apply measurable_snd hB, Measure.compProd_apply (measurable_snd (hS hB)),
      Measure.compProd_apply (measurable_snd hB)]
    apply lintegral_congr_ae
    filter_upwards [hErg] with t ht
    exact (Measure.map_apply hS hB).symm.trans (congrArg (fun m : Measure X => m B) ht.toMeasurePreserving.map_eq)
  have hglab := Measure.ae_ae_of_ae_compProd hlabel
  have hinv : g ∘ S =ᵐ[μ] g := by
    apply (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun (hg.comp hS) hg)).2
    apply Measure.ae_compProd_of_ae_ae
    · exact measurableSet_eq_fun ((hg.comp hS).comp measurable_snd) (hg.comp measurable_snd)
    filter_upwards [hErg, hglab] with t ht ht'
    filter_upwards [ht.toMeasurePreserving.quasiMeasurePreserving.ae ht', ht'] with x hs hx
    exact hs.trans hx.symm
  refine ⟨hμ, ⟨?_, ?_⟩, hρ, hd⟩
  · apply Measurable.eventuallyMeasurable
    intro B hB
    exact ⟨hg hB, hinv.preimage B⟩
  · intro A hA
    obtain ⟨hAm, hAi⟩ := hA
    let B := {t | K t A = 1}
    have hB : MeasurableSet B := K.measurable_coe hAm (measurableSet_singleton 1)
    have hAi' : ∀ᵐ t ∂ρ, ∀ᵐ x ∂K t, (S x ∈ A) = (x ∈ A) := by
      have hAij : ∀ᵐ y ∂J, (S y.2 ∈ A) = (y.2 ∈ A) :=
        ae_of_ae_map measurable_snd.aemeasurable hAi
      exact Measure.ae_ae_of_ae_compProd hAij
    refine ⟨B, hB, (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun hAm.mem (hg hB).mem)).2 ?_⟩
    apply Measure.ae_compProd_of_ae_ae
    · exact measurableSet_eq_fun (hAm.mem.comp measurable_snd) ((hg hB).mem.comp measurable_snd)
    filter_upwards [hErg, hAi', hglab] with t ht hi hl
    rcases ht.toPreErgodic.ae_mem_or_ae_notMem hAm.nullMeasurableSet hi with hfull | hempty
    · have hb : t ∈ B := (ae_iff_prob_eq_one hAm.mem).1 hfull
      filter_upwards [hl, hfull] with x he hx
      change (x ∈ A) = (g x ∈ B)
      rw [he]
      exact propext (iff_of_true hx hb)
    · have hb : t ∉ B := by
        change K t A ≠ 1
        rw [measure_eq_zero_iff_ae_notMem.2 hempty]
        exact zero_ne_one
      filter_upwards [hl, hempty] with x he hx
      change (x ∈ A) = (g x ∈ B)
      rw [he]
      exact propext (iff_of_false hx hb)

private theorem liftedMixture
    (he : MeasurePreserving e (ResidueFourierSpec.haar FullDepth) ResidueSpec.residueHaar)
    (hei : ∀ z, e (ResidueFourierSpec.project FullDepth z) = z)
    {g : Path (Torus (b + l)) → Torus (b + l)} (hg : Measurable g)
    (h : (Prod.fst : Frozen a → Torus (b + l)) =ᵐ[samplerLaw a] g ∘ word a e) :
    ∃ (K : Kernel (Torus (b + l)) (Path (Torus s))) (_ : IsMarkovKernel K),
      (∀ t, K t = (frozenLiftedLaw a e t : Measure (Path (Torus s)))) ∧
      ((topLaw a) ⊗ₘ K).map Prod.snd = (jointModelLaw a : Measure (Path (Torus s))) ∧
      ∀ᵐ y ∂(topLaw a) ⊗ₘ K, g (LatticeLiftSpec.projectWord a.basis y.2) = y.1 := by
  let ρ := topLaw a
  let lift := LatticeKernelSpec.torusLiftKernel a.basis
  let proj := LatticeLiftSpec.projectWord a.basis
  have hm := measurableFrozenFamily a he.measurable
  let := rawProbability a
  obtain ⟨K₀, hK₀, hK₀t, hJ₀⟩ := mapFamily ρ (rawLaw a) hm.snd
  let : IsMarkovKernel K₀ := hK₀
  let K := lift ∘ₖ K₀
  have hKt t : K t = (frozenLiftedLaw a e t : Measure (Path (Torus s))) := by
    change lift ∘ₘ K₀ t = lift ∘ₘ ((rawLaw a).map (frozenWord a e t))
    rw [hK₀t]
  refine ⟨K, inferInstance, hKt, ?_, ?_⟩
  · have hObs : (K₀ ∘ₘ ρ) =
        (jointProjectedMarkedLaw a : Measure (ResidueSpec.ProfiniteInt × ℝ × Path (Torus (b + l)))).map
          (fun x => x.2.2) := by
      rw [← Measure.snd_compProd, Measure.snd, hJ₀, Measure.map_map measurable_snd hm]
      have hl := congrArg (fun m : Measure (Torus (b + l) × Path (Torus (b + l))) =>
          m.map Prod.snd) (JointErgodic.frozenWordLaw a e he hei)
      rw [Measure.map_map measurable_snd hm] at hl
      rw [← hl]
      have hAm : AEMeasurable (fun x : JointModelSample a =>
          (inputTops a x, (jointProjectedSample a x).2.2))
          (jointModelInputLaw a : Measure (JointModelSample a)) := inputPairMeasurable a e hei |>.aemeasurable
      rw [measurable_snd.aemeasurable.map_map_of_aemeasurable hAm]
      change _ = (((jointModelInputLaw a : Measure (JointModelSample a)).map
        (jointProjectedSample a))).map (fun x => x.2.2)
      exact (Measure.map_map (measurable_snd.comp measurable_snd)
        (measurableJointProjectedSample a)).symm
    change ((ρ ⊗ₘ K).map Prod.snd) = _
    rw [← Measure.snd, Measure.snd_compProd, show K ∘ₘ ρ = lift ∘ₘ K₀ ∘ₘ ρ from
      Measure.comp_assoc.symm, hObs]
    exact congrArg ProbabilityMeasure.toMeasure
      (liftJointMarkedObserved a.basis (jointProjectedMarkedLaw a)).symm
  · have hbase : ∀ᵐ x ∂ρ ⊗ₘ K₀, g x.2 = x.1 := by
      rw [hJ₀]
      exact (ae_map_iff hm.aemeasurable
        (measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst)).2 h.symm
    have hbase' := Measure.ae_ae_of_ae_compProd hbase
    apply Measure.ae_compProd_of_ae_ae
    · exact measurableSet_eq_fun ((hg.comp (LatticeLiftSpec.measurable_projectWord _)).comp
        measurable_snd) measurable_fst
    filter_upwards [hbase'] with t ht
    rw [show K t = lift ∘ₘ K₀ t from rfl]
    apply Measure.ae_comp_of_ae_ae
      (measurableSet_eq_fun (hg.comp (LatticeLiftSpec.measurable_projectWord _)) measurable_const)
    filter_upwards [ht] with w hw
    have hp := (torusLiftConditionalProduct a.basis w).2
    have hf : ∀ᵐ y ∂(lift w).map proj, y = w := by
      rw [hp]
      simp [ae_dirac_eq]
    filter_upwards [ae_of_ae_map (LatticeLiftSpec.measurable_projectWord _).aemeasurable hf]
      with y hy
    exact (congrArg g hy).trans hw

/-- A probability measure is singled out by its values on a countable generating
π-system and by its total mass. -/
private theorem measurableMeasureSingleton {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (ν : Measure X) [IsProbabilityMeasure ν] :
    MeasurableSet ({ν} : Set (Measure X)) := by
  obtain ⟨U, hU, hgen⟩ := (inferInstance : MeasurableSpace.CountablyGenerated X).1
  let : Countable U := hU.to_subtype
  let sets (i : U) : Set X := i
  let C := piiUnionInter (fun i => ({sets i} : Set (Set X))) Set.univ
  have hC : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C := by
    rw [generateFrom_piiUnionInter_singleton_left]
    exact hgen.trans (congrArg MeasurableSpace.generateFrom (by
      ext A
      simp [sets])).symm
  have hpi : IsPiSystem C := by
    apply isPiSystem_piiUnionInter
    intro i
    rintro _ rfl _ rfl _
    simp
  have hcount : C.Countable := by
    apply (Set.countable_range (fun t : Finset U => ⋂ i ∈ t, sets i)).mono
    intro S hS
    change S ∈ piiUnionInter (fun i => ({sets i} : Set (Set X))) Set.univ at hS
    rw [piiUnionInter_singleton_left] at hS
    obtain ⟨t, _, rfl⟩ := hS
    exact ⟨t, rfl⟩
  let : Countable C := hcount.to_subtype
  have hCmeas (A : C) : MeasurableSet (A : Set X) :=
    hC.symm ▸ MeasurableSpace.measurableSet_generateFrom A.property
  have heq : ({ν} : Set (Measure X)) =
      {μ | IsProbabilityMeasure μ} ∩ ⋂ A : C, {μ : Measure X | μ A = ν A} := by
    ext μ
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h => h.symm ▸ ⟨inferInstance, fun _ => rfl⟩, ?_⟩
    rintro ⟨hμ, h⟩
    exact ext_of_generate_finite C hC hpi (fun A hA => h ⟨A, hA⟩) (by simp)
  rw [heq]
  exact ProbabilityMeasure.measurableSet_isProbabilityMeasure.inter
    (MeasurableSet.iInter fun A => measurableSet_eq_fun (Measure.measurable_coe (hCmeas A)) measurable_const)

private theorem componentLawDirac {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSingletonClass T] (μ : Measure X) [IsProbabilityMeasure μ]
    {g : X → T} (hg : Measurable g) (K : Kernel T X) [IsMarkovKernel K]
    (hd : Disintegrates μ g id K) (t : T) (ht : μ.map g = Measure.dirac t) :
    componentDistributionValue μ g K = Measure.dirac μ := by
  have hmarg := congrArg Measure.snd hd
  rw [Measure.snd_compProd, ht, Measure.dirac_bind (Kernel.measurable K), Measure.snd,
    Measure.map_map measurable_snd (hg.prodMk measurable_id)] at hmarg
  change K t = μ.map id at hmarg
  rw [Measure.map_id] at hmarg
  change μ.map (K ∘ g) = Measure.dirac μ
  rw [← Measure.map_map (Kernel.measurable K) hg, ht, Measure.map_dirac' (Kernel.measurable K), hmarg]

private theorem componentLawDiffuse {X T : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace T] [StandardBorelSpace T] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X → X) {g : X → T} (hg : Measurable g) (hgS : g ∘ S =ᵐ[μ] g)
    (K : Kernel T X) [IsMarkovKernel K] (hd : Disintegrates μ g id K)
    (hErg : ∀ᵐ t ∂μ.map g, Ergodic S (K t)) (hnull : NullSingletonClass (μ.map g)) :
    NullSingletonClass (componentDistributionValue μ g K) := by
  let := hnull
  have he : componentDistributionValue μ g K = (μ.map g).map K := by
    unfold componentDistributionValue ErgodicComponents.Specs.componentLawValue
    exact (Measure.map_map (Kernel.measurable K) hg).symm
  constructor
  intro ν
  by_cases hν : IsProbabilityMeasure ν
  · by_cases hE : Ergodic S ν
    · by_contra hn
      exact FiniteInvariant.noErgodicAtom μ S g hg hgS (fun t => measure_singleton t)
        g K hg.aemeasurable hd ⟨ν, hν, hE, pos_iff_ne_zero.mpr hn⟩
    · rw [he, Measure.map_apply (Kernel.measurable K) (measurableMeasureSingleton ν)]
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hErg] with t ht
      exact fun heq => hE (Set.mem_singleton_iff.1 heq ▸ ht)
  · let A : Set (Measure X) := {ν' | ¬IsProbabilityMeasure ν'}
    have hA : MeasurableSet A := ProbabilityMeasure.measurableSet_isProbabilityMeasure.compl
    rw [he]
    have hsub : {ν} ⊆ A := Set.singleton_subset_iff.2 hν
    apply measure_mono_null hsub
    rw [Measure.map_apply (Kernel.measurable K) hA]
    apply measure_eq_zero_iff_ae_notMem.2
    exact Eventually.of_forall fun t h => h inferInstance

theorem invariantDescription : invariantDescriptionStatement := by
  intro s b l a ha
  obtain ⟨e, _, _, he, hei⟩ := ResidueFourier.profiniteModel
  obtain ⟨g, hg, h⟩ := frozenObservable a e he hei ha
  obtain ⟨K, hK, hKt, hμ, hlabel⟩ := liftedMixture a e he hei hg h
  let : IsMarkovKernel K := hK
  let top := g ∘ LatticeLiftSpec.projectWord a.basis
  have htop : Measurable top := hg.comp (LatticeLiftSpec.measurable_projectWord _)
  have hErg : ∀ᵐ t ∂topLaw a, Ergodic ShiftSpec.shift (K t) := by
    filter_upwards [JointErgodic.frozenErgodicity a ha.1 e he hei] with t ht
    exact hKt t ▸ ht.2.2.2.2
  obtain ⟨hS, hgen, hLaw, hd⟩ := invariantMixture (topLaw a) K ShiftSpec.shift
    measurableShift hErg top htop hlabel
  rw [hμ] at hS hgen hLaw hd
  let μ : Measure (Path (Torus s)) := jointModelLaw a
  have heq := FiniteInvariant.ergodicIffConstant μ ShiftSpec.shift hS top htop hgen
  obtain ⟨hconst, hdiff⟩ := JointErgodic.topDichotomy a
  have hdich : Ergodic ShiftSpec.shift μ ↔ l = 0 ∧ ∀ i, a.t i = 0 := by
    constructor
    · intro hE
      by_contra hn
      let := hdiff hn
      obtain ⟨t, ht⟩ := heq.1 hE
      have hnull : μ (top ⁻¹' {t}) = 0 := by
        rw [← Measure.map_apply htop (measurableSet_singleton t), hLaw]
        exact measure_singleton t
      have hfull := (ae_iff_prob_eq_one (htop (measurableSet_singleton t)).mem).1 ht
      exact zero_ne_one (hnull.symm.trans hfull)
    · intro hc
      obtain ⟨t, ht⟩ := hconst hc
      apply heq.2
      refine ⟨t, (ae_map_iff htop.aemeasurable (measurableSet_singleton t)).1 ?_⟩
      rw [hLaw, ht]
      rw [ae_dirac_eq]
      exact Filter.mem_pure.2 (Set.mem_singleton t)
  refine ⟨hS, g, hg, transferObservable a e he hei hg h, hgen, hLaw, heq, hdich,
    K, hK, hd, hErg, ?_, ?_⟩
  · intro hc
    obtain ⟨t, ht⟩ := hconst hc
    exact componentLawDirac μ htop K hd t (hLaw.trans ht)
  · intro hn
    exact componentLawDiffuse μ ShiftSpec.shift htop
      (FiniteInvariant.generatorInvariant hS hgen) K hd (hLaw.symm ▸ hErg)
      (hLaw.symm ▸ hdiff hn)

end
end ComplexShiftLimits.JointInvariants
