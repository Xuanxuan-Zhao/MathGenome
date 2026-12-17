import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.VaryingPhases
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FixedProblem
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseCorrections
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TwistGlue
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.JoinPersistence
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace ArithmeticShiftLaws

open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec (symbolCoding)
open ComplexShiftLimits.EntropySpec
open VaryingPhasesSpec ResidueSpecs

noncomputable section
open Classical

set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

local instance (k : ℕ) : BorelSpace (LiftedPhaseLetter k) :=
  inferInstanceAs (BorelSpace ((Fin k → Circle) × (Fin k → ℕ+ → ℂ)))

open private compact_extension from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseCorrections
open private stationary_map probMap_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
open private translate measurePreserving_translate from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

private theorem measurableCode {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} (hf : Measurable f) : Measurable (symbolCoding f) :=
  measurable_pi_iff.mpr fun h => hf.comp (measurable_pi_apply h)

private theorem continuousCode {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) : Continuous (symbolCoding f) :=
  continuous_pi fun h => hf.comp (continuous_apply h)

private theorem empiricalMap {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (f : A → B) (hf : Measurable f) (row : Path A) (N : ℕ+) :
    (empiricalLaw row N).map (symbolCoding f) = empiricalLaw (f ∘ row) N :=
  probMap_comp _ (measurable_of_countable _) (measurableCode hf)

private theorem mapEmpiricalLimit {A B : Type}
    [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]
    (f : A → B) (hf : Continuous f) (rows : ℕ → Path A) (N : ℕ → ℕ+)
    (μ : ProcessLaw A) (hμ : Tendsto (fun j => empiricalLaw (rows j) (N j)) atTop (𝓝 μ)) :
    Tendsto (fun j => empiricalLaw (f ∘ rows j) (N j)) atTop
      (𝓝 (μ.map (symbolCoding f))) := by
  simpa only [empiricalMap f hf.measurable] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ (continuousCode hf)

private theorem probMapCongr {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProbabilityMeasure A) {f g : A → B} (h : f =ᵐ[(μ : Measure A)] g) :
    μ.map f = μ.map g := by
  apply Subtype.ext
  exact Measure.map_congr h

private abbrev PhaseVector (k : ℕ) := Fin k → Circle
private abbrev Triple (k : ℕ) := PhaseVector k × (PhaseVector k × PhaseVector k)
private abbrev MarkedLetter (k : ℕ) := profiniteIntValue × ℝ × LiftedPhaseLetter k
private abbrev GlueLetter (k : ℕ) := MarkedLetter k × Triple k

local instance (k : ℕ) : BorelSpace (GlueLetter k) :=
  inferInstanceAs (BorelSpace (MarkedLetter k × Triple k))

local instance (k : ℕ) : OpensMeasurableSpace (Path (GlueLetter k)) :=
  inferInstanceAs (OpensMeasurableSpace (ℤ → GlueLetter k))

private def glueRow {k : ℕ} (v : Fin k → CoreSpec.Phase) (g : Fin k → CoreSpec.Phase)
    (t : Fin k → ℝ) (N : ℕ+) (z : ℤ) : GlueLetter k :=
  ((diagonalValue z, (z : ℝ) / (N : ℕ),
    CoreSpec.signedExtension (1, 0) (liftedPhaseRow v) z),
    CoreSpec.signedExtension 1 (fun n i => g i n) z,
    CoreSpec.signedExtension 1 (fun n i => archimedeanTwist (t i) n) z,
    CoreSpec.signedExtension 1 (fun n i => PhaseCorrectionsSpec.completePart (v i) n) z)

private theorem glueRelation {k : ℕ} (v : ℕ → Fin k → CoreSpec.Phase)
    (g : Fin k → CoreSpec.Phase) (t : ℕ → Fin k → ℝ) (N : ℕ → ℕ+)
    (μ : ProcessLaw (Triple k)) (hs : Stationary μ)
    (hμ : Tendsto (fun j => empiricalLaw
      (Prod.snd ∘ glueRow (v j) g (t j) (N j)) (N j)) atTop (𝓝 μ))
    (havg : ∀ i, Tendsto (fun j => CoreSpec.prefixAverage (N j) fun n =>
      dist (g i n) (PhaseCorrectionsSpec.completePart (v j i) n *
        archimedeanTwist (t j i) n)) atTop (𝓝 0)) :
    ∀ᵐ x ∂(μ : Measure (Path (Triple k))), ∀ h : ℤ, ∀ i : Fin k,
      (x h).1 i = (x h).2.2 i * (x h).2.1 i := by
  have hcenter (i : Fin k) :
      ∀ᵐ x ∂(μ : Measure (Path (Triple k))), (x 0).1 i = (x 0).2.2 i * (x 0).2.1 i := by
    let F : C(Path (Triple k), ℝ) :=
      ⟨fun x => dist ((x 0).1 i) ((x 0).2.2 i * (x 0).2.1 i), by fun_prop⟩
    have hf : ∀ x, 0 ≤ F x := fun x => by
      exact @dist_nonneg Circle _ ((x 0).1 i) ((x 0).2.2 i * (x 0).2.1 i)
    have hi : Integrable F (μ : Measure (Path (Triple k))) :=
      F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he (j : ℕ) :
        (∫ x, F x ∂(empiricalLaw (Prod.snd ∘ glueRow (v j) g (t j) (N j))
          (N j) : Measure _)) =
          CoreSpec.prefixAverage (N j) (fun n => dist (g i n)
            (PhaseCorrectionsSpec.completePart (v j i) n * archimedeanTwist (t j i) n)) := by
      rw [empiricalLaw, ProbabilityMeasure.toMeasure_map,
        integral_map (measurable_of_countable _).aemeasurable
          F.continuous.aestronglyMeasurable]
      have heq : CoreSpec.prefixAverage (N j) (fun n => dist (g i n)
          (PhaseCorrectionsSpec.completePart (v j i) n * archimedeanTwist (t j i) n)) =
          ∫ n, dist (g i n) (PhaseCorrectionsSpec.completePart (v j i) n *
            archimedeanTwist (t j i) n) ∂(CoreSpec.uniformPrefix (N j) (N j).pos : Measure ℕ) :=
        prefixAverage_eq_integral _ (N j).pos _
      rw [heq]
      apply integral_congr_ae
      apply ae_cond_of_forall_mem (measurableSet_Icc (α := ℕ))
      intro n hn
      have hp : 0 < n := hn.1
      simp [F, shiftedRow, glueRow, CoreSpec.signedExtension, hp]
    have hzero : (∫ x, F x ∂(μ : Measure (Path (Triple k)))) = 0 :=
      tendsto_nhds_unique
        (((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto μ).comp hμ)
        ((havg i).congr fun j => (he j).symm)
    have ha := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf) hi).mp hzero
    filter_upwards [ha] with x hx
    exact dist_eq_zero.mp hx
  have hp (h : ℤ) : MeasurePreserving (translate h : Path (Triple k) → Path (Triple k))
      (μ : Measure (Path (Triple k))) (μ : Measure (Path (Triple k))) := measurePreserving_translate μ hs h
  exact ae_all_iff.mpr fun h => ae_all_iff.mpr fun i =>
    (hp h).quasiMeasurePreserving.ae (hcenter i) |>.mono (fun x hx => by
      simpa [translate] using hx)

private def asCircle (z : ℂ) : Circle :=
  if h : z ∈ Submonoid.unitSphere ℂ then ⟨z, h⟩ else 1

set_option backward.isDefEq.respectTransparency false in
private theorem measurableAsCircle : Measurable asCircle := by
  have hs : MeasurableSet (Submonoid.unitSphere ℂ : Set ℂ) :=
    Metric.isClosed_sphere.measurableSet
  apply (MeasurableEmbedding.subtype_coe hs).measurable_comp_iff.mp
  change Measurable (fun z => (asCircle z : ℂ))
  have he : (fun z => (asCircle z : ℂ)) =
      fun z => if z ∈ Submonoid.unitSphere ℂ then z else 1 := by
    funext z
    by_cases h : z ∈ Submonoid.unitSphere ℂ
    · rw [asCircle, dite_eq_left h, ite_eq_left h]
    · rw [asCircle, dite_eq_right h, ite_eq_right h]
      exact Circle.coe_one
  rw [he]
  exact measurable_id.ite hs measurable_const

set_option backward.isDefEq.respectTransparency false in
private theorem asCircle_coe (z : Circle) : asCircle (z : ℂ) = z := by
  rw [asCircle, dite_eq_left z.property]
  exact Subtype.ext rfl

private abbrev Marks (k : ℕ) := profiniteIntValue × (ℝ × PhaseVector k)

private def marksOf {k : ℕ} (x : GlueLetter k) : Marks k :=
  (x.1.1, x.1.2.1, x.2.2.1)

private theorem marksZero {k : ℕ} (μ : ProcessLaw (GlueLetter k))
    (hs : Stationary μ)
    (hbase : μ.map (fun x => (x 0).1.1) =
      (⟨haarValue, inferInstance⟩ : ProbabilityMeasure profiniteIntValue))
    (hm : ∀ᵐ x ∂(μ : Measure (Path (GlueLetter k))), ∀ h : ℤ,
      (x h).1.1 = translateValue h (x 0).1.1 ∧ (x h).1.2.1 = (x 0).1.2.1)
    (ht : ∀ᵐ x ∂(μ : Measure (Path (GlueLetter k))), ∀ h : ℤ, (x h).2.2.1 = (x 0).2.2.1) :
    processEntropy (μ.map (symbolCoding marksOf)) = 0 := by
  have hmarks : Measurable (marksOf (k := k)) := by unfold marksOf; fun_prop
  apply ComplexShiftLimits.processEntropyPairZero _
    (stationary_map hs (measurableCode hmarks) (Eventually.of_forall fun _ => rfl))
  · change processEntropy ((μ.map (symbolCoding marksOf)).map
      (symbolCoding Prod.fst)) = 0
    rw [probMap_comp μ (measurableCode hmarks) (measurableCode measurable_fst)]
    let r (z : profiniteIntValue) : Path profiniteIntValue := fun h => translateValue h z
    have hr : Measurable r := measurable_pi_iff.mpr fun h =>
      ((continuous_id.add continuous_const : Continuous (translateValue h))).measurable
    have hz : Measurable (fun x : Path (GlueLetter k) => (x 0).1.1) := by fun_prop
    rw [probMapCongr μ (f := symbolCoding Prod.fst ∘ symbolCoding marksOf)
      (g := r ∘ fun x => (x 0).1.1) (by
        filter_upwards [hm] with x hx
        funext h
        exact (hx h).1), ← probMap_comp μ hz hr, hbase]
    exact EntropyRates.residueRateZero.2
  · change processEntropy ((μ.map (symbolCoding marksOf)).map
      (symbolCoding Prod.snd)) = 0
    rw [probMap_comp μ (measurableCode hmarks) (measurableCode measurable_snd)]
    let t (x : Path (GlueLetter k)) : ℝ × PhaseVector k := ((x 0).1.2.1, (x 0).2.2.1)
    have ht₀ : Measurable t := by unfold t; fun_prop
    let constant (z : ℝ × PhaseVector k) : Path (ℝ × PhaseVector k) := fun _ => z
    have hconstant : Measurable constant := measurable_pi_iff.mpr fun _ => measurable_id
    rw [probMapCongr μ (f := symbolCoding Prod.snd ∘ symbolCoding marksOf)
      (g := constant ∘ t) (by
        filter_upwards [hm, ht] with x hx hy
        funext h
        exact Prod.ext (hx h).2 (hy h)), ← probMap_comp μ ht₀ hconstant]
    exact EntropyRates.constantRateZero _

private def reconstructionProjection {k : ℕ} (x : Path (GlueLetter k)) :
    (PUnit.{1} × profiniteIntValue) × PhaseCorrectionsSpec.PhaseReadings (Fin k) :=
  ((PUnit.unit, (x 0).1.1), (fun i h => (x h).2.2.2 i),
    (fun i h => (x h).1.2.2.1 i), fun i d h => (x h).1.2.2.2 i d)

private theorem reconstructionProjection_continuous {k : ℕ} :
    Continuous (reconstructionProjection (k := k)) := by
  unfold reconstructionProjection PhaseCorrectionsSpec.PhaseReadings
  fun_prop

private theorem reconstructionProjection_empirical {k : ℕ} (v : Fin k → CoreSpec.Phase)
    (g : Fin k → CoreSpec.Phase) (t : Fin k → ℝ) (N : ℕ+) :
    (empiricalLaw (glueRow v g t N) N).map reconstructionProjection =
      (CoreSpec.uniformPrefix N N.pos).map
        (fun n => ((PUnit.unit.{1}, (n : profiniteIntValue)), PhaseCorrectionsSpec.phaseReadings v n)) := by
  rw [empiricalLaw, probMap_comp _ (measurable_of_countable _)
    reconstructionProjection_continuous.measurable]
  congr 1
  funext n
  simp only [Function.comp_apply, reconstructionProjection, shiftedRow, glueRow, add_zero,
    PhaseCorrectionsSpec.phaseReadings]
  refine Prod.ext ?_ ?_
  · simp [diagonalValue]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i h
    by_cases hh : 0 < (n : ℤ) + h <;> simp [CoreSpec.signedExtension, hh]
  · funext i h
    by_cases hh : 0 < (n : ℤ) + h <;> simp [CoreSpec.signedExtension, liftedPhaseRow, hh]
  · funext i d h
    by_cases hh : 0 < (n : ℤ) + h <;> simp [CoreSpec.signedExtension, liftedPhaseRow, hh]


private def decodePhase {k : ℕ} (V : Fin k → Nat.Primes → ℕ → Circle)
    (x : PhaseVector k × Marks k) (i : Fin k) : ℂ :=
  (((x.1 i / x.2.2.2 i : Circle) : ℂ)) *
    ComplexShiftLimits.PowerCorrectionSpec.residueCorrection
      (PhaseCorrectionsSpec.limitingCorrection (V i)) x.2.1

private def decodeLetter {k : ℕ} (V : Fin k → Nat.Primes → ℕ → Circle)
    (x : PhaseVector k × Marks k) : MarkedLetter k :=
  (x.2.1, x.2.2.1, (fun i => asCircle (decodePhase V x i)), fun i d =>
    decodePhase V x i * PhaseCorrectionsSpec.residueDivisorRatio (V i) d x.2.1)

private theorem measurableDecode {k : ℕ} (V : Fin k → Nat.Primes → ℕ → Circle)
    (hc : ∀ i, Measurable (ComplexShiftLimits.PowerCorrectionSpec.residueCorrection
      (PhaseCorrectionsSpec.limitingCorrection (V i))))
    (hd : ∀ i d, Measurable (PhaseCorrectionsSpec.residueDivisorRatio (V i) d)) :
    Measurable (decodeLetter V) := by
  have hp (i : Fin k) : Measurable (fun x => decodePhase V x i) := by
    unfold decodePhase
    refine Measurable.mul ?_ ((hc i).comp measurable_snd.fst)
    fun_prop
  exact measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
    ((measurable_pi_iff.mpr fun i => measurableAsCircle.comp (hp i)).prodMk
      (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun d =>
        (hp i).mul ((hd i d).comp measurable_snd.fst))))

private def joiningLetter {k : ℕ} (x : GlueLetter k) : PhaseVector k × Marks k :=
  (x.2.1, marksOf x)

private theorem decode_glue {k : ℕ} (V : Fin k → Nat.Primes → ℕ → Circle)
    (x : GlueLetter k)
    (hg : ∀ i, x.2.1 i = x.2.2.2 i * x.2.2.1 i)
    (hc : ∀ i, (x.1.2.2.1 i : ℂ) = (x.2.2.2 i : ℂ) *
      ComplexShiftLimits.PowerCorrectionSpec.residueCorrection
        (PhaseCorrectionsSpec.limitingCorrection (V i)) x.1.1)
    (hd : ∀ i d, x.1.2.2.2 i d = (x.1.2.2.1 i : ℂ) *
      PhaseCorrectionsSpec.residueDivisorRatio (V i) d x.1.1) :
    decodeLetter V (joiningLetter x) = x.1 := by
  have hp (i : Fin k) : decodePhase V (joiningLetter x) i = (x.1.2.2.1 i : ℂ) := by
    unfold decodePhase joiningLetter marksOf
    dsimp only
    rw [hg i, mul_div_cancel_right, hc i]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext i
    change asCircle (decodePhase V (joiningLetter x) i) = _
    rw [hp i, asCircle_coe]
  · funext i d
    change decodePhase V (joiningLetter x) i * _ = _
    rw [hp i, hd i d]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem varyingPhaseProduct : varyingPhaseProductStatement := by
  intro hP k v hv default N μ hlim
  have hlim' := (Extract.expandedDefaultIndependent default (1, 0)
    (fun j => liftedPhaseRow (v j)) N μ).mp hlim
  obtain ⟨hmarked, _, _, hmarks⟩ :=
    Extract.expandedCollapse (1, 0) (fun j => liftedPhaseRow (v j)) N μ hlim'
  have hbase : μ.map (fun x => (x 0).1) =
      (⟨haarValue, inferInstance⟩ : ProbabilityMeasure profiniteIntValue) := by
    have hb := Extract.markedBaseLaw (1, 0) (fun j => liftedPhaseRow (v j))
      N (μ.map ExtractSpec.collapseMarks) hmarked
    have h₁ := congrArg (fun (p : ProbabilityMeasure (profiniteIntValue × ℝ)) => p.map Prod.fst) hb
    have hf : Measurable (ExtractSpec.collapseMarks (E := LiftedPhaseLetter k)) := by
      unfold ExtractSpec.collapseMarks
      fun_prop
    have h₂ := probMap_comp μ hf
      (measurable_fst : Measurable (Prod.fst : ExtractSpec.Marked (LiftedPhaseLetter k) → _))
    change _ = μ.map (fun x => (x 0).1) at h₂
    rw [← h₂]
    have h₃ := probMap_comp (μ.map ExtractSpec.collapseMarks)
      (measurable_fst.prodMk measurable_snd.fst) (measurable_fst :
        Measurable (Prod.fst : profiniteIntValue × ℝ → profiniteIntValue))
    change _ = (μ.map ExtractSpec.collapseMarks).map Prod.fst at h₃
    rw [← h₃, h₁]
    apply Subtype.ext
    refine (ProbabilityMeasure.toMeasure_map _).trans ?_
    change Measure.map Prod.fst (haarValue.prod positionMeasureValue) = haarValue
    let : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  obtain ⟨φ, hφ, hN, hμ⟩ := hlim'
  let c (j : ℕ) (i : Fin k) := PhaseCorrectionsSpec.completePart (v (φ j) i)
  obtain ⟨ψ, g, t, hψ, hg, ht, herr⟩ := glueTwists k (fun j => (N (φ j) : ℕ)) c
    ⟨fun j => (N (φ j)).pos, hN⟩
    (fun j i => (PhaseCorrections.completePart_spec _ (hv (φ j) i)).1)
  obtain ⟨χ, V, _, hχ, hV, _⟩ :=
    PhaseCorrections.extractTables (fun j => v (φ (ψ j))) (fun (_ : ℕ) (_ : PUnit) => (0 : ℂ))
      (fun _ => ⟨0, by simp⟩)
  let θ := φ ∘ ψ ∘ χ
  let row (j : ℕ) := glueRow (v (θ j)) g (t (χ j)) (N (θ j))
  have hweak : Tendsto (fun j => empiricalLaw (Prod.fst ∘ row j) (N (θ j)))
      atTop (𝓝 μ) := hμ.comp (hψ.comp hχ).tendsto_atTop
  obtain ⟨η, jointPaths, hη, hjoint, hproj⟩ := compact_extension (fun j => ShiftLimits.ProcessSpec.uniformPrefix (N (θ j)))
    (fun j => shiftedRow (Prod.fst ∘ row j)) (fun j => shiftedRow (Prod.snd ∘ row j))
    μ hweak isCompact_univ (fun _ _ => mem_univ _)
  let r (j : ℕ) := row (η j)
  let M (j : ℕ) := N (θ (η j))
  let combine (x : Path (MarkedLetter k) × Path (Triple k)) : Path (GlueLetter k) :=
    fun h => (x.1 h, x.2 h)
  have hcombine : Continuous combine := by unfold combine; fun_prop
  let ρ := jointPaths.map combine
  have hρ : Tendsto (fun j => empiricalLaw (r j) (M j)) atTop (𝓝 ρ) := by
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint hcombine
    refine hm.congr (fun j => ?_)
    exact probMap_comp _ (measurable_of_countable _) hcombine.measurable
  have hπ : ρ.map (symbolCoding Prod.fst) = μ := by
    rw [probMap_comp jointPaths hcombine.measurable (measurableCode measurable_fst)]
    exact hproj
  have hM : Tendsto (fun j => (M j : ℕ)) atTop atTop :=
    hN.comp (hψ.comp (hχ.comp hη)).tendsto_atTop
  have hs : Stationary ρ := ComplexShiftLimits.ShiftLaws.stationary r M ρ ⟨hM, hρ⟩
  have hmarkedAE : ∀ᵐ x ∂(ρ : Measure (Path (GlueLetter k))), ∀ h : ℤ,
      (x h).1.1 = translateValue h (x 0).1.1 ∧ (x h).1.2.1 = (x 0).1.2.1 := by
    rw [← hπ, ProbabilityMeasure.toMeasure_map] at hmarks
    exact ae_of_ae_map (measurableCode measurable_fst).aemeasurable hmarks
  have hb : ρ.map (fun x => (x 0).1.1) =
      (⟨haarValue, inferInstance⟩ : ProbabilityMeasure profiniteIntValue) := by
    rw [← hπ, probMap_comp _ (measurableCode measurable_fst) (by fun_prop)] at hbase
    exact hbase
  let tw : GlueLetter k → PhaseVector k := fun x => x.2.2.1
  have htw : Continuous tw := continuous_snd.snd.fst
  have htwlim : ShiftLawSpec.IsJointShiftLimit 1
      (fun j i => archimedeanTwist (t (χ (η j)) i)) M (ρ.map (symbolCoding tw)) :=
    ⟨id, strictMono_id, hM, mapEmpiricalLimit tw htw r M ρ hρ⟩
  have htRatio (i : Fin k) : Tendsto (fun j => |t (χ (η j)) i| / (M j : ℕ))
      atTop (𝓝 0) := by
    have hsmall : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hsmall.comp (hχ.comp hη).tendsto_atTop)
    · exact fun j => div_nonneg (abs_nonneg _) (by positivity)
    · intro j
      have hpos : 0 < (((M j : ℕ) : ℝ)) := by positivity
      change |t (χ (η j)) i| / (M j : ℕ) ≤ 1 / ((χ (η j) : ℝ) + 1)
      rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div]
      exact ht (χ (η j)) i
  have htAE : ∀ᵐ x ∂(ρ : Measure (Path (GlueLetter k))), ∀ h : ℤ,
      (x h).2.2.1 = (x 0).2.2.1 := by
    have he := constantTwistLimits k M (fun j => t (χ (η j))) 1 _ htRatio htwlim
    rw [ProbabilityMeasure.toMeasure_map] at he
    exact ae_of_ae_map (measurableCode htw.measurable).aemeasurable he
  have hglueAE : ∀ᵐ x ∂(ρ : Measure (Path (GlueLetter k))), ∀ h : ℤ, ∀ i : Fin k,
      (x h).2.1 i = (x h).2.2.2 i * (x h).2.2.1 i := by
    have hf : Continuous (Prod.snd : GlueLetter k → Triple k) := continuous_snd
    have he := glueRelation (fun j => v (θ (η j))) g (fun j => t (χ (η j))) M
      (ρ.map (symbolCoding Prod.snd))
      (stationary_map hs (measurableCode measurable_snd) (Eventually.of_forall fun _ => rfl))
      (mapEmpiricalLimit Prod.snd hf r M ρ hρ)
      (fun i => (herr i).comp (hχ.comp hη).tendsto_atTop)
    rw [ProbabilityMeasure.toMeasure_map] at he
    exact ae_of_ae_map (measurableCode measurable_snd).aemeasurable he
  have hrec := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hρ
    (reconstructionProjection_continuous (k := k))
  have hrec' := hrec.congr (fun j => reconstructionProjection_empirical
    (v (θ (η j))) g (t (χ (η j))) (M j))
  obtain ⟨hc, hd, hrecAE⟩ := PhaseCorrections.jointReconstruction M (fun _ _ => PUnit.unit)
    (fun j => v (θ (η j))) V (ρ.map reconstructionProjection) hM
    (fun j => hv (θ (η j))) (fun i p e => (hV i p e).comp hη.tendsto_atTop) hrec'
  rw [ProbabilityMeasure.toMeasure_map] at hrecAE
  have hrecAE' := ae_of_ae_map reconstructionProjection_continuous.measurable.aemeasurable hrecAE
  have hjoin : Continuous (joiningLetter (k := k)) := by unfold joiningLetter marksOf; fun_prop
  let ν := ρ.map (symbolCoding joiningLetter)
  have hν : Stationary ν :=
    stationary_map hs (measurableCode hjoin.measurable) (Eventually.of_forall fun _ => rfl)
  have hzero : processEntropy (secondProcessMarginal ν) = 0 := by
    change processEntropy ((ρ.map (symbolCoding joiningLetter)).map (symbolCoding Prod.snd)) = 0
    rw [probMap_comp ρ (measurableCode hjoin.measurable) (measurableCode measurable_snd)]
    exact marksZero ρ hs hb hmarkedAE htAE
  let π := ρ.map (symbolCoding (fun x : GlueLetter k => x.2.1))
  have hπν : firstProcessMarginal ν = π :=
    probMap_comp ρ (measurableCode hjoin.measurable) (measurableCode measurable_fst)
  have hgweak : Tendsto (fun j => jointEmpiricalLaw 1 (fun i n => g i n) (M j))
      atTop (𝓝 π) :=
    mapEmpiricalLimit _ (continuous_snd.fst : Continuous (fun x : GlueLetter k => x.2.1))
      r M ρ hρ
  choose G hG using fun i => (completePhase_iff (g i)).mp (hg i)
  have hGweak : ShiftLawSpec.IsJointShiftLimit 1 (fun _ i n => G i n) M π := by
    refine ⟨id, strictMono_id, hM, hgweak.congr fun j => ?_⟩
    have he : CoreSpec.signedExtension (1 : PhaseVector k) (fun n i => g i n) =
        CoreSpec.signedExtension 1 (fun n i => G i n) := by
      funext z
      by_cases hz : 0 < z
      · simp only [CoreSpec.signedExtension, ite_eq_left hz]
        exact funext fun i => hG i z.toNat (by omega)
      · simp [CoreSpec.signedExtension, hz]
    exact congrArg (fun a => empiricalLaw a (M j)) he
  obtain ⟨A, mA, sbA, τ, K, hm, hK⟩ := hP k G 1 M π hGweak
  let : MeasurableSpace A := mA
  let : StandardBorelSpace A := sbA
  have hr := (RecoveryBridge.joiningRecovery τ K).mp hK
  obtain ⟨_, _, _, persist⟩ := JoinPersistence.stationaryJoiningPersistence τ K hr
  obtain ⟨ω, L, hω, hL⟩ :=
    (persist ν hν (hπν.trans hm.symm) hzero).2.2 (decodeLetter V) (measurableDecode V hc hd)
  refine ⟨A × Marks k, inferInstance, inferInstance, ω, L, hω.trans ?_, hL⟩
  change ν.map (symbolCoding (decodeLetter V)) = μ
  calc
    _ = ρ.map (symbolCoding (decodeLetter V) ∘ symbolCoding joiningLetter) :=
      probMap_comp ρ (measurableCode hjoin.measurable)
        (measurableCode (measurableDecode V hc hd))
    _ = ρ.map (symbolCoding Prod.fst) := probMapCongr ρ ?_
    _ = μ := hπ
  filter_upwards [hglueAE, hrecAE', hmarkedAE] with x hx hg hm
  funext h
  apply decode_glue V (x h) (hx h)
  · intro i
    rw [(hm h).1]
    exact hg.1 i h
  · intro i d
    rw [(hm h).1]
    exact hg.2 i d h


private theorem conditionalProductCode {A B : Type} [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace B] [StandardBorelSpace B]
    (μ : ProcessLaw A) (f : A → B) (hf : Measurable f)
    (h : ConditionalLawSpec.hasConditionalProductValue.{0, 0} μ) :
    ConditionalLawSpec.hasConditionalProductValue.{0, 0} (μ.map (symbolCoding f)) := by
  obtain ⟨W, mW, sbW, τ, K, hm, hK⟩ := h
  let : MeasurableSpace W := mW
  let : StandardBorelSpace W := sbW
  have hr := (RecoveryBridge.joiningRecovery τ K).mp hK
  obtain ⟨_, _, _, persist⟩ := JoinPersistence.stationaryJoiningPersistence τ K hr
  let addUnit : A → A × Unit := fun a => (a, ())
  have ha : Measurable addUnit := measurable_id.prodMk measurable_const
  let ν := μ.map (symbolCoding addUnit)
  have hν : Stationary ν :=
    stationary_map (hm ▸ stationary_map hK.1 (measurableCode measurable_snd)
      (Eventually.of_forall fun _ => rfl)) (measurableCode ha) (Eventually.of_forall fun _ => rfl)
  have hfst : firstProcessMarginal ν = secondProcessMarginal τ := by
    refine (probMap_comp μ (measurableCode ha) (measurableCode measurable_fst)).trans ?_
    change μ.map id = secondProcessMarginal τ
    refine Eq.trans ?_ hm.symm
    exact Subtype.ext ((ProbabilityMeasure.toMeasure_map _).trans Measure.map_id)
  have hzero : processEntropy (secondProcessMarginal ν) = 0 := by
    change processEntropy ((μ.map (symbolCoding addUnit)).map (symbolCoding Prod.snd)) = 0
    rw [probMap_comp μ (measurableCode ha) (measurableCode measurable_snd)]
    let u : Path A → Unit := fun _ => ()
    have hc : Measurable (fun z : Unit => fun _ : ℤ => z) :=
      measurable_pi_iff.mpr fun _ => measurable_id
    change processEntropy (μ.map ((fun z : Unit => fun _ : ℤ => z) ∘ u)) = 0
    rw [← probMap_comp μ measurable_const hc]
    exact EntropyRates.constantRateZero _
  obtain ⟨τ', K', hm', hK'⟩ := (persist ν hν hfst hzero).2.2
    (f ∘ Prod.fst) (hf.comp measurable_fst)
  refine ⟨W × Unit, inferInstance, inferInstance, τ', K', hm'.trans ?_, hK'⟩
  exact probMap_comp μ (measurableCode ha) (measurableCode (hf.comp measurable_fst))

private theorem expandedPhasesTight {k : ℕ} (v : ℕ → Fin k → CoreSpec.Phase)
    (N : ℕ → ℕ+) :
    ExtractSpec.TightLaws (fun j =>
      ShiftLawSpec.expandedMarkedEmpiricalLaw (1, 0) (liftedPhaseRow (v j)) (N j)) := by
  let B (h : ℤ) : ℝ := 1 + |(h : ℝ)|
  let L : Set (Fin k → ℕ+ → ℂ) :=
    {x | ∀ i d, x i d ∈ Metric.closedBall (0 : ℂ) 1}
  let C (h : ℤ) : Set (MarkedLetter k) := univ ×ˢ Icc (-B h) (B h) ×ˢ univ ×ˢ L
  let K : Set (Path (MarkedLetter k)) := Set.univ.pi C
  have hL : IsCompact L := isCompact_pi_infinite fun _ =>
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hK : IsCompact K := isCompact_univ_pi fun h =>
    isCompact_univ.prod (isCompact_Icc.prod (isCompact_univ.prod hL))
  unfold ExtractSpec.TightLaws
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hsupport : ∀ᵐ n ∂(ShiftLimits.ProcessSpec.uniformPrefix (N j) : Measure ℕ),
      shiftedRow (fun z => (diagonalValue z, (z : ℝ) / (N j : ℕ),
        CoreSpec.signedExtension (1, 0) (liftedPhaseRow (v j)) z)) n ∈ K := by
    apply ae_cond_of_forall_mem (measurableSet_Icc (α := ℕ))
    intro n hn
    simp only [K, Set.mem_pi, mem_univ, forall_const, C, mem_prod, true_and]
    intro h
    constructor
    · have hN : 1 ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).pos
      have hnN : (n : ℝ) ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast hn.2
      have hnum : |(n : ℝ) + (h : ℝ)| ≤ B h * (N j : ℕ) := calc
        _ ≤ (n : ℝ) + |(h : ℝ)| := by
          simpa only [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)] using abs_add_le (n : ℝ) (h : ℝ)
        _ ≤ _ := by
          dsimp [B]
          nlinarith [mul_nonneg (abs_nonneg (h : ℝ)) (sub_nonneg.mpr hN)]
      apply abs_le.mp
      simpa only [shiftedRow, Int.cast_add, Int.cast_natCast, abs_div,
        abs_of_nonneg (show 0 ≤ ((N j : ℕ) : ℝ) by positivity)] using
        (div_le_iff₀ (show 0 < ((N j : ℕ) : ℝ) by positivity)).mpr hnum
    · intro i d
      simp only [shiftedRow, Metric.mem_closedBall, dist_zero_right]
      unfold CoreSpec.signedExtension liftedPhaseRow ShiftLawSpec.divisibilityLift
      split
      · dsimp only
        split <;> simp
      · simp
  have ha : ∀ᵐ x ∂(ShiftLawSpec.expandedMarkedEmpiricalLaw (1, 0)
      (liftedPhaseRow (v j)) (N j) : Measure (Path (MarkedLetter k))), x ∈ K := by
    rw [ShiftLawSpec.expandedMarkedEmpiricalLaw, empiricalLaw, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_of_countable _).aemeasurable hK.measurableSet).mpr hsupport
  exact (ae_iff.mp ha).le.trans hε.le

/-- A prescribed limit may record only selected coordinates of the fully marked row.
The site projection includes forgetting the marks and selecting any fixed lifts. -/
theorem varyingPhaseProductProjected {k : ℕ} {E : Type} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (hP : FixedProblemSpec.fixedPhaseProductValue) (v : ℕ → Fin k → CoreSpec.Phase)
    (hv : ∀ j i, CoreSpec.IsMultiplicative (v j i)) (N : ℕ → ℕ+)
    (f : (profiniteIntValue × ℝ × LiftedPhaseLetter k) → E) (hf : Continuous f)
    (ν : ProcessLaw E)
    (hν : ShiftLawSpec.IsPrefixLimit N (fun j =>
      (ShiftLawSpec.expandedMarkedEmpiricalLaw (1, 0) (liftedPhaseRow (v j)) (N j)).map
        (symbolCoding f)) ν) :
    ConditionalLawSpec.hasConditionalProductValue.{0, 0} ν := by
  obtain ⟨φ, hφ, hN, hweak⟩ := hν
  let laws (j : ℕ) := ShiftLawSpec.expandedMarkedEmpiricalLaw (1, 0)
    (liftedPhaseRow (v (φ j))) (N (φ j))
  obtain ⟨ψ, μ, hψ, hμ⟩ := Extract.probabilitySubsequence laws
    (expandedPhasesTight (v ∘ φ) (N ∘ φ))
  have he : μ.map (symbolCoding f) = ν :=
    Extract.preserveMarginal laws μ ν (symbolCoding f) ψ (continuousCode hf) hψ hweak hμ
  rw [← he]
  exact conditionalProductCode μ f hf.measurable <|
    varyingPhaseProduct hP k v hv (1, 0) N μ ⟨φ ∘ ψ, hφ.comp hψ,
      hN.comp hψ.tendsto_atTop, hμ⟩

/-- The ordinary limit of the phase tuple with a fixed selection of lift coordinates. -/
theorem varyingPhaseProductOrdinary {k : ℕ} {E : Type} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (hP : FixedProblemSpec.fixedPhaseProductValue) (v : ℕ → Fin k → CoreSpec.Phase)
    (hv : ∀ j i, CoreSpec.IsMultiplicative (v j i)) (N : ℕ → ℕ+)
    (f : LiftedPhaseLetter k → E) (hf : Continuous f) (default : E) (ν : ProcessLaw E)
    (hν : ShiftLawSpec.IsOrdinaryShiftLimit default (fun j n => f (liftedPhaseRow (v j) n))
      N ν) : ConditionalLawSpec.hasConditionalProductValue.{0, 0} ν := by
  have hν' := (Extract.defaultIndependent default (f (1, 0)) _ N ν).mp hν
  obtain ⟨φ, hφ, hN, hweak⟩ := hν'
  refine varyingPhaseProductProjected hP v hv N (f ∘ fun x => x.2.2)
    (hf.comp continuous_snd.snd) ν ⟨φ, hφ, hN, hweak.congr fun j => ?_⟩
  change empiricalLaw (CoreSpec.signedExtension (f (1, 0))
    (fun n => f (liftedPhaseRow (v (φ j)) n))) (N (φ j)) =
    (empiricalLaw (fun z => (diagonalValue z, (z : ℝ) / (N (φ j) : ℕ),
      CoreSpec.signedExtension (1, 0) (liftedPhaseRow (v (φ j))) z)) (N (φ j))).map
      (symbolCoding (f ∘ fun x => x.2.2))
  rw [empiricalMap _ (hf.measurable.comp measurable_snd.snd)]
  apply congrArg (fun a => empiricalLaw a (N (φ j)))
  funext z
  by_cases hz : 0 < z <;>
    simp [CoreSpec.signedExtension, Function.comp_apply, hz]


end
end ArithmeticShiftLaws
