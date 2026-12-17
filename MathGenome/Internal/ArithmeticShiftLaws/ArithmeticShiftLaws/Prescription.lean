import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Prescription
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FibreLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ArithmeticExtraction
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxB
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleCriterion
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelFields
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidualMeans
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ProductConvergence
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.Prescription

open PrescriptionSpec CoreSpec ShiftLawSpec FibreLawSpec ArithmeticExtractionSpec
open PhaseCorrectionsSpec CharacterDataSpec
open ResidueSpecs (profiniteIntValue translateValue)
open ComplexShiftLimits.NoiseSpec (Torus)
open ComplexShiftLimits.PowerCorrectionSpec (residueCorrection)
open private basisData_subsequence forgetFrequencies continuous_forgetFrequencies
  empirical_forgetFrequencies prescribed_conditionalProduct finiteMonomial_eq_character
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FibreLaw
open private reindexComparison from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Stabilize
open private map_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract

noncomputable section

set_option synthInstance.maxSize 1024

private theorem continuous_restrictPhases {ι : Type} {s : ℕ} (e : Fin s → ι) :
    Continuous (restrictPhases e) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_pi fun h =>
    continuous_pi fun i => (continuous_apply (e i)).comp
      ((continuous_apply h).comp continuous_snd.snd)))

private def MarkedCoordinate {ι : Type} : Option ι → Type
  | none => profiniteIntValue × ℝ
  | some _ => ℤ → Circle

private instance {ι : Type} (i : Option ι) : MeasurableSpace (MarkedCoordinate i) := by
  cases i <;> unfold MarkedCoordinate <;> infer_instance

theorem phaseLawDetermination : phaseLawDeterminationStatement := by
  classical
  intro ι μ ν h
  let pack (x : profiniteIntValue × ℝ × Path (ι → Circle)) :
      ∀ i : Option ι, MarkedCoordinate i
    | none => (x.1, x.2.1)
    | some i => fun j => x.2.2 j i
  let unpack (x : ∀ i : Option ι, MarkedCoordinate i) :
      profiniteIntValue × ℝ × Path (ι → Circle) :=
    ((x none).1, (x none).2, fun j i => x (some i) j)
  have hp : Measurable pack := by
    apply Measurable.of_eval
    intro i
    cases i with
    | none => exact measurable_fst.prodMk measurable_snd.fst
    | some i => exact Measurable.of_eval fun j =>
        (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd.snd)
  have hu : Measurable unpack :=
    (measurable_pi_apply none).fst.prodMk ((measurable_pi_apply none).snd.prodMk
      (Measurable.of_eval fun j => Measurable.of_eval fun i =>
        (measurable_pi_apply j).comp (measurable_pi_apply (some i))))
  have he : μ.map pack = ν.map pack := by
    apply ShiftLimits.probabilityMeasure_ext_finiteMarginals
    intro H
    let J := Finset.filterMap id H (fun _ _ _ h₁ h₂ => h₁.trans h₂.symm)
    let e (i : Fin J.card) := (J.equivFin.symm i).val
    have hj (i : ι) (hi : some i ∈ H) : i ∈ J := (Finset.mem_filterMap _).mpr ⟨_, hi, rfl⟩
    let q (y : profiniteIntValue × ℝ × Path (Torus J.card)) (i : H) : MarkedCoordinate i.val :=
      match i with
      | ⟨none, _⟩ => (y.1, y.2.1)
      | ⟨some b, hb⟩ => fun j => y.2.2 j (J.equivFin ⟨b, hj b hb⟩)
    have hq : Measurable q := by
      apply Measurable.of_eval
      rintro ⟨_ | b, hb⟩
      · exact measurable_fst.prodMk measurable_snd.fst
      · exact Measurable.of_eval fun j =>
          (measurable_pi_apply (J.equivFin ⟨b, hj b hb⟩)).comp
            ((measurable_pi_apply j).comp measurable_snd.snd)
    have hcomp : q ∘ restrictPhases e = H.restrict ∘ pack := by
      funext y i
      rcases i with ⟨_ | b, hb⟩
      · rfl
      · change (fun j => y.2.2 j (e (J.equivFin ⟨b, hj b hb⟩))) = fun j => y.2.2 j b
        simp [e]
    have hr : Measurable (restrictPhases e) :=
      measurable_fst.prodMk (measurable_snd.fst.prodMk
        (Measurable.of_eval fun j => Measurable.of_eval fun i =>
          (measurable_pi_apply (e i)).comp ((measurable_pi_apply j).comp measurable_snd.snd)))
    rw [map_map _ hp H.measurable_restrict, map_map _ hp H.measurable_restrict,
      ← hcomp, ← map_map _ hr hq, ← map_map _ hr hq, h]
  have he' := congrArg (fun p : ProbabilityMeasure (∀ i : Option ι, MarkedCoordinate i) =>
    p.map unpack) he
  rw [map_map _ hp hu, map_map _ hp hu] at he'
  change μ.map id = ν.map id at he'
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_id] using
    congrArg ProbabilityMeasure.toMeasure he'

private theorem marked_restrict {ι : Type} [Countable ι] {s : ℕ} (e : Fin s → ι)
    (N : ℕ+) (row : ℕ → ι → Circle) :
    (markedEmpiricalLaw (fun _ => 1) row N).map (restrictPhases e) =
      markedEmpiricalLaw (fun _ => 1) (fun n i => row n (e i)) N := by
  simp only [ShiftLawSpec.markedEmpiricalLaw, ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw]
  rw [map_map _ (measurable_of_countable _) (continuous_restrictPhases e).measurable]
  congr 1
  funext n
  simp only [restrictPhases, Function.comp_apply, ShiftLimits.ProcessSpec.shiftedRow]
  congr 3
  funext h i
  by_cases hh : 0 < (n : ℤ) + h <;>
    simp [CoreSpec.signedExtension, ShiftLimits.ProcessSpec.shiftedRow, hh]

private theorem frequency_subsequence {m : ℕ} (N : ℕ → ℕ+) (d : Fin m → CharacterComparison)
    (β : BackgroundSpec.Law (Fin m)) (hd : HasFrequencyData N d β)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    HasFrequencyData (N ∘ φ) (fun i => reindexComparison (d i) φ) β := by
  intro a
  obtain ⟨D, ⟨C, K, hC, hCD, hK, hbound⟩, c, hc, hcase⟩ := hd a
  refine ⟨D, ⟨C, K, hC, hCD, hK, hbound.filter_mono hφ.tendsto_atTop⟩,
    c, hc.comp hφ.tendsto_atTop, ?_⟩
  rcases hcase with ⟨b, hb, h⟩ | ⟨hb, ⟨v, hv, hdir⟩, h⟩
  · exact Or.inl ⟨b, hb.comp hφ.tendsto_atTop, h⟩
  · exact Or.inr ⟨hb.comp hφ.tendsto_atTop, ⟨v, hv, hdir.comp hφ.tendsto_atTop⟩, h⟩

private theorem fibre_subsequence {s : ℕ} (N : ℕ → ℕ+) (f : ℕ → Fin s → CompletePhase)
    (μ : MarkedLaw (Torus s)) (hd : HasFibrePrescription N f μ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    HasFibrePrescription (N ∘ φ) (f ∘ φ) μ := by
  obtain ⟨m, L, b, d, c, β, ν, hb, hf, he⟩ := hd
  exact ⟨m, L, b, (fun i => reindexComparison (d i) φ), c, β, ν,
    basisData_subsequence b N f d c β ν hb φ hφ, frequency_subsequence N d β hf φ hφ, he⟩

private theorem law_of_prescription (hI : APhaseEstimatesSpec.PhaseInverseEstimate)
    (hL : APhaseEstimatesSpec.PhaseResidualFactorization)
    {s : ℕ} (N : ℕ → ℕ+) (f : ℕ → Fin s → CompletePhase)
    (μ : MarkedLaw (Torus s)) (hd : HasFibrePrescription N f μ) :
    Tendsto (fun j => markedEmpiricalLaw 1 (fun n i => f j i n) (N j)) atTop (𝓝 μ) := by
  obtain ⟨m, L, b, d, c, β, ν, hb, _, he⟩ := hd
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (FibreLaw.determinesFibreLaw hI hL b N f d c β ν hb) continuous_forgetFrequencies
  change (prescribedLaw b d c β ν).map forgetFrequencies = μ at he
  simpa only [empirical_forgetFrequencies, he] using h

theorem fibreUniqueness : fibreUniquenessStatement := by
  intro hI hL s N f μ η hμ hη
  exact tendsto_nhds_unique
    (law_of_prescription hI hL N f μ hμ) (law_of_prescription hI hL N f η hη)

theorem finitePrescription : finitePrescriptionStatement := by
  intro hI hL s N f d
  have hmarked (μ : MarkedLaw (Torus s))
      (hμ : IsMarkedShiftLimit d (fun j n i => f j i n) N μ) :
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ HasFibrePrescription (N ∘ σ) (f ∘ σ) μ := by
    obtain ⟨σ, m, L, b, u, c, β, ν, hσ, hb, hf, he⟩ :=
      FibreLaw.everyMarkedLimit hI hL N f d μ hμ
    exact ⟨σ, hσ, m, L, b, u, c, β, ν, hb, hf, he⟩
  refine ⟨hmarked, fun η hη => ?_⟩
  obtain ⟨μ, hμ, hproj⟩ := Extract.markedExtraction d (fun j n i => f j i n) N η hη
  obtain ⟨σ, hσ, hp⟩ := hmarked μ hμ
  exact ⟨μ, σ, hproj, hσ, hp⟩

private theorem factorSubsequence {u w : ℕ → ℕ}
    (hu : StrictMono u) (hw : StrictMono w) (hr : Set.range u ⊆ Set.range w) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ u = w ∘ κ := by
  have h (j : ℕ) := hr (Set.mem_range_self (f := u) j)
  choose κ hκ using h
  refine ⟨κ, fun i j hij => hw.lt_iff_lt.mp ?_, funext fun j => (hκ j).symm⟩
  simpa only [hκ] using hu hij

/-- Thin the sample indices at each stage, then retain a tail in every stage. -/
theorem commonFibre : commonFibreStatement := by
  intro hI hL ι _ N f μ ⟨hN, hμ⟩ s e
  have hex (k : ℕ) (u : ℕ → ℕ) (hu : StrictMono u) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        HasFibrePrescription (N ∘ u ∘ ψ) ((fun j i => f j (e k i)) ∘ u ∘ ψ)
          (μ.map (restrictPhases (e k))) := by
    have hconv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (hμ.comp hu.tendsto_atTop) (continuous_restrictPhases (e k))
    simp only [Function.comp_apply, marked_restrict] at hconv
    have hlimit : IsMarkedShiftLimit 1
        (fun j n i => f (u j) (e k i) n) (N ∘ u) (μ.map (restrictPhases (e k))) :=
      ⟨id, strictMono_id, hN.comp hu.tendsto_atTop, hconv⟩
    obtain ⟨ψ, m, L, b, d, c, β, ν, hψ, hb, hf, he⟩ :=
      FibreLaw.everyMarkedLimit hI hL (N ∘ u) (fun j i => f (u j) (e k i))
        1 (μ.map (restrictPhases (e k))) hlimit
    exact ⟨ψ, hψ, m, L, b, d, c, β, ν, hb, hf, he⟩
  choose ψ hψ hp using hex
  let stage : ℕ → {u : ℕ → ℕ // StrictMono u} :=
    Nat.rec ⟨id, strictMono_id⟩ (fun k u =>
      ⟨u.val ∘ ψ k u.val u.property, u.property.comp (hψ k u.val u.property)⟩)
  have hnest : Antitone (fun k => Set.range (stage k).val) := by
    apply antitone_nat_of_succ_le
    rintro k y ⟨j, hj⟩
    exact ⟨ψ k (stage k).val (stage k).property j, hj⟩
  have hfreq (k : ℕ) : ∃ᶠ j in atTop, j ∈ Set.range (stage (k + 1)).val := by
    rw [frequently_atTop']
    intro j
    exact ⟨(stage (k + 1)).val (j + 1),
      (Nat.lt_succ_self j).trans_le ((stage (k + 1)).property.id_le (j + 1)), ⟨_, rfl⟩⟩
  obtain ⟨σ, hσ, hr⟩ := extraction_forall_of_frequently hfreq
  refine ⟨σ, hσ, fun k => ?_⟩
  let tail (j : ℕ) := j + k
  obtain ⟨κ, hκ, he⟩ := factorSubsequence
    (hσ.comp (fun _ _ h => Nat.add_lt_add_right h k : StrictMono tail))
    (stage (k + 1)).property (by
      rintro y ⟨j, hj⟩
      rw [← hj]
      exact hnest (Nat.succ_le_succ (Nat.le_add_left k j)) (hr (tail j)))
  change HasFibrePrescription (N ∘ (σ ∘ tail))
    ((fun j i => f j (e k i)) ∘ (σ ∘ tail)) _
  rw [he]
  exact fibre_subsequence _ _ _ (hp k (stage k).val (stage k).property) κ hκ

private theorem prefix_map_limit {E F : Type} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace F] [TopologicalSpace F] [BorelSpace F]
    (N : ℕ → ℕ+) (x : ℕ → ℕ → E) (μ : ProbabilityMeasure E) (g : E → F)
    (hg : Continuous g)
    (hμ : Tendsto (fun j => (uniformPrefix (N j) (N j).pos).map (x j)) atTop (𝓝 μ)) :
    Tendsto (fun j => (uniformPrefix (N j) (N j).pos).map (fun n => g (x j n)))
      atTop (𝓝 (μ.map g)) := by
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hg).congr' ?_
  exact Eventually.of_forall fun _ => map_map _ (measurable_of_countable _) hg.measurable

private theorem phase_prescription {ι E : Type} [Countable ι] [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E]
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate)
    (hL : APhaseEstimatesSpec.PhaseResidualFactorization)
    (N : ℕ → ℕ+) (v : ℕ → ι → Phase) (f : ℕ → ι → CompletePhase)
    (a : ℕ → ℕ → E) (μ : ProbabilityMeasure E)
    (g : E → profiniteIntValue × ℝ × Path (ι → Circle))
    (hg : Continuous g) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hμ : Tendsto (fun j => (uniformPrefix (N j) (N j).pos).map (a j)) atTop (𝓝 μ))
    (hf : ∀ j i n, f j i n = completePart (v j i) n)
    (he : ∀ j n, g (a j n) = ((n : profiniteIntValue), (n : ℝ) / (N j : ℕ),
      fun h i => signedExtension 1 (completePart (v j i)) ((n : ℤ) + h))) :
    HasCommonPrescriptions N f (μ.map g) := by
  apply commonFibre hI hL N f (μ.map g)
  refine ⟨hN, (prefix_map_limit N a μ g hg hμ).congr' (Eventually.of_forall fun j => ?_)⟩
  simp only [ShiftLawSpec.markedEmpiricalLaw, ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw]
  change (uniformPrefix (N j) (N j).pos).map (g ∘ a j) =
    (uniformPrefix (N j) (N j).pos).map _
  congr 1
  funext n
  rw [Function.comp_apply, he]
  congr 2
  funext h i
  simp only [CoreSpec.signedExtension, ShiftLimits.ProcessSpec.shiftedRow, hf]
  split <;> rfl

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

theorem correctedPrescription : correctedPrescriptionStatement := by
  intro hI hL ι _ N v d ν hv hν
  obtain ⟨τ, hτ, hN, hν⟩ :=
    (Extract.markedDefaultIndependent d (fun _ => 1) (fun j n i => v j i n) N ν).mp hν
  let a (j n : ℕ) : ℝ × Path (ι → Circle) :=
    ((n : ℝ) / (N (τ j) : ℕ), fun h i => signedExtension 1 (v (τ j) i) ((n : ℤ) + h))
  let swap (x : profiniteIntValue × (ℝ × Path (ι → Circle))) := (x.2, x.1)
  let restore (x : (ℝ × Path (ι → Circle)) × profiniteIntValue) := (x.2, x.1)
  have hswap : Continuous swap := continuous_snd.prodMk continuous_fst
  have hrestore : Continuous restore := continuous_snd.prodMk continuous_fst
  have ha : Tendsto (fun j => (uniformPrefix (N (τ j)) (N (τ j)).pos).map
      (fun n => (a j n, (n : profiniteIntValue)))) atTop (𝓝 (ν.map swap)) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hswap).congr' ?_
    apply Eventually.of_forall
    intro j
    simp only [Function.comp_apply, ShiftLawSpec.markedEmpiricalLaw,
    ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw]
    rw [map_map _ (measurable_of_countable _) hswap.measurable]
    congr 1
    funext n
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext h i
        simp only [swap, a, Function.comp_apply, ShiftLimits.ProcessSpec.shiftedRow,
          CoreSpec.signedExtension]
        split <;> rfl
    · rfl
  obtain ⟨φ, V, _, μ₀, hφ, hV, _, hμ₀, hproj, _⟩ :=
    PhaseCorrections.commonExtraction (N ∘ τ) a (v ∘ τ) (fun (_ : ℕ) (_ : Unit) => 0)
      (ν.map swap) (fun _ => ⟨0, fun _ => by simp⟩) ha
  let μ : ProbabilityMeasure (CorrectedJoining ι) := μ₀.map Prod.fst
  let θ := τ ∘ φ
  let N' := N ∘ θ
  let v' := v ∘ θ
  let f (j : ℕ) (i : ι) := ShiftLimits.Phase.ofPrimeValues (v' j i)
  let x (j n : ℕ) : CorrectedJoining ι :=
    ((a (φ j) n, (n : profiniteIntValue)), phaseReadings (v' j) n)
  have hμ : Tendsto (fun j => (uniformPrefix (N' j) (N' j).pos).map (x j)) atTop (𝓝 μ) :=
    prefix_map_limit _ _ μ₀ Prod.fst continuous_fst hμ₀
  have hmarks : μ.map (fun x => (x.1.2, x.1.1.1, x.1.1.2)) = ν := by
    change (μ₀.map Prod.fst).map (restore ∘ Prod.fst) = ν
    have hm : Continuous (restore ∘ (Prod.fst : CorrectedJoining ι → _)) :=
      hrestore.comp continuous_fst
    rw [map_map _ measurable_fst hm.measurable]
    change μ₀.map (restore ∘ (Prod.fst ∘ Prod.fst)) = ν
    rw [← map_map _ (measurable_fst.comp measurable_fst) hrestore.measurable]
    change (μ₀.map (fun z => z.1.1)).map restore = ν
    rw [hproj, map_map _ hswap.measurable hrestore.measurable]
    apply ProbabilityMeasure.toMeasure_injective
    rw [show restore ∘ swap = id from rfl, ProbabilityMeasure.toMeasure_map, Measure.map_id]
  have hn' : Tendsto (fun j => (N' j : ℕ)) atTop atTop := hN.comp hφ.tendsto_atTop
  obtain ⟨hm, _, hident⟩ := PhaseCorrections.jointReconstruction N' (a ∘ φ) v' V μ
    hn' (fun j i => hv (θ j) i) hV hμ
  have hread (i : ι) (h : ℤ) :
      ∀ᵐ z ∂(μ : Measure (CorrectedJoining ι)), z.1.1.2 h i = z.2.2.1 i h := by
    let S : Set (CorrectedJoining ι) := {z | z.1.1.2 h i = z.2.2.1 i h}
    have hS : IsClosed S := isClosed_eq
      ((continuous_apply i).comp ((continuous_apply h).comp continuous_fst.fst.snd))
      ((continuous_apply h).comp ((continuous_apply i).comp continuous_snd.snd.fst))
    have hs j : (((uniformPrefix (N' j) (N' j).pos).map (x j)) : Measure _) S = 1 := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _) hS.measurableSet]
      have hall : x j ⁻¹' S = Set.univ := Set.eq_univ_of_forall fun n => rfl
      rw [hall, measure_univ]
    apply (mem_ae_iff_prob_eq_one hS.measurableSet).mpr
    have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hS
    simp only [hs, limsup_const] at hle
    exact le_antisymm prob_le_one hle
  have hid : ∀ᵐ x ∂(μ : Measure (CorrectedJoining ι)), ∀ i h,
      (x.1.1.2 h i : ℂ) = (x.2.1 i h : ℂ) *
        residueCorrection (limitingCorrection (V i)) (translateValue h x.1.2) := by
    filter_upwards [hident, ae_all_iff.2 (fun i => ae_all_iff.2 (hread i))] with x hx hr
    intro i h
    rw [hr i h]
    exact hx.1 i h
  refine ⟨θ, V, f, μ, hτ.comp hφ, hn', fun _ _ _ => rfl, hV, hμ, hmarks, hm, hid, ?_⟩
  apply phase_prescription hI hL N' v' f x μ _ _ hn' hμ (fun _ _ _ => rfl) (fun _ _ => rfl)
  exact continuous_fst.snd.prodMk (continuous_fst.fst.fst.prodMk
    (continuous_pi fun h => continuous_pi fun i =>
      (continuous_apply h).comp ((continuous_apply i).comp continuous_snd.fst)))

theorem ordinaryCorrectedPrescription : ordinaryCorrectedPrescriptionStatement := by
  intro hI hL ι _ N v d η hv hη
  obtain ⟨ν, hν, he⟩ := Extract.markedExtraction d (fun j n i => v j i n) N η hη
  exact ⟨ν, he, correctedPrescription hI hL N v d ν hv hν⟩

open private decode_coordinateTest summable_errors_tendsto originalError originalError_continuous
  originalError_bound from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ArithmeticExtraction

private theorem reconstructedLetter_spec {r : ℕ} {M : Fin r × ℕ → ℕ}
    (V : PhaseIndex M → Nat.Primes → ℕ → Circle) (C : PhaseIndex M → ℂ)
    (μ : ProbabilityMeasure (Joining M))
    (hm : ∀ b, Measurable (residueCorrection (limitingCorrection (V b))))
    (hid : ∀ᵐ x ∂(μ : Measure (Joining M)), ∀ b h,
      (x.1.2.2.1 b h : ℂ) = (x.1.2.1 b h : ℂ) *
        residueCorrection (limitingCorrection (V b)) (translateValue h x.1.1.2))
    (herr : ∀ a h, (∫ x, ‖coordinateTest a.1 (x.1.1.1.2 h) -
      localApproximant a V C (translateValue h x.1.1.2, fun b => x.1.2.1 b h)‖
      ∂(μ : Measure (Joining M))) ≤ (1 / 2 : ℝ) ^ a.2) :
    Measurable (reconstructedLetter V C) ∧
      ∀ᵐ x ∂(μ : Measure (Joining M)), ∀ h,
        x.1.1.1.2 h = reconstructedLetter V C (translateValue h x.1.1.2, fun b => x.1.2.1 b h) := by
  have hloc a : Measurable (localApproximant a V C) := by
    unfold localApproximant
    apply Finset.measurable_sum
    intro b _
    exact measurable_const.mul
      ((continuous_subtype_val.measurable.comp
        ((measurable_pi_apply (⟨a, b⟩ : PhaseIndex M)).comp measurable_snd)).mul
        ((hm ⟨a, b⟩).comp measurable_fst))
  constructor
  · apply Measurable.of_eval
    intro i
    have hw : Measurable (fun z => limUnder atTop (fun k => localApproximant (i, k) V C z)) :=
      (StronglyMeasurable.limUnder (l := atTop) fun k => (hloc (i, k)).stronglyMeasurable).measurable
    unfold reconstructedLetter
    exact hw.div (Complex.continuous_ofReal.measurable.comp (measurable_const.sub hw.norm))
  let W (h : ℤ) (x : Joining M) := (translateValue h x.1.1.2, fun b => x.1.2.1 b h)
  have hEq (a : Fin r × ℕ) (h : ℤ) : (fun x => ‖coordinateTest a.1 (x.1.1.1.2 h) -
      localApproximant a V C (W h x)‖) =ᵐ[(μ : Measure (Joining M))] originalError a C h := by
    filter_upwards [hid] with x hx
    unfold localApproximant originalError
    simp only [W, hx]
  have ht (i : Fin r) (h : ℤ) : ∀ᵐ x ∂(μ : Measure (Joining M)), Tendsto
      (fun k => localApproximant (i, k) V C (W h x)) atTop
      (𝓝 (coordinateTest i (x.1.1.1.2 h))) := by
    have hi k : Integrable (originalError (i, k) C h) (μ : Measure (Joining M)) :=
      Integrable.of_bound (originalError_continuous _ _ _).measurable.aestronglyMeasurable _
        (Eventually.of_forall (originalError_bound _ _ _))
    have hlim := summable_errors_tendsto (μ : Measure (Joining M))
      (fun k => originalError (i, k) C h)
      (fun k => (originalError_continuous _ _ _).measurable)
      (fun k x => show 0 ≤ originalError (i, k) C h x from norm_nonneg _) hi
      (fun k => (integral_congr_ae (hEq (i, k) h)).symm.trans_le (herr (i, k) h))
    filter_upwards [hlim, ae_all_iff.2 (fun k : ℕ => hEq (i, k) h)] with x hx heq
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [dist_comm _ (coordinateTest i (x.1.1.1.2 h)), dist_eq_norm, heq] using hx
  filter_upwards [ae_all_iff.2 (fun h : ℤ => ae_all_iff.2 (fun i : Fin r => ht i h))] with x hx
  intro h
  funext i
  change x.1.1.1.2 h i = reconstructedLetter V C (W h x) i
  unfold reconstructedLetter
  rw [(hx h i).limUnder_eq]
  exact (decode_coordinateTest i (x.1.1.1.2 h)).symm

private theorem prescribe_extraction (hI : APhaseEstimatesSpec.PhaseInverseEstimate)
    (hL : APhaseEstimatesSpec.PhaseResidualFactorization)
    {r : ℕ} (d : Fin r → ℂ) (X : ℕ → ℕ → Fin r → ℂ) (N : ℕ → ℕ+)
    (ν : MarkedLaw (Fin r → ℂ)) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hN : Tendsto (fun j => (N (τ j) : ℕ)) atTop atTop)
    (h : HasExtraction d (X ∘ τ) (N ∘ τ) ν) : HasAlgebraicPrescription d X N ν := by
  obtain ⟨M, v, c, φ, V, C, μ, _, hφ, hc, hv, _, _, hV, hC, hμ, hmarks, _, hm,
    hid, herr, _, _⟩ := h
  let θ := τ ∘ φ
  let f (j : ℕ) (b : PhaseIndex M) := ShiftLimits.Phase.ofPrimeValues (v (φ j) b)
  let extend (j : ℕ) := Function.invFun τ j
  let v₀ := v ∘ extend
  let c₀ := c ∘ extend
  have he j : extend (τ j) = j := Function.leftInverse_invFun hτ.injective j
  have hvθ j : v₀ (θ j) = v (φ j) := congrArg v (he (φ j))
  have hcθ j : c₀ (θ j) = c (φ j) := congrArg c (he (φ j))
  have hnθ : Tendsto (fun j => (N (θ j) : ℕ)) atTop atTop := hN.comp hφ.tendsto_atTop
  obtain ⟨hΨ, hread⟩ := reconstructedLetter_spec V C μ hm hid herr
  refine ⟨M, v₀, c₀, f, θ, V, C, μ, hτ.comp hφ, hnθ, fun j b => hc (extend j) b,
    fun j b => hv (extend j) b, ?_, ?_, ?_, ?_, hmarks, herr, hΨ, hread, ?_⟩
  · intro j b n
    rw [hvθ]
  · simpa only [hvθ] using hV
  · simpa only [hcθ] using hC
  · refine hμ.congr' (Eventually.of_forall fun j => ?_)
    change (uniformPrefix (N (θ j)) (N (θ j)).pos).map (fun n : ℕ =>
      (((observation d (X (θ j)) (N (θ j)) n, (n : profiniteIntValue)),
        phaseReadings (v (φ j)) n), c (φ j))) = _
    simp only [hvθ, hcθ]
  · let g (x : Joining M) : profiniteIntValue × ℝ × Path (PhaseIndex M → Circle) :=
      (x.1.1.2, x.1.1.1.1, fun h b => x.1.2.1 b h)
    have hg : Continuous g := continuous_fst.fst.snd.prodMk (continuous_fst.fst.fst.fst.prodMk
      (continuous_pi fun h => continuous_pi fun i =>
        (continuous_apply h).comp ((continuous_apply i).comp continuous_fst.snd.fst)))
    constructor
    · have hmapping : Measurable (reconstructedPath V C) :=
        measurable_fst.prodMk (measurable_snd.fst.prodMk (Measurable.of_eval fun h =>
          hΨ.comp (((continuous_id.add continuous_const :
            Continuous (translateValue h)).measurable.comp measurable_fst).prodMk
            ((measurable_pi_apply h).comp measurable_snd.snd))))
      change (μ.map g).map (reconstructedPath V C) = ν
      rw [map_map _ hg.measurable hmapping, ← hmarks]
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      apply Measure.map_congr
      filter_upwards [hread] with x hx
      exact congrArg (fun y => (x.1.1.2, x.1.1.1.1, y)) (funext hx).symm
    · let a (j n : ℕ) : Joining M :=
        (((observation d (X (θ j)) (N (θ j)) n, (n : profiniteIntValue)),
          phaseReadings (v (φ j)) n), c (φ j))
      exact phase_prescription hI hL (N ∘ θ) (v ∘ φ) f a μ g hg hnθ hμ
        (fun _ _ _ => rfl) (fun _ _ => rfl)

theorem algebraicPrescription.{u} : algebraicPrescriptionStatement.{u} := by
  intro hI hL A _ _ _ V hV r N hN L d X ht
  have hpa : PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ))
      ⟨fun j => (N j).pos, hN⟩ X := ⟨ht, ApproxB.phaseApproximation V hV r _ _ L ht⟩
  constructor
  · intro ν hν
    obtain ⟨τ, hτ, hn, h⟩ := ArithmeticExtraction.markedExtraction r d X N hN ν hpa hν
    exact prescribe_extraction hI hL d X N ν τ hτ hn.1 h
  · intro η hη
    obtain ⟨ν, τ, hτ, hn, hproj, h⟩ := ArithmeticExtraction.ordinaryExtraction r d X N hN η hpa hη
    exact ⟨ν, hproj, prescribe_extraction hI hL d X N ν τ hτ hn.1 h⟩

theorem fixedProduct : fixedProductStatement := FibreLaw.fixedPhaseProduct

theorem finiteProduct : finiteProductStatement := by
  intro hI hL s N f d ν hν
  obtain ⟨η, hη, hproj⟩ := Extract.markedExtraction d (fun j n i => f j i n) N ν hν
  obtain ⟨φ, m, L, b, u, c, β, ξ, _, hdata, _, hmark⟩ :=
    FibreLaw.everyMarkedLimit hI hL N f d η hη
  have hp := prescribed_conditionalProduct b u c β ξ
    ⟨N ∘ φ, frequencies u, hdata.2.2.2.2.1⟩
  change (prescribedLaw b u c β ξ).map forgetFrequencies = η at hmark
  rw [← hmark, map_map _ continuous_forgetFrequencies.measurable measurable_snd.snd] at hproj
  change (prescribedLaw b u c β ξ).map Prod.fst = ν at hproj
  exact hproj ▸ hp

theorem residualData : residualDataStatement := by
  intro s m L b N f d c β ν hb
  let g := residualRow b f d
  have hn : IsCutoffSequence (fun j => (N j : ℕ)) :=
    ⟨fun j => (N j).pos, hb.2.2.2.2.1.2.1⟩
  have hν : ShiftLimits.ProcessSpec.WeakConverges atTop
      (fun j => CharacterMeansSpec.oneSiteLaw (fun i n => g j i n) (N j) (N j).pos) ν := by
    apply (CharacterMeans.weakConverges_iff_divisorMeans (fun j i n => g j i n) _ hn ν).mpr
    intro u
    simpa only [ShiftLimits.FiniteFourierSpec.moment, finiteMonomial_eq_character] using hb.2.2.2.2.2 u
  exact ⟨hν, ArithmeticShiftLaws.residualEulerAccuracy (fun j => (N j : ℕ)) g hn ν hν⟩

theorem primePowerScale.{u} : primePowerScaleStatement.{u} := ScaleCriterion.scaleCriterion

theorem finiteOneSite.{u} : finiteOneSiteStatement.{u} := ScaleCriterion.jointOneSite

theorem kernelRecovery : kernelRecoveryStatement := by
  intro E _ _ ν hν
  obtain ⟨A, mA, hA, μ, K, hM, hK⟩ := hν
  let : MeasurableSpace A := mA
  let : StandardBorelSpace A := hA
  have h := (RecoveryBridge.joiningRecovery μ K).mp hK
  obtain ⟨k, he, hk⟩ := KernelFields.observedRecovery μ K h
  exact ⟨k, hM ▸ hk, A, mA, hA, μ, K, hM, he, KernelFields.quantizedPrediction μ K h⟩

end

end ArithmeticShiftLaws.Prescription
