import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FibreLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Stabilize
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundFourier
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeCenter
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Inadmissible
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidualIID
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundEntropy
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CompletedLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeBases
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointPredictionLaw
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

namespace ArithmeticShiftLaws.FibreLaw

open FibreLawSpec CharacterDataSpec
open ComplexShiftLimits.NoiseSpec (Torus torusCharacter)
open ComplexShiftLimits.LatticeSpec
open ComplexShiftLimits.LatticeKernelSpec
open ComplexShiftLimits.LatticeLiftSpec (projectWord wordCharacter)
open ShiftLimits.ProcessSpec (iid)
open Module (Basis)

noncomputable section

abbrev prescribedLaw := @FibreLawSpec.prescribedLaw

open private reindexComparison reindex_family tightBackground from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Stabilize

private theorem monomial_eq_character {n : ℕ} (u : ExponentVector n) (z : Torus n) :
    characterMonomial z (Finsupp.equivFunOnFinite.symm u) = torusCharacter u z := by
  change (Finsupp.equivFunOnFinite.symm u).prod (fun i k => z i ^ k) = _
  rw [Finsupp.prod_fintype _ _ (fun i => zpow_zero (z i))]
  rfl

private theorem finiteMonomial_eq_character {n : ℕ} (u : ExponentVector n) (z : Torus n) :
    ShiftLimits.FiniteFourierSpec.monomial u z = (torusCharacter u z : ℂ) := by
  change (∏ i, (z i : ℂ) ^ u i) = Circle.coeHom (∏ i, z i ^ u i)
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => (Circle.coe_zpow (z i) (u i)).symm

theorem extractBasisData : extractBasisDataStatement := by
  intro s m L b N f hN hst hL
  have ha (i : Fin m) : basisExponent b i ∈ admissibleExponents N f :=
    (hL (b i : ExponentVector s)).mp (b i).property
  let ρ : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩
  have hobs (j : ℕ) :
      (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (fun _ : ℕ => ()) = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_const, measure_univ, one_smul]
    rfl
  have ht : Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map
      (fun _ : ℕ => ())) atTop (𝓝 ρ) := by
    simp only [hobs]
    exact tendsto_const_nhds
  obtain ⟨φ, d, c, _, μ, hφ, hd, hc, _, _, hβ, ν, _, hν⟩ :=
    extractCharacterComparisons N f (basisExponent b) (fun _ _ => ()) ρ hN hst ha ht
  obtain ⟨D, ψ, hψ, hβ', hfreq⟩ :=
    BackgroundFourier.extractRules (N ∘ φ) (frequencies d) (μ.map Prod.fst) hβ
  let η := φ ∘ ψ
  let e (i : Fin m) := reindexComparison (d i) ψ
  have hη : StrictMono η := hφ.comp hψ
  have hs := stabilizedTestsSubsequence N f η hst hη
  refine ⟨η, e, c, μ.map Prod.fst, ν, hη, ⟨hs.1, ?_, ?_, ?_, hβ', ?_⟩, ?_⟩
  · intro v
    rw [hs.2]
    exact hL v
  · exact reindex_family ψ hψ hd
  · intro i
    exact ((hc i).1).comp hψ.tendsto_atTop
  · intro u
    have hh := (hν (Finsupp.equivFunOnFinite.symm u)).comp hψ.tendsto_atTop
    simp only [monomial_eq_character] at hh
    convert hh using 1
    funext j
    simp only [CharacterMeansSpec.divisorMean]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    funext n
    exact finiteMonomial_eq_character u _
  · intro a
    exact ⟨D a, hfreq a⟩

private theorem measurable_structuredSite {m : ℕ} (d : Fin m → CharacterComparison)
    (c : Fin m → Circle) (h : ℤ) (i : Fin m) :
    Measurable (fun x : BackgroundSpec.Point (Fin m) =>
      structuredCharacterValue (d i) (c i) (ResidueSpecs.translateValue h x.1) (x.2.2 h i)) := by
  have ht : Continuous (ResidueSpecs.translateValue h) :=
    continuous_id.add continuous_const
  have hT : Measurable (fun p : BackgroundSpec.Point (Fin m) => p.2.2 h i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply h).comp measurable_snd.snd)
  have hz : Measurable (fun p : BackgroundSpec.Point (Fin m) => ResidueSpecs.translateValue h p.1) :=
    ht.measurable.comp measurable_fst
  let F : ResidueSpecs.profiniteIntValue × Circle → Circle := fun x =>
    structuredCharacterValue (d i) (c i) x.1 x.2
  have hF : Measurable F := measurableStructuredCharacterValue (d i) (c i)
  let input : BackgroundSpec.Point (Fin m) → ResidueSpecs.profiniteIntValue × Circle :=
    fun p => (ResidueSpecs.translateValue h p.1, p.2.2 h i)
  have hinput : Measurable input := hz.prodMk hT
  change Measurable (F ∘ input)
  exact hF.comp hinput

private theorem measurable_structuredPath {m : ℕ} (d : Fin m → CharacterComparison)
    (c : Fin m → Circle) :
    Measurable (structuredCharacterPath d c) :=
  measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun i => measurable_structuredSite d c h i

private theorem iid_integral_prod {X : Type} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (F : Finset ℤ) (g : ℤ → X → ℂ)
    (hg : ∀ h, Measurable (g h)) :
    (∫ x, ∏ h ∈ F, g h (x h) ∂(iid ν : Measure (ℤ → X))) =
      ∏ h ∈ F, ∫ z, g h z ∂(ν : Measure X) := by
  simp_rw [← Finset.prod_coe_sort F]
  change (∫ x, ∏ h : F, g h (F.restrict x h) ∂Measure.infinitePi
    (fun _ : ℤ => (ν : Measure X))) = _
  have hm : Measurable (fun z : F → X => ∏ h : F, g h (z h)) :=
    Finset.measurable_prod _ fun h _ => (hg h).comp (measurable_pi_apply h)
  rw [integral_restrict_infinitePi (fun _ : ℤ => (ν : Measure X)) hm.aestronglyMeasurable]
  exact integral_fintype_prod_eq_prod (fun h : F => g h)

open private continuous_wordCharacter norm_wordCharacter character_mul
  fibreMoment_zero project_sampleWord liftKernel_eq_map measurable_sampleWord measurable_tagWord
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift

private theorem fibre_integral {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m))
    (F : Finset ℤ) (v : ℤ → ExponentVector s)
    (A : Set (BackgroundSpec.Point (Fin m))) (hA : MeasurableSet A) :
    (∫ p in Prod.snd ⁻¹' A, wordCharacter F v p.1
      ∂(prescribedLaw b d c β ν : Measure (Marked s m))) =
      ∫ x in A, ∫ g, ∫ z, wordCharacter F v
        (fun h => torusSection b (structuredCharacterPath d c x h * g h) * (z h : Torus s))
        ∂(iid (torusKernelHaar b) : Measure (ℤ → torusKernel b))
        ∂(iid ν : Measure (PhasePath m)) ∂(β : Measure _) := by
  let η : Measure (ℤ → torusKernel b) := iid (torusKernelHaar b)
  let γ : Measure (PhasePath m) := iid ν
  let M : Measure (BackgroundSpec.Point (Fin m)) := β
  let S (p : (BackgroundSpec.Point (Fin m) × PhasePath m) × (ℤ → torusKernel b)) :
      Marked s m :=
    ((fun h => torusSection b (structuredCharacterPath d c p.1.1 h * p.1.2 h) *
      (p.2 h : Torus s)), p.1.1)
  have hS : Measurable S := by
    apply Measurable.prodMk _ measurable_fst.fst
    apply Measurable.of_eval
    intro h
    apply Measurable.mul _ (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd))
    apply (measurable_torusSection b).comp
    exact (((measurable_pi_apply h).comp (measurable_structuredPath d c)).comp measurable_fst.fst).mul
      ((measurable_pi_apply h).comp measurable_fst.snd)
  have hm : Measurable (fun p : Marked s m => wordCharacter F v p.1) :=
    (continuous_wordCharacter F v).measurable.comp measurable_fst
  change (∫ p in Prod.snd ⁻¹' A, wordCharacter F v p.1
    ∂((M.prod γ).prod η).toProbabilityMeasure.map S) = _
  rw [ProbabilityMeasure.toMeasure_map,
    setIntegral_map (measurable_snd hA) hm.aestronglyMeasurable hS.aemeasurable]
  have he : S ⁻¹' (Prod.snd ⁻¹' A) =
      (A ×ˢ (Set.univ : Set (PhasePath m))) ×ˢ (Set.univ : Set (ℤ → torusKernel b)) := by
    ext p
    simp [S]
  simp only [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk]
  rw [he, ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_univ]
  have hi : Integrable (fun p => wordCharacter F v (S p).1)
      (((M.restrict A).prod γ).prod η) :=
    Integrable.of_bound (hm.comp hS).aestronglyMeasurable 1
      (ae_of_all _ fun p => (norm_wordCharacter F v (S p).1).le)
  rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left]

theorem fibreMoments : fibreMomentsStatement := by
  intro s m L b d c β ν F A hA
  constructor
  · intro u
    rw [fibre_integral b d c β ν _ _ A hA]
    apply setIntegral_congr_fun hA
    intro x _
    have hinner (g : PhasePath m) :
        (∫ z, wordCharacter F (fun h => latticeRowMap b (u h))
          (fun h => torusSection b (structuredCharacterPath d c x h * g h) * (z h : Torus s))
          ∂(iid (torusKernelHaar b) : Measure (ℤ → torusKernel b))) =
          ∏ h ∈ F, (torusCharacter (u h) (structuredCharacterPath d c x h * g h) : ℂ) := by
      have hp := project_sampleWord b (ComplexShiftLimits.canonicalTorusSection b)
        (fun h => structuredCharacterPath d c x h * g h)
      simp only [ComplexShiftLimits.LatticeLiftSpec.wordCharacter,
        ComplexShiftLimits.torusCharacter_latticeRowMap]
      have he (z : ℤ → torusKernel b) (h : ℤ) :
          torusProjection b (torusSection b (structuredCharacterPath d c x h * g h) * (z h : Torus s))
            = structuredCharacterPath d c x h * g h := congrFun (hp z) h
      simp only [he, integral_const, probReal_univ, one_smul]
    simp_rw [hinner]
    rw [iid_integral_prod ν F (fun h z => (torusCharacter (u h)
      (structuredCharacterPath d c x h * z) : ℂ))]
    · apply Finset.prod_congr rfl
      intro h _
      simp_rw [character_mul, Circle.coe_mul, integral_const_mul]
    · intro h
      have hc : Continuous (fun z : Torus m => torusCharacter (u h) z) :=
        continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (u h i)
      exact (continuous_subtype_val.comp hc).measurable.comp
        (measurable_const.mul (measurable_id : Measurable (id : Torus m → Torus m)))
  · rintro v ⟨h, hh, hv⟩
    rw [fibre_integral b d c β ν _ _ A hA]
    have hzero (x : BackgroundSpec.Point (Fin m)) (g : PhasePath m) :
        (∫ z, wordCharacter F v
          (fun j => torusSection b (structuredCharacterPath d c x j * g j) * (z j : Torus s))
          ∂(iid (torusKernelHaar b) : Measure (ℤ → torusKernel b))) = 0 := by
      let w : PhasePath m := fun j => structuredCharacterPath d c x j * g j
      have h := fibreMoment_zero b w F v hh hv
      rw [liftKernel_eq_map, integral_map (measurable_sampleWord b _ w).aemeasurable
        (continuous_wordCharacter F v).aestronglyMeasurable] at h
      exact h
    simp_rw [hzero, integral_zero]


private def forgetFrequencies {s m : ℕ} (p : Marked s m) : ResidueSpecs.profiniteIntValue × ℝ × PhasePath s :=
  (p.2.1, p.2.2.1, p.1)

private theorem continuous_forgetFrequencies {s m : ℕ} :
    Continuous (@forgetFrequencies s m) :=
  continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk continuous_fst)

private def splitMark {s m : ℕ} (p : InadmissibleSpec.JointPoint (Fin s) (Fin m)) :
    Marked s m := ((fun h => (p.2.2 h).1), InadmissibleSpec.background p)

private theorem continuous_splitMark {s m : ℕ} : Continuous (@splitMark s m) := by
  apply Continuous.prodMk
  · exact continuous_pi fun h => ((continuous_apply h).comp continuous_snd.snd).fst
  · exact continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_pi fun h => ((continuous_apply h).comp continuous_snd.snd).snd))

open private map_map from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract

private theorem empirical_forgetFrequencies {s m : ℕ} (N : ℕ+) (f : Fin s → CoreSpec.CompletePhase)
    (t : Fin m → ℝ) :
    (basisMarkedEmpirical N f t).map forgetFrequencies =
      ShiftLawSpec.markedEmpiricalLaw (1 : Torus s) (fun n i => f i n) N := by
  unfold basisMarkedEmpirical ShiftLawSpec.markedEmpiricalLaw
  change ((ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw _ N).map (@splitMark s m)).map _ = _
  rw [map_map _ continuous_splitMark.measurable continuous_forgetFrequencies.measurable]
  unfold ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
  rw [map_map _ (measurable_of_countable _) (continuous_forgetFrequencies.comp continuous_splitMark).measurable]
  congr 1
  funext n
  dsimp only [Function.comp_apply, splitMark, forgetFrequencies, InadmissibleSpec.background]
  congr 2
  funext h i
  change (f i).circleExtend ((n : ℤ) + h) =
    CoreSpec.signedExtension (1 : Torus s) (fun n i => f i n) ((n : ℤ) + h) i
  by_cases hh : 0 < (n : ℤ) + h
  · simp [ShiftLimits.Phase.circleExtend, CoreSpec.signedExtension, hh]
  · simp [ShiftLimits.Phase.circleExtend, CoreSpec.signedExtension, hh,
      Int.toNat_of_nonpos (le_of_not_gt hh), ShiftLimits.Phase.zero_apply]

private theorem everyMarkedLimit_of_determines (identify : determinesFibreLawStatement) :
    everyMarkedLimitStatement := by
  intro hI hR s N f default μ hμ
  obtain ⟨θ, hθ, hN, hconv⟩ :=
    (Extract.markedDefaultIndependent default (1 : Torus s) (fun j n i => f j i n) N μ).mp hμ
  obtain ⟨ψ, hψ, hst⟩ := stabilizeComparisonTests (N ∘ θ) (f ∘ θ)
  let α := θ ∘ ψ
  have hα : StrictMono α := hθ.comp hψ
  obtain ⟨Γ, hΓ⟩ := admissibleSubgroup (N ∘ α) (f ∘ α)
  let L : Submodule ℤ (ExponentVector s) := AddSubgroup.toIntSubmodule
    (Γ.comap (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin s)).symm.toAddEquiv.toAddMonoidHom)
  have hL : IsAdmissibleLattice (N ∘ α) (f ∘ α) L := by
    intro v
    change Finsupp.equivFunOnFinite.symm v ∈ (Γ : Set _) ↔ _
    rw [hΓ]
  obtain ⟨m, ⟨b⟩⟩ := ComplexShiftLimits.finiteLatticeBasis L
  obtain ⟨φ, d, c, β, ν, hφ, hdat, hrules⟩ :=
    extractBasisData b (N ∘ α) (f ∘ α) ((hN.comp hψ.tendsto_atTop)) hst hL
  refine ⟨α ∘ φ, m, L, b, d, c, β, ν, hα.comp hφ, hdat, hrules, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (identify hI hR b _ _ d c β ν hdat) continuous_forgetFrequencies
  simp only [empirical_forgetFrequencies, Function.comp_apply] at hm
  exact tendsto_nhds_unique hm ((hconv.comp hψ.tendsto_atTop).comp hφ.tendsto_atTop)


private def projectedSample {m : ℕ} (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (p : BackgroundSpec.Point (Fin m) × PhasePath m) :
    PhasePath m × BackgroundSpec.Point (Fin m) :=
  (structuredCharacterPath d c p.1 * p.2, p.1)

private theorem measurable_projectedSample {m : ℕ}
    (d : Fin m → CharacterComparison) (c : Fin m → Circle) :
    Measurable (projectedSample d c) :=
  (((measurable_structuredPath d c).comp measurable_fst).mul measurable_snd).prodMk measurable_fst

/-- On the admissible lattice it suffices to know the joint law of the basis projection
and the entire background. Cancellation off the lattice determines the remaining law. -/
theorem reconstructFromProjection {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m))
    (μ : ProbabilityMeasure (Marked s m))
    (hproj : (μ : Measure (Marked s m)).map (fun p => (projectWord b p.1, p.2)) =
      ((β : Measure _).prod (iid ν : Measure (PhasePath m))).map (projectedSample d c))
    (hvan : ∀ (F : Finset ℤ) (v : ℤ → ExponentVector s), (∃ h ∈ F, v h ∉ L) →
      ∀ (A : Set (BackgroundSpec.Point (Fin m))), MeasurableSet A →
      (∫ p in Prod.snd ⁻¹' A, wordCharacter F v p.1 ∂(μ : Measure (Marked s m))) = 0) :
    μ = prescribedLaw b d c β ν := by
  let σ := torusSection b
  have hσ := ComplexShiftLimits.canonicalTorusSection b
  have htag := ComplexShiftLimits.weightedTorusLiftTagLaw b hσ μ hvan
  let rebuild (p : (PhasePath m × BackgroundSpec.Point (Fin m)) × (ℤ → torusKernel b)) :
      Marked s m := ((fun h => σ (p.1.1 h) * (p.2 h : Torus s)), p.1.2)
  have hr : Measurable rebuild := by
    apply Measurable.prodMk _ measurable_fst.snd
    apply Measurable.of_eval
    intro h
    exact (hσ.1.comp ((measurable_pi_apply h).comp measurable_fst.fst)).mul
      (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd))
  have htagmap : Measurable (fun p : Marked s m => ((projectWord b p.1, p.2),
      ComplexShiftLimits.LatticeLiftSpec.tagWord b σ hσ p.1)) :=
    (((ComplexShiftLimits.LatticeLiftSpec.measurable_projectWord b).comp measurable_fst).prodMk measurable_snd).prodMk
      ((by exact measurable_tagWord b hσ : Measurable (ComplexShiftLimits.LatticeLiftSpec.tagWord b σ hσ)).comp
      measurable_fst)
  have he : rebuild ∘ (fun p : Marked s m => ((projectWord b p.1, p.2),
      ComplexShiftLimits.LatticeLiftSpec.tagWord b σ hσ p.1)) = id := by
    funext p
    dsimp only [rebuild, Function.comp_apply, id_eq]
    congr 1
    funext h
    change σ (projectWord b p.1 h) * ((σ (projectWord b p.1 h))⁻¹ * p.1 h) = _
    exact mul_inv_cancel_left _ _
  apply ProbabilityMeasure.toMeasure_injective
  have h := congrArg (fun a : Measure _ => a.map rebuild) htag
  rw [Measure.map_map hr htagmap, he, Measure.map_id, hproj] at h
  rw [h]
  change (((((β : Measure _).prod (iid ν : Measure (PhasePath m))).map
    (projectedSample d c)).prod (iid (torusKernelHaar b) : Measure (ℤ → torusKernel b))).map
    rebuild) = _
  rw [← Measure.map_id (μ := (iid (torusKernelHaar b) : Measure (ℤ → torusKernel b))),
    Measure.map_prod_map _ _ (measurable_projectedSample d c) measurable_id,
    Measure.map_map hr ((measurable_projectedSample d c).prodMap measurable_id)]
  let X := (BackgroundSpec.Point (Fin m) × PhasePath m) × (ℤ → torusKernel b)
  let η : ProbabilityMeasure X :=
    ⟨((β : Measure _).prod (iid ν : Measure (PhasePath m))).prod
      (iid (torusKernelHaar b) : Measure (ℤ → torusKernel b)), inferInstance⟩
  change _ = ((η.map (rebuild ∘ Prod.map (projectedSample d c) id)) : Measure (Marked s m))
  rw [ProbabilityMeasure.toMeasure_map]
  rfl


open private measurable_from_completion map_completion_restrict from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CompletedLaws

private theorem setIntegral_eq_zero_of_condExp {Ω A : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → A) (hY : Measurable Y)
    (g : Ω → ℂ) (hg : Measurable g) (hgi : Integrable g P)
    (hzero : P.completion[g | ComplexShiftLimits.EntropySpec.completedField P
      (MeasurableSpace.comap Y inferInstance)] =ᵐ[P.completion] 0)
    (S : Set A) (hS : MeasurableSet S) :
    (∫ x in Y ⁻¹' S, g x ∂P) = 0 := by
  let M := @NullMeasurableSpace.instMeasurableSpace Ω mΩ P
  let Pc : @Measure Ω M := P.completion
  let B := ComplexShiftLimits.EntropySpec.completedField P (MeasurableSpace.comap Y inferInstance)
  letI : MeasurableSpace Ω := mΩ
  have hB : B ≤ M := fun _ ⟨s, hs, he⟩ => ⟨s, hY.comap_le s hs, he⟩
  have hM : mΩ ≤ M := fun _ h => h.nullMeasurableSet
  have ht : Pc.trim hM = P := by
    exact @Measure.ext Ω mΩ _ _ fun _ hs => trim_measurableSet_eq hM hs
  have hgc : Integrable g Pc := integrable_of_integrable_trim hM (ht ▸ hgi)
  have : IsFiniteMeasure Pc := ⟨measure_lt_top P Set.univ⟩
  have : SigmaFinite (Pc.trim hB) := (isFiniteMeasure_trim (μ := Pc) hB).toSigmaFinite
  have hBs : MeasurableSet[B] (Y ⁻¹' S) :=
    ⟨Y ⁻¹' S, ⟨S, hS, rfl⟩, EventuallyEq.rfl⟩
  calc
    _ = ∫ x, g x ∂(@Measure.map (NullMeasurableSpace Ω P) Ω _ mΩ id
        (Pc.restrict (Y ⁻¹' S))) := (congrArg (fun Q : @Measure Ω mΩ => ∫ x, g x ∂Q)
          (map_completion_restrict P (hY hS))).symm
    _ = ∫ x in Y ⁻¹' S, g x ∂Pc :=
      integral_map (measurable_from_completion P).aemeasurable hg.aestronglyMeasurable
    _ = ∫ x in Y ⁻¹' S, Pc[g | B] x ∂Pc := (setIntegral_condExp hB hgc hBs).symm
    _ = 0 := (integral_congr_ae (ae_restrict_le hzero)).trans (integral_zero _ _)

private theorem arithmeticOffLattice {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase) (t : ℕ → Fin m → ℝ)
    (μ : ProbabilityMeasure (InadmissibleSpec.JointPoint (Fin s) (Fin m)))
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate)
    (hst : StabilizedComparisonTests N f) (hL : IsAdmissibleLattice N f L)
    (ht : BackgroundSpec.HasPolynomialFrequencyGrowth N t)
    (hlim : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
        (InadmissibleSpec.jointRow (f j) (t j)) (N j)) μ)
    (F : Finset ℤ) (v : ℤ → ExponentVector s) (hv : ∃ h ∈ F, v h ∉ L)
    (A : Set (BackgroundSpec.Point (Fin m))) (hA : MeasurableSet A) :
    (∫ p in Prod.snd ⁻¹' A, wordCharacter F v p.1
      ∂(μ.map splitMark : Measure (Marked s m))) = 0 := by
  classical
  let e := F.equivFin.symm
  let h (i : Fin F.card) : ℤ := e i
  let a (i : Fin F.card) : CharacterExponent (Fin s) := Finsupp.equivFunOnFinite.symm (v (h i))
  have hh : Function.Injective h := Subtype.val_injective.comp e.injective
  have ha : ∃ i, a i ∉ admissibleExponents N f := by
    obtain ⟨j, hj, hnj⟩ := hv
    refine ⟨F.equivFin ⟨j, hj⟩, ?_⟩
    simpa [a, h, e] using fun hj' => hnj ((hL (v j)).mpr hj')
  have hz := inadmissibleConditionalMoment N f t μ hI hst ht hlim _ h a hh ha
  have he (p : InadmissibleSpec.JointPoint (Fin s) (Fin m)) :
      InadmissibleSpec.moment h a p = wordCharacter F v (splitMark p).1 := by
    simp only [InadmissibleSpec.moment, a, monomial_eq_character, h, splitMark,
      ComplexShiftLimits.LatticeLiftSpec.wordCharacter, ← Finset.prod_coe_sort F]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  have hw : Measurable (fun p : Marked s m => wordCharacter F v p.1) :=
    (continuous_wordCharacter F v).measurable.comp measurable_fst
  have hg : Measurable (InadmissibleSpec.moment (J := Fin m) h a) := by
    have heq : InadmissibleSpec.moment (J := Fin m) h a = (fun p => wordCharacter F v p.1) ∘ splitMark :=
      funext he
    rw [heq]
    exact hw.comp continuous_splitMark.measurable
  have hgi : Integrable (InadmissibleSpec.moment (J := Fin m) h a) (μ : Measure _) := by
    refine Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    rw [he]
    exact (norm_wordCharacter F v (splitMark p).1).le
  have hY : Measurable (@InadmissibleSpec.background (Fin s) (Fin m)) :=
    continuous_splitMark.measurable.snd
  rw [ProbabilityMeasure.toMeasure_map, setIntegral_map (measurable_snd hA)
    hw.aestronglyMeasurable (continuous_splitMark (s := s) (m := m)).measurable.aemeasurable]
  change (∫ p in InadmissibleSpec.background ⁻¹' A, wordCharacter F v (splitMark p).1
    ∂(μ : Measure _)) = 0
  simpa only [he] using setIntegral_eq_zero_of_condExp (μ : Measure _)
    InadmissibleSpec.background hY (InadmissibleSpec.moment h a) hg hgi hz A hA


private abbrev JointSample (s m : ℕ) := StabilizeSpec.JointPoint (Fin s) (Fin m) Unit

private def empiricalSample {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase)
    (d : Fin m → CharacterComparison) (j : ℕ) : ProbabilityMeasure (JointSample s m) :=
  StabilizeSpec.jointSampleLaw (N j) (f j) (basisExponent b) d j (fun _ => ())

private theorem circleExtend_eq_signed (g : CoreSpec.CompletePhase) (n : ℤ) :
    g.circleExtend n = CoreSpec.signedExtension 1 (fun k => g k) n := by
  by_cases hn : 0 < n
  · simp [ShiftLimits.Phase.circleExtend, CoreSpec.signedExtension, hn]
  · simp [ShiftLimits.Phase.circleExtend, CoreSpec.signedExtension, hn,
      Int.toNat_of_nonpos (le_of_not_gt hn)]

private def joinResidual {s m : ℕ} (p : JointSample s m) :
    ShiftLawSpec.Path (Torus m × BackgroundSpec.Site (Fin m)) :=
  fun h => (p.2.1.2 h, BackgroundSpec.expandBackground p.1 h)

private theorem continuous_joinResidual {s m : ℕ} : Continuous (@joinResidual s m) :=
  continuous_pi fun h =>
    ((continuous_apply h).comp continuous_snd.fst.snd).prodMk
      ((continuous_apply h).comp (continuousExpandBackground.comp continuous_fst))

open private jointSampleLaw_background residual_site_moment prefixAverage_divisor
  quotient_bounds from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Stabilize
open ShiftLimits.ProcessSpec (empiricalLaw marginal Stationary shift
  firstProcessMarginal secondProcessMarginal IsStationaryJoining₂)
open ComplexShiftLimits.BackgroundJoiningSpec (markedShift)

private theorem residualProduct {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase)
    (d : Fin m → CharacterComparison) (c : Fin m → Circle) (β : BackgroundSpec.Law (Fin m))
    (ν : ProbabilityMeasure (Torus m)) (μ₀ : ProbabilityMeasure (JointSample s m))
    (hR : APhaseEstimatesSpec.PhaseResidualFactorization)
    (hd : HasBasisData b N f d c β ν)
    (hlim : Tendsto (empiricalSample b N f d) atTop (𝓝 μ₀)) :
    (μ₀ : Measure (JointSample s m)).map (fun p => (p.1, p.2.1.2)) =
      (β : Measure (BackgroundSpec.Point (Fin m))).prod (iid ν : Measure (PhasePath m)) := by
  obtain ⟨_, _, hcomp, _, hbg, hν⟩ := hd
  have hN := hbg.2.1
  let g := residualRow b f d
  let ρ : ShiftLawSpec.ProcessLaw (Torus m) := μ₀.map (fun p => p.2.1.2)
  let J := μ₀.map joinResidual
  let B := BackgroundSpec.expandedBackgroundLaw β
  have hβ : μ₀.map Prod.fst = β := by
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst
    simp only [empiricalSample, jointSampleLaw_background] at hh
    exact tendsto_nhds_unique hh hbg.2.2
  have hρ : ShiftLawSpec.IsJointShiftLimit 1 (fun j i n => g j i n) N ρ := by
    refine ⟨id, strictMono_id, hN, ?_⟩
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
      (continuous_snd.fst.snd : Continuous (fun p : JointSample s m => p.2.1.2))
    refine hh.congr fun j => ?_
    unfold empiricalSample StabilizeSpec.jointSampleLaw
    rw [map_map _ (measurable_of_countable _) measurable_snd.fst.snd]
    unfold ShiftLawSpec.jointEmpiricalLaw ShiftLawSpec.ordinaryEmpiricalLaw empiricalLaw
    congr 1
    funext n h i
    by_cases hn : 0 < (n : ℤ) + h <;>
      simp [ShiftLimits.ProcessSpec.shiftedRow, CoreSpec.signedExtension, hn, g, residualRow,
        CharacterDataSpec.residualPhase, CharacterDataSpec.comparisonQuotient]
  have hg (i : Fin m) := (quotient_bounds N (fun j => characterMonomial (f j) (basisExponent b i))
    (d i) hN (hcomp i).1).2
  have hp i : ShiftLimits.Phase.PrimeConvergence (fun j => g j i) :=
    fun p hp => (hg i).1 ⟨p, hp⟩
  have hb i : ShiftLimits.Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) (fun j => g j i) := by
    obtain ⟨B, hB⟩ := (hg i).2
    exact ⟨B, fun j => hB j⟩
  have hsite : marginal 0 ρ = ν := by
    apply finiteResidualLawUnique
    intro u
    let v : ExponentVector m := Finsupp.equivFunOnFinite u
    have hv : Finsupp.equivFunOnFinite.symm v = u := Equiv.symm_apply_apply _ _
    have ht : Continuous (fun z : Torus m => torusCharacter v z) :=
      continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (v i)
    have hc : Continuous (fun z : Torus m => (torusCharacter v z : ℂ)) :=
      continuous_subtype_val.comp ht
    let site (p : JointSample s m) := p.2.1.2 0
    have hs : Continuous site := (continuous_apply _).comp continuous_snd.fst.snd
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hs
    have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hh
      (BoundedContinuousFunction.mkOfCompact ⟨fun z => (torusCharacter v z : ℂ), hc⟩)
    have he j : (∫ z, (torusCharacter v z : ℂ)
        ∂((empiricalSample b N f d j).map site : Measure (Torus m))) =
        CharacterMeansSpec.divisorMean (fun i n => g j i n) v (N j) := by
      have h := residual_site_moment (N j) (f j) (basisExponent b) d j (fun _ => ()) u
      rw [← hv, prefixAverage_divisor] at h
      simp only [monomial_eq_character] at h
      unfold CharacterMeansSpec.divisorMean
      convert h using 1
      · rfl
      apply congrArg (fun x : ℂ => x / ((N j : ℕ) : ℂ))
      apply Finset.sum_congr rfl
      intro k _
      congr 2
      funext n
      exact finiteMonomial_eq_character v _
    change Tendsto (fun j => ∫ z, (torusCharacter v z : ℂ)
        ∂((empiricalSample b N f d j).map site : Measure (Torus m))) atTop
      (𝓝 (∫ z, (torusCharacter v z : ℂ) ∂(μ₀.map site : Measure (Torus m)))) at hw
    simp only [he] at hw
    have heq := tendsto_nhds_unique hw (hν v)
    change (∫ z, (↑(characterMonomial z u : Circle) : ℂ) ∂(marginal 0 ρ : Measure (Torus m))) = _
    rw [← hv]
    simp only [monomial_eq_character]
    change (∫ z, (torusCharacter v z : ℂ) ∂(ρ.map (fun z => z 0) : Measure (Torus m))) = _
    rwa [map_map _ measurable_snd.fst.snd (measurable_pi_apply 0)]
  -- Stationarity comes from the common residual and frequency row, with the two marks retained.
  let pack (p : JointSample s m) : ResidueSpecs.profiniteIntValue × ℝ ×
      ShiftLawSpec.Path (Torus m × Torus m) :=
    (p.1.1, p.1.2.1, fun h => (p.2.1.2 h, p.1.2.2 h))
  have hpack : Continuous pack := continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
    (continuous_pi fun h => ((continuous_apply h).comp continuous_snd.fst.snd).prodMk
      ((continuous_apply h).comp continuous_fst.snd.snd)))
  let a (j : ℕ) (n : ℤ) : Torus m × Torus m :=
    ((fun i => (g j i).circleExtend n), fun i => BackgroundSpec.frequencyPhase (frequencies d j i) n)
  have hemp j : (empiricalSample b N f d j).map pack =
      ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw (a j) (N j) := by
    unfold empiricalSample StabilizeSpec.jointSampleLaw ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
    rw [map_map _ (measurable_of_countable _) hpack.measurable]
    congr 1
    funext n
    dsimp only [Function.comp_apply, pack, a, ShiftLimits.ProcessSpec.shiftedRow]
    congr 2
    funext h
    congr 1
    funext i
    rw [circleExtend_eq_signed]
    rfl
  have hplim : ComplexShiftLimits.ShiftSpec.IsMarkedShiftLimitAlong a N (μ₀.map pack) := by
    refine ⟨hN, ?_⟩
    rw [← funext hemp]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hpack
  have hstat := ComplexShiftLimits.BackgroundJoining.markedStationary a N _ hplim
  let expand (p : ResidueSpecs.profiniteIntValue × ℝ × ShiftLawSpec.Path (Torus m × Torus m)) :
      ShiftLawSpec.Path (Torus m × BackgroundSpec.Site (Fin m)) :=
    fun h => ((p.2.2 h).1, BackgroundSpec.expandBackground
      (p.1, p.2.1, fun k => (p.2.2 k).2) h)
  have hex : Measurable expand := by
    apply Measurable.of_eval
    intro h
    exact ((measurable_pi_apply h).comp measurable_snd.snd).fst.prodMk
      ((measurable_pi_apply h).comp (measurableExpandBackground.comp (measurable_fst.prodMk
        (measurable_snd.fst.prodMk (Measurable.of_eval fun k =>
          ((measurable_pi_apply k).comp measurable_snd.snd).snd)))))
  have hmarked : Measurable (markedShift (A := Torus m × Torus m)) :=
    ((continuous_id.add continuous_const).measurable.comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk (ShiftLimits.measurable_shift.comp measurable_snd.snd))
  have hcomm : shift ∘ expand = expand ∘ markedShift := by
    funext p h
    have herr := congrFun (expandBackgroundShift (p.1, p.2.1, fun k => (p.2.2 k).2)) h
    exact Prod.ext rfl herr.symm
  have hjoin : IsStationaryJoining₂ J ρ B := by
    refine ⟨?_, ?_, ?_⟩
    · have hJ : J = (μ₀.map pack).map expand := (map_map _ hpack.measurable hex).symm
      change J.map shift = J
      rw [hJ, map_map _ hex ShiftLimits.measurable_shift, hcomm, ← map_map _ hmarked hex, hstat]
    · unfold firstProcessMarginal J
      rw [map_map _ continuous_joinResidual.measurable
        (Measurable.of_eval fun h => (measurable_pi_apply h).fst)]
      rfl
    · unfold secondProcessMarginal J B BackgroundSpec.expandedBackgroundLaw
      rw [← hβ, map_map _ continuous_joinResidual.measurable
        (Measurable.of_eval fun h => (measurable_pi_apply h).snd),
        map_map _ measurable_fst measurableExpandBackground]
      rfl
  have hI := residualZeroEntropyIndependence hR N (fun j i => g j i) 1 ρ B J hp hb hρ hjoin
    (BackgroundEntropy.entropyZero β ⟨N, frequencies d, hbg⟩)
  have hIID := residualShiftLimitIID hR N (fun j i => g j i) 1 ρ hp hb hρ
  rw [hsite] at hIID
  let readBack (x : ShiftLawSpec.Path (BackgroundSpec.Site (Fin m))) :
      BackgroundSpec.Point (Fin m) := ((x 0).1, (x 0).2.1, fun h => (x h).2.2)
  have hread : Measurable readBack := (measurable_pi_apply 0).fst.prodMk
    ((measurable_pi_apply 0).snd.fst.prodMk (Measurable.of_eval fun h => (measurable_pi_apply h).snd.snd))
  have hback (x : BackgroundSpec.Point (Fin m)) : readBack (BackgroundSpec.expandBackground x) = x := by
    rcases x with ⟨z, u, T⟩
    simp [readBack, BackgroundSpec.expandBackground, ResidueSpecs.translateValue, ResidueSpecs.diagonalValue]
  have hpull := congrArg (fun μ : Measure (PhasePath m × ShiftLawSpec.Path
    (BackgroundSpec.Site (Fin m))) => μ.map (fun p => (readBack p.2, p.1))) hI
  have hreadPair : Measurable (fun p : PhasePath m × ShiftLawSpec.Path (BackgroundSpec.Site (Fin m)) =>
      (readBack p.2, p.1)) := (hread.comp measurable_snd).prodMk measurable_fst
  have hsplit : Measurable (fun x : ShiftLawSpec.Path (Torus m × BackgroundSpec.Site (Fin m)) =>
      (fun h => (x h).1, fun h => (x h).2)) :=
    (Measurable.of_eval fun h => (measurable_pi_apply h).fst).prodMk
      (Measurable.of_eval fun h => (measurable_pi_apply h).snd)
  rw [Measure.map_map hreadPair hsplit] at hpull
  rw [hIID] at hpull
  have hswap : ((B : Measure (ShiftLawSpec.Path (BackgroundSpec.Site (Fin m)))).prod
      (iid ν : Measure (PhasePath m))).map Prod.swap =
      (iid ν : Measure (PhasePath m)).prod (B : Measure _) := Measure.prod_swap
  rw [← hswap, Measure.map_map hreadPair measurable_swap] at hpull
  change _ = ((B : Measure _).prod (iid ν : Measure (PhasePath m))).map
    (Prod.map readBack id) at hpull
  rw [← Measure.map_prod_map _ _ hread measurable_id, Measure.map_id] at hpull
  have he : readBack ∘ BackgroundSpec.expandBackground = id := funext hback
  have hB : (B : Measure (ShiftLawSpec.Path (BackgroundSpec.Site (Fin m)))).map readBack =
      (β : Measure (BackgroundSpec.Point (Fin m))) := by
    change ((β : Measure _).map BackgroundSpec.expandBackground).map readBack = _
    rw [Measure.map_map hread measurableExpandBackground, he, Measure.map_id]
  rw [hB] at hpull
  change ((μ₀ : Measure (JointSample s m)).map joinResidual).map _ = _ at hpull
  rw [Measure.map_map (hreadPair.comp hsplit) continuous_joinResidual.measurable] at hpull
  refine (Measure.map_congr (ae_of_all _ fun p => ?_)).trans hpull
  change (p.1, p.2.1.2) = (readBack (BackgroundSpec.expandBackground p.1), p.2.1.2)
  rw [hback]


open ResidueLimits (strippedResidue_division translationInvariant)
open private modulusPart_ne_zero from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
open private residueMarginal from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundEntropy

private theorem profiniteCharacter_eq_residueCharacter (q : ℕ+) (χ : DirichletCharacter ℂ (q : ℕ))
    (z : ResidueSpecs.profiniteIntValue) :
    CharacterDataSpec.profiniteCharacter q χ z = ResidueLimitsSpec.residueCharacter χ z := by
  let D := ResidueLimitsSpec.modulusPart (q : ℕ) z
  obtain ⟨y, hy, hr⟩ := strippedResidue_division (q : ℕ) z
  have hs : CharacterDataSpec.stripModulus q z = y := by
    funext p
    change ComplexShiftLimits.ResidueSpec.divideLocal p D (z p) = y p
    rw [← hy]
    change ComplexShiftLimits.ResidueSpec.divideLocal p D
      ((D : OrdinaryV89.PrimeIntegers p) * y p) = y p
    rw [mul_comm]
    exact ComplexShiftLimits.divideLocalOfMul p (modulusPart_ne_zero _ _) _
  let C (r : ZMod (q : ℕ)) : Circle :=
    if hu : IsUnit r then
      ⟨χ r, (mem_sphere_zero_iff_norm).mpr (by
        rw [← hu.unit_spec]
        exact χ.unit_norm_eq_one hu.unit)⟩
    else 1
  change C (ResidueSpecs.residueValue (q : ℕ) (CharacterDataSpec.stripModulus q z)) =
    C (ResidueLimitsSpec.strippedResidue (q : ℕ) z)
  exact congrArg C ((congrArg (ResidueSpecs.residueValue (q : ℕ)) hs).trans hr)

private theorem structured_eq_factor {m : ℕ}
    (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (hβ : BackgroundSpec.IsAllowedBackground β) :
    ∀ᵐ x ∂(β : Measure _), ∀ h i, structuredCharacterPath d c x h i =
      c i * PrimeCenterSpec.residueFactor (d i).character (d i).limitPhase x.1 h * x.2.2 h i := by
  rw [ae_all_iff]
  intro h
  rw [ae_all_iff]
  intro i
  let z (x : BackgroundSpec.Point (Fin m)) := ResidueSpecs.translateValue h x.1
  have ht : Continuous (ResidueSpecs.translateValue h) := continuous_id.add continuous_const
  have hz : Measurable z := ht.measurable.comp measurable_fst
  have hm : (β : Measure _).map z = ResidueSpecs.haarValue := by
    rw [show z = ResidueSpecs.translateValue h ∘ Prod.fst from rfl,
      ← Measure.map_map ht.measurable measurable_fst, ← ProbabilityMeasure.toMeasure_map,
      residueMarginal β hβ]
    exact (translationInvariant (ResidueSpecs.diagonalValue h)).map_eq
  have heq := characterCentredSeries_ae_eq (d i).limitPhase
  rw [← hm] at heq
  have he := (ae_map_iff hz.aemeasurable
    (measurableSet_eq_fun
      (by
        classical
        unfold characterCentredSeries CharacterDataSpec.characterCentredSeries
        split
        · exact measurable_const
        · exact ComplexShiftLimits.measurableCentredSeries _)
      (ComplexShiftLimits.measurableCentredSeries _))).mp heq
  filter_upwards [he] with x hx
  change structuredCharacterValue (d i) (c i) (z x) (x.2.2 h i) = _
  unfold structuredCharacterValue CharacterDataSpec.structuredCharacterValue PrimeCenterSpec.residueFactor
  change CharacterDataSpec.characterCentredSeries (d i).limitPhase (z x) =
    ComplexShiftLimits.ResidueSpec.centredSeries (characterPrimeAngle (d i).limitPhase) (z x) at hx
  rw [profiniteCharacter_eq_residueCharacter, hx]
  ac_rfl

private theorem integer_projection {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase)
    (d : Fin m → CharacterComparison) (j : ℕ) (i : Fin m) (n : ℤ) (hn : 0 < n) :
    torusProjection b (fun l => CoreSpec.signedExtension 1 (fun k => f j l k) n) i =
      characterCentreRotation (d i).limitPhase (N j) *
        PrimeCenterSpec.integerFactor (d i).character (d i).limitPhase (N j) n *
        BackgroundSpec.frequencyPhase (frequencies d j i) n *
        CoreSpec.signedExtension 1 (fun k => residualRow b f d j i k) n := by
  let e := basisExponent b i
  have h := congrArg (fun F : CoreSpec.CompletePhase => F n.toNat)
    (characterComparison_factorization (d i) (fun j => characterMonomial (f j) e) j)
  have hχ : CharacterPhaseSpec.twist (frequencies d j i) n.toNat =
      BackgroundSpec.frequencyPhase (frequencies d j i) n := by
    change Circle.exp (frequencies d j i * Real.log (n.toNat : ℝ)) =
      BackgroundSpec.frequencyPhase (frequencies d j i) n
    rw [BackgroundSpec.frequencyPhase, ite_eq_left hn]
    have hcast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn.le
    rw [hcast]
  have hproj : torusProjection b (fun l => f j l n.toNat) i =
      characterMonomial (fun l => f j l n.toNat) e :=
    (monomial_eq_character (b i : ExponentVector s) _).symm
  simp only [PrimeCenterSpec.integerFactor, CoreSpec.signedExtension, ite_eq_left hn]
  rw [hproj]
  change CharacterDataSpec.characterMonomial (fun l => f j l n.toNat) e = _
  rw [← characterMonomial_eval (f j) e]
  change characterMonomial (f j) e n.toNat = _
  rw [h]
  simp only [CharacterDataSpec.comparisonPhase, ShiftLimits.Phase.mul_eval]
  rw [← hχ]
  unfold residualRow frequencies
  change _ * _ * _ * _ =
    ComplexShiftLimits.ResidueSpec.centreRotation (d i).limitPhase (N j) *
      (_ * _ / ComplexShiftLimits.ResidueSpec.centreRotation (d i).limitPhase (N j)) * _ * _
  rw [mul_div_cancel]
  ac_rfl


open private measurable_centred_path from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
open private measurable_residueFactor from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeCenter

open private integral_uniformPrefix_eq_sum tendsto_of_prefix_test_bound from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

private theorem agreementInLimit {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (N : ℕ → ℕ+) (x : ℕ → ℕ → X) (μ : ProbabilityMeasure X)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hx : Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (x j)) atTop (𝓝 μ))
    (a b : X → Circle) (ha : Continuous a) (hb : Continuous b)
    (K : ℕ) (he : ∀ j n, K < n → a (x j n) = b (x j n)) :
    a =ᵐ[(μ : Measure X)] b := by
  let test : BoundedContinuousFunction (Circle × Circle) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun p => dist p.1 p.2, continuous_fst.dist continuous_snd⟩
  let g : BoundedContinuousFunction X ℝ := test.compContinuous ⟨fun p => (a p, b p), ha.prodMk hb⟩
  have hg : ∀ p, g p = dist (a p) (b p) := fun _ => rfl
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hx) g
  have hr : Tendsto (fun j => ∫ n, g (x j n) ∂(ShiftLimits.ProcessSpec.uniformPrefix (N j) : Measure ℕ))
      atTop (𝓝 (∫ p, g p ∂(μ : Measure X))) := by
    refine ht.congr fun j => ?_
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_of_countable _).aemeasurable g.continuous.aestronglyMeasurable]
  have hbound (j : ℕ) : ‖(∫ n, g (x j n)
      ∂(ShiftLimits.ProcessSpec.uniformPrefix (N j) : Measure ℕ)) - 0‖ ≤
      (K : ℝ) * ‖test‖ / (N j : ℕ) := by
    rw [sub_zero, integral_uniformPrefix_eq_sum, norm_div, Real.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      ‖∑ n ∈ Finset.range (N j : ℕ), g (x j (n + 1))‖
          ≤ ∑ n ∈ Finset.range (N j : ℕ), ‖g (x j (n + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range (N j : ℕ), if n + 1 ≤ K then ‖test‖ else 0 := by
        apply Finset.sum_le_sum
        intro n _
        split
        · exact test.norm_coe_le_norm _
        · rw [hg, he _ _ (by omega), dist_self, norm_zero]
      _ = ((min K (N j : ℕ) : ℕ) : ℝ) * ‖test‖ := by
        rw [← Finset.sum_filter]
        have heq : (Finset.range (N j : ℕ)).filter (fun n => n + 1 ≤ K) =
            Finset.range (min K (N j : ℕ)) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [heq, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      _ ≤ K * ‖test‖ := mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left K (N j : ℕ))
        (norm_nonneg _)
  have hz := tendsto_of_prefix_test_bound hN tendsto_const_nhds hbound
  have heq := tendsto_nhds_unique hr hz
  have hzero := (integral_eq_zero_iff_of_nonneg (fun p => by rw [hg]; exact dist_nonneg)
    (g.integrable (μ : Measure X))).mp heq
  filter_upwards [hzero] with p hp
  exact dist_eq_zero.mp ((hg p).symm.trans hp)

private theorem projectedLimit {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase)
    (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m))
    (μ₀ : ProbabilityMeasure (JointSample s m))
    (hd : HasBasisData b N f d c β ν)
    (hlim : Tendsto (empiricalSample b N f d) atTop (𝓝 μ₀)) :
    ∀ᵐ p ∂(μ₀ : Measure (JointSample s m)),
      projectWord b p.2.1.1 = structuredCharacterPath d c p.1 * p.2.1.2 := by
  obtain ⟨_, _, hc, hcentre, hbg, _⟩ := hd
  have hN := hbg.2.1
  have hβ : μ₀.map Prod.fst = β := by
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst
    simp only [empiricalSample, jointSampleLaw_background] at hh
    exact tendsto_nhds_unique hh hbg.2.2
  have hs := (comparisonResidualBounds N (fun j i => characterMonomial (f j) (basisExponent b i))
    d hN (fun i => (hc i).1)).1
  let row (j n : ℕ) : JointSample s m :=
    (((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / ((N j : ℕ) : ℝ),
        fun h i => BackgroundSpec.frequencyPhase (frequencies d j i) ((n : ℤ) + h)),
      ((fun h i => CoreSpec.signedExtension 1 (fun k => f j i k) ((n : ℤ) + h)),
        fun h i => CoreSpec.signedExtension 1 (fun k => residualRow b f d j i k) ((n : ℤ) + h)), ())
  have he j : (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (row j) =
      empiricalSample b N f d j := by
    rfl
  let A := (ℝ × PhasePath m) × ((PhasePath s × PhasePath m) × Unit)
  let swap (p : JointSample s m) : A × ResidueSpecs.profiniteIntValue :=
    ((p.1.2, p.2), p.1.1)
  let unswap (p : A × ResidueSpecs.profiniteIntValue) : JointSample s m :=
    ((p.2, p.1.1), p.1.2)
  have hswap : Continuous swap := (continuous_fst.snd.prodMk continuous_snd).prodMk continuous_fst.fst
  have hunswap : Continuous unswap := (continuous_snd.prodMk continuous_fst.fst).prodMk continuous_fst.snd
  let x (j n : ℕ) : A := (swap (row j n)).1
  have hx : Tendsto (fun j => (CoreSpec.uniformPrefix (N j) (N j).pos).map
      (fun n : ℕ => (x j n, (n : ResidueSpecs.profiniteIntValue)))) atTop (𝓝 (μ₀.map swap)) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hswap).congr fun j => ?_
    rw [← he j, map_map _ (measurable_of_countable _) hswap.measurable]
    rfl
  let rot (j : ℕ) (i : Fin m) := characterCentreRotation (d i).limitPhase (N j)
  have hrot : Tendsto rot atTop (𝓝 c) := tendsto_pi_nhds.mpr hcentre
  let E := Fin m → ℤ → ℝ × Circle
  let intRead (j n : ℕ) : E := fun i h =>
    (PrimeCenterSpec.centredInteger (characterPrimeAngle (d i).limitPhase) (N j) ((n : ℤ) + h),
      PrimeCenterSpec.integerFactor (d i).character (d i).limitPhase (N j) ((n : ℤ) + h))
  let locRead (z : ResidueSpecs.profiniteIntValue) : E := fun i h =>
    (PrimeCenterSpec.centredResidue (characterPrimeAngle (d i).limitPhase) z h,
      PrimeCenterSpec.residueFactor (d i).character (d i).limitPhase z h)
  let localLaw : ProbabilityMeasure ((A × ResidueSpecs.profiniteIntValue) × E) :=
    (μ₀.map swap).map (fun y => (y, locRead y.2))
  have hlocal : Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map
      (fun n => (swap (row j n), intRead j n))) atTop (𝓝 localLaw) :=
    PrimeCenter.adjoinCountable N x (μ₀.map swap) (fun i => (d i).modulus)
      (fun i => (d i).character) (fun i => (d i).limitPhase) hs hN hx
  let X := Torus m × ((A × ResidueSpecs.profiniteIntValue) × E)
  let sample (j n : ℕ) : X := (rot j, swap (row j n), intRead j n)
  let Λ : ProbabilityMeasure X := (diracProba c).prod localLaw
  have hsample : Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (sample j))
      atTop (𝓝 Λ) := by
    have h := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (((continuous_diracProba.tendsto c).comp hrot).prodMk_nhds hlocal)
    refine h.congr fun j => ?_
    change ((diracProba (rot j)).prod ((ShiftLimits.ProcessSpec.uniformPrefix (N j)).map _)) = _
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map]
    change (Measure.dirac (rot j)).prod (Measure.map _ _) = Measure.map _ _
    rw [Measure.dirac_prod, Measure.map_map measurable_prodMk_left (measurable_of_countable _)]
    rfl
  have hstruct := structured_eq_factor d c β ⟨N, frequencies d, hbg⟩
  have hstruct' : ∀ᵐ p ∂(μ₀ : Measure (JointSample s m)),
      ∀ h i, structuredCharacterPath d c p.1 h i =
        c i * PrimeCenterSpec.residueFactor (d i).character (d i).limitPhase p.1.1 h * p.1.2.2 h i := by
    rw [← hβ, ProbabilityMeasure.toMeasure_map] at hstruct
    exact (ae_map_iff measurable_fst.aemeasurable (by
      let P (h : ℤ) (i : Fin m) (x : BackgroundSpec.Point (Fin m)) : Prop :=
        structuredCharacterPath d c x h i = c i *
          PrimeCenterSpec.residueFactor (d i).character (d i).limitPhase x.1 h * x.2.2 h i
      change MeasurableSet {x | ∀ h i, P h i x}
      rw [show {x | ∀ h i, P h i x} = ⋂ h, ⋂ i, {x | P h i x} from by ext; simp]
      apply MeasurableSet.iInter
      intro h
      apply MeasurableSet.iInter
      intro i
      exact measurableSet_eq_fun (measurable_structuredSite d c h i)
        ((measurable_const.mul
          ((measurable_pi_apply h).comp ((measurable_residueFactor _ _).comp measurable_fst))).mul
          ((measurable_pi_apply i).comp ((measurable_pi_apply h).comp measurable_snd.snd))))).mp hstruct
  have hmap : ∀ᵐ p ∂(μ₀ : Measure (JointSample s m)), ∀ h i,
      projectWord b p.2.1.1 h i =
        (c i * PrimeCenterSpec.residueFactor (d i).character (d i).limitPhase p.1.1 h *
          p.1.2.2 h i) * p.2.1.2 h i := by
    rw [ae_all_iff]
    intro h
    rw [ae_all_iff]
    intro i
    let a (p : X) := torusProjection b ((unswap p.2.1).2.1.1 h) i
    let e (p : X) : Circle := p.1 i * (p.2.2 i h).2 *
      (unswap p.2.1).1.2.2 h i * (unswap p.2.1).2.1.2 h i
    have ha : Continuous a := (continuous_apply i).comp
      ((ComplexShiftLimits.continuous_torusProjection b).comp
        ((continuous_apply h).comp (hunswap.comp continuous_snd.fst).snd.fst.fst))
    have he₀ : Continuous e :=
      (((continuous_apply i).comp continuous_fst).mul
        (((continuous_apply h).comp ((continuous_apply i).comp continuous_snd.snd)).snd)).mul
        ((continuous_apply i).comp ((continuous_apply h).comp
          (hunswap.comp continuous_snd.fst).fst.snd.snd)) |>.mul
        ((continuous_apply i).comp ((continuous_apply h).comp
          (hunswap.comp continuous_snd.fst).snd.fst.snd))
    have heq := agreementInLimit N sample Λ hN hsample a e ha he₀ h.natAbs (by
      intro j n hn
      have hp : 0 < (n : ℤ) + h := by omega
      exact integer_projection b N f d j i _ hp)
    let lift (p : JointSample s m) : X := (c, swap p, locRead p.1.1)
    have hloc : Measurable locRead := by
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro k
      exact ((measurable_pi_apply k).comp (measurable_centred_path _)).prodMk
        ((measurable_pi_apply k).comp (measurable_residueFactor _ _))
    have hlift : Measurable lift := measurable_const.prodMk
      (hswap.measurable.prodMk (hloc.comp measurable_fst.fst))
    have hΛ : (Λ : Measure X) = (μ₀ : Measure (JointSample s m)).map lift := by
      change ((diracProba c).prod localLaw : Measure X) = _
      rw [ProbabilityMeasure.toMeasure_prod]
      change (Measure.dirac c).prod (localLaw : Measure ((A × ResidueSpecs.profiniteIntValue) × E)) = _
      rw [Measure.dirac_prod]
      unfold localLaw
      simp only [ProbabilityMeasure.toMeasure_map]
      let F (y : A × ResidueSpecs.profiniteIntValue) := (y, locRead y.2)
      have hF : Measurable F := measurable_id.prodMk (hloc.comp measurable_snd)
      have hC : Measurable (Prod.mk c : ((A × ResidueSpecs.profiniteIntValue) × E) → X) :=
        measurable_prodMk_left
      change Measure.map (Prod.mk c) (Measure.map F (Measure.map swap _)) = _
      rw [Measure.map_map hC hF, Measure.map_map (hC.comp hF) hswap.measurable]
      rfl
    rw [hΛ] at heq
    exact (ae_map_iff hlift.aemeasurable (measurableSet_eq_fun ha.measurable he₀.measurable)).mp heq
  filter_upwards [hmap, hstruct'] with p hp hq
  funext h i
  exact (hp h i).trans (congrArg (fun z : Circle => z * p.2.1.2 h i) (hq h i).symm)

private def pairMark {s m : ℕ} (p : JointSample s m) :
    InadmissibleSpec.JointPoint (Fin s) (Fin m) :=
  (p.1.1, p.1.2.1, fun h => (p.2.1.1 h, p.1.2.2 h))

private theorem continuous_pairMark {s m : ℕ} : Continuous (@pairMark s m) :=
  continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
    (continuous_pi fun h => ((continuous_apply h).comp continuous_snd.fst.fst).prodMk
      ((continuous_apply h).comp continuous_fst.snd.snd)))

private theorem empirical_pairMark {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase)
    (d : Fin m → CharacterComparison) (j : ℕ) :
    (empiricalSample b N f d j).map pairMark =
      ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
        (InadmissibleSpec.jointRow (f j) (frequencies d j)) (N j) := by
  unfold empiricalSample StabilizeSpec.jointSampleLaw ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
  rw [map_map _ (measurable_of_countable _) continuous_pairMark.measurable]
  congr 1
  funext n
  dsimp only [Function.comp_apply, pairMark, ShiftLimits.ProcessSpec.shiftedRow, InadmissibleSpec.jointRow]
  congr 2
  funext h
  congr 1
  funext i
  exact (circleExtend_eq_signed (f j i) _).symm

private theorem identify_jointLimit {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase)
    (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m))
    (μ₀ : ProbabilityMeasure (JointSample s m))
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate) (hR : APhaseEstimatesSpec.PhaseResidualFactorization)
    (hd : HasBasisData b N f d c β ν)
    (hlim : Tendsto (empiricalSample b N f d) atTop (𝓝 μ₀)) :
    (μ₀.map pairMark).map splitMark = prescribedLaw b d c β ν := by
  have hbg := hd.2.2.2.2.1
  have hμ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_pairMark
  simp only [empirical_pairMark] at hμ
  apply reconstructFromProjection b d c β ν
  · have hprod := residualProduct b N f d c β ν μ₀ hR hd hlim
    have he := projectedLimit b N f d c β ν μ₀ hd hlim
    have hF : Measurable (fun p : Marked s m => (projectWord b p.1, p.2)) :=
      ((ComplexShiftLimits.LatticeLiftSpec.measurable_projectWord b).comp measurable_fst).prodMk
        measurable_snd
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hF continuous_splitMark.measurable,
      Measure.map_map (hF.comp continuous_splitMark.measurable) continuous_pairMark.measurable,
      ← hprod, Measure.map_map (measurable_projectedSample d c) (measurable_fst.prodMk measurable_snd.fst.snd)]
    exact Measure.map_congr (he.mono fun p hp => Prod.ext hp rfl)
  · exact arithmeticOffLattice N f (frequencies d) (μ₀.map pairMark) hI hd.1 hd.2.1 hbg.1
      ⟨hbg.2.1, hμ⟩

private theorem basisData_subsequence {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase)
    (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m))
    (hd : HasBasisData b N f d c β ν) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    HasBasisData b (N ∘ φ) (f ∘ φ) (fun i => reindexComparison (d i) φ) c β ν := by
  obtain ⟨hst, hL, hcd, hc, hβ, hν⟩ := hd
  obtain ⟨hs, he⟩ := stabilizedTestsSubsequence N f φ hst hφ
  refine ⟨hs, ?_, reindex_family φ hφ hcd, ?_, ⟨?_, hβ.2.1.comp hφ.tendsto_atTop,
    hβ.2.2.comp hφ.tendsto_atTop⟩, ?_⟩
  · intro v
    rw [he]
    exact hL v
  · exact fun i => (hc i).comp hφ.tendsto_atTop
  · intro i
    obtain ⟨C, hC, hh⟩ := hβ.1 i
    exact ⟨C, hC, fun j => hh (φ j)⟩
  · exact fun u => (hν u).comp hφ.tendsto_atTop

open private extract_joint_sample from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Stabilize

theorem determinesFibreLaw : determinesFibreLawStatement := by
  intro hI hR s m L b N f d c β ν hd
  rw [tendsto_def]
  intro U hU
  by_contra h
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  let ρ : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩
  have hobs (j : ℕ) : (ShiftLimits.ProcessSpec.uniformPrefix (N (φ j))).map
      (fun _ : ℕ => ()) = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_const, measure_univ, one_smul]
    rfl
  have ht : Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N (φ j))).map
      (fun _ : ℕ => ())) atTop (𝓝 ρ) := by
    simpa only [hobs] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => ρ) atTop (𝓝 ρ))
  obtain ⟨ψ, μ₀, hψ, hμ, _⟩ := extract_joint_sample (N ∘ φ) (f ∘ φ) (basisExponent b)
    (fun i => reindexComparison (d i) φ) (fun _ _ => ()) ρ ht
  let η := φ ∘ ψ
  let e (i : Fin m) := reindexComparison (d i) η
  have hd' := basisData_subsequence b N f d c β ν hd η (hφ.comp hψ)
  have hlim : Tendsto (empiricalSample b (N ∘ η) (f ∘ η) e) atTop (𝓝 μ₀) := by
    exact hμ
  have he := identify_jointLimit b (N ∘ η) (f ∘ η) e c β ν μ₀ hI hR hd' hlim
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_pairMark
  have hh' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh continuous_splitMark
  rw [he] at hh'
  simp only [empirical_pairMark, e, reindexComparison,
    Function.comp_apply] at hh'
  obtain ⟨j, hj⟩ := (hh'.eventually hU).exists
  exact hbad (ψ j) hj

theorem everyMarkedLimit : everyMarkedLimitStatement :=
  everyMarkedLimit_of_determines determinesFibreLaw


open private conditionalLaw_map from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private blockSampleIdentity from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointPredictionLaw

private theorem iid_pair {A D : Type} [MeasurableSpace A] [MeasurableSpace D]
    (ν : ProbabilityMeasure A) (η : ProbabilityMeasure D) :
    ((iid ν : Measure (ℤ → A)).prod (iid η : Measure (ℤ → D))).map
      (fun p h => (p.1 h, p.2 h)) = (iid (ν.prod η) : Measure (ℤ → A × D)) := by
  let q (p : (ℤ → A) × (ℤ → D)) (h : ℤ) := (p.1 h, p.2 h)
  have hq : Measurable q := Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp measurable_fst).prodMk ((measurable_pi_apply h).comp measurable_snd)
  have he (F : Finset ℤ) :
      (((iid ν : Measure (ℤ → A)).prod (iid η : Measure (ℤ → D))).map q).map F.restrict =
        Measure.pi (fun _ : F => (ν : Measure A).prod (η : Measure D)) := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow A D F
    have hf := (measurePreserving_arrowProdEquivProdArrow A D F
      (fun _ => (ν : Measure A)) (fun _ => (η : Measure D))).symm e
    have hrA : Measurable (F.restrict : (ℤ → A) → F → A) := F.measurable_restrict
    have hrD : Measurable (F.restrict : (ℤ → D) → F → D) := F.measurable_restrict
    rw [Measure.map_map (F.measurable_restrict) hq]
    change _ = _
    rw [show F.restrict ∘ q = e.symm ∘ Prod.map F.restrict F.restrict from rfl,
      ← Measure.map_map e.symm.measurable (hrA.prodMap hrD), ← Measure.map_prod_map _ _ hrA hrD]
    change (((Measure.infinitePi (fun _ : ℤ => (ν : Measure A))).map F.restrict).prod
      ((Measure.infinitePi (fun _ : ℤ => (η : Measure D))).map F.restrict)).map e.symm = _
    rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
    exact hf.map_eq
  change (((iid ν : Measure (ℤ → A)).prod (iid η : Measure (ℤ → D))).map q) =
    Measure.infinitePi (fun _ : ℤ => (ν : Measure A).prod (η : Measure D))
  apply Measure.eq_infinitePi
  intro F t ht
  have hm : MeasurableSet (Set.univ.pi fun i : F => t i) := MeasurableSet.univ_pi fun i => ht i
  rw [show Set.pi (F : Set ℤ) t = F.restrict ⁻¹' (Set.univ.pi fun i : F => t i) from by
    ext w
    simp [Set.mem_pi, Finset.restrict]]
  rw [← Measure.map_apply (F.measurable_restrict) hm, he, Measure.pi_pi]
  exact Finset.prod_coe_sort F (fun i => ((ν : Measure A).prod (η : Measure D)) (t i))

private def sampleSite {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (x : BackgroundSpec.Site (Fin m)) (e : Torus m × torusKernel b) : Torus s :=
  torusSection b ((fun i => structuredCharacterValue (d i) (c i) x.1 (x.2.2 i)) * e.1) * e.2.val

private theorem measurable_sampleSite {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (d : Fin m → CharacterComparison) (c : Fin m → Circle) :
    Measurable (fun p : BackgroundSpec.Site (Fin m) × (Torus m × torusKernel b) =>
      sampleSite b d c p.1 p.2) := by
  unfold sampleSite
  have hf : Measurable (fun p : BackgroundSpec.Site (Fin m) × (Torus m × torusKernel b) =>
      fun i => structuredCharacterValue (d i) (c i) p.1.1 (p.1.2.2 i)) := by
    apply Measurable.of_eval
    intro i
    let input (p : BackgroundSpec.Site (Fin m) × (Torus m × torusKernel b)) :
        ResidueSpecs.profiniteIntValue × Circle := (p.1.1, p.1.2.2 i)
    have hinput : Measurable input :=
      measurable_fst.fst.prodMk ((measurable_pi_apply i).comp measurable_fst.snd.snd)
    let F (p : ResidueSpecs.profiniteIntValue × Circle) :=
      structuredCharacterValue (d i) (c i) p.1 p.2
    have hF : Measurable F := measurableStructuredCharacterValue (d i) (c i)
    change Measurable (F ∘ input)
    exact hF.comp hinput
  exact ((measurable_torusSection b).comp (hf.mul measurable_snd.fst)).mul
    (measurable_subtype_coe.comp measurable_snd.snd)

section

open ComplexShiftLimits.EntropySpec (IsConditionalLaw observedField finiteKernelProduct processEntropy)

variable {A D E : Type} [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace E]

private def sitewiseRead (F : A × D → E) (p : (ℤ → A) × (ℤ → D)) (h : ℤ) : A × E :=
  (p.1 h, F (p.1 h, p.2 h))

private theorem measurable_sitewiseRead {F : A × D → E} (hF : Measurable F) :
    Measurable (sitewiseRead F) := by
  apply Measurable.of_eval
  intro h
  exact ((measurable_pi_apply h).comp measurable_fst).prodMk
    (hF.comp (((measurable_pi_apply h).comp measurable_fst).prodMk
      ((measurable_pi_apply h).comp measurable_snd)))

private def sitewiseLaw (B : ShiftLawSpec.ProcessLaw A) (ξ : ProbabilityMeasure D) (F : A × D → E) :
    ShiftLawSpec.ProcessLaw (A × E) :=
  (B.prod (iid ξ)).map (sitewiseRead F)

private def sitewiseKernel (ξ : ProbabilityMeasure D) (F : A × D → E)
    (w : ℤ → A × E) (h : ℤ) : ProbabilityMeasure E :=
  ξ.map (fun e => F ((w h).1, e))

private theorem sitewise_firstMarginal (B : ShiftLawSpec.ProcessLaw A)
    (ξ : ProbabilityMeasure D) (F : A × D → E) (hF : Measurable F) :
    firstProcessMarginal (sitewiseLaw B ξ F) = B := by
  unfold firstProcessMarginal sitewiseLaw
  rw [map_map _ (measurable_sitewiseRead hF)
    (Measurable.of_eval fun h => (measurable_pi_apply h).fst)]
  apply ProbabilityMeasure.toMeasure_injective
  change ((B : Measure (ℤ → A)).prod (iid ξ : Measure (ℤ → D))).map Prod.fst = _
  simp

private theorem sitewise_stationary (B : ShiftLawSpec.ProcessLaw A) (hB : Stationary B)
    (ξ : ProbabilityMeasure D) (F : A × D → E) (hF : Measurable F) :
    Stationary (sitewiseLaw B ξ F) := by
  let P := sitewiseLaw B ξ F
  have hb := (ShiftLimits.stationary_iff_measurePreserving B).mp hB
  have hξ := (ShiftLimits.stationary_iff_measurePreserving (iid ξ)).mp (ShiftLimits.stationary_iid ξ)
  apply (ShiftLimits.stationary_iff_measurePreserving P).mpr
  refine ⟨ShiftLimits.measurable_shift, ?_⟩
  have hp := (hb.prod hξ).map_eq
  change (((B : Measure (ℤ → A)).prod (iid ξ : Measure (ℤ → D))).map (sitewiseRead F)).map shift = _
  rw [Measure.map_map ShiftLimits.measurable_shift (measurable_sitewiseRead hF),
    show shift ∘ sitewiseRead F = sitewiseRead F ∘ Prod.map shift shift from rfl,
    ← Measure.map_map (measurable_sitewiseRead hF) (hb.measurable.prodMap hξ.measurable), hp]
  rfl

private theorem sitewise_blockLaw (B : ShiftLawSpec.ProcessLaw A) (ξ : ProbabilityMeasure D)
    (F : A × D → E) (hF : Measurable F) (J : Finset ℤ) :
    let P : Measure (ℤ → A × E) := sitewiseLaw B ξ F
    IsConditionalLaw P (observedField P (fun w h => (w h).1) Set.univ)
      (fun w (i : J) => (w i).2) (finiteKernelProduct (sitewiseKernel ξ F) J) := by
  dsimp only
  let Q (w : ℤ → A) : ProbabilityMeasure (J → E) :=
    ⟨Measure.pi (fun i : J => (ξ.map fun e => F (w i, e) : Measure E)), inferInstance⟩
  have hm : Measurable (fun p : (ℤ → A) × (ℤ → D) => fun i : J => F (p.1 i, p.2 i)) :=
    Measurable.of_eval fun i => ((measurable_pi_apply (i : ℤ)).comp (measurable_sitewiseRead hF)).snd
  have hmap (w : ℤ → A) : ((iid ξ : Measure (ℤ → D)).map (fun p (i : J) => F (w i, p i))) =
      (Q w : Measure (J → E)) := by
    have hme (i : J) : Measurable (fun e : D => F (w i, e)) :=
      hF.comp measurable_prodMk_left
    have hm' : Measurable (fun (p : J → D) (i : J) => F (w i, p i)) :=
      Measurable.of_eval fun i => (hme i).comp (measurable_pi_apply i)
    rw [show (fun p (i : J) => F (w i, p i)) = (fun p (i : J) => F (w i, p i)) ∘
        (J.restrict : (ℤ → D) → J → D) from rfl,
      ← Measure.map_map hm' J.measurable_restrict]
    change ((Measure.infinitePi (fun _ : ℤ => (ξ : Measure D))).map J.restrict).map _ = _
    rw [Measure.infinitePi_map_restrict, Measure.pi_map_pi (fun i => (hme i).aemeasurable)]
    rfl
  have hQ : Measurable Q := by
    apply Measurable.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have he (w : ℤ → A) : (Q w : Measure (J → E)) S =
        (iid ξ : Measure (ℤ → D)) (Prod.mk w ⁻¹'
          ((fun p : (ℤ → A) × (ℤ → D) => fun i : J => F (p.1 i, p.2 i)) ⁻¹' S)) := by
      rw [← hmap w]
      exact Measure.map_apply (hm.comp (measurable_prodMk_left : Measurable
        (Prod.mk w : (ℤ → D) → (ℤ → A) × (ℤ → D)))) hS
    change Measurable (fun w => (Q w : Measure (J → E)) S)
    simp_rw [he]
    exact measurable_measure_prodMk_left (hm hS)
  exact blockSampleIdentity B (iid ξ) (sitewiseRead F) (measurable_sitewiseRead hF)
    (fun _ _ => rfl) J Q hQ hmap

private theorem sitewise_oneSiteLaw (B : ShiftLawSpec.ProcessLaw A) (ξ : ProbabilityMeasure D)
    (F : A × D → E) (hF : Measurable F) (i : ℤ) :
    let P : Measure (ℤ → A × E) := sitewiseLaw B ξ F
    IsConditionalLaw P (observedField P (fun w h => (w h).1) Set.univ)
      (fun w => (w i).2) (fun w => sitewiseKernel ξ F w i) := by
  classical
  let J : Finset ℤ := {i}
  let j : J := ⟨i, by simp [J]⟩
  have he (w : ℤ → A × E) :
      (finiteKernelProduct (sitewiseKernel ξ F) J w).map (Function.eval j) =
        sitewiseKernel ξ F w i := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (Measure.pi fun l : J => (sitewiseKernel ξ F w l : Measure E)).map (Function.eval j) = _
    simp [Measure.pi_map_eval, j]
  simpa only [Function.comp_def, Function.eval, he, j] using
    conditionalLaw_map (sitewise_blockLaw B ξ F hF J) (measurable_pi_apply j)

end

private theorem prescribed_secondMarginal {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m)) :
    secondProcessMarginal (sitewiseLaw (BackgroundSpec.expandedBackgroundLaw β) (ν.prod (torusKernelHaar b))
      (fun p => sampleSite b d c p.1 p.2)) =
      (prescribedLaw b d c β ν).map Prod.fst := by
  let A := BackgroundSpec.Site (Fin m)
  let D := Torus m × torusKernel b
  let ξ : ProbabilityMeasure D := ν.prod (torusKernelHaar b)
  let B := BackgroundSpec.expandedBackgroundLaw β
  have hV := measurable_sitewiseRead (measurable_sampleSite b d c)
  let S (p : ((BackgroundSpec.Point (Fin m) × PhasePath m) × (ℤ → torusKernel b))) :=
    (BackgroundSpec.expandBackground p.1.1, fun h => (p.1.2 h, p.2 h))
  have hS : Measurable S := (measurableExpandBackground.comp measurable_fst.fst).prodMk
    (Measurable.of_eval fun h => ((measurable_pi_apply h).comp measurable_fst.snd).prodMk
      ((measurable_pi_apply h).comp measurable_snd))
  let assoc : ((BackgroundSpec.Point (Fin m) × PhasePath m) × (ℤ → torusKernel b)) ≃ᵐ
      (BackgroundSpec.Point (Fin m) × PhasePath m × (ℤ → torusKernel b)) :=
    MeasurableEquiv.prodAssoc
  have hS' : S = Prod.map BackgroundSpec.expandBackground
      (fun (p : PhasePath m × (ℤ → torusKernel b)) h => (p.1 h, p.2 h)) ∘ assoc := rfl
  have hp : (((β : Measure _).prod (iid ν : Measure (PhasePath m))).prod
      (iid (torusKernelHaar b) : Measure (ℤ → torusKernel b))).map S =
      (B : Measure (ℤ → A)).prod (iid ξ : Measure (ℤ → D)) := by
    have hm : Measurable (fun (p : PhasePath m × (ℤ → torusKernel b)) h => (p.1 h, p.2 h)) :=
      Measurable.of_eval fun h => ((measurable_pi_apply h).comp measurable_fst).prodMk
        ((measurable_pi_apply h).comp measurable_snd)
    rw [hS', ← Measure.map_map (measurableExpandBackground.prodMap hm) assoc.measurable,
      (measurePreserving_prodAssoc _ _ _).map_eq,
      ← Measure.map_prod_map _ _ measurableExpandBackground hm, iid_pair ν (torusKernelHaar b)]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  unfold secondProcessMarginal sitewiseLaw prescribedLaw FibreLawSpec.prescribedLaw
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_map (Measurable.of_eval fun h => (measurable_pi_apply h).snd) hV,
    ← hp, Measure.map_map ((Measurable.of_eval fun h => (measurable_pi_apply h).snd).comp hV) hS]
  let X := (BackgroundSpec.Point (Fin m) × PhasePath m) × (ℤ → torusKernel b)
  let M : Measure X := ((β : Measure _).prod (iid ν : Measure (PhasePath m))).prod
    (iid (torusKernelHaar b) : Measure (ℤ → torusKernel b))
  let R (p : X) : Marked s m :=
    ((fun h => (sitewiseRead (fun p => sampleSite b d c p.1 p.2) (S p) h).2), p.1.1)
  have hR : Measurable R :=
    ((Measurable.of_eval fun h => (measurable_pi_apply h).snd).comp
      (hV.comp hS)).prodMk measurable_fst.fst
  change _ = (M.map R).map Prod.fst
  rw [Measure.map_map measurable_fst hR]
  rfl

private theorem expandedBackground_stationary {m : ℕ}
    (β : BackgroundSpec.Law (Fin m)) (hβ : BackgroundSpec.IsAllowedBackground β) :
    Stationary (BackgroundSpec.expandedBackgroundLaw β) := by
  obtain ⟨N, t, _, h⟩ := hβ
  have hs := ComplexShiftLimits.BackgroundJoining.markedStationary
    (fun j n i => BackgroundSpec.frequencyPhase (t j i) n) N β h
  have hm : Measurable (@markedShift (Torus m)) := by
    change Measurable (fun x : BackgroundSpec.Point (Fin m) =>
      (ResidueSpecs.translateValue 1 x.1, x.2.1, shift x.2.2))
    have ht : Continuous (ResidueSpecs.translateValue 1) := continuous_id.add continuous_const
    exact (ht.measurable.comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk (ShiftLimits.measurable_shift.comp measurable_snd.snd))
  change (β.map BackgroundSpec.expandBackground).map shift = _
  rw [map_map _ measurableExpandBackground ShiftLimits.measurable_shift,
    show shift ∘ BackgroundSpec.expandBackground = BackgroundSpec.expandBackground ∘ markedShift
      from funext fun x => (expandBackgroundShift x).symm,
    ← map_map _ hm measurableExpandBackground]
  exact congrArg (fun x : BackgroundSpec.Law (Fin m) => x.map BackgroundSpec.expandBackground) hs

private theorem prescribed_conditionalProduct {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m))
    (hβ : BackgroundSpec.IsAllowedBackground β) :
    ConditionalLawSpec.hasConditionalProductValue.{0,0} ((prescribedLaw b d c β ν).map Prod.fst) := by
  let A := BackgroundSpec.Site (Fin m)
  let B := BackgroundSpec.expandedBackgroundLaw β
  let ξ := ν.prod (torusKernelHaar b)
  let F (p : A × (Torus m × torusKernel b)) := sampleSite b d c p.1 p.2
  have hF : Measurable F := measurable_sampleSite b d c
  have hstat := sitewise_stationary B (expandedBackground_stationary β hβ) ξ F hF
  have hzero : ComplexShiftLimits.EntropySpec.processEntropy
      (firstProcessMarginal (sitewiseLaw B ξ F)) = 0 := by
    rw [sitewise_firstMarginal B ξ F hF]
    exact BackgroundEntropy.entropyZero β hβ
  exact ⟨A, inferInstance, inferInstance, sitewiseLaw B ξ F, sitewiseKernel ξ F,
    prescribed_secondMarginal b d c β ν, hstat, hzero,
    sitewise_oneSiteLaw B ξ F hF, sitewise_blockLaw B ξ F hF⟩

theorem fixedPhaseProduct : fixedPhaseProductStatement := by
  intro hI hR s f default N μ hμ
  obtain ⟨η, hη, he⟩ := Extract.markedExtraction default (fun _ n i => f i n) N μ hμ
  obtain ⟨φ, m, L, b, d, c, β, ν, _, hdata, _, hmark⟩ :=
    everyMarkedLimit hI hR N (fun _ => f) default η hη
  have hp := prescribed_conditionalProduct b d c β ν
    ⟨N ∘ φ, frequencies d, hdata.2.2.2.2.1⟩
  change (FibreLawSpec.prescribedLaw b d c β ν).map forgetFrequencies = η at hmark
  rw [← hmark, map_map _ continuous_forgetFrequencies.measurable measurable_snd.snd] at he
  change (prescribedLaw b d c β ν).map Prod.fst = μ at he
  exact he ▸ hp

end
end ArithmeticShiftLaws.FibreLaw
