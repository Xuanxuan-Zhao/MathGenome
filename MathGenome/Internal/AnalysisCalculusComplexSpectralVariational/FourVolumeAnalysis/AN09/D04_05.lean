import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Lidskii
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealBanach
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D04_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.TraceIdeals.HilbertSchmidt
import Batteries.Tactic.OpenPrivate

namespace FourVolumeAnalysis.AN09
open ExpandedFA.TraceIdeals
open ExpandedFA.TraceIdeals.HilbertSchmidtDefinitions.Spec
open ExpandedFA.TraceIdeals.TraceNormIdeal
open ContinuousLinearMap
open private adjMem from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealTests

theorem lidskiiFormula : Specs.lidskiiFormula := ⟨@lidskii, @lidskii_multiplicity⟩

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Relate the singular-value class to the column definition in D16. -/
theorem schattenTwo_iff (A : H →L[ℂ] K) :
    Specs.MemSchattenValue 2 A ↔ IsHilbertSchmidtValue A := by
  constructor
  · intro h
    have ht := (schattenHolder A.adjoint A (r := 1) le_rfl
      (by norm_num) (adjMem h).1 h).1
    let b := TraceClassDefinitions.Spec.chosenBasis (𝕜 := ℂ) (H := H)
    apply (HilbertSchmidt.finiteness_in_basis A b
      (HilbertSchmidtBasis.hilbertBasis_isBasis b)).mpr
    have hs := (idealTrace_basis _ b ht).1
    simpa only [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      norm_pow, RCLike.norm_ofReal, Real.norm_eq_abs, abs_norm] using hs
  · intro h
    refine ⟨by norm_num, (compact_iff_native A).mp (HilbertSchmidt.compactness A h), ?_⟩
    simp only [Real.rpow_two]
    exact (HilbertSchmidt.singular_norm_identity ⟨A,h⟩).1

theorem schattenTwo_norm (A : H →L[ℂ] K) (h : IsHilbertSchmidtValue A) :
    Specs.schattenNormValue 2 A = HilbertSchmidtNormValue ⟨A,h⟩ := by
  have e := (HilbertSchmidt.singular_norm_identity ⟨A,h⟩).2
  change HilbertSchmidtNormValue ⟨A,h⟩ ^ 2 = ∑' n, Specs.singularSeqValue A n ^ 2 at e
  unfold Specs.schattenNormValue
  simp only [Real.rpow_two]
  rw [← e, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_sq
  exact Real.sqrt_nonneg _

theorem schattenTwoBasis : Specs.schattenTwoBasis := by
  intro H K _ _ _ _ _ _ A ha ι b
  have h := (schattenTwo_iff A).mp ha
  have hb := HilbertSchmidtBasis.hilbertBasis_isBasis b
  rw [schattenTwo_norm A h, (HilbertSchmidt.normSquare_in_basis ⟨A,h⟩ b hb).2]
  exact ((HilbertSchmidt.finiteness_in_basis A b hb).mp h).hasSum

theorem schattenTwoHilbert : Specs.schattenTwoHilbert := by
  intro H K _ _ _ _ _ _
  obtain ⟨E, n, i, c, j, inj, ran, norm, pair⟩ :=
    HilbertSchmidt.complete_trace_hilbert_realization (𝕜 := ℂ) (H := H) (K := K)
  refine ⟨E, n, i, c, j, inj, fun A => (ran A).trans (schattenTwo_iff A).symm, ?_, ?_⟩
  · intro x
    have hx := (ran (j x)).mp ⟨x,rfl⟩
    exact (norm x hx).trans (schattenTwo_norm _ hx).symm
  · intro x y
    exact ⟨(memSchatten_one_iff _).mpr (pair y x).1, (pair y x).2⟩

end FourVolumeAnalysis.AN09
