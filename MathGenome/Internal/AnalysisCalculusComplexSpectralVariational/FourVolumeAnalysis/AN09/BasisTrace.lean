import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealDefs
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.TraceIdeals.TraceBasisCyclicity
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

noncomputable section
namespace FourVolumeAnalysis.AN09
open ExpandedFA.TraceIdeals.TraceClassDefinitions.Spec
open ExpandedFA.TraceIdeals ExpandedFA.TraceIdeals.TraceNormIdeal
open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem memSchatten_one_iff (A : H →L[ℂ] K) :
  MemSchatten 1 A ↔ IsTraceClassValue A := by
  change (1 ≤ (1 : ℝ) ∧ IsCompactOperator A ∧
    Summable (fun n => singularSequence A n ^ (1 : ℝ))) ↔ _
  simp only [le_refl, true_and, Real.rpow_one, IsTraceClassValue, compact_iff_native]

theorem schattenNorm_one (A : H →L[ℂ] K) :
  schattenNorm 1 A = TraceNormValue A := by
  change (∑' n, singularSequence A n ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) = _
  simp only [div_one, Real.rpow_one, TraceNormValue]

theorem idealTrace_basis (A : H →L[ℂ] H) {ι : Type*} (b : HilbertBasis ι ℂ H) :
  MemSchatten 1 A →
  Summable (fun i => ‖inner ℂ (b i) (A (b i))‖) ∧
  HasSum (fun i => inner ℂ (b i) (A (b i))) (idealTrace A) := by
  intro h
  exact TraceBasisCyclicity.diagonal_trace ℂ H A ((memSchatten_one_iff A).mp h) ι b

theorem idealTrace_bound (A : H →L[ℂ] H) :
  MemSchatten 1 A → ‖idealTrace A‖ ≤ schattenNorm 1 A := by
  intro h
  rw [schattenNorm_one]
  exact TraceBasisCyclicity.trace_bound ℂ H A ((memSchatten_one_iff A).mp h)

theorem idealTrace_add (A B : H →L[ℂ] H) :
  MemSchatten 1 A → MemSchatten 1 B →
  MemSchatten 1 (A + B) ∧ idealTrace (A + B) = idealTrace A + idealTrace B := by
  intro ha hb
  refine ⟨(memSchatten_one_iff _).mpr (traceClass_add A B
    ((memSchatten_one_iff A).mp ha) ((memSchatten_one_iff B).mp hb)).1, ?_⟩
  let b := chosenBasis (𝕜 := ℂ) (H := H)
  have h := ((idealTrace_basis A b ha).2.add (idealTrace_basis B b hb).2).tsum_eq
  simp only [idealTrace, Specs.idealTraceValue, TraceValue, add_apply,
    inner_add_right] at h ⊢
  exact h

theorem idealTrace_smul (c : ℂ) (A : H →L[ℂ] H) :
  MemSchatten 1 A →
  MemSchatten 1 (c • A) ∧ idealTrace (c • A) = c * idealTrace A := by
  intro ha
  refine ⟨(memSchatten_one_iff _).mpr (traceClass_smul c A
    ((memSchatten_one_iff A).mp ha)).1, ?_⟩
  simp only [idealTrace, Specs.idealTraceValue, TraceValue, smul_apply,
    inner_smul_right, tsum_mul_left]

theorem idealTrace_adjoint (A : H →L[ℂ] H) :
  MemSchatten 1 A → idealTrace A.adjoint = conj (idealTrace A) := by
  intro _
  unfold idealTrace Specs.idealTraceValue TraceValue
  rw [← Complex.star_def, tsum_star]
  apply tsum_congr
  intro i
  rw [ContinuousLinearMap.adjoint_inner_right, Complex.star_def, inner_conj_symm]

theorem idealTrace_cyclic (A : H →L[ℂ] K) (B : K →L[ℂ] H) :
  (MemSchatten 1 A ∨ MemSchatten 1 B) →
  MemSchatten 1 (B.comp A) ∧ MemSchatten 1 (A.comp B) ∧
  idealTrace (B.comp A) = idealTrace (A.comp B) := by
  intro h
  obtain ⟨hb, ha, he⟩ := TraceBasisCyclicity.rectangular_cyclicity ℂ H K A B
    (h.imp (memSchatten_one_iff A).mp (memSchatten_one_iff B).mp)
  exact ⟨(memSchatten_one_iff _).mpr hb, (memSchatten_one_iff _).mpr ha, he⟩

theorem idealTrace_rankOne (x y : H) :
  idealTrace ((innerSL ℂ y).smulRight x) = inner ℂ y x := by
  exact TraceBasisCyclicity.rankOne_trace ℂ H x y

theorem memSchatten_finiteRank (A : H →L[ℂ] K) (p : ℝ) :
  FiniteDimensional ℂ A.range → 1 ≤ p → MemSchatten p A := by
  intro hfin hp
  have hc := (finite_rank_traceClass A).1
  refine ⟨hp, (compact_iff_native A).mp hc, ?_⟩
  apply summable_of_ne_finset_zero (s := Finset.range (Module.finrank ℂ A.range))
  intro n hn
  have hz := (ExpandedFA.CompactSpectral.SingularApproximation.singular_rank_cases
    ℂ H K A hc).1 hfin (n + 1) (Nat.succ_pos n)
  change singularSequence A n ^ p = 0
  have he : singularSequence A n = 0 :=
    hz.2.mpr (Nat.lt_succ_of_le (le_of_not_gt (mt Finset.mem_range.mpr hn)))
  rw [he, Real.zero_rpow (ne_of_gt (lt_of_lt_of_le zero_lt_one hp))]

end FourVolumeAnalysis.AN09

