import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_Degrees
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_Reduction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace JointGeometry.UnboundedIdeal

open BoundedIdeal BoundedIdeal.Coded BoundedIdeal.UnitCertificate
open _root_.Specs.JointGeometry.UnboundedIdeal
open MvPolynomial

theorem witness_mem_ideal : WitnessSound := by
  intro n s B f h v hw
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨v, hw.1.symm⟩

open private sum_on_indices restore_witness polynomial_eq_zero_iff from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_02

theorem bounded_search_correct : BoundedSearchCorrect := by
  intro n s E order B f h
  dsimp only
  have hzero (i : Fin s) (hi : i ∉ active f) : polynomial (f i) = 0 := by
    apply (polynomial_eq_zero_iff _).mpr
    simpa [active] using hi
  have hg (j : Fin (active f).card) : polynomial (generators f j) ≠ 0 := by
    have hj := (active f).orderEmbOfFin_mem rfl j
    simpa [active, generators, polynomial_eq_zero_iff] using hj
  have hc := solveBoundedCorrect B (generators f) h hg
  cases hx : Coded.solve B (generators f) h with
  | some x =>
    rw [hx] at hc
    have hw := restore_witness (A := active f)
      (f := fun i => polynomial (f i)) (h := polynomial h) (w := decode B (generators f) x) hc
    exact ⟨hw, witness_mem_ideal hw⟩
  | none =>
    rw [hx] at hc
    rintro ⟨v, hv⟩
    apply hc
    refine ⟨fun j => v ((active f).orderEmbOfFin rfl j), ?_, fun j => hv.2 _⟩
    change polynomial h = ∑ j : Fin (active f).card,
      v ((active f).orderEmbOfFin rfl j) * polynomial (f ((active f).orderEmbOfFin rfl j))
    rw [← sum_on_indices (A := active f) (fun i => v i * polynomial (f i)), hv.1]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [hzero i hi]).symm

theorem degree_one_failure : DegreeOneFailure := by
  dsimp only [DegreeOneFailure]
  classical
  let x : Poly ℚ 1 := X 0
  let f : Fin 2 → Poly ℚ 1 := ![x ^ 2, x ^ 2 - x]
  change (∃ v, IsWitness 2 f x v) ∧ ¬ ∃ v, IsWitness 1 f x v
  have hsquare : (x ^ 2).totalDegree = 2 := totalDegree_X_pow _ _
  have hsub : (x ^ 2 - x).totalDegree = 2 := by
    apply le_antisymm
    · have hx : x.totalDegree = 1 := totalDegree_X _
      have hb := totalDegree_sub (x ^ 2) x
      rw [hsquare, hx] at hb
      exact hb.trans (by decide)
    · let a : Fin 1 →₀ ℕ := Finsupp.single 0 2
      have hne : Finsupp.single (0 : Fin 1) 1 ≠ a := by
        intro he
        have := DFunLike.congr_fun he 0
        norm_num [a] at this
      have hm : a ∈ (x ^ 2 - x).support := by
        rw [mem_support_iff, coeff_sub]
        simp [x, coeff_X_pow, coeff_X, a, hne]
      simpa [a, Finsupp.sum_single_index] using le_totalDegree hm
  have hf (i : Fin 2) : (f i).totalDegree = 2 := by
    fin_cases i
    · exact hsquare
    · exact hsub
  constructor
  · refine ⟨![1, -1], ⟨?_, ?_⟩⟩
    · simp [Fin.sum_univ_two, f]
    · intro i _
      fin_cases i
      · simpa [f] using hsquare.le
      · change ((-1) * (x ^ 2 - x)).totalDegree ≤ 2
        rw [neg_one_mul, totalDegree_neg, hsub]
  · rintro ⟨v, hv⟩
    have hz (i : Fin 2) : v i * f i = 0 := by
      by_contra hne
      obtain ⟨hvne, hfne⟩ := mul_ne_zero_iff.mp hne
      have hb := hv.2 i hne
      rw [totalDegree_mul_of_isDomain hvne hfne, hf i] at hb
      omega
    exact (X_ne_zero (R := ℚ) (0 : Fin 1)) (by simpa only [hz, Finset.sum_const_zero] using hv.1)

theorem unit_completeness : UnitCompleteness := by
  intro k _ E n s d f hn hd hf
  constructor
  · intro h
    apply (sharpBound E f hn hd hf).mp
    rintro ⟨x, hx⟩
    obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
    have he := congrArg (aeval x) hv
    simp [map_sum, hx] at he
  · rintro ⟨v, hv⟩
    exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨v, hv.1.symm⟩

theorem representation_degree_lower_bound : RepresentationDegreeLowerBound :=
  Amplifier.finalIdealDegreeLowerBound

theorem sparse_decision_expSpaceHard : SparseDecisionHardness := by
  intro L hL
  exact Transducers.manyOneTrans (BinaryModel.boundedReplacement_expSpaceHard L hL)
    (ReplacementReduction.sparse_reduction 5)

theorem dense_decision_expSpaceHard : DenseDecisionHardness := by
  intro L hL
  exact Transducers.manyOneTrans (BinaryModel.boundedReplacement_expSpaceHard L hL)
    (ReplacementReduction.dense_reduction 5)

end JointGeometry.UnboundedIdeal
