import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ShiftSymbol
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ShiftPolynomial
import MathGenome.Internal.FourierSobolev.P102.U4.SchwartzRestriction

noncomputable section
namespace FourVolumes.EQ01.C04_02
open Fundamental.Spec P102.U4 MvPolynomial ShiftPolynomial ShiftPolynomial.Spec
open ShiftSymbol.Spec (word TD shifted)
open scoped LineDeriv FourierTransform
variable {n : ℕ}
set_option maxHeartbeats 800000

def restrictTD : TD n →ₗ[ℂ] D n where
  toFun T := T.comp (testToSchwartzCLM n ℂ)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma restrict_deriv (T : TD n) (j : Fin n) :
    restrictTD (∂_{EuclideanSpace.single j (1 : ℝ)} T) = diff {j} (restrictTD T) := by
  ext φ
  change (∂_{EuclideanSpace.single j (1 : ℝ)} T) (testToSchwartzCLM n ℂ φ) =
    distributionPartial {j} (restrictTD T) φ
  rw [TemperedDistribution.lineDerivOp_apply_apply]
  simp [distributionPartial, testPartialWord, restrictTD, coordinateVector,
    EuclideanSpace.basisFun_apply]
  congr 1

lemma restrict_word (a : ℂ) (η : Space n) (t : ℝ) (T : TD n) (l : List (Fin n)) (c : ℂ) :
    act (restrictTD T) (shift η a t (monomial (l : Multiset (Fin n)).toFinsupp c)) =
      c • restrictTD (word a η t T l) := by
  induction l with
  | nil =>
    change act _ (shift _ _ _ (monomial (0 : Multiset (Fin n)).toFinsupp c)) = _
    rw [Multiset.toFinsupp_zero, monomial_zero', shift, aeval_C, algebraMap_eq, act_C]
    rfl
  | cons j l ih =>
    have h : (↑(j :: l) : Multiset (Fin n)) = (l : Multiset (Fin n)) + {j} := by
      rw [add_comm, Multiset.singleton_add]; rfl
    rw [h, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, monomial_add_single,
      pow_one, shift_X, ih, word, map_add, map_smul, map_smul, restrict_deriv, map_smul]
    module

lemma restrict_shift (P : Poly n) (a : ℂ) (η : Space n) (t : ℝ) (T : TD n) :
    restrictTD (shifted P a η t T) = act (restrictTD T) (shift η a t P) := by
  unfold shifted
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_smul, ← restrict_word, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]

lemma exists_shift (P : Poly n) (η : Space n) (t : ℝ) :
    ∃ U, equation P (MvPolynomial.map (starRingEnd ℂ) P) η t U := by
  obtain ⟨_, _, _, B, _, h⟩ := ShiftSymbol.solution P η t
  refine ⟨restrictTD (𝓕⁻ B), ?_⟩
  have e := congrArg restrictTD h
  rw [restrict_shift, restrict_shift] at e
  exact e

lemma top_nonzero (Q : Poly n) (h : 0 < Q.totalDegree) :
    ∃ η : Space n, topPart Q η Q.totalDegree ≠ 0 := by
  obtain ⟨η, _, he⟩ := ShiftSymbol.direction Q h
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter] at he
  exact ⟨η, he⟩

theorem malgrangeEhrenpreisComplex : Spec.complexType := by
  intro n P hp
  by_cases h : P.totalDegree = 0
  · have he := totalDegree_eq_zero_iff_eq_C.mp h
    have hc : P.coeff 0 ≠ 0 := by
      intro hz
      exact hp (he.trans (by rw [hz, map_zero]))
    refine ⟨(P.coeff 0)⁻¹ • deltaZero n ℂ, ?_⟩
    unfold IsFundamentalSolution
    rw [← act_eq]
    conv_lhs => arg 2; rw [he]
    rw [act_C, smul_inv_smul₀ hc]
  let Q := MvPolynomial.map (starRingEnd ℂ) P
  have hd : Q.totalDegree = P.totalDegree := by
    unfold Q totalDegree
    rw [support_map_of_injective P (starRingEnd ℂ).injective]
  obtain ⟨η, hn⟩ := top_nonzero Q (by rw [hd]; exact Nat.pos_of_ne_zero h)
  let t : Fin (Q.totalDegree + 1) → ℝ := fun i => i.val
  have ht : Function.Injective t := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℝ) hij)
  choose U hu using fun i => exists_shift P η (t i)
  obtain ⟨c, hc⟩ := extraction P Q η Q.totalDegree le_rfl hn t ht U hu
  exact ⟨_, hc⟩

abbrev tests (n : ℕ) (𝕜 : Type) [RCLike 𝕜] := TestSpace 𝕜 (⊤ : Spatial.Spec.Domain n)

lemma complexify_word (l : List (Fin n)) (φ : tests n ℝ) :
    testPartialWord ⊤ l (complexifyTest ⊤ φ) =
      complexifyTest ⊤ (testPartialWord ⊤ l φ) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [testPartialWord, testPartialWord, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ih]
    generalize testPartialWord ⊤ l φ = ψ
    ext x
    have h := (ψ.contDiff.differentiable (by simp)).differentiableAt (x := x)
    have hc := Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
    change lineDeriv ℝ (Complex.ofRealCLM ∘ ⇑ψ) x _ =
      Complex.ofRealCLM ((TestFunction.lineDerivCLM ℝ (coordinateVector n i) ψ : tests n ℝ) x)
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp), hc.differentiableAt.lineDeriv_eq_fderiv,
      h.lineDeriv_eq_fderiv, hc.fderiv]
    rfl

def realDist (T : D n) : WholeDist n ℝ :=
  Complex.reCLM.comp ((T.restrictScalars ℝ).comp (complexifyTest ⊤))

lemma real_partial (T : D n) (d : MultiIndex n) (φ : tests n ℝ) :
    (distributionPartial d T (complexifyTest ⊤ φ)).re =
      distributionPartial d (realDist T) φ := by
  simp only [distributionPartial, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, complexify_word]
  rw [show (-1 : ℂ) ^ d.card = ↑((-1 : ℝ) ^ d.card) by push_cast; rfl]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem malgrangeEhrenpreisReal : Spec.realType := by
  intro n P hp
  have hn : MvPolynomial.map Complex.ofRealHom P ≠ 0 := by
    rw [← map_zero (MvPolynomial.map Complex.ofRealHom)]
    exact (MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective).ne hp
  obtain ⟨T, hT⟩ := malgrangeEhrenpreisComplex _ hn
  refine ⟨realDist T, ?_⟩
  unfold IsFundamentalSolution at *
  ext φ
  have e := congrArg (fun S : D n => (S (complexifyTest ⊤ φ)).re) hT
  refine Eq.trans ?_ e
  unfold Operator
  rw [support_map_of_injective P (f := Complex.ofRealHom) Complex.ofReal_injective,
    sum_apply, sum_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [coeff_map, smul_apply, smul_apply]
  change P.coeff d * distributionPartial _ (realDist T) φ =
    ((P.coeff d : ℂ) * distributionPartial _ T (complexifyTest ⊤ φ)).re
  simp [Complex.mul_re, real_partial]

end FourVolumes.EQ01.C04_02
