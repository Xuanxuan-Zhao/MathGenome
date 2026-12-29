import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.OrthogonalFamily
import MathGenome.Internal.NumericalAnalysis.NumAnalysis206.Quadrature.OrthogonalPolynomial
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open MeasureTheory Polynomial NumAnalysis206.Quadrature
namespace JointExpansions.AN13

private lemma moments (I : Set ℝ) (hI : IsCompact I) (μ : Measure I) [IsFiniteMeasure μ]
    (k : ℕ) : FiniteMoment (μ.map Subtype.val) k := by
  let : CompactSpace I := isCompact_iff_compactSpace.mp hI
  have hc : Continuous (fun x : ℝ => |x| ^ k) := continuous_id.abs.pow k
  exact (integrable_map_measure hc.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mpr
    ((hc.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private lemma points {I : Set ℝ} (μ : Measure I) (h : μ.support.Infinite)
    (n : ℕ) : HasSupportPoints (μ.map Subtype.val) n := by
  have hi : (μ.map (Subtype.val : I → ℝ)).support.Infinite := by
    apply (h.image Subtype.val_injective.injOn).mono
    rintro _ ⟨x,hx,rfl⟩
    rw [(closed_support _).1]
    intro U hxU ho
    rw [Measure.map_apply measurable_subtype_coe ho.measurableSet]
    exact (Measure.mem_support_iff_forall x).mp hx _
      ((ho.preimage continuous_subtype_val).mem_nhds hxU)
  exact hi.exists_subset_card_eq (n+1)

variable (ν : Measure ℝ)

private lemma pair_comm (a b : ℝ[X]) : polyPair ν a b = polyPair ν b a := by
  simp only [polyPair, mul_comm]

private lemma pair_smul (c : ℝ) (a b : ℝ[X]) :
    polyPair ν (c • a) b = c * polyPair ν a b := by
  simp only [polyPair, eval_smul, smul_eq_mul, mul_assoc, integral_const_mul]

variable [IsFiniteMeasure ν] (hm : ∀ k, FiniteMoment ν k)
include hm in
private lemma pair_add (a b d : ℝ[X]) :
    polyPair ν (a+b) d = polyPair ν a d + polyPair ν b d := by
  have hi (x : ℝ[X]) := polynomial_products ν (x.natDegree + d.natDegree)
    (hm _) x d (by omega)
  simp only [polyPair, eval_add, add_mul, integral_add (hi a) (hi b)]

include hm in
private lemma expansion (p : Polynomial.Sequence ℝ)
    (ho : ∀ i j, polyPair ν (p i) (p j) = if i = j then 1 else 0)
    (n : ℕ) (d : ℝ[X]) (hd : d.degree < n) :
    (∑ j ∈ Finset.range n, polyPair ν d (p j) • p j) = d := by
  have hmem : d ∈ Submodule.span ℝ (p '' Set.Iio n) := by
    rw [p.span_degreeLT (fun i _ => isUnit_iff_ne_zero.mpr
      (leadingCoeff_ne_zero.mpr (p.ne_zero i))), mem_degreeLT]
    exact hd
  clear hd
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    change i < n at hi
    simp [ho, ite_smul, Finset.sum_ite_eq, hi]
  | zero => simp [polyPair]
  | add x y _ _ hx hy =>
    simp only [pair_add ν hm, add_smul, Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx =>
    simp only [pair_smul, mul_smul, ← Finset.smul_sum, hx]

private lemma monic_exists (n : ℕ) (h : FiniteMoment ν (2*n))
    (hg : (gramMatrix ν n).PosDef) : ∃ f, IsMonicOrthogonal ν n f := by
  cases n with
  | zero =>
    refine ⟨1, monic_one, natDegree_one, ?_⟩
    intro q hq
    have hz : q = 0 := degree_eq_bot.mp (WithBot.lt_coe_bot.mp hq)
    simp [hz]
  | succ k => exact (orthogonal_polynomial_exists_unique ν _ (by omega) h hg).exists

theorem orthogonalFamily : orthogonalFamilySpec := by
  intro I hI μ _ hi
  let ν : Measure ℝ := μ.map Subtype.val
  have hm : ∀ k, FiniteMoment ν k := moments I hI μ
  have hs : ∀ n, HasSupportPoints ν n := points μ hi
  have hg (n : ℕ) := (gram_support ν n (hm _)).mpr (hs n)
  choose q hq using fun n => monic_exists ν n (hm _) (hg n)
  have hd (n : ℕ) : (q n).degree = n := by
    rw [degree_eq_natDegree (hq n).1.ne_zero, (hq n).2.1]
  have hp (n : ℕ) : 0 < polyPair ν (q n) (q n) := by
    simpa only [polyPair, pow_two] using polynomial_square_positive ν n (hm _) (hg n)
      (q n) (hq n).1.ne_zero (hq n).2.1.le
  let c (n : ℕ) := (Real.sqrt (polyPair ν (q n) (q n)))⁻¹
  have hc (n : ℕ) : 0 < c n := inv_pos.mpr (Real.sqrt_pos.mpr (hp n))
  let p : Polynomial.Sequence ℝ := ⟨fun n => c n • q n, fun n => by
    rw [smul_eq_C_mul, degree_C_mul (hc n).ne', hd]⟩
  have pe (n : ℕ) : p n = c n • q n := rfl
  have lower (i j : ℕ) (h : j < i) : polyPair ν (q i) (p j) = 0 :=
    (hq i).2.2 _ (by rw [p.degree_eq, Nat.cast_lt]; exact h)
  have ho (i j : ℕ) : polyPair ν (p i) (p j) = if i = j then 1 else 0 := by
    split_ifs with h
    · subst j
      rw [pe, pair_smul, pair_comm, pair_smul, ← mul_assoc, ← sq]
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt (hp i).le, inv_mul_cancel₀ (hp i).ne']
    · rcases lt_or_gt_of_ne h with h | h
      · rw [pair_comm, pe j, pair_smul, lower j i h, mul_zero]
      · rw [pe i, pair_smul, lower i j h, mul_zero]
  refine ⟨hm, hs, p, p.degree_eq, ?_, ho, ?_, ?_, ?_⟩
  · intro n
    rw [pe, smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, (hq n).1.leadingCoeff, mul_one]
    exact hc n
  · exact fun n => p.span_degreeLE fun i _ =>
      isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (p.ne_zero i))
  · let P : Polynomial.Sequence ℂ := ⟨fun n => (p n).map Complex.ofRealHom, fun n =>
      (degree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective _).trans
        (p.degree_eq n)⟩
    exact fun n => P.span_degreeLE fun i _ =>
      isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (P.ne_zero i))
  · intro n
    have hdif : ((X : ℝ[X]) ^ n - q n).degree < n := by
      have hx := monic_X_pow (R := ℝ) n
      exact (degree_sub_lt_left ((degree_X_pow n).trans (hd n).symm) hx.ne_zero
        (hx.trans (hq n).1.symm)).trans_eq (degree_X_pow n)
    have he : monomialResidual ν p n = q n := by
      unfold monomialResidual
      apply sub_eq_iff_eq_add.mpr
      rw [add_comm, ← sub_eq_iff_eq_add]
      symm
      refine Eq.trans (Finset.sum_congr rfl ?_) (expansion ν hm p ho n _ hdif)
      intro j hj
      have ha := pair_add ν hm (X ^ n - q n) (q n) (p j)
      rw [sub_add_cancel, lower n j (Finset.mem_range.mp hj), add_zero] at ha
      rw [ha]
    dsimp only
    rw [he]
    exact ⟨hp n, pe n⟩

end JointExpansions.AN13
