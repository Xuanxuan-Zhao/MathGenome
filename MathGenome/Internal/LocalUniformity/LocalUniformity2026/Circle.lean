import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Circle
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CircleModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sel
import Mathlib.Algebra.Polynomial.BigOperators
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped BigOperators

namespace LocalUniformity.Circle

open CircleModelSpec

noncomputable section

universe u v

def localPolynomialCorrelation : CircleSpec.localPolynomialCorrelationType :=
  CircleSpec.localPolynomialCorrelation

def polynomialCorrelation : CircleSpec.polynomialCorrelationType :=
  CircleSpec.polynomialCorrelation

section Correlations

variable {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}

private theorem polynomial_nonempty : Nonempty M.AdaptedPolynomial :=
  ⟨⟨fun _ => 0, fun i => by
    change N.exp 0 ∈ M.layer i
    rw [(ExpDerivative.exponential N).1.1]
    exact (M.layer i).one_mem⟩⟩

open private measurable_window_set from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sel in
private theorem measurable_correlation (F : M.Quotient → ℂ) (f : ArithmeticSequence) (H : ℝ) :
    Measurable (fun x => AtomSpec.localCorrelation F f x H) := by
  let value (s : Finset ℤ) := ⨆ g : M.AdaptedPolynomial,
    ‖∑ n ∈ s, zeroExtend f n * AtomSpec.nilsequence F g n‖
  have hJ : Measurable (fun x : ℝ => (ShortInterval.mk x H).integers) :=
    measurable_window_set (fun x => ⟨x, H⟩) measurable_id measurable_const
  exact (measurable_of_countable value).comp hJ

private theorem norm_correlation_sum_le (F : M.Quotient → ℂ) (A : ℝ)
    (hF : ∀ y, ‖F y‖ ≤ A) (f : ArithmeticSequence) (s : Finset ℤ)
    (g : M.AdaptedPolynomial) :
    ‖∑ n ∈ s, zeroExtend f n * AtomSpec.nilsequence F g n‖ ≤ ∑ n ∈ s, ‖zeroExtend f n‖ * A := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)

private theorem bddAbove_correlation (F : M.Quotient → ℂ) (A : ℝ)
    (hF : ∀ y, ‖F y‖ ≤ A) (f : ArithmeticSequence) (s : Finset ℤ) :
    BddAbove (Set.range fun g : M.AdaptedPolynomial =>
      ‖∑ n ∈ s, zeroExtend f n * AtomSpec.nilsequence F g n‖) :=
  ⟨∑ n ∈ s, ‖zeroExtend f n‖ * A, by
    rintro _ ⟨g, rfl⟩
    exact norm_correlation_sum_le F A hF f s g⟩

private theorem integrable_correlation (F : M.Quotient → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hF : ∀ y, ‖F y‖ ≤ A) (f : ArithmeticSequence) (X H : ℝ) :
    IntegrableOn (fun x => AtomSpec.localCorrelation F f x H) (Set.Icc X (2 * X)) := by
  let _ : Nonempty M.AdaptedPolynomial := polynomial_nonempty
  let s := Finset.Ioc ⌊X⌋ ⌊2 * X + H⌋
  apply IntegrableOn.of_bound (C := ∑ n ∈ s, ‖zeroExtend f n‖ * A) measure_Icc_lt_top
    (measurable_correlation F f H).aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [] with x hx
  have hsub : (ShortInterval.mk x H).integers ⊆ s := Finset.Ioc_subset_Ioc
    (Int.floor_mono hx.1) (Int.floor_mono (add_le_add_left hx.2 H))
  have hn : 0 ≤ AtomSpec.localCorrelation F f x H :=
    Real.iSup_nonneg (fun _ => norm_nonneg _)
  rw [Real.norm_of_nonneg hn]
  apply ciSup_le
  intro g
  apply (norm_correlation_sum_le F A hF f _ g).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg (norm_nonneg _) hA)

end Correlations

open private exp_realLine from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CircleModel in
private theorem polynomial_of_circle {k : ℕ} (S : StandardCircle k) (g : S.manifold.AdaptedPolynomial) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧
      ∀ t : ℝ, FilteredLieGroup.AdaptedPolynomial.eval g t = P.eval t := by
  let a (i : Fin (k + 1)) : ℝ := g.coefficient i
  let P := ∑ i : Fin (k + 1), Polynomial.monomial (i : ℕ) (a i)
  refine ⟨P, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    exact fun i _ => (Polynomial.natDegree_monomial_le (a i)).trans (Nat.le_of_lt_succ i.isLt)
  · intro t
    rw [FilteredLieGroup.AdaptedPolynomial.eval, exp_realLine]
    change (∑ i : Fin (k + 1), t ^ (i : ℕ) * a i) = P.eval t
    change _ = Polynomial.evalRingHom t (∑ i : Fin (k + 1), Polynomial.monomial (i : ℕ) (a i))
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm]

theorem polynomialCircle : CircleSpec.polynomialCircleStatement := by
  intro j hj
  have hk : 1 ≤ j - 1 := by omega
  obtain ⟨S, _⟩ := CircleModel.circle (j - 1) hk
  obtain ⟨F, hF, hphase, hrealize⟩ := CircleModel.polynomialPhase (j - 1) hk S
  refine ⟨S, F, hF, hphase, fun f => ?_⟩
  have hEq (x H : ℝ) :
      CircleSpec.localPolynomialCorrelation j f x H = AtomSpec.localCorrelation F f x H := by
    unfold CircleSpec.localPolynomialCorrelation AtomSpec.localCorrelation
    apply congrArg sSup
    ext r
    constructor
    · rintro ⟨⟨P, hP⟩, rfl⟩
      obtain ⟨g, _, hg⟩ := hrealize P hP
      exact ⟨g, by simp only [hg]⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨P, hP, hg⟩ := polynomial_of_circle S g
      refine ⟨⟨P, hP⟩, ?_⟩
      simp only [AtomSpec.nilsequence, hg, hphase]
  refine ⟨fun H => ?_, hEq, fun X H _ _ => ?_⟩
  · simpa only [hEq] using measurable_correlation F f H
  · constructor
    · simpa only [hEq] using integrable_correlation F 1 zero_le_one hF.2.2 f X H
    · simp only [CircleSpec.polynomialCorrelation, AtomSpec.localUniformity, hEq]

theorem periodicProduct : CircleSpec.periodicProductStatement.{u,v} := by
  intro N k d M B F hF w hw
  obtain ⟨⟨A, hA, hwA⟩, p, hp, hper⟩ := hw
  obtain ⟨S, _⟩ := CircleModel.circle 1 le_rfl
  obtain ⟨W, gW, hW, hWLip, hAffine, hgW, hWeight⟩ :=
    CircleModel.arithmeticPeriodic S p p A w hp le_rfl hA hwA hper
  obtain ⟨hWfixed, hNormalize⟩ := Atoms.normalizeFixedObservable S.basis W A le_rfl
    ⟨2 * p * A, by positivity, hWLip⟩ hW
  obtain ⟨N', M', B', φ, π₁, π₂, hφ, hφinv, hLat, hLayer, hπ₁, hπ₂, _, _, hProdObs, hProdPoly⟩ :=
    CircleModel.product B S.basis
  let F' := fun x => F (π₁ x) * AtomSpec.normalizeObservable W A (π₂ x)
  have hF' : AtomSpec.IsFixedObservable B' F' := hProdObs F _ hF hWfixed
  let C := max 1 A
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hLift (g : M.AdaptedPolynomial) :
      ∃ g' : M'.AdaptedPolynomial,
        (∀ t : ℝ, φ (FilteredLieGroup.AdaptedPolynomial.eval g' t) =
          (FilteredLieGroup.AdaptedPolynomial.eval g t, FilteredLieGroup.AdaptedPolynomial.eval gW t)) ∧
        ∀ n : ℕ, 0 < n →
          (C : ℂ) * AtomSpec.nilsequence F' g' (n : ℤ) =
            w n * AtomSpec.nilsequence F g (n : ℤ) := by
    obtain ⟨g', hg'⟩ := hProdPoly g gW
    refine ⟨g', hg', fun n hn => ?_⟩
    have hcoord := hg' (n : ℝ)
    simp only [AtomSpec.nilsequence, Int.cast_natCast, F', hπ₁, hπ₂, hcoord]
    rw [mul_left_comm, hNormalize]
    have hWn := hWeight n hn
    simp only [AtomSpec.nilsequence, Int.cast_natCast] at hWn
    rw [hWn, mul_comm]
  refine ⟨p, A, S, W, gW, N', M', B', φ, π₁, π₂, hp, hA, hper, hwA, hW, hWLip,
    hAffine, hgW, hφ, hφinv, hLat, hLayer, hπ₁, hπ₂, hF', hLift, fun f => ?_⟩
  let fw : ArithmeticSequence := fun n => f n * w n
  have hLe (x H : ℝ) :
      AtomSpec.localCorrelation F fw x H ≤ C * AtomSpec.localCorrelation F' f x H := by
    let _ : Nonempty M.AdaptedPolynomial := polynomial_nonempty
    let s := (ShortInterval.mk x H).integers
    apply ciSup_le
    intro g
    obtain ⟨g', _, hg'⟩ := hLift g
    have hs :
        (∑ n ∈ s, zeroExtend fw n * AtomSpec.nilsequence F g n) =
          (C : ℂ) * ∑ n ∈ s, zeroExtend f n * AtomSpec.nilsequence F' g' n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      unfold zeroExtend
      by_cases hn : 0 < n
      · simp only [ite_eq_left hn, fw]
        have hn' := Int.toNat_of_nonneg hn.le
        have hh := hg' n.toNat (Int.pos_iff_toNat_pos.mp hn)
        rw [hn'] at hh
        rw [mul_left_comm (C : ℂ), hh, ← mul_assoc]
      · simp [hn]
    change ‖∑ n ∈ s, zeroExtend fw n * AtomSpec.nilsequence F g n‖ ≤ _
    rw [hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_correlation F' 1 hF'.2.2 f s) g') hC
  refine ⟨fun H => measurable_correlation F fw H, hLe, fun X H _ _ => ?_⟩
  have hI := integrable_correlation F 1 zero_le_one hF.2.2 fw X H
  have hI' := integrable_correlation F' 1 zero_le_one hF'.2.2 f X H
  refine ⟨hI, ?_⟩
  change (∫ x in Set.Icc X (2 * X), AtomSpec.localCorrelation F fw x H) ≤
    C * ∫ x in Set.Icc X (2 * X), AtomSpec.localCorrelation F' f x H
  rw [← integral_const_mul]
  exact integral_mono hI (hI'.const_mul C) (fun x => hLe x H)

end

end LocalUniformity.Circle
