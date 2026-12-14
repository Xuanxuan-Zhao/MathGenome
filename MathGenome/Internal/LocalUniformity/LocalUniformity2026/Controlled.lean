import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Controlled
import Mathlib.Data.Nat.Choose.Sum

open Filter
open scoped BigOperators

namespace LocalUniformity.Controlled

noncomputable section

def orbit.{u,v} : ControlledSpec.orbitType.{u,v} := @ControlledSpec.orbit.{u,v}
def IsFixedDataTest.{u,v} : ControlledSpec.fixedDataTestType.{u,v} :=
  @ControlledSpec.IsFixedDataTest.{u,v}
def HasTestBounds.{u,v} : ControlledSpec.testBoundsType := ControlledSpec.HasTestBounds.{u,v}
def IsTestAt.{u,v} : ControlledSpec.testAtType := ControlledSpec.IsTestAt.{u,v}
def IsControlled.{w,u,v} := @ControlledSpec.IsControlled.{w,u,v}
def IsControlledProduct.{w,u,v} :=
  @ControlledSpec.IsControlledProduct.{w,u,v}
def translate : ControlledSpec.translateType := ControlledSpec.translate
def IsControlledAtAccuracy.{w,u,v} :=
  @ControlledSpec.IsControlledAtAccuracy.{w,u,v}
def IsInverseTestAt.{u,v} : ControlledSpec.inverseTestAtType := ControlledSpec.IsInverseTestAt.{u,v}

theorem test_oneBounded.{u,v} : ControlledSpec.testOneBoundedStatement.{u,v} := by
  intro k D M L a h n
  obtain ⟨N, j, hj, X, d, B, F, hd, hM, hL, hLip, hunit, p, rfl⟩ := h
  exact hunit _

theorem test_exponent_increase.{u,v} : ControlledSpec.exponentIncreaseStatement.{u,v} := by
  intro k t C C' a ht hC h
  obtain ⟨N, j, hj, X, d, B, F, hd, hM, hL, hF⟩ := h
  have hpow := Real.rpow_le_rpow_of_exponent_le ht hC
  have hexp := Real.exp_le_exp.mpr hpow
  refine ⟨N, j, hj, X, d, B, F, hd.trans hpow, ?_, hL.trans hexp, hF⟩
  intro i i' l
  obtain ⟨q, hq, hheight⟩ := hM i i' l
  exact ⟨q, hq, hheight.trans hexp⟩

/-- Pointwise contraction of an observable and its differences decreases both
parts of the Lipschitz norm. -/
private theorem observable_lipschitz_mono {N : NilpotentLieGroup} {k d : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d) {F G : X.Quotient → ℂ}
    (hF : B.LipschitzObservable F) (hunit : ∀ x, ‖F x‖ ≤ 1)
    (hpoint : ∀ x, ‖G x‖ ≤ ‖F x‖)
    (hdiff : ∀ x y, ‖G x - G y‖ ≤ ‖F x - F y‖) :
    B.LipschitzObservable G ∧ B.lipschitzNorm G ≤ B.lipschitzNorm F := by
  let constants (U : X.Quotient → ℂ) :=
    {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖U x - U y‖ ≤ C * B.quotientDistance x y}
  have hsub : constants F ⊆ constants G := fun C hC =>
    ⟨hC.1, fun x y => (hdiff x y).trans (hC.2 x y)⟩
  have hnonempty : (constants F).Nonempty := hF
  have hlower : BddBelow (constants G) := ⟨0, fun _ hC => hC.1⟩
  have hupper : BddAbove (Set.range fun x => ‖F x‖) := ⟨1, Set.forall_mem_range.mpr hunit⟩
  exact ⟨hnonempty.mono hsub,
    add_le_add (ciSup_mono hupper hpoint) (csInf_le_csInf hlower hnonempty hsub)⟩

theorem test_conjugate.{u,v} : ControlledSpec.conjugateTestStatement.{u,v} := by
  intro k D M L a ha
  obtain ⟨N, j, hj, X, d, B, F, hd, hM, hL, hLip, hunit, p, rfl⟩ := ha
  let G : X.Quotient → ℂ := fun x => conjugate (F x)
  have hpoint (x : X.Quotient) : ‖G x‖ = ‖F x‖ := norm_star _
  have hdiff (x y : X.Quotient) : ‖G x - G y‖ = ‖F x - F y‖ := by
    change ‖star (F x) - star (F y)‖ = _
    rw [← star_sub, norm_star]
  obtain ⟨hLip', hL'⟩ := observable_lipschitz_mono B hLip hunit
    (fun x => (hpoint x).le) (fun x y => (hdiff x y).le)
  exact ⟨N, j, hj, X, d, B, G, hd, hM, hL'.trans hL, hLip',
    fun x => (hpoint x).le.trans (hunit x), p, rfl⟩

theorem test_contract.{u,v} : ControlledSpec.contractTestStatement.{u,v} := by
  intro k D M L a c hc ha
  obtain ⟨N, j, hj, X, d, B, F, hd, hM, hL, hLip, hunit, p, rfl⟩ := ha
  let G : X.Quotient → ℂ := fun x => c * F x
  have hmul (z : ℂ) : ‖c * z‖ ≤ ‖z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg z) hc
  have hdiff (x y : X.Quotient) : ‖G x - G y‖ ≤ ‖F x - F y‖ := by
    simpa only [G, mul_sub] using hmul (F x - F y)
  obtain ⟨hLip', hL'⟩ := observable_lipschitz_mono B hLip hunit (fun x => hmul (F x)) hdiff
  exact ⟨N, j, hj, X, d, B, G, hd, hM, hL'.trans hL, hLip',
    fun x => (hmul (F x)).trans (hunit x), p, rfl⟩

private theorem translate_polynomial {N : NilpotentLieGroup} {k d : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d)
    (p : X.AdaptedPolynomial) (r : ℝ) :
    ∃ q : X.AdaptedPolynomial, ∀ t,
      FilteredNilmanifold.AdaptedPolynomial.eval X q t =
        FilteredNilmanifold.AdaptedPolynomial.eval X p (t + r) := by
  let c (j i : ℕ) : ℝ := r ^ (j - i) * (j.choose i : ℝ)
  have hbinom (t : ℝ) (j : Fin (k + 1)) :
      (t + r) ^ (j : ℕ) = ∑ i : Fin (k + 1), t ^ (i : ℕ) * c j i := by
    calc
      (t + r) ^ (j : ℕ) = ∑ i ∈ Finset.range ((j : ℕ) + 1), t ^ i * c j i := by
        simpa only [c, mul_assoc] using add_pow t r (j : ℕ)
      _ = ∑ i : Fin (k + 1), t ^ (i : ℕ) * c j i := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => t ^ i * c j i)]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.isLt)) ?_
        intro i _ hn
        have hlt : (j : ℕ) < i := by
          simp only [Finset.mem_range, not_lt] at hn
          omega
        simp [c, Nat.choose_eq_zero_of_lt hlt]
  let coefficients (i : Fin (k + 1)) := ∑ j : Fin (k + 1), c j i • p.coefficient j
  have hmem (i : Fin (k + 1)) : coefficients i ∈ X.lieLayer i := by
    obtain ⟨tail, _, htail⟩ := B.adapted_tail i
    rw [htail]
    apply Submodule.sum_mem
    intro j _
    by_cases h : (i : ℕ) ≤ j
    · apply Submodule.smul_mem
      have hp : p.coefficient j ∈ X.lieLayer i :=
        X.decreasing h (p.mem_layer j)
      rw [htail] at hp
      exact hp
    · simp [c, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
  refine ⟨⟨coefficients, hmem⟩, fun t => ?_⟩
  change N.exp (∑ i : Fin (k + 1), t ^ (i : ℕ) • coefficients i) =
    N.exp (∑ j : Fin (k + 1), (t + r) ^ (j : ℕ) • p.coefficient j)
  congr 1
  simp only [coefficients, hbinom, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem test_translate.{u,v} : ControlledSpec.translateTestStatement.{u,v} := by
  intro k D M L a r ha
  obtain ⟨N, j, hj, X, d, B, F, hd, hM, hL, hLip, hunit, p, rfl⟩ := ha
  obtain ⟨q, hq⟩ := translate_polynomial B p r
  refine ⟨N, j, hj, X, d, B, F, hd, hM, hL, hLip, hunit, q, ?_⟩
  funext n
  simp only [ControlledSpec.translate, ControlledSpec.orbit, Int.cast_add, hq]

theorem product_oneBounded.{u,v,w} : ControlledSpec.productOneBoundedStatement.{u,v,w} := by
  intro ι l t k m a ha
  obtain ⟨C, f, hC, hf⟩ := ha
  filter_upwards [hf] with i hi
  intro n
  rw [hi.2 n, Complex.norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun j _ => test_oneBounded.{u,v} k _ _ _ (f j i) (hi.1 j) n)

end
end LocalUniformity.Controlled
