import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Homogenize
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_HomogeneousIdentities

namespace JointGeometry.Homogenize

open MvPolynomial
open VariableBlocks (appendExponent appendExponent_castSucc appendExponent_last
  appendPoint_castSucc appendPoint_last)

noncomputable section

variable {k : Type*} [CommSemiring k] {n D E : ℕ}

private def restrictExponent (b : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.comapDomain Fin.castSucc b (Fin.castSucc_injective _).injOn

@[simp] private theorem restrictExponent_apply (b : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    restrictExponent b i = b i.castSucc := rfl

@[simp] private theorem restrictExponent_append (a : Fin n →₀ ℕ) (j : ℕ) :
    restrictExponent (appendExponent a j) = a := by
  ext i
  simp

private theorem degree_append (a : Fin n →₀ ℕ) (j : ℕ) :
    (appendExponent a j).degree = a.degree + j := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc]

private theorem append_restrict_last (b : Fin (n + 1) →₀ ℕ) :
    appendExponent (restrictExponent b) (b (Fin.last n)) = b := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private theorem degree_restrict_add_last (b : Fin (n + 1) →₀ ℕ) :
    (restrictExponent b).degree + b (Fin.last n) = b.degree := by
  rw [← degree_append, append_restrict_last]

private theorem append_restrict_complement {b : Fin (n + 1) →₀ ℕ} (hb : b.degree = D) :
    appendExponent (restrictExponent b) (D - (restrictExponent b).degree) = b := by
  have h := degree_restrict_add_last b
  rw [hb] at h
  rw [show D - (restrictExponent b).degree = b (Fin.last n) by omega,
    append_restrict_last]

private theorem dehomogenize_monomial (b : Fin (n + 1) →₀ ℕ) (c : k) :
    dehomogenize (monomial b c) = monomial (restrictExponent b) c := by
  rw [dehomogenize, aeval_monomial, monomial_eq, Finsupp.prod_fintype, Finsupp.prod_fintype,
    Fin.prod_univ_castSucc]
  · simp
  · simp
  · simp

private theorem dehomogenize_as_sum (p : MvPolynomial (Fin (n + 1)) k) :
    dehomogenize p = ∑ b ∈ p.support, monomial (restrictExponent b) (p.coeff b) := by
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [dehomogenize_monomial]

/-- Setting the appended variable to one cannot increase total degree. -/
theorem totalDegree_dehomogenize_le (p : MvPolynomial (Fin (n + 1)) k) :
    (dehomogenize p).totalDegree ≤ p.totalDegree := by
  rw [dehomogenize_as_sum]
  apply totalDegree_finsetSum_le
  intro b hb
  have h := degree_restrict_add_last b
  have hbp : b.degree ≤ p.totalDegree := le_totalDegree hb
  exact (totalDegree_monomial_le _ _).trans
    (show (restrictExponent b).degree ≤ p.totalDegree by omega)

/-- The power of the appended variable is determined by the retained exponent
and the common homogeneous degree. -/
theorem coeff_dehomogenize {p : MvPolynomial (Fin (n + 1)) k} (hp : p.IsHomogeneous D)
    (a : Fin n →₀ ℕ) :
    (dehomogenize p).coeff a = p.coeff (appendExponent a (D - a.degree)) := by
  classical
  rw [dehomogenize_as_sum, coeff_sum]
  let b₀ := appendExponent a (D - a.degree)
  change (∑ b ∈ p.support, (monomial (restrictExponent b) (p.coeff b)).coeff a) = p.coeff b₀
  rw [Finset.sum_eq_single b₀]
  · simp [b₀]
  · intro b hb hne
    rw [coeff_monomial, ite_eq_right]
    intro ha
    apply hne
    have hd : b.degree = D := by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hp (mem_support_iff.mp hb)
    simpa only [ha, b₀] using (append_restrict_complement hd).symm
  · intro hb
    simp [b₀, notMem_support_iff.mp hb]

/-- No two supported terms in a homogeneous form coalesce when the last
coordinate is dropped, and the projected support is exact. -/
theorem support_dehomogenize {p : MvPolynomial (Fin (n + 1)) k} (hp : p.IsHomogeneous D) :
    let project : (Fin (n + 1) →₀ ℕ) → (Fin n →₀ ℕ) :=
      fun b => Finsupp.comapDomain Fin.castSucc b (Fin.castSucc_injective _).injOn
    Set.InjOn project (↑p.support : Set _) ∧
      (dehomogenize p).support = p.support.image project := by
  classical
  change Set.InjOn (restrictExponent (n := n)) (↑p.support : Set (Fin (n + 1) →₀ ℕ)) ∧
    (dehomogenize p).support = p.support.image restrictExponent
  have reconstruct (b : Fin (n + 1) →₀ ℕ) (hb : b ∈ p.support) :
      appendExponent (restrictExponent b) (D - (restrictExponent b).degree) = b :=
    append_restrict_complement (by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hp (mem_support_iff.mp hb))
  constructor
  · intro b hb c hc he
    rw [← reconstruct b hb, he, reconstruct c hc]
  · ext a
    rw [mem_support_iff, coeff_dehomogenize hp, Finset.mem_image, ← mem_support_iff]
    constructor
    · intro hb
      exact ⟨_, hb, restrictExponent_append _ _⟩
    · rintro ⟨b, hb, rfl⟩
      rwa [reconstruct b hb]

theorem homogenizeTo_isHomogeneous (f : MvPolynomial (Fin n) k) (hf : f.totalDegree ≤ D) :
    (homogenizeTo D f hf).IsHomogeneous D := by
  unfold homogenizeTo
  apply IsHomogeneous.sum
  intro a ha
  have h : a.degree ≤ D := (le_totalDegree ha).trans hf
  exact isHomogeneous_monomial _ ((degree_append _ _).trans (by omega))

@[simp] theorem dehomogenize_homogenizeTo (f : MvPolynomial (Fin n) k)
    (hf : f.totalDegree ≤ D) : dehomogenize (homogenizeTo D f hf) = f := by
  rw [homogenizeTo, map_sum]
  simp only [dehomogenize_monomial, restrictExponent_append]
  exact f.as_sum.symm

/-- Dehomogenization is injective on each homogeneous component. -/
theorem eq_of_dehomogenize_eq {p q : MvPolynomial (Fin (n + 1)) k}
    (hp : p.IsHomogeneous D) (hq : q.IsHomogeneous D) (he : dehomogenize p = dehomogenize q) :
    p = q := by
  ext b
  by_cases hb : b.degree = D
  · have h := congrArg (fun f : MvPolynomial (Fin n) k => f.coeff (restrictExponent b)) he
    simpa only [coeff_dehomogenize hp, coeff_dehomogenize hq, append_restrict_complement hb] using h
  · rw [hp.coeff_eq_zero hb, hq.coeff_eq_zero hb]

@[simp] theorem homogenizeTo_dehomogenize {p : MvPolynomial (Fin (n + 1)) k}
    (hp : p.IsHomogeneous D) :
    homogenizeTo D (dehomogenize p) ((totalDegree_dehomogenize_le p).trans hp.totalDegree_le) = p :=
  eq_of_dehomogenize_eq (homogenizeTo_isHomogeneous _ _) hp (dehomogenize_homogenizeTo _ _)

/-- Homogenization gives a linear equivalence with forms of the specified degree. -/
def homogenizeLinearEquiv (D : ℕ) :
    restrictTotalDegree (Fin n) k D ≃ₗ[k] homogeneousSubmodule (Fin (n + 1)) k D :=
  LinearEquiv.symm
    { toFun := fun p => ⟨dehomogenize p.val, (mem_restrictTotalDegree _ _ _).mpr
          ((totalDegree_dehomogenize_le p.val).trans p.property.totalDegree_le)⟩
      invFun := fun f => ⟨homogenizeTo D f.val ((mem_restrictTotalDegree _ _ _).mp f.property),
        homogenizeTo_isHomogeneous _ _⟩
      left_inv := fun p => Subtype.ext (homogenizeTo_dehomogenize p.property)
      right_inv := fun f => Subtype.ext
        (dehomogenize_homogenizeTo f.val ((mem_restrictTotalDegree _ _ _).mp f.property))
      map_add' := fun p q => Subtype.ext (map_add dehomogenize p.val q.val)
      map_smul' := fun c p => Subtype.ext (dehomogenize.toLinearMap.map_smul c p.val) }

theorem exists_homogenizeLinearEquiv (D : ℕ) :
    ∃ e : restrictTotalDegree (Fin n) k D ≃ₗ[k] homogeneousSubmodule (Fin (n + 1)) k D,
      (∀ f, (e f).val = homogenizeTo D f.val
        ((mem_restrictTotalDegree _ _ _).mp f.property)) ∧
      (∀ p, (e.symm p).val = dehomogenize p.val) := by
  refine ⟨homogenizeLinearEquiv D, fun _ => rfl, fun p => ?_⟩
  rw [homogenizeLinearEquiv, LinearEquiv.symm_symm]
  rfl

/-- Homogenizing a product to the sum of the chosen degrees gives the product
of the two homogenizations. -/
theorem homogenizeTo_mul (f g : MvPolynomial (Fin n) k)
    (hf : f.totalDegree ≤ D) (hg : g.totalDegree ≤ E) :
    homogenizeTo (D + E) (f * g) ((totalDegree_mul f g).trans (Nat.add_le_add hf hg)) =
      homogenizeTo D f hf * homogenizeTo E g hg := by
  apply eq_of_dehomogenize_eq (homogenizeTo_isHomogeneous _ _)
    ((homogenizeTo_isHomogeneous f hf).mul (homogenizeTo_isHomogeneous g hg))
  simp

/-- Increasing the homogenization degree pads with a power of the last variable. -/
theorem homogenizeTo_pad (f : MvPolynomial (Fin n) k) (hf : f.totalDegree ≤ D) (hDE : D ≤ E) :
    homogenizeTo E f (hf.trans hDE) = X (Fin.last n) ^ (E - D) * homogenizeTo D f hf := by
  have h := (isHomogeneous_X_pow (R := k) (Fin.last n) (E - D)).mul
    (homogenizeTo_isHomogeneous f hf)
  rw [Nat.sub_add_cancel hDE] at h
  apply eq_of_dehomogenize_eq (homogenizeTo_isHomogeneous _ _) h
  simp

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A homogeneous element in the span of homogeneous generators has a
representation with complementary-degree multipliers. -/
theorem exists_homogeneous_multipliers {σ ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial σ k) (d : ι → ℕ) (D : ℕ) (p : MvPolynomial σ k)
    (hF : ∀ i, (F i).IsHomogeneous (d i)) (hp : p.IsHomogeneous D)
    (hm : p ∈ Ideal.span (Set.range F)) :
    ∃ W : ι → MvPolynomial σ k, (∑ i, W i * F i) = p ∧
      (∀ i, (W i).IsHomogeneous (D - d i)) ∧ (∀ i, D < d i → W i = 0) := by
  obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  let W : ι → MvPolynomial σ k := fun i =>
    if d i ≤ D then homogeneousComponent (D - d i) (v i) else 0
  refine ⟨W, ?_, ?_, fun i hi => ite_eq_right (not_le.mpr hi)⟩
  · have he := congrArg (homogeneousComponent D) hv
    rw [map_sum, homogeneousComponent_eq_self hp] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    have h := DirectSum.coe_decompose_mul_of_right_mem
      (homogeneousSubmodule σ k) (a := v i) (b := F i) D (hF i)
    rw [← DirectSum.Decomposition.decompose'_eq] at h
    simpa only [MvPolynomial.decomposition.decompose'_apply, W, ite_mul, zero_mul] using h.symm
  · intro i
    by_cases hi : d i ≤ D
    · simpa [W, hi] using homogeneousComponent_isHomogeneous (D - d i) (v i)
    · simpa [W, hi] using isHomogeneous_zero (σ := σ) (R := k) (D - d i)

end

end JointGeometry.Homogenize
