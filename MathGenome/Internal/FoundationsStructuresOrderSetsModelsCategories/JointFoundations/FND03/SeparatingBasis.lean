import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.Algebra.CharP.IntermediateField
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SeparatingBasis
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.Ring

open Module MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin IntermediateField nonZeroDivisors
namespace JointFoundations.FND03
variable (k R : Type*) [Field k] [Field R] [Algebra k R] [PerfectField k]
    [Algebra.EssFiniteType k R]

theorem separatingBasis :
    ∃ s : Finset R, IsTranscendenceBasis k ((↑) : s → R) ∧
      Module.Finite (IntermediateField.adjoin k (s : Set R)) R ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (s : Set R)) R := by
  obtain ⟨s, h, hs⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k R
  have := Algebra.EssFiniteType.of_comp k (IntermediateField.adjoin k (s : Set R)) R
  exact ⟨s, h, Algebra.finite_of_essFiniteType_of_isAlgebraic, hs⟩

section
omit [Algebra.EssFiniteType k R] [PerfectField k]
variable {k R} {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
private noncomputable def ex (e : ι → Fin p) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e i).val)

-- Distinct residue vectors give disjoint polynomial supports.
private lemma poly_free [CharP k p] (f : (ι → Fin p) → MvPolynomial ι k)
    (h : ∑ e, f e ^ p * monomial (ex e) 1 = 0) (e : ι → Fin p) : f e = 0 := by
  classical
  have dvd (a : ι → Fin p) (m : ι →₀ ℕ) (hm : (f a ^ p).coeff m ≠ 0) (i : ι) :
      p ∣ m i := by
    by_contra hn
    rw [← map_frobenius_expand p, coeff_map, coeff_expand_of_not_dvd _ hn, map_zero] at hm
    exact hm rfl
  by_contra hn
  obtain ⟨m, hm⟩ := support_nonempty.mpr (pow_ne_zero p hn)
  replace hm := mem_support_iff.mp hm
  have H := congrArg (fun q : MvPolynomial ι k => q.coeff (m + ex e)) h
  rw [coeff_sum, Finset.sum_eq_single e, coeff_mul_monomial, mul_one, AddMonoidAlgebra.coeff_zero] at H
  · exact hm H
  · intro a _ ha
    rw [coeff_mul_monomial']
    split
    next le =>
      rw [mul_one]
      by_contra hne
      apply ha
      ext i
      have h₁ := Nat.mod_eq_zero_of_dvd (dvd e m hm i)
      have h₂ := Nat.mod_eq_zero_of_dvd (dvd a _ hne i)
      have eq := congrArg (fun t : ι →₀ ℕ => t i % p) (tsub_add_cancel_of_le le)
      simp only [Finsupp.add_apply, Nat.add_mod, h₁, h₂, zero_add, Nat.mod_mod] at eq
      change (a i).val % p = (e i).val % p at eq
      simpa [Nat.mod_eq_of_lt (a i).isLt, Nat.mod_eq_of_lt (e i).isLt] using eq
    · rfl
  · simp

variable [CharP R p]
private noncomputable def mon (x : ι → R) (e : ι → Fin p) := ∏ i, x i ^ (e i).val

-- Clear a common denominator before taking p-th powers.
private lemma rat_free {x : ι → R} (hx : AlgebraicIndependent k x)
    (c : (ι → Fin p) → IntermediateField.adjoin k (Set.range x))
    (h : ∑ e, (c e : R) ^ p * mon x e = 0) (e : ι → Fin p) : c e = 0 := by
  let A := Algebra.adjoin k (Set.range x)
  have := (algebraMap k R).charP (algebraMap k R).injective p
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ c
  have aux (a : ι → Fin p) : ∃ f : MvPolynomial ι k,
      aeval x f = ((b.val : A) : R) * (c a : R) := by
    obtain ⟨y, hy⟩ := hb a
    have hy' : (y : R) = ((b.val : A) : R) * (c a : R) := congrArg Subtype.val hy
    rw [← hy']
    have mem := y.property
    change (y : R) ∈ Algebra.adjoin k (Set.range x) at mem
    rwa [Algebra.adjoin_range_eq_range_aeval] at mem
  choose f hf using aux
  have H : ∑ a, f a ^ p * monomial (ex a) 1 = 0 := by
    apply hx
    rw [map_zero, map_sum, ← mul_zero ((b.val : R) ^ p), ← h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul, map_pow, hf, mul_pow, mul_assoc, aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (by simp)]
    rfl
  have he := hf e
  rw [poly_free f H e, map_zero] at he
  rcases mul_eq_zero.mp he.symm with hn | hn
  · exact False.elim (nonZeroDivisors.ne_zero b.property (Subtype.ext hn))
  · exact Subtype.ext hn


-- Expand the roots of the coefficients in a basis of the separable extension.
private lemma field_free {x : ι → R} (hx : AlgebraicIndependent k x)
    [Module.Finite (IntermediateField.adjoin k (Set.range x)) R]
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) R] :
    LinearIndependent (frobenius R p).fieldRange (mon x (p := p)) := by
  classical
  let K := IntermediateField.adjoin k (Set.range x)
  have := (algebraMap K R).charP (algebraMap K R).injective p
  let b := Module.finBasis K R
  have li : LinearIndependent K (fun i => b i ^ p) := by
    simpa using b.linearIndependent.map_pow_expChar_pow_of_isSeparable p 1
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro g hg e
  choose y hy using fun a => (g a).property
  let c (a : ι → Fin p) (j : Fin (finrank K R)) := b.repr (y a) j
  let u (a : ι → Fin p) : K := ∏ i, (⟨x i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : K) ^ (a i).val
  have hu (a) : (u a : R) = mon x a := by simp [u, mon]
  have H : ∑ j, (∑ a, c a j ^ p * u a) • b j ^ p = 0 := by
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm, ← hg]
    apply Finset.sum_congr rfl
    intro a _
    change _ = (g a : R) * mon x a
    rw [← hy a, frobenius_def, ← b.sum_repr (y a), sum_pow_char, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Algebra.smul_def, map_mul, map_pow, IntermediateField.algebraMap_apply, hu, c, mul_pow]
    ring
  have hc (j) : c e j = 0 := by
    apply rat_free hx (fun a => c a j) _ e
    have H' := congrArg (algebraMap K R) (li _ H j)
    simpa only [map_sum, map_mul, map_pow, map_zero, IntermediateField.algebraMap_apply, hu] using H'
  have he : y e = 0 := by
    rw [← b.sum_repr (y e)]
    exact Finset.sum_eq_zero fun j _ => by rw [show b.repr (y e) j = 0 from hc j, zero_smul]
  apply Subtype.ext
  rw [← hy e, he, map_zero]
  rfl


end
section
omit [Algebra.EssFiniteType k R]
variable {k R} {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime] [CharP R p]
private lemma scale_pow {V : Submodule (frobenius R p).fieldRange R} {z : R}
    (hz : z ∈ V) (y : R) : y ^ p * z ∈ V :=
  V.smul_mem (⟨y ^ p, y, rfl⟩ : (frobenius R p).fieldRange) hz

private lemma poly_span (x : ι → R) {z : R} (hz : z ∈ Algebra.adjoin k (Set.range x)) :
    z ∈ Submodule.span (frobenius R p).fieldRange (Set.range (mon x (p := p))) := by
  have := (algebraMap k R).charP (algebraMap k R).injective p
  have := PerfectField.toPerfectRing (K := k) p
  rw [Algebra.adjoin_range_eq_range_aeval] at hz
  obtain ⟨f, rfl⟩ := hz
  rw [f.as_sum, map_sum]
  apply Submodule.sum_mem
  intro m _
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  obtain ⟨a, ha⟩ := (frobeniusEquiv k p).surjective (f.coeff m)
  change a ^ p = f.coeff m at ha
  rw [← ha, map_pow]
  apply scale_pow
  let e : ι → Fin p := fun i => ⟨m i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
  have eq : (∏ i, x i ^ m i) = (∏ i, x i ^ (m i / p)) ^ p * mon x e := by
    rw [← Finset.prod_pow, mon, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, ← pow_add, Nat.div_add_mod' (m i) p]
  rw [eq]
  apply scale_pow
  apply Submodule.subset_span
  exact ⟨e, rfl⟩

private lemma rat_span (x : ι → R) {z : R} (hz : z ∈ IntermediateField.adjoin k (Set.range x)) :
    z ∈ Submodule.span (frobenius R p).fieldRange (Set.range (mon x (p := p))) := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  by_cases h : s = 0
  · simp [h]
  have eq : r / s = s⁻¹ ^ p * (r * s ^ (p - 1)) := by
    rw [inv_pow, mul_left_comm, ← div_eq_inv_mul, div_eq_mul_inv r s]
    congr 1
    symm
    rw [div_eq_iff (pow_ne_zero p h), ← mul_right_inj' h, ← pow_succ',
      Nat.sub_add_cancel (Fact.out : p.Prime).pos, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  rw [eq]
  exact scale_pow (poly_span x (mul_mem hr (pow_mem hs _))) _


private lemma field_span (x : ι → R)
    [Module.Finite (IntermediateField.adjoin k (Set.range x)) R]
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) R] :
    ⊤ ≤ Submodule.span (frobenius R p).fieldRange (Set.range (mon x (p := p))) := by
  let K := IntermediateField.adjoin k (Set.range x)
  have := (algebraMap K R).charP (algebraMap K R).injective p
  let b := Module.finBasis K R
  let d := b.mapPowExpCharPowOfIsSeparable p 1
  intro y _
  rw [← d.sum_repr y]
  apply Submodule.sum_mem
  intro j _
  have hd : d j = b j ^ p := by
    simp [d, Basis.mapPowExpCharPowOfIsSeparable, Basis.mk_apply]
  rw [Algebra.smul_def, hd, mul_comm]
  exact scale_pow (rat_span x (d.repr y j).property) _

end
theorem positiveBasis (k R : Type*) [Field k] [Field R] [Algebra k R] [PerfectField k]
    [Algebra.EssFiniteType k R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    ∃ s : Finset R, IsTranscendenceBasis k ((↑) : s → R) ∧
      Module.Finite (IntermediateField.adjoin k (s : Set R)) R ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (s : Set R)) R ∧
      Module.finrank (frobenius R p).fieldRange R = p ^ (Algebra.trdeg k R).toNat ∧
      LinearIndependent (frobenius R p).fieldRange
        (fun e : s → Fin p => ∏ i : s, (i : R) ^ (e i).val) := by
  classical
  obtain ⟨s, hs, hfin, hsep⟩ := separatingBasis k R
  refine ⟨s, hs, hfin, hsep, ?_⟩
  let x := ((↑) : s → R)
  have eq : Set.range x = (s : Set R) := Subtype.range_coe
  rw [← eq] at hfin hsep
  have li := field_free (p := p) (x := x) (k := k) hs.1
  refine ⟨?_, li⟩
  rw [finrank_eq_card_basis (Basis.mk li (field_span (k := k) x)),
    ← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  simp

end JointFoundations.FND03

