import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D01_02_Powers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_InvariantDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.MvPolynomial.Ideal

namespace JointGeometry.GEO02.Invariants

open MvPolynomial Finset
open scoped Pointwise

variable {k : Type*} [Field k] {n : ℕ} {G : Type*} [Group G]

private theorem substitution_one_apply (f : MvPolynomial (Fin n) k) :
    substitution (1 : Matrix (Fin n) (Fin n) k) f = f := by
  have h : substitution (1 : Matrix (Fin n) (Fin n) k) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [Matrix.one_apply, Finset.sum_ite_eq']
  exact congrArg (fun a : MvPolynomial (Fin n) k →ₐ[k] _ => a f) h

private theorem substitution_mul_apply (M N : Matrix (Fin n) (Fin n) k)
    (f : MvPolynomial (Fin n) k) :
    substitution M (substitution N f) = substitution (M * N) f := by
  have h : (substitution M).comp (substitution N) = substitution (M * N) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, substitution_X, map_sum, map_smul, smul_sum,
      Matrix.mul_apply, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  exact congrArg (fun a : MvPolynomial (Fin n) k →ₐ[k] _ => a f) h

private theorem substitution_homogeneous (M : Matrix (Fin n) (Fin n) k)
    {d : ℕ} {f : MvPolynomial (Fin n) k} (hf : f.IsHomogeneous d) :
    (substitution M f).IsHomogeneous d := by
  rw [substitution, ← Nat.one_mul d]
  apply hf.aeval
  intro j
  apply IsHomogeneous.sum
  intro i _
  rw [smul_eq_C_mul]
  exact (isHomogeneous_X k i).C_mul _

variable [Fintype G]

private theorem orbit_sum_mem (A : MatrixRepresentation k n G)
    {ℓ : MvPolynomial (Fin n) k} (hℓ : ℓ.IsHomogeneous 1) {r : ℕ}
    (hr : 0 < r) (hr' : r ≤ Fintype.card G) :
    (∑ t ∈ (univ : Finset G).powersetCard r, ∏ g ∈ t, substitution (A g) ℓ)
      ∈ boundedInvariantIdeal A := by
  classical
  apply Ideal.subset_span
  refine ⟨?_, r, hr, hr', ?_⟩
  · intro h
    let e : G ≃ G := Equiv.mulLeft h
    simp only [map_sum, map_prod, substitution_mul_apply, ← map_mul]
    have he : ((univ : Finset G).powersetCard r).map
        (Finset.mapEmbedding e.toEmbedding).toEmbedding = univ.powersetCard r := by
      rw [← powersetCard_map, Finset.map_univ_equiv]
    conv_rhs => rw [← he, Finset.sum_map]
    exact Finset.sum_congr rfl fun t _ => by
      change _ = ∏ g ∈ t.map e.toEmbedding, substitution (A g) ℓ
      rw [Finset.prod_map]
      rfl
  · apply IsHomogeneous.sum
    intro t ht
    have hp := IsHomogeneous.prod t (fun g => substitution (A g) ℓ) (fun _ => 1)
      (fun g _ => substitution_homogeneous (A g) hℓ)
    simpa [(mem_powersetCard.mp ht).2] using hp

/-- The orbit product evaluated at the original linear form has a zero factor.
Grouping the expansion by the number of orbit factors gives the ideal membership. -/
theorem linear_pow_mem_boundedInvariantIdeal (A : MatrixRepresentation k n G)
    (ℓ : MvPolynomial (Fin n) k) (hℓ : ℓ.IsHomogeneous 1) :
    ℓ ^ Fintype.card G ∈ boundedInvariantIdeal A := by
  classical
  have hprod : (∏ g : G, (ℓ - substitution (A g) ℓ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : G))
    simp [substitution_one_apply]
  rw [Finset.prod_sub, Finset.sum_powerset] at hprod
  have hgroup : ∀ r : ℕ,
      (∑ t ∈ (univ : Finset G).powersetCard r,
        (-1) ^ t.card * (∏ _ ∈ univ \ t, ℓ) * ∏ g ∈ t, substitution (A g) ℓ) =
      ((-1) ^ r * ℓ ^ (Fintype.card G - r)) *
        (∑ t ∈ (univ : Finset G).powersetCard r, ∏ g ∈ t, substitution (A g) ℓ) := by
    intro r
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
    rw [Finset.prod_const, card_sdiff_of_subset hsub, hcard, card_univ]
  simp_rw [hgroup, card_univ] at hprod
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos (Fintype.card G)))] at hprod
  simp only [pow_zero, Nat.sub_zero, one_mul, powersetCard_zero, sum_singleton,
    prod_empty, mul_one] at hprod
  have hmem : _ ∈ boundedInvariantIdeal A :=
    hprod.symm ▸ (boundedInvariantIdeal A).zero_mem
  refine ((boundedInvariantIdeal A).add_mem_iff_left ?_).mp hmem
  apply (boundedInvariantIdeal A).sum_mem
  intro r hr
  have h := Finset.mem_erase.mp hr
  exact (boundedInvariantIdeal A).mul_mem_left _
    (orbit_sum_mem A hℓ (Nat.pos_of_ne_zero h.1)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp h.2)))

/-- In the subset expansion only functions using every index survive. -/
private theorem polarization_weight {R : Type*} [CommRing R] {m : ℕ}
    (f : Fin m → Fin m) (a : Fin m → R) :
    (∑ t ∈ (univ : Finset (Fin m)).powerset,
      (-1) ^ (m - t.card) * ∏ i, (if f i ∈ t then a (f i) else 0)) =
      (if Function.Surjective f then ∏ i, a (f i) else 0) := by
  classical
  let weight : Fin m → R := fun j => if j ∈ Set.range f then 0 else -1
  have hterm : ∀ t : Finset (Fin m),
      (-1) ^ (m - t.card) * (∏ i, (if f i ∈ t then a (f i) else 0)) =
        (∏ j ∈ univ \ t, weight j) * ∏ i, a (f i) := by
    intro t
    by_cases ht : ∀ i, f i ∈ t
    · have hweight : ∀ j ∈ univ \ t, weight j = -1 := by
        intro j hj
        have hn : j ∉ Set.range f := by
          rintro ⟨i, rfl⟩
          exact (mem_sdiff.mp hj).2 (ht i)
        simp only [weight, ite_eq_right hn]
      rw [prod_congr rfl hweight, prod_const, card_sdiff_of_subset (subset_univ t)]
      simp [ht]
    · push Not at ht
      obtain ⟨i, hi⟩ := ht
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi)]
      have hz : (∏ j ∈ univ \ t, weight j) = 0 :=
        prod_eq_zero (mem_sdiff.mpr ⟨mem_univ _, hi⟩) (by simp [weight])
      rw [hz, mul_zero, zero_mul]
  simp_rw [hterm, ← Finset.sum_mul]
  have hexpand := Finset.prod_add (fun _ : Fin m => (1 : R)) weight univ
  simp only [prod_const_one, one_mul] at hexpand
  rw [← hexpand]
  by_cases hs : Function.Surjective f
  · have hw : ∀ j, weight j = 0 := fun j => by simp [weight, hs j]
    simp [hw, hs]
  · have hn : ∃ j, j ∉ Set.range f := by simpa [Function.Surjective] using hs
    obtain ⟨j, hj⟩ := hn
    have hz : ∏ j, (1 + weight j) = 0 :=
      prod_eq_zero (mem_univ j) (by change 1 + (if j ∈ Set.range f then (0 : R) else -1) = 0; rw [ite_eq_right hj, add_neg_cancel])
    simp [hz, hs]

private theorem subset_polarization {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin m → R) :
    (∑ t ∈ (univ : Finset (Fin m)).powerset,
      (-1) ^ (m - t.card) * (∑ i ∈ t, a i) ^ m) =
        (m.factorial : R) * ∏ i, a i := by
  classical
  have hsum (t : Finset (Fin m)) :
      (∑ i ∈ t, a i) ^ m = ∑ f : Fin m → Fin m, ∏ i, (if f i ∈ t then a (f i) else 0) := by
    have ht : (∑ i ∈ t, a i) = ∑ i, (if i ∈ t then a i else 0) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_of_subset (subset_univ t)]
    rw [ht]
    exact Fintype.sum_pow _ _
  simp_rw [hsum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [polarization_weight, ← Finset.sum_filter]
  let e (f : Fin m → Fin m) (hf : f ∈ univ.filter Function.Surjective) :
      Equiv.Perm (Fin m) :=
    Equiv.ofBijective f (Finite.surjective_iff_bijective.mp (mem_filter.mp hf).2)
  have h : (∑ f ∈ (univ : Finset (Fin m → Fin m)).filter Function.Surjective, ∏ i, a (f i)) =
      ∑ σ : Equiv.Perm (Fin m), ∏ i, a (σ i) := by
    refine Finset.sum_bij e (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro f hf g hg hfg
      exact congrArg (fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m)) hfg
    · intro σ _
      refine ⟨σ, mem_filter.mpr ⟨mem_univ _, σ.surjective⟩, ?_⟩
      ext i
      rfl
  rw [h]
  simp_rw [Equiv.prod_comp]
  simp [Fintype.card_perm, nsmul_eq_mul]

private theorem factorial_ne_zero_of_characteristic {p m : ℕ} [CharP k p]
    (hp : p = 0 ∨ m < p) : (m.factorial : k) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero ?_ (ih (hp.imp_right fun h => (Nat.lt_succ_self m).trans h))
    rw [ne_eq, CharP.cast_eq_zero_iff k p]
    rcases hp with rfl | hp
    · simp
    · exact fun h => (Nat.not_le_of_lt hp) (Nat.le_of_dvd (Nat.succ_pos m) h)

/-- In characteristic zero or characteristic greater than the group order,
every form of degree at least the group order belongs to the bounded invariant ideal. -/
theorem isHomogeneous_mem_boundedInvariantIdeal (A : MatrixRepresentation k n G)
    {p : ℕ} [CharP k p] (hp : p = 0 ∨ Fintype.card G < p)
    {d : ℕ} (hd : Fintype.card G ≤ d)
    (f : MvPolynomial (Fin n) k) (hf : f.IsHomogeneous d) :
    f ∈ boundedInvariantIdeal A := by
  classical
  let S := MvPolynomial (Fin n) k
  let m := Fintype.card G
  have hpow : (Ideal.span (Set.range (X : Fin n → S))) ^ m ≤ boundedInvariantIdeal A := by
    rw [Ideal.span, Submodule.span_pow, Submodule.span_le]
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Set.mem_pow_iff_prod.mp hy
    have hlinear : ∀ i, (a i).IsHomogeneous 1 := by
      intro i
      obtain ⟨j, hj⟩ := ha i
      rw [← hj]
      exact isHomogeneous_X k j
    have hpolar : (m.factorial : S) * (∏ i, a i) ∈ boundedInvariantIdeal A := by
      rw [← subset_polarization]
      apply (boundedInvariantIdeal A).sum_mem
      intro t _
      exact (boundedInvariantIdeal A).mul_mem_left _
        (linear_pow_mem_boundedInvariantIdeal A _ (IsHomogeneous.sum t a 1 (fun i _ => hlinear i)))
    have hc : (m.factorial : k) ≠ 0 := factorial_ne_zero_of_characteristic hp
    have hinv : C (m.factorial : k)⁻¹ * (m.factorial : S) = 1 := by
      change C (m.factorial : k)⁻¹ * (m.factorial : MvPolynomial (Fin n) k) = 1
      rw [← map_natCast (C : k →+* MvPolynomial (Fin n) k), ← map_mul,
        inv_mul_cancel₀ hc, map_one]
    have := (boundedInvariantIdeal A).mul_mem_left (C (m.factorial : k)⁻¹) hpolar
    rwa [← mul_assoc, hinv, one_mul] at this
  apply hpow
  exact (mem_pow_idealOfVars_iff m f).mpr fun x hx => hd.trans_eq (hf.degree_eq_sum_deg_support hx)

end JointGeometry.GEO02.Invariants
