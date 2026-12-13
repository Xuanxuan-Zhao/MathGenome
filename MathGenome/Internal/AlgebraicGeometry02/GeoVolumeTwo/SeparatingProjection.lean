import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SeparatingProjection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Dimension
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
## A separating finite map for SUR08

We work on the whole affine neighbourhood. Start with Noether normalization
and change its coordinates one at a time. For a separating basis element
a/b and exponential characteristic p we use the new coordinate
x^(p*m) - a*b^(p-1). For large m this preserves finiteness, and adjoining
p-th powers recovers a/b. The field criterion below then gives separability.
This replaces the projective incidence and smooth-point argument of the paper.
-/

open AlgebraicGeometry CategoryTheory
open IntermediateField
universe u
noncomputable section
namespace GeoVolumeTwo.SeparatingProjection

variable (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

theorem of_finite_pair (x : Fin 2 → A) (hd : ringKrullDim A = 2)
    (hf : Module.Finite (Algebra.adjoin k (Set.range x)) A)
    (hs : Algebra.IsSeparable (adjoin k (Set.range (algebraMap A (FractionRing A) ∘ x)))
      (FractionRing A)) : Specs.GeoVolumeTwo.SeparatingProjection.projection k A := by
  obtain ⟨d,y,hy,hm,he⟩ := P103.Ch06.NoetherNormalization.normalization_elements k A
  have ed : d = 2 := by exact_mod_cast he.symm.trans hd
  subst d
  have hb := hy.isTranscendenceBasis_iff_isAlgebraic.mpr (by infer_instance)
  have ht := hb.lift_cardinalMk_eq_trdeg
  have hi : IsTranscendenceBasis k x := by
    apply Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite
    simpa using ht.le
  refine ⟨MvPolynomial.aeval x, algebraicIndependent_iff_injective_aeval.mp hi.1, ?_, ?_⟩
  · let g := MvPolynomial.aeval (R := k) x
    have hr : Module.Finite g.range A := by
      dsimp [g]
      rwa [MvPolynomial.aeval_range]
    have hv : g.range.val.Finite := hr
    exact hv.comp (AlgHom.Finite.of_surjective g.rangeRestrict g.rangeRestrict_surjective)
  · have e : (fun i => algebraMap A (FractionRing A) (MvPolynomial.aeval (R := k) x
        (MvPolynomial.X i))) = algebraMap A (FractionRing A) ∘ x :=
      funext fun i => congrArg _ (MvPolynomial.aeval_X x i)
    rw [e]
    exact hs

open Polynomial

omit [Algebra.FiniteType k A] in
private theorem bounded_lift (x y c : A) (hc : c ∈ Algebra.adjoin k ({x,y} : Set A)) :
    ∃ n : ℕ, ∀ B : Subalgebra k A, y ∈ B →
      ∃ P : B[X], aeval x P = c ∧ P.natDegree ≤ n := by
  induction hc using Algebra.adjoin_induction with
  | mem t ht =>
    rcases ht with rfl | ht
    · exact ⟨1, fun B _ => ⟨X, aeval_X _, by simp⟩⟩
    · obtain rfl : t = y := ht
      exact ⟨0, fun B h => ⟨C ⟨t,h⟩, aeval_C _ _, by simp⟩⟩
  | algebraMap r =>
    exact ⟨0, fun B _ => ⟨C (algebraMap k B r), aeval_C _ _, by simp⟩⟩
  | add _ _ _ _ h g =>
    obtain ⟨n,hn⟩ := h
    obtain ⟨m,hm⟩ := g
    refine ⟨max n m, fun B hy => ?_⟩
    obtain ⟨P,hP,dP⟩ := hn B hy
    obtain ⟨Q,hQ,dQ⟩ := hm B hy
    exact ⟨P+Q, by rw [map_add,hP,hQ], (natDegree_add_le _ _).trans (max_le_max dP dQ)⟩
  | mul _ _ _ _ h g =>
    obtain ⟨n,hn⟩ := h
    obtain ⟨m,hm⟩ := g
    refine ⟨n+m, fun B hy => ?_⟩
    obtain ⟨P,hP,dP⟩ := hn B hy
    obtain ⟨Q,hQ,dQ⟩ := hm B hy
    exact ⟨P*Q, by rw [map_mul,hP,hQ], natDegree_mul_le.trans (Nat.add_le_add dP dQ)⟩

omit [Algebra.FiniteType k A] in
/-- In the monic relation for a, replace a by T = X^N - z where z = x^N - a.
The degree of each lower term is bounded by b i + N*i < N*d. -/
theorem integral_power_sub (x y a : A)
    (ha : _root_.IsIntegral (Algebra.adjoin k ({x,y} : Set A)) a) :
    ∃ n : ℕ, ∀ N > n, _root_.IsIntegral (Algebra.adjoin k ({x^N-a,y} : Set A)) x := by
  obtain ⟨f,hf,he⟩ := ha
  change aeval a f = 0 at he
  choose b hb using fun i : ℕ => bounded_lift k A x y (f.coeff i) (f.coeff i).property
  let d := f.natDegree
  refine ⟨(Finset.range d).sup b, fun N hN => ?_⟩
  let B := Algebra.adjoin k ({x^N-a,y} : Set A)
  have hy : y ∈ B := Algebra.subset_adjoin (by simp)
  choose P hP hp using fun i => hb i B hy
  let z : B := ⟨x^N-a, Algebra.subset_adjoin (by simp)⟩
  let T : B[X] := X^N-C z
  have hm : T.Monic := monic_X_pow_sub_C z (by omega)
  have ht : aeval x T = a := by
    simp only [T, map_sub, map_pow, aeval_X, aeval_C]
    change x^N-(x^N-a) = a
    abel
  have hd : 0 < d := by
    by_contra! h
    rw [hf.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h), map_one] at he
    exact one_ne_zero he
  let Q := ∑ i ∈ Finset.range d, P i * T^i
  refine ⟨T^d + Q, (hm.pow d).add_of_left ?_, ?_⟩
  · apply degree_lt_degree
    rw [hm.natDegree_pow, show T.natDegree = N from natDegree_X_pow_sub_C]
    apply Nat.lt_of_le_of_lt (m := d*N-1) _ (by have := Nat.mul_pos hd (show 0 < N by omega); omega)
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_mul_le.trans
    rw [hm.natDegree_pow, show T.natDegree = N from natDegree_X_pow_sub_C]
    have hj := Nat.mul_le_mul_right N (Finset.mem_range.mp hi)
    rw [Nat.succ_mul] at hj
    have hh := (hp i).trans_lt ((Finset.le_sup hi).trans_lt hN)
    omega
  · conv at he => lhs; arg 2; rw [f.as_sum_range_C_mul_X_pow, Finset.sum_range_succ]
    simp only [map_add, map_sum, map_mul, map_pow, aeval_C, aeval_X, hf.coeff_natDegree,
      map_one, one_mul] at he
    change aeval x (T^d + Q) = 0
    simp only [Q, map_add, map_sum, map_mul, map_pow, ht, hP]
    rw [add_comm]
    exact he

theorem finite_perturb (x y a : A)
    (hm : Module.Finite (Algebra.adjoin k ({x,y} : Set A)) A) (p : ℕ) (hp : 0 < p) :
    ∃ m : ℕ, Module.Finite (Algebra.adjoin k ({x^(p*m)-a,y} : Set A)) A := by
  let D := Algebra.adjoin k ({x,y} : Set A)
  obtain ⟨n,hn⟩ := integral_power_sub k A x y a (Algebra.IsIntegral.isIntegral a)
  let m := n+1
  have hx := hn (p*m) (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_left m hp))
  refine ⟨m, ?_⟩
  let B := Algebra.adjoin k ({x^(p*m)-a,y} : Set A)
  let T := integralClosure B A
  have h : D ≤ T.restrictScalars k := by
    apply Algebra.adjoin_le
    rintro w (rfl|hw)
    · exact hx
    · obtain rfl : w = y := hw
      exact T.algebraMap_mem ⟨w, Algebra.subset_adjoin (by simp)⟩
  let : Algebra D T := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower D T A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral T A :=
    ⟨fun a => (Algebra.IsIntegral.isIntegral (R := D) a).tower_top⟩
  have : Algebra.IsIntegral B A := Algebra.IsIntegral.trans T
  have : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType k B A
  exact Algebra.IsIntegral.finite

section Fields
variable {K : Type u} [Field K] [Algebra k K] (p : ℕ) [ExpChar K p]

private def prePow (L : IntermediateField k K) (n : ℕ) : IntermediateField k K where
  __ := L.toSubfield.comap (iterateFrobenius K p n)
  algebraMap_mem' r := by
    change (algebraMap k K r) ^ p ^ n ∈ L
    exact pow_mem (L.algebraMap_mem r) _

private lemma mem_prePow (L : IntermediateField k K) (n : ℕ) (x : K) :
    x ∈ prePow k p L n ↔ x ^ p ^ n ∈ L := Iff.rfl

/-- For a finitely generated field K algebraic over F, it suffices that
F and the p-th powers generate K. Finite generation gives a uniform exponent
into the separable closure, which we then lower one step at a time. -/
theorem separable_criterion [Algebra.EssFiniteType k K]
    (F : IntermediateField k K) [Algebra.IsAlgebraic F K]
    (h : ∀ L : IntermediateField k K, F ≤ L → (∀ x : K, x^p ∈ L) → L = ⊤) :
    Algebra.IsSeparable F K := by
  let S := separableClosure F K
  let L := S.restrictScalars k
  have hf : F ≤ L := fun x hx => S.algebraMap_mem ⟨x,hx⟩
  have hall : ∀ x : K, ∃ n : ℕ, x ^ p ^ n ∈ L := by
    intro x
    have := separableClosure.isPurelyInseparable F K
    obtain ⟨n,y,hy⟩ := IsPurelyInseparable.pow_mem S p x
    exact ⟨n, hy ▸ (show algebraMap S K y ∈ L from y.property)⟩
  choose b hb using hall
  obtain ⟨s,hs⟩ := IntermediateField.fg_top k K
  have hm : prePow k p L (s.sup b) = ⊤ := by
    apply top_unique
    rw [← hs, adjoin_le_iff]
    intro x hx
    change x ^ p ^ s.sup b ∈ L
    obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := b) (show x ∈ s from hx))
    rw [he,pow_add,pow_mul]
    exact pow_mem (hb x) _
  suffices ∀ n, prePow k p L n = ⊤ → L = ⊤ by
    rw [← separableClosure.eq_top_iff, ← (restrictScalars_injective k).eq_iff, restrictScalars_top]
    exact this _ hm
  intro n
  induction n with
  | zero =>
    intro e
    apply top_unique
    intro x _
    have hx : x ^ p ^ 0 ∈ L := show x ∈ prePow k p L 0 from e.symm ▸ mem_top
    simpa using hx
  | succ n ih =>
    intro e
    apply ih
    apply h
    · exact fun x hx => pow_mem (hf hx) _
    · intro x
      change (x^p) ^ p ^ n ∈ L
      rw [← pow_mul, ← pow_succ' p n]
      exact (mem_prePow k p L (n+1) x).mp (by rw [e]; trivial)

theorem contains_of_separating (s : Set K) [Algebra.IsSeparable (adjoin k s) K]
    (L : IntermediateField k K) (hs : s ⊆ L) (hp : ∀ x : K, x^p ∈ L) : L = ⊤ := by
  let F := adjoin k s
  have hF : F ≤ L := adjoin_le_iff.mpr hs
  have : ExpChar F p := inferInstance
  have e := adjoin_eq_adjoin_pow_expChar_of_isSeparable' F K Set.univ p
  rw [adjoin_univ] at e
  apply top_unique
  intro x htop
  clear htop
  have hx : x ∈ adjoin F ((· ^ p) '' (Set.univ : Set K)) := by rw [← e]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem t ht =>
    obtain ⟨z,_,rfl⟩ := ht
    exact hp z
  | algebraMap r => exact hF r.property
  | add _ _ _ _ h g => exact add_mem h g
  | mul _ _ _ _ h g => exact mul_mem h g
  | inv _ _ h => exact inv_mem h
end Fields

theorem adjust (x y : A) (t : FractionRing A)
    (hm : Module.Finite (Algebra.adjoin k ({x,y} : Set A)) A) (p : ℕ) (hp : 0 < p) :
    ∃ u : A, Module.Finite (Algebra.adjoin k ({u,y} : Set A)) A ∧
      ∀ L : IntermediateField k (FractionRing A), (∀ z : FractionRing A, z^p ∈ L) →
        algebraMap A (FractionRing A) u ∈ L → t ∈ L := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective A t
  obtain ⟨m,hm'⟩ := finite_perturb k A x y (a*b^(p-1)) hm p hp
  refine ⟨_,hm',fun L h hu => ?_⟩
  let i := algebraMap A (FractionRing A)
  rw [map_sub,map_pow,pow_mul] at hu
  have h1 := L.sub_mem (pow_mem (h (i x)) m) hu
  rw [sub_sub_cancel, map_mul, map_pow] at h1
  have h2 := L.div_mem h1 (h (i b))
  have hn : i b ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective A _)).mpr
    (nonZeroDivisors.ne_zero hb)
  have eq : i a * i b ^ (p-1) / i b ^ p = i a / i b := by
    conv => lhs; rhs; rw [← Nat.sub_add_cancel hp, pow_succ]
    rw [mul_comm (i b ^ (p-1)), mul_div_mul_right _ _ (pow_ne_zero _ hn)]
  exact eq ▸ h2

private lemma pair_range {α : Type*} (x : Fin 2 → α) : Set.range x = {x 0,x 1} := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|h)
    · exact ⟨0,rfl⟩
    · exact ⟨1,Eq.symm (show a = x 1 from h)⟩

theorem affine_projection [PerfectField k] (hd : ringKrullDim A = 2) :
    Specs.GeoVolumeTwo.SeparatingProjection.projection k A := by
  classical
  obtain ⟨d,x,hx,hm,he⟩ := P103.Ch06.NoetherNormalization.normalization_elements k A
  have ed : d = 2 := by exact_mod_cast he.symm.trans hd
  subst d
  have hb := hx.isTranscendenceBasis_iff_isAlgebraic.mpr (by infer_instance)
  have : Algebra.IsAlgebraic A (FractionRing A) :=
    IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  have ht := (hb.algebraMap_comp (A := FractionRing A)).lift_cardinalMk_eq_trdeg
  obtain ⟨s,hs,hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k (FractionRing A)
  have hcard : s.card = 2 := by
    have h1 : Algebra.trdeg k (FractionRing A) = 2 := by simpa using ht.symm
    have h2 := hs.lift_cardinalMk_eq_trdeg
    rw [h1] at h2
    simp at h2
    exact_mod_cast h2
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨p,hp⟩ := ExpChar.exists (FractionRing A)
  have hpos := expChar_pos (FractionRing A) p
  rw [pair_range] at hm
  obtain ⟨u,hu,hua⟩ := adjust k A (x 0) (x 1) a hm p hpos
  rw [Set.pair_comm] at hu
  obtain ⟨v,hv,hvb⟩ := adjust k A (x 1) u b hu p hpos
  let z : Fin 2 → A := ![v,u]
  have hz : Module.Finite (Algebra.adjoin k (Set.range z)) A := by
    rw [pair_range]
    exact hv
  apply of_finite_pair k A z hd hz
  have hi : IsTranscendenceBasis k z := by
    apply Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite
    exact hb.lift_cardinalMk_eq_trdeg.le
  have := (hi.algebraMap_comp (A := FractionRing A)).isAlgebraic_field
  apply separable_criterion k p
  intro L hL hpow
  apply contains_of_separating k p (↑({a,b} : Finset (FractionRing A))) L _ hpow
  intro w hw
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact hua L hpow (hL (subset_adjoin _ _ ⟨1,rfl⟩))
  · exact hvb L hpow (hL (subset_adjoin _ _ ⟨0,rfl⟩))

theorem separatingProjection : Specs.GeoVolumeTwo.SeparatingProjection.separatingProjection.{u} := by
  intro k _ _ X _ f _ _ hd p U hp hU
  have : Nonempty U := ⟨⟨p,hp⟩⟩
  let : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) :=
    (f.finiteType_appLE (isAffineOpen_top (Spec (.of k))) hU le_top).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  apply affine_projection k Γ(X,U)
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph).symm.trans
    ((Dimension.openDimension_conditional k X f U).trans hd)

end GeoVolumeTwo.SeparatingProjection
