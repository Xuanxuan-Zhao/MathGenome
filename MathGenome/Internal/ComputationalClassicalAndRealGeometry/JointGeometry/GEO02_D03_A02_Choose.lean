import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Residual
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Choose
import MathGenome.Internal.AlgebraCore.P103.Ch06.StrongNullstellensatz
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

namespace JointGeometry.Residual

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {K : Type u} [Field K] {n d : ℕ}

private theorem eval_scaled_of_homogeneous {f : S K n} (hf : f.IsHomogeneous d)
    (c : K) (x : Fin (n + 1) → K) :
    eval (fun j => c * x j) f = c ^ d * eval x f := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg := hf.degree_eq_sum_deg_support hm
  simp only [eval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hdeg]
  ac_rfl

private theorem chart_t_mem_radical [IsAlgClosed K] {V : Submodule K (S K n)}
    (hd : V ≤ degreePiece K n d) (hV : NoChartZero V) :
    t K n ∈ (Ideal.span (V : Set (S K n))).radical := by
  rw [← P103.Ch06.StrongNullstellensatz.vanishingIdeal_zeroLocus K (n + 1)]
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  change aeval x (X 0 : S K n) = 0
  rw [aeval_X]
  by_contra h0
  let y : Fin n → K := fun j => x j.succ / x 0
  obtain ⟨f, hf, hfy⟩ := hV y
  have hfx : eval x f = 0 := hx f (Ideal.subset_span hf)
  have hscaled : (fun j => x 0 * Fin.cases 1 y j) = x := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [y, div_eq_mul_inv, mul_left_comm, h0]
  have hfhom : f.IsHomogeneous d := hd hf
  have h := eval_scaled_of_homogeneous hfhom (x 0) (Fin.cases 1 y)
  rw [hscaled, hfx] at h
  exact hfy ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ h0))

theorem chart_span_localized_eq_top : Specs.JointGeometry.Residual.chart_span_localized_eq_topType.{u} := by
  intro K _ _ n d V hd hV
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp (chart_t_mem_radical hd hV)
  let f := algebraMap (S K n) (Localization.Away (t K n))
  refine Ideal.eq_top_of_isUnit_mem ((Ideal.span (V : Set (S K n))).map f)
    (Ideal.mem_map_of_mem f hm) ?_
  rw [map_pow]
  exact IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away (t K n)) (t K n) m

theorem saturation_isHomogeneous : Specs.JointGeometry.Residual.saturation_isHomogeneousType.{u} := by
  intro K _ n L hL j f hf
  obtain ⟨m, hm⟩ := mem_saturation_iff.mp hf
  have ht : t K n ^ m ∈ homogeneousSubmodule (Fin (n + 1)) K m :=
    isHomogeneous_X_pow 0 m
  have hcomp := hL (m + j) hm
  rw [DirectSum.coe_decompose_mul_add_of_left_mem _ ht] at hcomp
  exact mem_saturation_iff.mpr ⟨m, hcomp⟩

theorem saturation_t_regular : Specs.JointGeometry.Residual.saturation_t_regularType.{u} := by
  intro K _ n L
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (saturation L) (t K n) *
    Ideal.Quotient.mk (saturation L) f = 0 at hx
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
  obtain ⟨m, hm⟩ := mem_saturation_iff.mp hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (mem_saturation_iff.mpr ⟨m + 1, by simpa only [pow_succ, mul_assoc] using hm⟩)

theorem exists_form_avoiding_primes : Specs.JointGeometry.Residual.exists_form_avoiding_primesType.{u} := by
  intro K _ _ n d V hd hV primes hfinite hprimes
  let : Finite primes := hfinite.to_subtype
  let W (p : primes) : Submodule K V :=
    ((p.val : Submodule (S K n) (S K n)).restrictScalars K).comap V.subtype
  have hproper (p : primes) : W p ≠ ⊤ := by
    intro hp
    have hle : Ideal.span (V : Set (S K n)) ≤ p.val := by
      apply Ideal.span_le.mpr
      intro f hf
      have hmem : (⟨f, hf⟩ : V) ∈ W p := hp.symm ▸ Submodule.mem_top
      exact hmem
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp (chart_t_mem_radical hd hV)
    exact (hprimes p.val p.property).2
      ((hprimes p.val p.property).1.mem_of_pow_mem m (hle hm))
  obtain ⟨f, hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hproper
  exact ⟨f.val, f.property, fun p hp => hf ⟨p, hp⟩⟩

theorem exists_regular_form : Specs.JointGeometry.Residual.exists_regular_formType.{u} := by
  intro K _ _ n d V hd hV G i _
  let primes := associatedPrimes (S K n) (A G i)
  have hfinite : primes.Finite := associatedPrimes.finite (S K n) (A G i)
  have hreg : IsSMulRegular (A G i) (Ideal.Quotient.mk (I G i) (t K n)) :=
    saturation_t_regular (J G i)
  have ht (p : Ideal (S K n)) (hp : p ∈ primes) : p.IsPrime ∧ t K n ∉ p := by
    refine ⟨(AssociatedPrimes.mem_iff.mp hp).isPrime, fun htp => ?_⟩
    have hzero : t K n ∈ ⋃ q ∈ primes, (q : Set (S K n)) :=
      Set.mem_iUnion₂_of_mem hp htp
    rw [biUnion_associatedPrimes_eq_zero_divisors (S K n) (A G i)] at hzero
    obtain ⟨x, hx, htx⟩ := hzero
    exact hx (hreg.right_eq_zero_of_smul htx)
  obtain ⟨f, hf, hfp⟩ := exists_form_avoiding_primes hd hV primes hfinite ht
  refine ⟨f, hf, IsSMulRegular.of_right_eq_zero_of_smul fun x hx => ?_⟩
  by_contra hne
  have hzero : f ∈ {r : S K n | ∃ x : A G i, x ≠ 0 ∧ r • x = 0} := ⟨x, hne, hx⟩
  rw [← biUnion_associatedPrimes_eq_zero_divisors (S K n) (A G i)] at hzero
  obtain ⟨p, hp, hfp'⟩ := Set.mem_iUnion₂.mp hzero
  exact hfp p hp hfp'

theorem admissible_residual_isHomogeneous :
    Specs.JointGeometry.Residual.admissible_residual_isHomogeneousType.{u} := by
  intro K _ n d V G hG i
  apply saturation_isHomogeneous
  apply Ideal.homogeneous_span
  intro f hf
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_of_mem_take hf)
  exact ⟨d, hG.1 (hG.2 j).1⟩

private theorem admissible_append {V : Submodule K (S K n)} {G : List (S K n)} {f : S K n}
    (hG : Admissible d V G) (hf : f ∈ V) (hI : I G G.length ≠ ⊤)
    (hreg : IsSMulRegular (A G G.length) (Ideal.Quotient.mk (I G G.length) f)) :
    Admissible d V (G ++ [f]) := by
  refine ⟨hG.1, ?_⟩
  intro j
  have hle : j.val ≤ G.length := by
    have hj := j.isLt
    simp only [List.length_append, List.length_singleton] at hj
    exact Nat.le_of_lt_succ hj
  have hIeq : I (G ++ [f]) j.val = I G j.val := by
    change saturation (Ideal.span {p | p ∈ (G ++ [f]).take j.val}) =
      saturation (Ideal.span {p | p ∈ G.take j.val})
    rw [List.take_append_of_le_length hle]
  change (G ++ [f]).get j ∈ V ∧ I (G ++ [f]) j.val ≠ ⊤ ∧
    IsSMulRegular (S K n ⧸ I (G ++ [f]) j.val)
      (Ideal.Quotient.mk (I (G ++ [f]) j.val) ((G ++ [f]).get j))
  rw [hIeq]
  rcases lt_or_eq_of_le hle with hj | hj
  · have heq : (G ++ [f]).get j = G.get ⟨j.val, hj⟩ := List.getElem_append_left hj
    simpa only [heq] using hG.2 ⟨j.val, hj⟩
  · have heq : (G ++ [f]).get j = f := by
      change (G ++ [f])[j.val] = f
      rw [List.getElem_append_right hj.ge]
      simp [hj]
    have hIeq' := congrArg (I G) hj
    rw [heq, hIeq']
    exact ⟨hf, hI, hreg⟩

theorem exists_admissible_prefix : Specs.JointGeometry.Residual.exists_admissible_prefixType.{u} := by
  intro K _ _ n d V hd hV
  suffices ∀ m : ℕ, ∃ G : List (S K n), Admissible d V G ∧ G.length ≤ m ∧
      (I G G.length = ⊤ ∨ G.length = m) from this n
  intro m
  induction m with
  | zero => exact ⟨[], ⟨hd, fun j => Fin.elim0 j⟩, Nat.le_refl _, Or.inr rfl⟩
  | succ m ih =>
    obtain ⟨G, hG, hlen, hstop⟩ := ih
    by_cases hI : I G G.length = ⊤
    · exact ⟨G, hG, Nat.le_succ_of_le hlen, Or.inl hI⟩
    · have hlen' := hstop.resolve_left hI
      obtain ⟨f, hf, hreg⟩ := exists_regular_form hd hV G G.length hI
      have heq : (G ++ [f]).length = m + 1 := by simp [hlen']
      exact ⟨G ++ [f], admissible_append hG hf hI hreg, heq.le, Or.inr heq⟩

end JointGeometry.Residual
