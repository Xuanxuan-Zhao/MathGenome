import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CyclicForms
import Mathlib.RingTheory.Trace.Basic

open Polynomial IntermediateField Module
namespace JointFoundations.FND03.CyclicForms

theorem kummerGenerator : kummerGeneratorType := by
  intro F L _ _ _ _ _ _ p _ hd hζ
  subst p
  obtain ⟨z, ⟨b, hb⟩, hz⟩ := exists_root_adjoin_eq_top_of_isCyclic F L hζ
  exact ⟨z, b, hb.symm, hz⟩

private lemma lastDifference {F L : Type*} [Field F] [Field L] [Algebra F L]
    (D : End F L) (n : ℕ) (x : L) (hn : (D ^ n) x = 0) (hx : D x ≠ 0) :
    ∃ y, D y ≠ 0 ∧ D (D y) = 0 := by
  induction n generalizing x with
  | zero =>
    simp at hn
    simp [hn] at hx
  | succ n ih =>
    by_cases h : D (D x) = 0
    · exact ⟨x, hx, h⟩
    rw [pow_succ] at hn
    exact ih (D x) hn h

theorem artinSchreierGenerator : artinSchreierGeneratorType := by
  intro F L _ _ _ _ _ hc p hp _ hd
  have := charP_of_injective_algebraMap (algebraMap F L).injective p
  obtain ⟨σ, hσ⟩ := hc
  have hord := orderOf_eq_card_of_forall_mem_zpowers hσ
  rw [IsGalois.card_aut_eq_finrank, hd] at hord
  have hne : σ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hord
    exact hp.out.ne_one hord.symm
  let D : End F L := σ.toLinearMap - 1
  have hnil : D ^ p = 0 := by
    have := charP_of_injective_algebraMap (algebraMap F (End F L)).injective p
    have hpow : σ ^ p = 1 := hord ▸ pow_orderOf_eq_one σ
    unfold D
    rw [sub_pow_char_of_commute p (Commute.one_right _), one_pow,
      ← AlgEquiv.pow_toLinearMap, hpow]
    exact sub_self _
  obtain ⟨x, hx⟩ : ∃ x, D x ≠ 0 := by
    by_contra! h
    exact hne (AlgEquiv.ext fun x => sub_eq_zero.mp (h x))
  obtain ⟨y, hy, hy'⟩ := lastDifference D p x (by rw [hnil]; rfl) hx
  have hfix : σ (D y) = D y := sub_eq_zero.mp hy'
  let z := y / D y
  have hz : σ z = z + 1 := by
    unfold z
    rw [map_div₀, hfix, add_comm, ← sub_eq_iff_eq_add, ← sub_div, show σ y - y = D y from rfl, div_self hy]
  have hb : z ^ p - z ∈ (⊥ : IntermediateField F L) := by
    apply (IsGalois.mem_bot_iff_fixed _).mpr
    intro τ
    obtain ⟨n, rfl : σ ^ n = τ⟩ := mem_powers_iff_mem_zpowers.mpr (hσ τ)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_sub, map_pow, hz, add_pow_char,
        one_pow, add_sub_add_right_eq_sub]
  obtain ⟨b, hb'⟩ := mem_bot.mp hb
  refine ⟨z, b, hb'.symm, ?_⟩
  have := isSimpleOrder_of_finrank_prime F L (hd.symm ▸ hp.out)
  rcases eq_bot_or_eq_top F⟮z⟯ with h | h
  · have hm := mem_adjoin_simple_self F z
    rw [h] at hm
    have := (IsGalois.mem_bot_iff_fixed z).mp hm σ
    simp [this] at hz
  · exact h

private lemma traceFrobenius {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] (p : ℕ) [Fact p.Prime] [CharP F p]
    (x : L) : Algebra.trace F L (x ^ p) = (Algebra.trace F L x) ^ p := by
  have := charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [map_pow (algebraMap F (AlgebraicClosure F)), trace_eq_sum_embeddings, trace_eq_sum_embeddings]
  simp only [map_pow]
  exact (map_sum (frobenius (AlgebraicClosure F) p) (fun σ : L →ₐ[F] AlgebraicClosure F => σ x) Finset.univ).symm

private lemma descendRoot {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (b : F) (x : L) (hx : x ^ p - x = algebraMap F L b) (hd : finrank F L < p) :
    ∃ y : F, y ^ p - y = b := by
  have hn : (finrank F L : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt finrank_pos hd
  have ht := congrArg (Algebra.trace F L) hx
  rw [map_sub, traceFrobenius p, Algebra.trace_algebraMap, nsmul_eq_mul] at ht
  have hc : (finrank F L : F) ^ p = finrank F L := by
    rw [← frobenius_def, map_natCast]
  refine ⟨Algebra.trace F L x / (finrank F L : F), ?_⟩
  rw [div_pow, hc, ← sub_div, ht, mul_div_cancel_left₀ _ hn]

theorem artinSchreierDichotomy : artinSchreierDichotomyType := by
  intro F _ p hp _ b
  let f : F[X] := X ^ p - X - C b
  have hlt : (X + C b).degree < (p : WithBot ℕ) := by
    rw [degree_X_add_C]
    exact_mod_cast hp.out.one_lt
  have hm : f.Monic := by
    unfold f
    rw [sub_sub]
    exact monic_X_pow_sub hlt
  have hd : f.degree = p := by
    unfold f
    rw [sub_sub, degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hlt),
      degree_X_pow]
  have hdeg : f.natDegree = p := natDegree_eq_of_degree_eq_some hd
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) f
    (by rw [hd]; exact_mod_cast hp.out.ne_zero)
  have hi : IsIntegral F x := ⟨f, hm, hx⟩
  have dvd := minpoly.dvd F x hx
  by_cases h : (minpoly F x).natDegree < p
  · left
    have hs : f.Separable := by
      rw [separable_def]
      refine ⟨0, -1, ?_⟩
      simp [f, derivative_X_pow]
    have := adjoin.finiteDimensional hi
    have : Algebra.IsSeparable F F⟮x⟯ :=
      (isSeparable_adjoin_simple_iff_isSeparable F _).mpr (hs.of_dvd dvd)
    apply descendRoot p b (AdjoinSimple.gen F x)
    · apply Subtype.ext
      change x ^ p - x = algebraMap F (AlgebraicClosure F) b
      simpa [f, sub_eq_zero] using hx
    · rwa [adjoin.finrank hi]
  · have he : f = minpoly F x := eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hi) hm dvd (hdeg ▸ le_of_not_gt h)
    exact Or.inr ⟨by change Irreducible f; rw [he]; exact minpoly.irreducible hi, hdeg⟩

end JointFoundations.FND03.CyclicForms
