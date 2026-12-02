import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.MinimalClassification
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalAbelianGroup
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalAffineClone
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalTwoElementClones
import Batteries.Tactic.OpenPrivate

/-! Existence and uniqueness of the polynomial type of a finite minimal algebra. -/

universe s t r u v w k

namespace TopicsUA.Tame

open UniversalAlgebra BigOperators

open private transport_trans transport_cancel essential_transport not_essential_of_eq_at
  polynomial_mem_of_operations PreservesMeet boolMeet boolJoin boolNeg flipBool
  transport_flip_meet transport_flip_neg from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalTwoElementClones

variable {S : Signature.{s}} {T : Signature.{t}} {R : Signature.{r}}
  {A : Type u} {B : Type v} {D : Type w}
  {M : Algebra S A} {N : Algebra T B} {P : Algebra R D}

private theorem pullback_polynomial_iff {e : A ≃ B} (h : PolynomiallyEquivalent M N e)
    {n : Nat} (f : (Fin n → B) → B) :
    IsPolynomial M (transportOperation e.symm f) ↔ IsPolynomial N f := by
  have hc : transportOperation e (transportOperation e.symm f) = f := by
    simpa only [Equiv.symm_symm] using transport_cancel e.symm f
  simpa only [hc] using
    (polynomiallyEquivalent_iff_polynomial M N e).mp h n (transportOperation e.symm f)

private theorem model_polynomial_iff {e : A ≃ B} {d : A ≃ D}
    (he : PolynomiallyEquivalent M N e) (hd : PolynomiallyEquivalent M P d)
    {n : Nat} (f : (Fin n → B) → B) :
    IsPolynomial N f ↔ IsPolynomial P (transportOperation (e.symm.trans d) f) := by
  rw [transport_trans, ← (polynomiallyEquivalent_iff_polynomial M P d).mp hd]
  exact (pullback_polynomial_iff he f).symm

private theorem type1_excludes_binary (h : HasPolynomialType1 M)
    {e : A ≃ B} (he : PolynomiallyEquivalent M N e)
    {f : (Fin 2 → B) → B} (hf : IsPolynomial N f)
    (h0 : EssentialCoordinate f 0) (h1 : EssentialCoordinate f 1) : False := by
  obtain ⟨_, _, G, hG⟩ := (hasPolynomialType1_iff M).mp h
  obtain (⟨a, ha⟩ | ⟨i, g, _, hg⟩) :=
    (hG 2 _).mp ((pullback_polynomial_iff he f).mpr hf)
  · exact not_essential_of_eq_at (fun x y _ => (ha x).trans (ha y).symm)
      (essential_transport e.symm h0)
  · fin_cases i
    · exact not_essential_of_eq_at (fun x y hxy => by
          rw [hg x, hg y]
          exact congrArg g (hxy 0 (by decide)))
        (essential_transport e.symm h1)
    · exact not_essential_of_eq_at (fun x y hxy => by
          rw [hg x, hg y]
          exact congrArg g (hxy 1 (by decide)))
        (essential_transport e.symm h0)

private theorem type1_excludes_type2 (h1 : HasPolynomialType1 M) (h2 : HasPolynomialType2 M) :
    False := by
  classical
  obtain ⟨_, hn, K, field, _, V, group, moduleStructure, e, he⟩ := h2
  let := field
  let := group
  let := moduleStructure
  obtain ⟨a, b, hab⟩ := hn.exists_pair_ne
  have hab' := e.injective.ne hab
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  apply type1_excludes_binary h1 he (IsPolynomial.op (vectorSpaceAlgebra K V) none)
  · refine ⟨fun _ => 0, e a, e b, ?_⟩
    simpa [vectorSpaceAlgebra, PolynomialTypesSpec.vectorSpaceAlgebraValue,
      Function.update_of_ne h01.symm] using hab'
  · refine ⟨fun _ => 0, e a, e b, ?_⟩
    simpa [vectorSpaceAlgebra, PolynomialTypesSpec.vectorSpaceAlgebraValue,
      Function.update_of_ne h01] using hab'

private theorem boolMeet_essential :
    EssentialCoordinate boolMeet 0 ∧ EssentialCoordinate boolMeet 1 := by
  constructor
  · exact ⟨fun _ => true, false, true, by simp [boolMeet]⟩
  · exact ⟨fun _ => true, false, true, by simp [boolMeet]⟩

private theorem type1_excludes_boolMeet {N : Algebra T Bool}
    (h1 : HasPolynomialType1 M) (hmeet : IsPolynomial N boolMeet)
    (h : ∃ e : A ≃ Bool, PolynomiallyEquivalent M N e) : False := by
  obtain ⟨e, he⟩ := h
  exact type1_excludes_binary h1 he hmeet boolMeet_essential.1 boolMeet_essential.2

private theorem transport_pair {n₀ n₁ : B} (e : A ≃ B) (f : (Fin 2 → A) → A) :
    transportOperation e f ![n₀, n₁] = e (f ![e.symm n₀, e.symm n₁]) := by
  change e (f (fun i => e.symm (![n₀, n₁] i))) = _
  congr 2
  funext i
  fin_cases i <;> rfl

/-- In the sum at opposite corners, each coordinate contributes the same two terms. -/
private theorem affine_rectangle {K : Type k} [Field K] [AddCommGroup B] [Module K B]
    {f : (Fin 2 → B) → B} (hf : IsAffineOperation K f) (a b : B) :
    f ![a, a] + f ![b, b] = f ![a, b] + f ![b, a] := by
  obtain ⟨c, q, h⟩ := hf
  simp only [h, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  abel

private theorem type2_excludes_boolMeet {N : Algebra T Bool}
    (h2 : HasPolynomialType2 M) (hmeet : IsPolynomial N boolMeet)
    (h : ∃ e : A ≃ Bool, PolynomiallyEquivalent M N e) : False := by
  obtain ⟨e, he⟩ := h
  obtain ⟨_, _, K, field, _, V, group, moduleStructure, d, hd⟩ := h2
  let := field
  let := group
  let := moduleStructure
  let E := e.symm.trans d
  -- The transported meet has three equal corner values and a different fourth value.
  have hpol : IsPolynomial (vectorSpaceAlgebra K V) (transportOperation E boolMeet) :=
    (model_polynomial_iff he hd boolMeet).mp hmeet
  have heq := affine_rectangle ((vectorSpace_polynomial_iff K _).mp hpol) (E false) (E true)
  simp only [transport_pair, Equiv.symm_apply_apply, boolMeet, Matrix.cons_val_zero,
    Matrix.cons_val_one, Bool.false_and, Bool.true_and] at heq
  exact (by decide : true ≠ false) (E.injective (add_left_cancel heq))

private theorem bool_equiv_cases (e : Bool ≃ Bool) : e = Equiv.refl Bool ∨ e = flipBool := by
  cases h : e false
  · have ht : e true = true := by
      cases ht : e true
      · exact ((by decide : true ≠ false) (e.injective (ht.trans h.symm))).elim
      · rfl
    exact Or.inl (Equiv.ext fun x => by cases x <;> assumption)
  · have ht : e true = false := by
      cases ht : e true
      · rfl
      · exact ((by decide : true ≠ false) (e.injective (ht.trans h.symm))).elim
    exact Or.inr (Equiv.ext fun x => by cases x <;> assumption)

private theorem transport_refl {n : Nat} (f : (Fin n → A) → A) :
    transportOperation (Equiv.refl A) f = f := rfl

private theorem polynomial_monotone {N : Algebra T Bool}
    (hops : ∀ σ, Monotone (N.op σ)) {n : Nat} {f : (Fin n → Bool) → Bool}
    (hf : IsPolynomial N f) : Monotone f := by
  have hC : IsCloneWithConstants (fun (k : Nat) (f : (Fin k → Bool) → Bool) => Monotone f) := by
    refine ⟨?_, ?_, ?_⟩
    · intro k i x y hxy
      exact hxy i
    · intro k b x y hxy
      exact le_rfl
    · intro k m f g hf hg x y hxy
      exact hf (fun i => hg i hxy)
  exact polynomial_mem_of_operations hC N hops hf

private theorem boolMeet_monotone : Monotone boolMeet := by
  intro x y h
  change (x 0 && x 1) ≤ (y 0 && y 1)
  exact (by decide : ∀ a b c d : Bool, a ≤ c → b ≤ d → (a && b) ≤ (c && d))
    _ _ _ _ (h 0) (h 1)

private theorem boolJoin_monotone : Monotone boolJoin := by
  intro x y h
  change (x 0 || x 1) ≤ (y 0 || y 1)
  exact (by decide : ∀ a b c d : Bool, a ≤ c → b ≤ d → (a || b) ≤ (c || d))
    _ _ _ _ (h 0) (h 1)

private theorem type3_excludes_monotone {N : Algebra T Bool}
    (h3 : HasPolynomialType3 M) (hops : ∀ σ, Monotone (N.op σ))
    (h : ∃ e : A ≃ Bool, PolynomiallyEquivalent M N e) : False := by
  obtain ⟨e, he⟩ := h3
  obtain ⟨d, hd⟩ := h
  have hpol := (model_polynomial_iff he hd boolNeg).mp
    (IsPolynomial.op twoElementBooleanAlgebra .complement)
  have hneg : IsPolynomial N boolNeg := by
    rcases bool_equiv_cases (e.symm.trans d) with hr | hf
    · rwa [hr, transport_refl] at hpol
    · rw [hf] at hpol
      exact transport_flip_neg ▸ hpol
  have hle : (fun _ : Fin 1 => false) ≤ fun _ => true := fun _ => by
    change false ≤ true
    decide
  have hbad : true ≤ false := polynomial_monotone hops hneg hle
  exact (by decide : ¬ true ≤ false) hbad

private theorem semilattice_excludes_join : ¬ IsPolynomial twoElementSemilattice boolJoin := by
  have hC : IsCloneWithConstants (fun _ f => PreservesMeet f) := by
    refine ⟨fun _ _ _ => rfl, fun _ b _ _ => ?_, ?_⟩
    · cases b <;> rfl
    · intro k n f g hf hg x y
      change f (fun i => g i (fun j => x j && y j)) = (f (fun i => g i x) && f (fun i => g i y))
      rw [show (fun i => g i (fun j => x j && y j)) = (fun i => g i x && g i y) from
        funext (fun i => hg i x y)]
      exact hf _ _
  have hops (σ : twoElementSemilatticeSignature.Symbol) :
      PreservesMeet (twoElementSemilattice.op σ) := by
    intro x y
    change ((x 0 && y 0) && (x 1 && y 1)) = ((x 0 && x 1) && (y 0 && y 1))
    ac_rfl
  intro h
  have hm := polynomial_mem_of_operations hC twoElementSemilattice hops h
  have hbad : false = true := hm ![true, false] ![false, true]
  exact Bool.false_ne_true hbad

private theorem type4_excludes_type5 (h4 : HasPolynomialType4 M) (h5 : HasPolynomialType5 M) :
    False := by
  obtain ⟨e, he⟩ := h4
  obtain ⟨d, hd⟩ := h5
  change PolynomiallyEquivalent M twoElementLattice e at he
  change PolynomiallyEquivalent M twoElementSemilattice d at hd
  apply semilattice_excludes_join
  -- Relabeling the lattice preserves the pair of operations, with a swap under complement.
  rcases bool_equiv_cases (e.symm.trans d) with hr | hf
  · simpa only [hr, transport_refl] using
      (model_polynomial_iff he hd boolJoin).mp (IsPolynomial.op twoElementLattice .join)
  · simpa only [hf, show transportOperation flipBool boolMeet = boolJoin from transport_flip_meet]
      using (model_polynomial_iff he hd boolMeet).mp (IsPolynomial.op twoElementLattice .meet)

private theorem polynomial_types_disjoint (i j : Fin 5) (hij : i < j) :
    ![HasPolynomialType1 M, HasPolynomialType2 M, HasPolynomialType3 M,
      HasPolynomialType4 M, HasPolynomialType5 M] i →
    ![HasPolynomialType1 M, HasPolynomialType2 M, HasPolynomialType3 M,
      HasPolynomialType4 M, HasPolynomialType5 M] j → False := by
  fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ _ < _) hij)
  · exact type1_excludes_type2
  · exact fun h₁ => type1_excludes_boolMeet h₁ (IsPolynomial.op twoElementBooleanAlgebra .meet)
  · exact fun h₁ => type1_excludes_boolMeet h₁ (IsPolynomial.op twoElementLattice .meet)
  · exact fun h₁ => type1_excludes_boolMeet h₁ (IsPolynomial.op twoElementSemilattice ())
  · exact fun h₂ => type2_excludes_boolMeet h₂ (IsPolynomial.op twoElementBooleanAlgebra .meet)
  · exact fun h₂ => type2_excludes_boolMeet h₂ (IsPolynomial.op twoElementLattice .meet)
  · exact fun h₂ => type2_excludes_boolMeet h₂ (IsPolynomial.op twoElementSemilattice ())
  · intro h₃ h₄
    exact type3_excludes_monotone h₃
      (N := twoElementLattice) (fun σ => by cases σ; exacts [boolMeet_monotone, boolJoin_monotone]) h₄
  · exact fun h₃ => type3_excludes_monotone h₃ (N := twoElementSemilattice) (fun _ => boolMeet_monotone)
  · exact type4_excludes_type5

private theorem minimal_has_polynomial_type (M : Algebra S A) (h : IsMinimalPolynomialAlgebra M) :
    HasPolynomialType1 M ∨ HasPolynomialType2 M ∨ HasPolynomialType3 M ∨
      HasPolynomialType4 M ∨ HasPolynomialType5 M := by
  classical
  by_cases htwo : Nat.card A = 2
  · exact classify_two_element_minimal_algebra M h htwo
  let := h.1
  let := h.2.1
  have hcard : 3 ≤ Nat.card A := by
    have := Finite.one_lt_card (α := A)
    omega
  by_cases hess : ∃ (n : Nat) (f : (Fin n → A) → A), IsPolynomial M f ∧
      ∃ i j : Fin n, i ≠ j ∧ EssentialCoordinate f i ∧ EssentialCoordinate f j
  · obtain ⟨G, hG⟩ := exists_addCommGroup_polynomials M h hcard hess
    let := G
    exact Or.inr (Or.inl (hasPolynomialType2_of_polynomialGroup M h hcard hG.1
      ((isPolynomial_unary_iff M (fun x : A => -x)).mp hG.2)))
  · apply Or.inl (hasPolynomialType1_of_essentiallyUnary M h ?_)
    intro n f hf i j hi hj
    by_contra hij
    exact hess ⟨n, f, hf, i, j, hij, hi, hj⟩

/-- A finite minimal algebra realizes exactly one type in Pálfy's classification. -/
theorem classify_finite_minimal_algebra (M : Algebra S A) (h : IsMinimalPolynomialAlgebra M) :
    ∃! i : Fin 5,
      ![HasPolynomialType1 M, HasPolynomialType2 M, HasPolynomialType3 M,
        HasPolynomialType4 M, HasPolynomialType5 M] i := by
  have hex : ∃ i : Fin 5,
      ![HasPolynomialType1 M, HasPolynomialType2 M, HasPolynomialType3 M,
        HasPolynomialType4 M, HasPolynomialType5 M] i := by
    rcases minimal_has_polynomial_type M h with h₁ | h₂ | h₃ | h₄ | h₅
    · exact ⟨0, h₁⟩
    · exact ⟨1, h₂⟩
    · exact ⟨2, h₃⟩
    · exact ⟨3, h₄⟩
    · exact ⟨4, h₅⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj => ?_⟩
  rcases lt_trichotomy j i with hji | hji | hij
  · exact (polynomial_types_disjoint j i hji hj hi).elim
  · exact hji
  · exact (polynomial_types_disjoint i j hij hi hj).elim

end TopicsUA.Tame
