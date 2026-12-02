import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompleteLattice
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CyclicCounterexample
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CyclicObstruction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CyclicRelationCriterion

/-! The smallest counterexample reduction in CS15. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A} {p : ℕ}

private theorem card_proper_subset_lt [Finite A] {U : Set A}
    (hU : U ≠ Set.univ) : Nat.card U < Nat.card A := by
  by_contra! hcard
  have hsurj : Function.Surjective (Subtype.val : U → A) :=
    (Subtype.val_injective.bijective_of_nat_card_le hcard).2
  apply hU
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨y, rfl⟩ := hsurj x
  exact y.property

private theorem card_quotient_lt [Finite A] (θ : Congruence M) (hθ : θ ≠ ⊥) :
    Nat.card (Quotient θ.toSetoid) < Nat.card A := by
  by_contra! hcard
  have hinj := (θ.quotientMap_surjective.bijective_of_nat_card_le hcard).1
  apply hθ
  apply bot_unique
  intro a b hab
  exact (Congruence.bot_rel_iff a b).2 (hinj ((θ.quotientMap_eq_iff a b).2 hab))

/-- A tuple in a subalgebra with a cyclic term forces a constant in the
original cyclic relation, by restricting to the power of that subalgebra. -/
private theorem constant_of_tuple_in_subuniverse [Finite A] (hp : 2 ≤ p)
    (hM : IsIdempotentAlgebra M) {R : Set (Fin p → A)}
    (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R)
    (hrotate : ∀ a ∈ R, a ∘ finRotate p ∈ R)
    {U : Set A} (hU : IsSubuniverse M U) {a : Fin p → A} (ha : a ∈ R)
    (haU : ∀ i, a i ∈ U)
    (hc : ∃ c : Term S (Fin p), IsCyclic (fun b => c.eval hU.algebra b)) :
    ∃ b : A, (fun _ : Fin p => b) ∈ R := by
  let i₀ : Fin p := ⟨0, by omega⟩
  let : Nonempty U := ⟨⟨a i₀, haU i₀⟩⟩
  let f : Hom (Algebra.pi (fun _ : Fin p => hU.algebra)) (Algebra.pi (fun _ : Fin p => M)) :=
    Hom.piLift (fun i => hU.inclusion.comp (Hom.piProj (fun _ : Fin p => hU.algebra) i))
  have hdiag (σ : S.Symbol) (b : U) : hU.algebra.op σ (fun _ => b) = b :=
    Subtype.ext ((hM σ).2 b.val)
  obtain ⟨b, hb⟩ := (cyclicTerm_iff_constant_in_cyclicSubalgebras hU.algebra p hdiag hp).1 hc
    (f ⁻¹' R) (f.isSubuniverse_preimage hR) ⟨fun i => ⟨a i, haU i⟩, ha⟩
    (fun b hb => hrotate (f b) hb)
  exact ⟨b.val, hb⟩

private theorem cyclic_eval_finCycle {c : Term S (Fin p)}
    (hc : IsCyclic (fun a => c.eval M a)) (a : Fin p → A) (i : Fin p) :
    c.eval M (a ∘ finCycle i) = c.eval M a := by
  rw [finCycle_eq_finRotate_iterate]
  induction i.val with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ, ← Function.comp_assoc]
    exact (hc.2.2 _).trans ih

/-- The term used in the quotient can be evaluated on the same shifts in
the original algebra, where its output lies in a single congruence class. -/
private theorem tuple_in_congruence_class
    {R : Set (Fin p → A)} (hR : IsSubuniverse (Algebra.pi (fun _ : Fin p => M)) R)
    (hrotate : ∀ ⦃a⦄, a ∈ R → a ∘ finRotate p ∈ R) (hRn : R.Nonempty)
    (θ : Congruence M) {c : Term S (Fin p)}
    (hc : IsCyclic (fun a => c.eval θ.quotientAlgebra a)) :
    ∃ b ∈ R, ∃ q : Quotient θ.toSetoid, ∀ i, θ.quotientMap (b i) = q := by
  obtain ⟨a, ha⟩ := hRn
  let shifts (j : Fin p) : Fin p → A := a ∘ finCycle j
  let b := c.eval (Algebra.pi (fun _ : Fin p => M)) shifts
  refine ⟨b, hR.eval_mem c shifts (fun j => cyclicShift_mem hrotate j ha),
    c.eval θ.quotientAlgebra (θ.quotientMap ∘ a), fun i => ?_⟩
  let _ := i.neZero
  have hcoord (j : Fin p) : shifts j i = shifts i j :=
    congrArg a (add_comm i j)
  change θ.quotientMap (Hom.piProj (fun _ : Fin p => M) i b) = _
  dsimp only [b]
  rw [Hom.map_eval, Hom.map_eval]
  have hargs : θ.quotientMap ∘ Hom.piProj (fun _ : Fin p => M) i ∘ shifts =
      (θ.quotientMap ∘ a) ∘ finCycle i :=
    funext (fun j => congrArg θ.quotientMap (hcoord j))
  rw [hargs]
  exact cyclic_eval_finCycle hc _ i

/-- CS15. A smallest counterexample for the fixed Taylor system is simple
and carries a nonempty cyclic subalgebra without constant tuples. -/
theorem exists_smallest_cyclic_counterexample :
    CyclicCounterexampleSpec.existsSmallestCyclicCounterexample.{s, u} := by
  classical
  intro S A hFin hNe p m M t left right hp hAp _ hM ht hcounter
  let counterexample (k : ℕ) : Prop :=
    ∃ (B : Type u) (_ : Finite B) (_ : Nonempty B) (N : Algebra S B),
      Nat.card B = k ∧ IsIdempotentAlgebra N ∧
      CyclicCounterexampleSpec.satisfiesTaylorSystem N t left right ∧
      ¬ CyclicCounterexampleSpec.hasCyclicTerm N p
  have hA : counterexample (Nat.card A) := ⟨A, hFin, hNe, M, rfl, hM, ht, hcounter⟩
  have hex : ∃ k, counterexample k := ⟨Nat.card A, hA⟩
  obtain ⟨B, hBFin, hBNe, N, hcard, hN, hNt, hNc⟩ := Nat.find_spec hex
  have hle : Nat.card B ≤ Nat.card A := hcard ▸ Nat.find_min' hex hA
  have hmin {C : Type u} [Finite C] [Nonempty C] (P : Algebra S C)
      (hCB : Nat.card C < Nat.card B) (hP : IsIdempotentAlgebra P)
      (hPt : CyclicCounterexampleSpec.satisfiesTaylorSystem P t left right) :
      CyclicCounterexampleSpec.hasCyclicTerm P p := by
    by_contra hPc
    exact Nat.find_min hex (hcard ▸ hCB) ⟨C, inferInstance, inferInstance, P, rfl, hP, hPt, hPc⟩
  have hsub {U : Set B} (hU : IsSubuniverse N U) (hUne : U.Nonempty) (hUproper : U ≠ Set.univ) :
      CyclicCounterexampleSpec.hasCyclicTerm hU.algebra p := by
    let : Nonempty U := hUne.to_subtype
    exact hmin hU.algebra (card_proper_subset_lt hUproper)
      (fun σ => ⟨(hN σ).1, fun b => Subtype.ext ((hN σ).2 b.val)⟩)
      ⟨⟨hNt.1.1, satisfiesIdentity_subuniverse hU hNt.1.2⟩,
        fun i => satisfiesIdentity_subuniverse hU (hNt.2 i)⟩
  have hquot (θ : Congruence N) (hQ : Nat.card (Quotient θ.toSetoid) < Nat.card B) :
      CyclicCounterexampleSpec.hasCyclicTerm θ.quotientAlgebra p := by
    let _ := θ.quotient_nonempty hBNe
    let _ := Finite.of_surjective _ θ.quotientMap_surjective
    refine hmin θ.quotientAlgebra hQ (fun σ => ⟨(hN σ).1, fun b => ?_⟩)
      ⟨⟨hNt.1.1, satisfiesIdentity_quotient θ hNt.1.2⟩,
        fun i => satisfiesIdentity_quotient θ (hNt.2 i)⟩
    obtain ⟨a, rfl⟩ := θ.quotientMap_surjective b
    change θ.quotientAlgebra.op σ (fun _ => θ.quotientMap a) = θ.quotientMap a
    rw [← θ.quotientMap.map_op, (hN σ).2 a]
  have hp2 := hp.two_le
  let i₀ : Fin p := ⟨0, by omega⟩
  have hfail : ¬ ∀ R : Set (Fin p → B), IsSubuniverse (Algebra.pi (fun _ : Fin p => N)) R →
      R.Nonempty → (∀ a ∈ R, a ∘ finRotate p ∈ R) → ∃ b : B, (fun _ : Fin p => b) ∈ R :=
    fun h => hNc ((cyclicTerm_iff_constant_in_cyclicSubalgebras N p
      (fun σ => (hN σ).2) hp2).2 h)
  push Not at hfail
  obtain ⟨R, hR, hRn, hrotate, hnoconst⟩ := hfail
  have hObstruction : IsCyclicObstruction N R := by
    refine ⟨hp, hle.trans_lt hAp, hN, hRn, hR, fun a ha => hrotate a ha, hnoconst, ?_⟩
    intro U hU hUproper a ha haU
    have hUne : U.Nonempty := ⟨a i₀, haU i₀⟩
    obtain ⟨b, hb⟩ := constant_of_tuple_in_subuniverse hp2 hN hR hrotate hU ha haU
      (hsub hU hUne hUproper)
    exact hnoconst b hb
  have hsimple : N.IsSimple := by
    refine ⟨?_, fun θ => ?_⟩
    · apply not_subsingleton_iff_nontrivial.mp
      intro h
      obtain ⟨a, ha⟩ := hRn
      exact hnoconst (a i₀) ((funext fun i => h.elim (a i) (a i₀)) ▸ ha)
    · by_cases hθ : θ = ⊥
      · exact Or.inl hθ
      · right
        obtain ⟨c, hc⟩ := hquot θ (card_quotient_lt θ hθ)
        obtain ⟨b, hb, q, hq⟩ := tuple_in_congruence_class hR (fun a ha => hrotate a ha) hRn θ hc
        let U : Set B := {a | θ.quotientMap a = q}
        have hU : IsSubuniverse N U := by
          intro σ a ha
          change θ.quotientMap (N.op σ a) = q
          rw [θ.quotientMap.map_op, show (fun i => θ.quotientMap (a i)) = (fun _ => q) from funext ha]
          rw [← hq i₀, ← θ.quotientMap.map_op, (hN σ).2 (b i₀)]
        have hUfull : U = Set.univ := by
          by_contra hUproper
          exact hObstruction.no_proper_subalgebra hU hUproper hb hq
        apply top_unique
        intro x y _
        have hx : x ∈ U := hUfull ▸ Set.mem_univ x
        have hy : y ∈ U := hUfull ▸ Set.mem_univ y
        exact (θ.quotientMap_eq_iff x y).1 ((show θ.quotientMap x = q from hx).trans hy.symm)
  exact ⟨B, hBFin, hBNe, N, hle, hN, hNt, hNc, hmin, hsub, hquot, hsimple,
    R, hObstruction, hObstruction.coordinate_surjective, hObstruction.prefix_one⟩

end TopicsUA.CSP
