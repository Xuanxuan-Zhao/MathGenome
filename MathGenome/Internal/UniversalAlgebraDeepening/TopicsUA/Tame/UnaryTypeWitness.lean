import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.UnaryTypeWitness
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.VarietyTypes
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.FreeDiagonalProjectionFactor
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.TermConditions
import Batteries.Tactic.OpenPrivate

/-! The type-one witness in the converse direction of TC12. -/

universe s u w

namespace TopicsUA.Tame

open UniversalAlgebra

open private IsUnaryPolynomial.map_rel from
  MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.PrincipalChains
open private generated_with_pair_eq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalRetractions
open private unary_polynomial_comp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.UnaryChains

section Trace

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}
  [Finite A] [Nonempty A] {α β : Congruence M}

/-- A separating pair generates the upper congruence over the lower one, so
a chain in the chosen upper class has a separating polynomial edge. -/
private theorem exists_return_polynomial
    (h : IsPrimeInterval α β) {a b c d : A}
    (hab : β a b) (hne : ¬ α a b) (hcd : β c d) (hsep : ¬ α c d) :
    ∃ r : A → A, IsUnaryPolynomial M r ∧ β (r c) a ∧ ¬ α (r c) (r d) := by
  classical
  let R (x y : A) := x = c ∧ y = d
  have hgen : Congruence.generated M (fun x y => α x y ∨ R x y) a b := by
    rw [show Congruence.generated M (fun x y => α x y ∨ R x y) = β from
      generated_with_pair_eq h hcd hsep]
    exact hab
  have chain := (generated_union_iff_unary_polynomial_chain M R α a b).mp hgen
  let edge (x y : A) := α x y ∨
    ∃ c' d', R c' d' ∧ ∃ p : A → A, IsUnaryPolynomial M p ∧ x = p c' ∧ y = p d'
  change Relation.ReflTransGen (Relation.SymmGen edge) a b at chain
  by_contra! hcollapse
  have step (x y : A) (hx : β x a) (hxy : edge x y) : β y a ∧ α x y := by
    rcases hxy with hα | ⟨_, _, ⟨rfl, rfl⟩, p, hp, rfl, rfl⟩
    · exact ⟨β.toSetoid.trans' (β.toSetoid.symm' (h.1.le hα)) hx, hα⟩
    · exact ⟨β.toSetoid.trans' (β.toSetoid.symm' (IsUnaryPolynomial.map_rel hp β hcd)) hx,
        hcollapse p hp hx⟩
  have stepRev (x y : A) (hx : β x a) (hyx : edge y x) : β y a ∧ α x y := by
    rcases hyx with hα | ⟨_, _, ⟨rfl, rfl⟩, p, hp, rfl, rfl⟩
    · exact ⟨β.toSetoid.trans' (h.1.le hα) hx, α.toSetoid.symm' hα⟩
    · have hy := β.toSetoid.trans' (IsUnaryPolynomial.map_rel hp β hcd) hx
      exact ⟨hy, α.toSetoid.symm' (hcollapse p hp hy)⟩
  have stays : β b a ∧ α a b := by
    clear hgen hab hne
    induction chain with
    | refl => exact ⟨β.toSetoid.refl' _, α.toSetoid.refl' _⟩
    | @tail x y _ hedge ih =>
      have ⟨hy, hxy⟩ := hedge.elim (step x y ih.1) (stepRev x y ih.1)
      exact ⟨hy, α.toSetoid.trans' ih.2 hxy⟩
  exact hne stays.2

/-- A prime pair whose upper class has two lower classes and only constant
and projection polynomials on them has a trace quotient of type one. -/
private theorem type_one_of_labeled_class
    (h : IsPrimeInterval α β) {a : A}
    (ε : {z : A // β z a} → Bool) (x y : {z : A // β z a})
    (hx : ε x = false) (hy : ε y = true)
    (hlabel : ∀ x y, α x.val y.val ↔ ε x = ε y)
    (hlocal : ∀ (n : Nat) (f : (Fin n → {z : A // β z a}) → {z : A // β z a}),
      IsLocalPolynomial M {z | β z a} f →
        (∃ b, ∀ z, ε (f z) = b) ∨ (∃ i : Fin n, ∀ z, ε (f z) = ε (z i))) :
    HasPrimeType α β (0 : Fin 5) := by
  classical
  let H : Set A := {z | β z a}
  have hxy : β x.val y.val := β.toSetoid.trans' x.property (β.toSetoid.symm' y.property)
  have hxySep : ¬ α x.val y.val := by
    intro he
    have heq := (hlabel x y).mp he
    rw [hx, hy] at heq
    contradiction
  obtain ⟨U, hU⟩ := exists_minimalSet h
  obtain ⟨s, hs, hsRange, hsSep⟩ := hU.exists_polynomial_separating_pair h hxy hxySep
  have hsU (z : A) : s z ∈ U := hsRange ▸ Set.mem_range_self z
  have hsxy := IsUnaryPolynomial.map_rel hs β hxy
  let N : Set A := {z ∈ U | β (s x.val) z}
  have hN : IsTrace α β U N := isTrace_class (hsU _) (hsU _) hsxy hsSep
  have hsN (z : H) : s z.val ∈ N :=
    ⟨hsU _, IsUnaryPolynomial.map_rel hs β
      (β.toSetoid.trans' x.property (β.toSetoid.symm' z.property))⟩
  obtain ⟨r, hr, hrx, hrSep⟩ := exists_return_polynomial h hxy hxySep hsxy hsSep
  have hrH (z : N) : r z.val ∈ H :=
    β.toSetoid.trans' (β.toSetoid.symm' (IsUnaryPolynomial.map_rel hr β z.property.2))
      (β.toSetoid.trans' hrx x.property)
  let R (z : N) : H := ⟨r z.val, hrH z⟩
  let sx : N := ⟨s x.val, hsN x⟩
  let sy : N := ⟨s y.val, hsN y⟩

  -- The return map separates the two points of the trace. The composite
  -- has a polynomial inverse on the minimal set, which gives the other map.
  have hsInjectiveOnLabels (z z' : H)
      (he : α (s z.val) (s z'.val)) : α z.val z'.val := by
    by_contra hne
    have hneLabels : ε z ≠ ε z' := fun he' => hne ((hlabel z z').mpr he')
    cases hz : ε z <;> cases hz' : ε z'
    · exact hneLabels (hz.trans hz'.symm)
    · exact hsSep (α.toSetoid.trans'
        (IsUnaryPolynomial.map_rel hs α ((hlabel x z).mpr (hx.trans hz.symm)))
        (α.toSetoid.trans' he
          (IsUnaryPolynomial.map_rel hs α ((hlabel z' y).mpr (hz'.trans hy.symm)))))
    · exact hsSep (α.toSetoid.trans'
        (IsUnaryPolynomial.map_rel hs α ((hlabel x z').mpr (hx.trans hz'.symm)))
        (α.toSetoid.trans' (α.toSetoid.symm' he)
          (IsUnaryPolynomial.map_rel hs α ((hlabel z y).mpr (hz.trans hy.symm)))))
    · exact hneLabels (hz.trans hz'.symm)
  let g := s ∘ r
  have hg : IsUnaryPolynomial M g := unary_polynomial_comp (p := s) (q := r) hs hr
  have hgSep : ¬ α (g sx.val) (g sy.val) :=
    fun he => hrSep (hsInjectiveOnLabels (R sx) (R sy) he)
  obtain ⟨hImage, e, p, ⟨_, hp, he, hep⟩⟩ :=
    hU.exists_polynomial_inverse h hg (hsU _) (hsU _) hsxy hgSep
  have hImageEq : g '' U = U :=
    Minimal.eq_of_subset hU hImage.1 (by rintro z ⟨t, _, rfl⟩; exact hsU _)
  have hpFix (z : A) (hz : z ∈ U) : p (g z) = z := by
    calc
      p (g z) = p (e ⟨z, hz⟩).val := congrArg p (he ⟨z, hz⟩).symm
      _ = (e.symm (e ⟨z, hz⟩)).val := (hep (e ⟨z, hz⟩)).symm
      _ = z := congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
  have hpU (z : A) (hz : z ∈ U) : p z ∈ U := by
    have hz' : z ∈ g '' U := (Set.ext_iff.mp hImageEq z).mpr hz
    obtain ⟨t, ht, rfl⟩ := hz'
    rw [hpFix t ht]
    exact ht
  have hpN (z : N) : p z.val ∈ N := by
    have hrel : β (g sx.val) z.val :=
      β.toSetoid.trans' (β.toSetoid.symm' (hsN (R sx)).2) z.property.2
    have hrel' := IsUnaryPolynomial.map_rel hp β hrel
    rw [hpFix sx.val (hsU _)] at hrel'
    exact ⟨hpU z.val z.property.1, hrel'⟩
  let t := p ∘ s
  have ht : IsUnaryPolynomial M t := unary_polynomial_comp (p := p) (q := s) hp hs
  let T (z : H) : N := ⟨t z.val, hpN ⟨s z.val, hsN z⟩⟩
  have hTR (z : N) : T (R z) = z :=
    Subtype.ext (hpFix z.val z.property.1)

  let θ := traceCongruence α N
  let q := θ.quotientMap
  let label : TraceQuotient α N → Bool := Quotient.lift (ε ∘ R) (by
    intro z z' hzz'
    exact (hlabel (R z) (R z')).mp (IsUnaryPolynomial.map_rel hr α hzz'))
  have hlabelQ (z : N) : label (q z) = ε (R z) := rfl
  have hlabelInj : Function.Injective label := by
    intro z z'
    obtain ⟨b, rfl⟩ := θ.quotientMap_surjective z
    obtain ⟨b', rfl⟩ := θ.quotientMap_surjective z'
    intro heq
    have hα := (hlabel (R b) (R b')).mpr heq
    have htα := IsUnaryPolynomial.map_rel ht α hα
    change α (T (R b)).val (T (R b')).val at htα
    rw [hTR, hTR] at htα
    exact (θ.quotientMap_eq_iff b b').mpr htα

  refine ⟨U, N, hU, hN, ?_⟩
  change HasPolynomialType1 (traceQuotientAlgebra α N)
  apply (hasPolynomialType1_iff _).mpr
  refine ⟨Finite.of_surjective q θ.quotientMap_surjective, hN.trace_quotient_nontrivial, ⊥, ?_⟩
  intro n f
  constructor
  · intro hf
    obtain ⟨F, ⟨P, hP, hFP⟩, hF⟩ := (trace_quotient_polynomial_iff α N f).mp hf
    let L (z : Fin n → H) : H := R (F (fun i => T (z i)))
    have hL : IsLocalPolynomial M H L := by
      refine ⟨fun z => r (P (fun i => t (z i))), ?_, ?_⟩
      · exact ((isPolynomial_unary_iff M r).mpr hr).comp (g := fun _ z =>
          P (fun i => t (z i))) (fun _ => IsPolynomial.comp (f := P) hP (fun i =>
            ((isPolynomial_unary_iff M t).mpr ht).comp (fun _ => IsPolynomial.proj M i)))
      · intro z
        exact congrArg r (hFP (fun i => T (z i)))
    have hcomm (z : Fin n → N) :
        ε (L (fun i => R (z i))) = label (f (fun i => q (z i))) := by
      have hh : (fun i => T (R (z i))) = z := funext fun i => hTR (z i)
      change ε (R (F (fun i => T (R (z i))))) = _
      rw [hh, ← hF]
      exact (hlabelQ (F z)).symm
    rcases hlocal n L hL with ⟨b, hb⟩ | ⟨i, hi⟩
    · refine Or.inl ⟨f (fun _ => q sx), fun z => hlabelInj ?_⟩
      choose z' hz using fun i => θ.quotientMap_surjective (z i)
      rw [← funext hz, ← hcomm, ← hcomm, hb, hb]
    · refine Or.inr ⟨i, 1, (⊥ : Subgroup (Equiv.Perm _)).one_mem, fun z => hlabelInj ?_⟩
      change label (f z) = label (z i)
      choose z' hz using fun j => θ.quotientMap_surjective (z j)
      rw [← funext hz, ← hcomm, hi]
      rfl
  · rintro (⟨b, hb⟩ | ⟨i, e, he, hf⟩)
    · rw [funext hb]
      exact IsPolynomial.const _ b
    · have he' : e = 1 := Subgroup.mem_bot.mp he
      subst e
      rw [funext hf]
      exact IsPolynomial.proj _ i

end Trace

/-- A finite member of a locally finite variety without a Taylor term
realizes type one at a prime congruence interval. -/
theorem exists_unary_type_witness {S : Signature.{s}} (V : SetAlgClass.{s, w} S)
    (hV : V.IsVariety) (hfin : V.IsLocallyFinite) (hno : ¬ HasTaylorTerm V) :
    ∃ B : SetAlg.{s, w} S, V B ∧ Finite B.Carrier ∧
      ∃ α β : Congruence B.algebra, IsPrimeInterval α β ∧ HasPrimeType α β (0 : Fin 5) := by
  classical
  obtain ⟨hF, B, hB, ⟨e⟩⟩ := finite_free_in_variety V 2 (by decide) hV hfin
  obtain ⟨ε, hx, hy, hlocal, _, _, _, α, _, hα, hlabel⟩ :=
    free_diagonal_projection_factor V hV hfin hno
  let i := e.symm
  let α' := i.congruenceOrderIso α
  let β' := i.congruenceOrderIso (freeDiagonal V)
  let a := e.toEquiv (binaryGenerator V 0)
  let H : Set B.Carrier := {z | β' z a}
  let E : H ≃ freeDiagonalClass V := i.toEquiv.subtypeEquiv fun z => by
    change freeDiagonal V (e.toEquiv.symm z) (e.toEquiv.symm a) ↔
      freeDiagonal V (e.toEquiv.symm z) (binaryGenerator V 0)
    rw [show e.toEquiv.symm a = binaryGenerator V 0 from e.toEquiv.symm_apply_apply _]
  have hprime : IsPrimeInterval α' β' :=
    (apply_covBy_apply_iff i.congruenceOrderIso).mpr hα
  let hfinite : Finite B.Carrier := Finite.of_injective i.toEquiv i.toEquiv.injective
  let _ : Nonempty B.Carrier := B.nonempty
  refine ⟨B, hB, hfinite, α', β', hprime, ?_⟩
  apply type_one_of_labeled_class hprime (a := a) (ε ∘ E)
    (E.symm (markedDiagonalGenerator V 0)) (E.symm (markedDiagonalGenerator V 1))
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hx
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hy
  · intro z z'
    exact hlabel (E z) (E z')
  · intro n f hf
    let g (z : Fin n → freeDiagonalClass V) := E (f (fun j => E.symm (z j)))
    have hg : IsLocalPolynomial (binaryFreeAlgebra V) (freeDiagonalClass V) g := by
      obtain ⟨p, ⟨m, t, params, hp⟩, hfp⟩ := hf
      refine ⟨fun z => t.eval (binaryFreeAlgebra V) (Sum.elim z (fun j => i (params j))),
        ⟨m, t, fun j => i (params j), fun _ => rfl⟩, ?_⟩
      intro z
      change i ((f (fun j => E.symm (z j))).val) = _
      rw [hfp, hp]
      change i.toHom (t.eval B.algebra _) = _
      rw [i.toHom.map_eval]
      apply congrArg (t.eval (binaryFreeAlgebra V))
      funext j
      cases j with
      | inl j => exact congrArg Subtype.val (E.apply_symm_apply (z j))
      | inr j => rfl
    rcases hlocal n g hg with ⟨b, hb⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨b, fun z => by
        simpa only [g, Function.comp_apply, Equiv.symm_apply_apply] using hb (fun j => E (z j))⟩
    · exact Or.inr ⟨j, fun z => by
        simpa only [g, Function.comp_apply, Equiv.symm_apply_apply] using hj (fun j => E (z j))⟩

end TopicsUA.Tame
