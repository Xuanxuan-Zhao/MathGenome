import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.TraceTransport
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalTransport
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.Traces
import Batteries.Tactic.OpenPrivate

/-! Polynomial transport between traces of a prime congruence interval. -/

universe s u

namespace TopicsUA.Tame

open UniversalAlgebra

open private IsUnaryPolynomial.map_rel from
  MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.PrincipalChains
open private generated_with_pair_eq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalRetractions
open private unary_polynomial_comp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.UnaryChains

variable {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A]
  {M : Algebra S A} {α β : Congruence M} {U V N P : Set A}

/-- Project a chain in the target trace's ambient β-class onto the target minimal
set. A projected edge separates the generating pair and lands in the trace. -/
private theorem exists_polynomial_separating_into_trace (h : IsPrimeInterval α β)
    (hV : IsMinimalSet α β V) (hP : IsTrace α β V P)
    {a b : A} (hab : β a b) (hsep : ¬ α a b) :
    ∃ f : A → A, IsUnaryPolynomial M f ∧ Set.range f ⊆ V ∧ f a ∈ P ∧
      ¬ α (f a) (f b) := by
  obtain ⟨c, hc, d, hd, hcd, hcdSep⟩ := hP.exists_pair
  have hPClass := hP.eq_class hc
  have hPV : P ⊆ V := by
    rw [hPClass]
    exact fun _ hx => hx.1
  obtain ⟨e, he, heRange, _, heFix⟩ := hV.exists_idempotent_polynomial h
  have heInto (x : A) : e x ∈ V := heRange ▸ Set.mem_range_self x
  suffices ∃ q : A → A, IsUnaryPolynomial M q ∧ e (q a) ∈ P ∧
      ¬ α (e (q a)) (e (q b)) by
    obtain ⟨q, hq, hqa, hqab⟩ := this
    exact ⟨e ∘ q, unary_polynomial_comp (p := e) (q := q) he hq,
      Set.range_subset_iff.mpr (fun x => heInto (q x)), hqa, hqab⟩
  by_contra! hcollapse
  let R (x y : A) := x = a ∧ y = b
  let edge (x y : A) := α x y ∨
    ∃ z w, R z w ∧ ∃ q : A → A, IsUnaryPolynomial M q ∧ x = q z ∧ y = q w
  have hgen : Congruence.generated M (fun x y => α x y ∨ R x y) c d := by
    change Congruence.generated M (fun x y => α x y ∨ (x = a ∧ y = b)) c d
    rw [generated_with_pair_eq h hab hsep]
    exact hcd
  have hchain := (generated_union_iff_unary_polynomial_chain M R α c d).mp hgen
  change Relation.ReflTransGen (Relation.SymmGen edge) c d at hchain
  have edgeBeta {x y : A} (hxy : edge x y) : β x y := by
    rcases hxy with hα | ⟨z, w, ⟨rfl, rfl⟩, q, hq, rfl, rfl⟩
    · exact Congruence.le_iff.mp h.1.le hα
    · exact IsUnaryPolynomial.map_rel hq β hab
  have edgeAlpha {x y : A} (hcx : β c x) (hxy : edge x y) : α (e x) (e y) := by
    rcases hxy with hα | ⟨z, w, ⟨rfl, rfl⟩, q, hq, rfl, rfl⟩
    · exact IsUnaryPolynomial.map_rel he α hα
    · apply hcollapse q hq
      rw [hPClass]
      refine ⟨heInto _, ?_⟩
      have hproj := IsUnaryPolynomial.map_rel he β hcx
      rwa [heFix c (hPV hc)] at hproj
  have hproj : β c d ∧ α (e c) (e d) := by
    clear hgen hcd hcdSep hd
    induction hchain with
    | refl => exact ⟨β.toSetoid.refl' c, α.toSetoid.refl' (e c)⟩
    | @tail x y _ hxy ih =>
      rcases hxy with hxy | hyx
      · exact ⟨β.toSetoid.trans' ih.1 (edgeBeta hxy),
          α.toSetoid.trans' ih.2 (edgeAlpha ih.1 hxy)⟩
      · have hcy := β.toSetoid.trans' ih.1 (β.toSetoid.symm' (edgeBeta hyx))
        exact ⟨hcy, α.toSetoid.trans' ih.2 (α.toSetoid.symm' (edgeAlpha hcy hyx))⟩
  apply hcdSep
  simpa only [heFix c (hPV hc), heFix d (hPV hd)] using hproj.2

/-- Any two traces of the same prime interval have inverse ambient polynomial
restrictions identifying their induced clones and every ambient congruence. -/
theorem IsTrace.exists_polynomial_transport (h : IsPrimeInterval α β)
    (hU : IsMinimalSet α β U) (hV : IsMinimalSet α β V)
    (hN : IsTrace α β U N) (hP : IsTrace α β V P) :
    ∃ (e : N ≃ P) (f r : A → A),
      AreInversePolynomialRestrictions M e f r ∧
      PolynomiallyEquivalent (inducedAlgebra M N) (inducedAlgebra M P) e ∧
      ∀ (θ : Congruence M) (x y : N), θ (e x : A) (e y : A) ↔ θ (x : A) (y : A) := by
  obtain ⟨a, ha, b, hb, hab, hsep⟩ := hN.exists_pair
  have hNClass := hN.eq_class ha
  have hNU : N ⊆ U := by
    rw [hNClass]
    exact fun _ hx => hx.1
  obtain ⟨f, hf, hfRange, hfa, hfSep⟩ :=
    exists_polynomial_separating_into_trace h hV hP hab hsep
  obtain ⟨hImage, e, r, he⟩ :=
    hU.exists_polynomial_inverse h hf (hNU ha) (hNU hb) hab hfSep
  have hfImage : f '' U = V :=
    Minimal.eq_of_subset hV hImage.1 ((Set.image_subset_range f U).trans hfRange)
  have htransport : ∃ (e : U ≃ V), AreInversePolynomialRestrictions M e f r := by
    rw [← hfImage]
    exact ⟨e, he⟩
  obtain ⟨eUV, heUV⟩ := htransport

  have hPClass := hP.eq_class hfa
  have hPV : P ⊆ V := by
    rw [hPClass]
    exact fun _ hx => hx.1
  let aU : U := ⟨a, hNU ha⟩
  have heUVa : (eUV aU : A) = f a := heUV.2.2.1 aU
  have hclasses (x : U) : (eUV x : A) ∈ P ↔ (x : A) ∈ N := by
    rw [hPClass, hNClass]
    change ((eUV x : A) ∈ V ∧ β (f a) (eUV x : A)) ↔
      ((x : A) ∈ U ∧ β a (x : A))
    rw [← heUVa, heUV.preserves_congruences β aU x]
    exact ⟨fun hx => ⟨x.property, hx.2⟩, fun hx => ⟨(eUV x).property, hx.2⟩⟩

  let liftN (x : N) : U := ⟨x, hNU x.property⟩
  let liftP (y : P) : V := ⟨y, hPV y.property⟩
  have hforward (x : N) : (eUV (liftN x) : A) ∈ P := (hclasses _).2 x.property
  have hback (y : P) : (eUV.symm (liftP y) : A) ∈ N := by
    apply (hclasses _).1
    simpa only [Equiv.apply_symm_apply] using y.property
  let equiv : N ≃ P :=
    { toFun := fun x => ⟨eUV (liftN x), hforward x⟩
      invFun := fun y => ⟨eUV.symm (liftP y), hback y⟩
      left_inv := fun x =>
        Subtype.ext (congrArg (fun z : U => (z : A)) (eUV.symm_apply_apply (liftN x)))
      right_inv := fun y =>
        Subtype.ext (congrArg (fun z : V => (z : A)) (eUV.apply_symm_apply (liftP y))) }
  have hrestr : AreInversePolynomialRestrictions M equiv f r :=
    ⟨heUV.1, heUV.2.1, fun x => heUV.2.2.1 (liftN x), fun y => heUV.2.2.2 (liftP y)⟩
  exact ⟨equiv, f, r, hrestr, hrestr.polynomiallyEquivalent, hrestr.preserves_congruences⟩

end TopicsUA.Tame
