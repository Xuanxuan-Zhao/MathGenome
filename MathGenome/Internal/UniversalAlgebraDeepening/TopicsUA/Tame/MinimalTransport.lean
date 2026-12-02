import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.MinimalTransport
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalRetractions
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Batteries.Tactic.OpenPrivate

/-! Polynomial transport between minimal sets of a prime congruence interval. -/

universe s u

namespace TopicsUA.Tame

open UniversalAlgebra

open private IsUnaryPolynomial.map_rel from
  MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.PrincipalChains
open private unary_polynomial_iterate from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalRetractions

section PolynomialRestrictions

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U V : Set A}

/-- The ambient unary polynomials induce the forward and inverse maps of the equivalence. -/
def AreInversePolynomialRestrictions (M : Algebra S A) {U V : Set A}
    (e : U ≃ V) (f r : A → A) : Prop :=
  MinimalTransportSpec.areInversePolynomialRestrictionsValue M e f r

theorem AreInversePolynomialRestrictions.preserves_congruences
    {e : U ≃ V} {f r : A → A} (h : AreInversePolynomialRestrictions M e f r)
    (θ : Congruence M) (a b : U) :
    θ (e a : A) (e b : A) ↔ θ (a : A) (b : A) := by
  obtain ⟨hf, hr, he, her⟩ := h
  constructor
  · intro hab
    have hab' := IsUnaryPolynomial.map_rel hr θ hab
    simpa only [← her, Equiv.symm_apply_apply] using hab'
  · intro hab
    rw [he a, he b]
    exact IsUnaryPolynomial.map_rel hf θ hab

private theorem transport_local_polynomial {e : U ≃ V} {f r : A → A}
    (h : AreInversePolynomialRestrictions M e f r)
    {n : ℕ} {q : (Fin n → U) → U} (hq : IsLocalPolynomial M U q) :
    IsLocalPolynomial M V (transportOperation e q) := by
  obtain ⟨hf, hr, he, her⟩ := h
  obtain ⟨p, hp, hqp⟩ := hq
  have hpr : IsPolynomial M (fun x => p (fun i => r (x i))) :=
    IsPolynomial.comp hp fun i => ((isPolynomial_unary_iff M r).2 hr).comp
      (g := fun _ x => x i) (fun _ => IsPolynomial.proj M i)
  have hfpr : IsPolynomial M (fun x => f (p (fun i => r (x i)))) :=
    ((isPolynomial_unary_iff M f).2 hf).comp
      (g := fun _ x => p (fun i => r (x i))) (fun _ => hpr)
  refine ⟨_, hfpr, fun y => ?_⟩
  change (e (q (fun i => e.symm (y i))) : A) = f (p (fun i => r (y i)))
  rw [he, hqp]
  exact congrArg (f ∘ p) (funext fun i => her (y i))

/-- Conjugation along inverse polynomial restrictions identifies the induced clones. -/
theorem AreInversePolynomialRestrictions.polynomiallyEquivalent
    {e : U ≃ V} {f r : A → A} (h : AreInversePolynomialRestrictions M e f r) :
    PolynomiallyEquivalent (inducedAlgebra M U) (inducedAlgebra M V) e := by
  intro n
  apply Set.Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    apply (induced_polynomial_iff M V _).2
    exact transport_local_polynomial h ((induced_polynomial_iff M U _).1 hq)
  · intro q hq
    obtain ⟨hf, hr, he, her⟩ := h
    have hs : AreInversePolynomialRestrictions M e.symm r f := ⟨hr, hf, her, he⟩
    refine ⟨transportOperation e.symm q, (induced_polynomial_iff M U _).2
      (transport_local_polynomial hs ((induced_polynomial_iff M V _).1 hq)), ?_⟩
    funext x
    simp [transportOperation, LocalPolynomialsSpec.transportOperationValue]

private theorem unaryPolynomial_comp {f g : A → A}
    (hf : IsUnaryPolynomial M f) (hg : IsUnaryPolynomial M g) :
    IsUnaryPolynomial M (f ∘ g) :=
  (isPolynomial_unary_iff M _).1 <|
    ((isPolynomial_unary_iff M f).2 hf).comp (g := fun _ x => g (x 0))
      (fun _ => (isPolynomial_unary_iff M g).2 hg)

end PolynomialRestrictions

variable {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A]
  {M : Algebra S A} {α β : Congruence M} {U V : Set A}

/-- A unary polynomial separating a pair in a minimal set has a polynomial inverse
on its image, which is again minimal. -/
theorem IsMinimalSet.exists_polynomial_inverse (h : IsPrimeInterval α β)
    (hU : IsMinimalSet α β U) {f : A → A} (hf : IsUnaryPolynomial M f)
    {a b : A} (ha : a ∈ U) (hb : b ∈ U) (hab : β a b) (hsep : ¬ α (f a) (f b)) :
    IsMinimalSet α β (f '' U) ∧
      ∃ (e : U ≃ (f '' U : Set A)) (r : A → A), AreInversePolynomialRestrictions M e f r := by
  obtain ⟨e, he, heRange, _, heFix⟩ := hU.exists_idempotent_polynomial h
  obtain ⟨g, hg, hgRange, hgSep⟩ :=
    hU.exists_polynomial_separating_pair h (IsUnaryPolynomial.map_rel hf β hab) hsep
  let p := g ∘ f
  have hp : IsUnaryPolynomial M p := unaryPolynomial_comp (f := g) (g := f) hg hf
  have hpMaps : Set.MapsTo p U U := fun x _ => hgRange ▸ Set.mem_range_self (f x)
  have heMaps (x : A) : e x ∈ U := heRange ▸ Set.mem_range_self x
  have hpRange : Set.range (p ∘ e) = U := by
    apply Minimal.eq_of_subset hU
    · refine ⟨p ∘ e, ⟨unaryPolynomial_comp (f := p) (g := e) hp he, a, b, hab, ?_⟩, rfl⟩
      simpa only [Function.comp_apply, heFix a ha, heFix b hb, p] using hgSep
    · exact Set.range_subset_iff.mpr (fun x => hpMaps (heMaps x))

  have hpSurj : Function.Surjective (hpMaps.restrict p U U) := by
    intro y
    have hy : (y : A) ∈ Set.range (p ∘ e) := hpRange ▸ y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨⟨e x, heMaps x⟩, Subtype.ext hx⟩
  let := Fintype.ofFinite U
  let n := (Fintype.card U).factorial
  have hpower : (hpMaps.restrict p U U)^[n] = id :=
    Function.injective_iff_iterate_factorial_card_eq_id.mp
      (Finite.injective_iff_surjective.mpr hpSurj)
  have hfix (x : A) (hx : x ∈ U) : p^[n] x = x := by
    rw [hpMaps.iterate_restrict] at hpower
    exact congrArg Subtype.val (congrFun hpower ⟨x, hx⟩)

  let r := p^[n.pred] ∘ g
  have hr : IsUnaryPolynomial M r :=
    unaryPolynomial_comp (f := p^[n.pred]) (g := g) (unary_polynomial_iterate hp _) hg
  have hrLeft (x : A) (hx : x ∈ U) : r (f x) = x := by
    have hn : n.pred.succ = n := Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)
    have hxFix := hfix x hx
    rw [← hn, Function.iterate_succ_apply] at hxFix
    exact hxFix
  have hrMaps : Set.MapsTo r (f '' U) U := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hrLeft x hx]
    exact hx
  have hrRight (y : A) (hy : y ∈ f '' U) : f (r y) = y := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hrLeft x hx]
  let equiv : U ≃ (f '' U : Set A) :=
    { toFun := fun x => ⟨f x, ⟨x, x.property, rfl⟩⟩
      invFun := fun y => ⟨r y, hrMaps y.property⟩
      left_inv := fun x => Subtype.ext (hrLeft x x.property)
      right_inv := fun y => Subtype.ext (hrRight y y.property) }

  refine ⟨?_, equiv, r, hf, hr, fun _ => rfl, fun _ => rfl⟩
  have hfRange : Set.range (f ∘ e) = f '' U := by
    rw [Set.range_comp, heRange]
  refine ⟨⟨f ∘ e, ⟨unaryPolynomial_comp (f := f) (g := e) hf he, a, b, hab, ?_⟩, hfRange⟩, ?_⟩
  · simpa only [Function.comp_apply, heFix a ha, heFix b hb] using hsep
  · intro W hW hsub y hy
    obtain ⟨q, ⟨hq, c, d, hcd, hqSep⟩, hqRange⟩ := hW
    have hqInto (x : A) : q x ∈ f '' U := hsub (hqRange ▸ Set.mem_range_self x)
    have hrqSep : ¬ α (r (q c)) (r (q d)) := by
      intro hcd'
      have hcd'' := IsUnaryPolynomial.map_rel hf α hcd'
      rw [hrRight _ (hqInto c), hrRight _ (hqInto d)] at hcd''
      exact hqSep hcd''
    have hrqRange : Set.range (r ∘ q) = U :=
      Minimal.eq_of_subset hU
        ⟨r ∘ q, ⟨unaryPolynomial_comp (f := r) (g := q) hr hq, c, d, hcd, hrqSep⟩, rfl⟩
        (Set.range_subset_iff.mpr fun x => hrMaps (hqInto x))
    have hy' : r y ∈ Set.range (r ∘ q) := hrqRange ▸ hrMaps hy
    obtain ⟨x, hx⟩ := hy'
    have hxy := congrArg f hx
    change f (r (q x)) = f (r y) at hxy
    rw [hrRight _ (hqInto x), hrRight _ hy] at hxy
    exact hqRange ▸ ⟨x, hxy⟩

/-- Any two minimal sets of the same prime interval admit inverse polynomial restrictions. -/
theorem IsMinimalSet.exists_polynomial_transport (h : IsPrimeInterval α β)
    (hU : IsMinimalSet α β U) (hV : IsMinimalSet α β V) :
    ∃ (e : U ≃ V) (f r : A → A), AreInversePolynomialRestrictions M e f r := by
  obtain ⟨a, ha, b, hb, hab, hnot⟩ := hU.exists_pair
  obtain ⟨f, hf, hfRange, hsep⟩ := hV.exists_polynomial_separating_pair h hab hnot
  obtain ⟨hImage, e, r, he⟩ := hU.exists_polynomial_inverse h hf ha hb hab hsep
  have himage : f '' U = V := Minimal.eq_of_subset hV hImage.1 (by
    rw [← hfRange]
    exact Set.image_subset_range f U)
  rw [← himage]
  exact ⟨e, f, r, he⟩

/-- Retraction, separation, and polynomial transport for a minimal set. -/
theorem IsMinimalSet.transport_theorem : MinimalTransportSpec.MinimalSetTheoremType := by
  intro S A _ _ M α β U h hU
  change IsMinimalSet α β U at hU
  exact ⟨hU.exists_idempotent_polynomial h,
    fun {a b} hab hnot => hU.exists_polynomial_separating_pair h hab hnot,
    fun {f} hf {a b} ha hb hab hsep => hU.exists_polynomial_inverse h hf ha hb hab hsep,
    fun {V} hV => hU.exists_polynomial_transport h hV⟩

end TopicsUA.Tame
