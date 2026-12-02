import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedMonadRecovery

/-! The comparison on a given small choice of weighted arities. -/

noncomputable section

namespace TopicsUA.SmallWeightedTheoryEquivalenceSpec

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped MonoidalClosed
open WeightedArityNerveSpec (ArityHypotheses HasNerveAction SmallWeightedCocomplete nervePresheaf)
open EnrichedTheorySpec (Lawvere Label accessibleMonad triangleFunctor)
open WeightClassSpec (Operations)
open EnrichedNaturalHomSpec (Presheaf)
open EnrichedMonadSpec (MonadData HomData AlgebraData appHom)
open EnrichedPresheafMonadSpec (component)
open WeightedTheoryToMonadSpec (Realization arity covariantTriangle triangleHom
  SemanticComparison TriangleComparison)
open WeightedMonadRecoverySpec (FreeTheory)

universe w v i u

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers
local notation "eP" => EnrichedPointwiseSpec.enrichment

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
  {Φ : WeightClassSpec.Class.{w,v,i} V} {ι : EnrichedFunctor V A K}
  {opsA : Operations V Aᵒᵖ}
  {N : letI := eP opsA; EnrichedFunctor V K (Presheaf V A)}

/-- At the arities, the canonical comparison from the original theory to the
theory of the lifted monad inserts the identity in the representable weight. -/
def RecoveryOnHoms {E : Lawvere (A := A) Φ} {opsB : Operations V E.Lᵒᵖᵒᵖ}
    (T : Realization E opsA opsB N) (hN : HasNerveAction opsA ι N)
    (B : letI := eP opsA; FreeTheory Φ ι T.lift.monad) (t : E ⟶ B.theory) : Prop :=
  letI := eP opsA
  ∀ a b : A,
    let H := (arity E).obj a ⟶[V] (arity E).obj b
    let obj_eq (x : K) (c : A) :
        (N.obj x).toEnrichedFunctor.obj (op c) = (ι.obj c ⟶[V] x) :=
      congrArg (fun P : EnrichedFunctor V Aᵒᵖ V ↦ P.obj (op c)) (hN.1 x)
    HEq ((triangleFunctor t).map (E.lawvereArity.obj (op b)) (E.lawvereArity.obj (op a)))
      ((λ_ H).inv ≫ (eId V (ι.obj b) ≫ eqToHom (obj_eq (ι.obj b) b).symm) ▷ H ≫
        T.presheaf.inclusion (N.obj (ι.obj b)) a b ≫
        component opsA (appHom T.lift.comparison.inv (ι.obj b)) a ≫
        eqToHom (obj_eq (T.lift.monad.functor.obj (ι.obj b)) a))

/-- The map of realizations has the prescribed coend action and commutes with
semantics. The last equation is the compatibility of transport through the
nerve with restriction of carrier algebra actions. -/
def Reindexing {E F : Lawvere (A := A) Φ} {opsB : Operations V E.Lᵒᵖᵒᵖ}
    {opsC : Operations V F.Lᵒᵖᵒᵖ}
    (T : Realization E opsA opsB N) (U : Realization F opsA opsC N)
    (t : E ⟶ F) (q : letI := eP opsA; HomData T.lift.monad U.lift.monad) : Prop :=
  letI := eP opsA
  ∃ (h : ∀ a, (covariantTriangle t).obj ((arity E).obj a) = (arity F).obj a)
    (p : HomData T.presheaf.monad U.presheaf.monad),
    EnrichedMonadRestrictionSpec.IsInduced T.lift U.lift p q ∧
    TriangleComparison t p ∧
    (∀ (W : Presheaf V A) (a b : A),
      T.presheaf.inclusion W a b ≫ component opsA (appHom p.toStrictNatTrans W) a =
        W.toEnrichedFunctor.obj (op b) ◁ triangleHom t h a b ≫ U.presheaf.inclusion W a b) ∧
    ∀ X : AlgebraData U.lift.monad,
      appHom T.lift.comparison.inv X.carrier ≫
        N.forget.map (appHom q.toStrictNatTrans X.carrier ≫ X.action) =
      appHom p.toStrictNatTrans (N.obj X.carrier) ≫ appHom U.lift.comparison.inv X.carrier ≫
        N.forget.map X.action

/-- Equivalence with the accessible enriched monads for any small generating
arity choice, with the canonical constructions and enriched semantics. -/
def SmallComparison : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
    (Φ : WeightClassSpec.Class.{w,v,i} V) (ι : EnrichedFunctor V A K)
    (opsA : Operations V Aᵒᵖ),
    WeightClassSpec.LocallySmall Φ → WeightClassSpec.Saturated Φ → WeightClassSpec.AxiomA Φ →
    SmallWeightedCocomplete (V := V) K → ArityHypotheses Φ ι →
    letI := eP opsA
    ∃ (cat : Category.{max w u} (MonadData V K)),
      letI := cat
      ∃ (hom : ∀ P Q : MonadData V K, (P ⟶ Q) ≃ HomData P Q)
        (N : EnrichedFunctor V K (Presheaf V A))
        (hN : HasNerveAction opsA ι N)
        (opsB : ∀ E : Lawvere (A := A) Φ, Operations V E.Lᵒᵖᵒᵖ)
        (T : ∀ E : Lawvere (A := A) Φ, Realization E opsA (opsB E) N)
        (B : ∀ P : MonadData V K, FreeTheory Φ ι P)
        (e : Lawvere (A := A) Φ ≌ (ObjectProperty.FullSubcategory (accessibleMonad (K := K) Φ))),
        (∀ P, (hom P P (𝟙 P)).toStrictNatTrans = EnrichedBasicsSpec.id P.functor) ∧
        (∀ P Q R (f : P ⟶ Q) (g : Q ⟶ R),
          (hom P R (f ≫ g)).toStrictNatTrans =
            EnrichedBasicsSpec.comp (hom P Q f).toStrictNatTrans (hom Q R g).toStrictNatTrans) ∧
        ∃ (forward_obj : ∀ E, e.functor.obj E = ⟨(T E).lift.monad, (T E).accessible⟩)
          (inverse_obj : ∀ P, e.inverse.obj P = (B P.obj).theory),
          (∀ E F (t : E ⟶ F),
            Reindexing (T E) (T F) t
              (hom _ _ ((eqToHom (forward_obj E).symm ≫ e.functor.map t ≫
                eqToHom (forward_obj F)).hom))) ∧
          (∀ P Q (p : P ⟶ Q) (a b : A),
            HEq ((triangleFunctor (eqToHom (inverse_obj P).symm ≫ e.inverse.map p ≫
                eqToHom (inverse_obj Q))).map (op (Label.mk b)) (op (Label.mk a)))
              (WeightedMonadToTheorySpec.mapHom (hom _ _ p.hom) ι a b)) ∧
          (∀ E, RecoveryOnHoms (T E) hN (B (T E).lift.monad)
            ((e.unitIso.app E).hom ≫ eqToHom (inverse_obj _) ≫
              eqToHom (congrArg (fun P : ObjectProperty.FullSubcategory (accessibleMonad (K := K) Φ) ↦
                (B P.obj).theory) (forward_obj E)))) ∧
          ∀ E, SemanticComparison (T E)

end TopicsUA.SmallWeightedTheoryEquivalenceSpec
