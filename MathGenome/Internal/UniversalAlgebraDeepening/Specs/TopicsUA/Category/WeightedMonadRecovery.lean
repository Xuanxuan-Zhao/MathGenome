import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedTheoryToMonad
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedMonadToTheory

/-! The canonical recovery of an accessible enriched monad from its small free arities. -/

noncomputable section

namespace TopicsUA.WeightedMonadRecoverySpec

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory Opposite
open scoped MonoidalClosed
open EnrichedNaturalHomSpec (Presheaf)
open EnrichedTheorySpec (Label Lawvere modelFunctor Model triangleFunctor)
open EnrichedFreeArityAlgebrasSpec (FreeArity ArityLaws freeObj extendHom restrictHom)
open EnrichedMonadSpec (MonadData HomData AlgebraData AlgebraOperations appHom)
open WeightedArityNerveSpec
open WeightedTheoryToMonadSpec (Realization arity covariantTriangle triangleHom)
open EnrichedPresheafMonadSpec (component)
open WeightClassSpec (Operations)

universe w v i u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
  {Φ : WeightClassSpec.Class.{w,v,i} V}

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers
local notation "eP" => EnrichedPointwiseSpec.enrichment
local notation "⟪" X "⟫" => ForgetEnrichment.of V X

/-- The Lawvere theory obtained by reversing the pure functor on the Kleisli arities. -/
structure FreeTheory (Φ : WeightClassSpec.Class.{w,v,i} V)
    (ι : EnrichedFunctor V A K) (P : MonadData V K) where
  laws : ArityLaws P ι
  pure : @EnrichedFunctor V _ _ A _ (FreeArity P ι) (laws.enrichment P ι)
  labels : WeightedMonadToTheorySpec.OnLabels P ι laws pure
  pure_homs : WeightedMonadToTheorySpec.OnPureHoms P ι laws pure
  continuous : let E := WeightedMonadToTheorySpec.extension P ι laws pure labels
    @WeightClassSpec.Continuous V _ _ _ Aᵒᵖ _ _ E.enrichment Φ E.arities

def FreeTheory.theory {ι : EnrichedFunctor V A K} {P : MonadData V K}
    (B : FreeTheory Φ ι P) : Lawvere (A := A) Φ :=
  ⟨WeightedMonadToTheorySpec.extension P ι B.laws B.pure B.labels, B.continuous⟩

/-- The map on a coend summand, given by the action of P followed by composition. -/
def evaluation (ι : EnrichedFunctor V A K) (P : MonadData V K) (X : K) (a b : A) :
    ((ι.obj b ⟶[V] X) ⊗ (ι.obj a ⟶[V] P.functor.obj (ι.obj b))) ⟶
      (ι.obj a ⟶[V] P.functor.obj X) :=
  (β_ _ _).hom ≫ (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) ◁ P.functor.map (ι.obj b) X ≫
    eComp V (ι.obj a) (P.functor.obj (ι.obj b)) (P.functor.obj X)

section

variable {ι : EnrichedFunctor V A K} {P : MonadData V K} {B : FreeTheory Φ ι P}
  {opsA : Operations V Aᵒᵖ} {opsB : Operations V B.theory.Lᵒᵖᵒᵖ}

variable (N : letI := eP opsA; EnrichedFunctor V K (Presheaf V A))

/-- The comparison on the nerve, its unit and multiplication compatibility,
and the induced isomorphism of monads on the ambient category. -/
structure Recovery (T : Realization B.theory opsA opsB N) where
  comparison : letI := eP opsA
    StrictNatIso (P.functor.comp V N) (N.comp V T.presheaf.monad.functor)
  unit (X : K) : letI := eP opsA
    N.forget.map (appHom P.η X) ≫ appHom comparison.hom X =
      appHom T.presheaf.monad.η (N.obj X)
  mul (X : K) : letI := eP opsA
    N.forget.map (appHom P.μ X) ≫ appHom comparison.hom X =
      appHom comparison.hom (P.functor.obj X) ≫
        T.presheaf.monad.functor.forget.map (appHom comparison.hom X) ≫
        appHom T.presheaf.monad.μ (N.obj X)
  summand (X : K) (a b : A) : letI := eP opsA
    HEq (T.presheaf.inclusion (N.obj X) a b ≫ component opsA (appHom comparison.inv X) a)
      (evaluation ι P X a b)
  iso : letI := eP opsA; StrictNatIso T.lift.monad.functor P.functor
  hom : letI := eP opsA; HomData T.lift.monad P
  inv : letI := eP opsA; HomData P T.lift.monad
  hom_eq : letI := eP opsA; hom.toStrictNatTrans = iso.hom
  inv_eq : letI := eP opsA; inv.toStrictNatTrans = iso.inv
  descends (X : K) : letI := eP opsA
    N.forget.map (appHom hom.toStrictNatTrans X) ≫ appHom comparison.hom X =
      appHom T.lift.comparison.hom X

/-- The original monad, viewed as a lift of the coend monad on the nerve. -/
abbrev Recovery.asLift {N : letI := eP opsA; EnrichedFunctor V K (Presheaf V A)}
    {T : Realization B.theory opsA opsB N} (r : Recovery N T) :
    letI := eP opsA; EnrichedMonadRestrictionSpec.Lift N T.presheaf.monad := by
  letI := eP opsA
  exact { monad := P, comparison := r.comparison, unit := r.unit, mul := r.mul }

end

/-- The action of a free arrow on an algebra, on the full tensor of hom-objects. -/
def algebraAction (ι : EnrichedFunctor V A K) (P : MonadData V K) (X : AlgebraData P)
    (a b : A) :
    ((ι.obj b ⟶[V] X.carrier) ⊗ (ι.obj a ⟶[V] P.functor.obj (ι.obj b))) ⟶
      (ι.obj a ⟶[V] X.carrier) :=
  evaluation ι P X.carrier a b ≫
    enrichedPostcomp (ι.obj a) (ForgetEnrichment.homTo V X.action)

/-- The represented model and its identification along the free adjunction.
The action formula uses the tensor of the two hom-objects, with the weight first. -/
def RepresentedModels {ι : EnrichedFunctor V A K} {P : MonadData V K}
    (B : FreeTheory Φ ι P) : Prop :=
  ∀ ops : AlgebraOperations P,
    letI := ops.enrichment
    letI := WeightedMonadToTheorySpec.labelEnrichment P ι B.laws
    ∃ F : EnrichedFunctor V (Label A) (AlgebraData P),
      ∃ fObj : ∀ a, F.obj ⟨a⟩ = freeObj P (ι.obj a),
      (∀ a b, IsIso (F.map ⟨a⟩ ⟨b⟩)) ∧
      (∀ a b, HEq (F.map ⟨a⟩ ⟨b⟩ ≫ EnrichedMonadSpec.proj (F.obj ⟨a⟩) (F.obj ⟨b⟩))
        (extendHom P (ι.obj a) (freeObj P (ι.obj b)))) ∧
      ∀ X : AlgebraData P,
        ∃ (M : Model B.theory)
          (hM : HEq (modelFunctor M) (WeightedArityNerveSpec.nervePresheaf F X))
          (r : StrictNatIso (B.theory.lawvereArity.comp V (modelFunctor M))
            (nervePresheaf ι X.carrier)),
          (∀ a : A, HEq (MonoidalClosed.uncurry' (r.hom.app (op a)))
            (EnrichedMonadSpec.proj (F.obj ⟨a⟩) X ≫
              eqToHom (congrArg (fun Y : AlgebraData P ↦ Y.carrier ⟶[V] X.carrier) (fObj a)) ≫
              restrictHom P (ι.obj a) X)) ∧
          ∀ a b : A,
            HEq (MonoidalClosed.uncurry' (r.hom.app (op b)) ▷
                (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) ≫ algebraAction ι P X a b)
              (MonoidalClosed.uncurry ((modelFunctor M).map
                  (B.theory.lawvereArity.obj (op b)) (B.theory.lawvereArity.obj (op a))) ≫
                MonoidalClosed.uncurry' (r.hom.app (op a)))

/-- Monads recovered from free arities, naturally in monad morphisms, with the
model of each algebra identified as the restriction of its representable. -/
def RecoverMonad : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
    (Φ : WeightClassSpec.Class.{w,v,i} V) (ι : EnrichedFunctor V A K)
    (opsA : Operations V Aᵒᵖ),
    WeightClassSpec.LocallySmall Φ → WeightClassSpec.Saturated Φ → WeightClassSpec.AxiomA Φ →
    SmallWeightedCocomplete (V := V) K → ArityHypotheses Φ ι →
    letI := eP opsA
    ∃ (N : EnrichedFunctor V K (Presheaf V A))
      (B : ∀ P : MonadData V K, FreeTheory Φ ι P)
      (opsB : ∀ P : MonadData V K, Operations V (B P).theory.Lᵒᵖᵒᵖ)
      (T : ∀ P : MonadData V K, Realization (B P).theory opsA (opsB P) N)
      (r : ∀ P : MonadData V K, WeightClassSpec.Accessible Φ P.functor → Recovery N (T P)),
      HasNerveAction opsA ι N ∧ EnrichedBasicsSpec.fullyFaithful N ∧
      (∀ P : MonadData V K, WeightClassSpec.Accessible Φ P.functor → RepresentedModels (B P)) ∧
      ∀ (P Q : MonadData V K) (hP : WeightClassSpec.Accessible Φ P.functor)
        (hQ : WeightClassSpec.Accessible Φ Q.functor) (p : HomData P Q),
        ∃ (t : (B P).theory ⟶ (B Q).theory)
          (h : ∀ a, (covariantTriangle t).obj ((arity (B P).theory).obj a) =
            (arity (B Q).theory).obj a)
          (q₀ : HomData (T P).presheaf.monad (T Q).presheaf.monad)
          (q : HomData (T P).lift.monad (T Q).lift.monad),
          (∀ a b : A, HEq (triangleHom t h a b) (WeightedMonadToTheorySpec.mapHom p ι a b)) ∧
          EnrichedMonadRestrictionSpec.IsInduced (T P).lift (T Q).lift q₀ q ∧
          (∀ (W : Presheaf V A) (a b : A),
            (T P).presheaf.inclusion W a b ≫ component opsA (appHom q₀.toStrictNatTrans W) a =
              W.toEnrichedFunctor.obj (op b) ◁ triangleHom t h a b ≫ (T Q).presheaf.inclusion W a b) ∧
          EnrichedMonadRestrictionSpec.IsInduced (r P hP).asLift (r Q hQ).asLift q₀ p ∧
          ∀ X : K,
            appHom q.toStrictNatTrans X ≫ appHom (r Q hQ).hom.toStrictNatTrans X =
              appHom (r P hP).hom.toStrictNatTrans X ≫ appHom p.toStrictNatTrans X

end TopicsUA.WeightedMonadRecoverySpec
