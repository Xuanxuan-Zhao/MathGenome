import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.FullWeightedModelRestriction
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.FullWeightedTheoryRestriction
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.SmallWeightedTheoryEquivalence
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedPresentableArityTheorem

/-! The weighted Lawvere comparison on small and on all presentable arities. -/

noncomputable section

namespace TopicsUA.EnrichedLawvereComparisonSpec

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalClosed
open EnrichedTheorySpec WeightedArityNerveSpec AbsoluteWeightedArityPresentationsSpec
open FullWeightedModelRestrictionSpec SmallWeightedTheoryEquivalenceSpec
open WeightedTheoryToMonadSpec (Realization SemanticComparison arity)
open WeightedMonadRecoverySpec (FreeTheory)
open EnrichedMonadSpec (MonadData HomData AlgebraData AlgebraOperations)
open EnrichedNaturalHomSpec (Presheaf)
open WeightClassSpec (Class Operations LocallySmall Saturated AxiomA B1 Presentable)

universe w v i u a

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {K : Type u} [EnrichedCategory V K] {A : Type i} [EnrichedCategory V A]
  {Φ : Class.{w,v,i} V} {I : EnrichedFunctor V A K}

local notation "eP" => EnrichedPointwiseSpec.enrichment
local notation "Ar" => AllArities (K := K) Φ
local notation "Monads" => ObjectProperty.FullSubcategory (accessibleMonad (K := K) Φ)

/-- The identification of ordinary monad arrows with enriched monad morphisms. -/
structure MonadArrows [Category.{max w u} (MonadData V K)] where
  equiv : ∀ P Q : MonadData V K, (P ⟶ Q) ≃ HomData P Q
  identity : ∀ P, (equiv P P (𝟙 P)).toStrictNatTrans = EnrichedBasicsSpec.id P.functor
  composition : ∀ P Q R (f : P ⟶ Q) (g : Q ⟶ R),
    (equiv P R (f ≫ g)).toStrictNatTrans =
      EnrichedBasicsSpec.comp (equiv P Q f).toStrictNatTrans (equiv Q R g).toStrictNatTrans

variable [Category.{max w u} (MonadData V K)]

/-- The small-label equivalence, with its coend realizations and enriched
semantics, for the given choice of arities. -/
structure SmallResult (I : EnrichedFunctor V A K) (opsA : Operations V Aᵒᵖ)
    (arrows : MonadArrows (V := V) (K := K)) where
  nerve : letI := eP opsA; EnrichedFunctor V K (Presheaf V A)
  nerve_action : HasNerveAction opsA I nerve
  opsB : ∀ E : Lawvere (A := A) Φ, Operations V E.Lᵒᵖᵒᵖ
  realize : ∀ E : Lawvere (A := A) Φ, Realization E opsA (opsB E) nerve
  free : ∀ P : MonadData V K, FreeTheory Φ I P
  equivalence : Lawvere (A := A) Φ ≌ Monads
  forward_obj : letI := eP opsA; ∀ E, equivalence.functor.obj E = ⟨(realize E).lift.monad, (realize E).accessible⟩
  inverse_obj : ∀ P, equivalence.inverse.obj P = (free P.obj).theory
  forward_map : letI := eP opsA; ∀ E F (t : E ⟶ F),
    Reindexing (realize E) (realize F) t
      (arrows.equiv _ _ ((eqToHom (forward_obj E).symm ≫ equivalence.functor.map t ≫
        eqToHom (forward_obj F)).hom))
  inverse_map : ∀ P Q (p : P ⟶ Q) (a b : A),
    HEq ((triangleFunctor (eqToHom (inverse_obj P).symm ≫ equivalence.inverse.map p ≫
        eqToHom (inverse_obj Q))).map (op (Label.mk b)) (op (Label.mk a)))
      (WeightedMonadToTheorySpec.mapHom (arrows.equiv _ _ p.hom) I a b)
  recovery : letI := eP opsA; ∀ E, RecoveryOnHoms (realize E) nerve_action (free (realize E).lift.monad)
    ((equivalence.unitIso.app E).hom ≫ eqToHom (inverse_obj _) ≫
      eqToHom (congrArg (fun P : Monads ↦ (free P.obj).theory) (forward_obj E)))
  semantics : ∀ E, SemanticComparison (realize E)

/-- Full-label model restriction on the very theories and triangles used
in the equivalence of theories. -/
structure ModelRestrictions (hI : ArityHypotheses Φ I)
    (R : Lawvere (A := Ar) Φ ⥤ Lawvere (A := A) Φ) where
  arities : PresheafRestriction (WeightedLimitsSpec.opposite (smallInclusion hI))
  smallTheory : ∀ E, SmallTheory (smallInclusion hI) E
  theory_eq : ∀ E, (smallTheory E).theory = R.obj E
  test : ∀ E, modelTest (smallTheory E)
  presheaves : ∀ E, PresheafRestriction (smallTheory E).incl
  models : ∀ E, ModelRestriction (fullInclusion (K := K) (Presentable Φ)) I
    (smallTheory E) (test E) arities (presheaves E)
  triangles : ∀ {E F : Lawvere (A := Ar) Φ} (f : E ⟶ F),
    ∃ (g : (smallTheory E).theory ⟶ (smallTheory F).theory)
      (H : Model F ⥤ Model E) (H₀ : Model (smallTheory F).theory ⥤ Model (smallTheory E).theory),
      g = eqToHom (theory_eq E) ≫ R.map f ≫ eqToHom (theory_eq F).symm ∧
      (smallTheory E).incl.comp V (triangleFunctor f) =
        (triangleFunctor g).comp V (smallTheory F).incl ∧
      H ⋙ ObjectProperty.ι _ = ObjectProperty.ι _ ⋙ precompose (triangleFunctor f) ∧
      H₀ ⋙ ObjectProperty.ι _ = ObjectProperty.ι _ ⋙ precompose (triangleFunctor g) ∧
      Nonempty (H ⋙ restrictModels (smallTheory E) (test E) ≅
        restrictModels (smallTheory F) (test F) ⋙ H₀)

/-- The ordinary comparison over the specified carrier category, with a
concrete presentation of each model. -/
def OrdinarySemantics {E : Lawvere (A := Ar) Φ}
    (N : ForgetEnrichment V K ⥤ StrictEnrichedFunctor V Arᵒᵖ V)
    (P : MonadData V K) : Prop :=
  ∃ ops : AlgebraOperations P,
    letI := ops.enrichment
    ∃ e : ForgetEnrichment V (AlgebraData P) ≌ Concrete E N,
      Nonempty (e.functor ⋙ carrier ≅ (EnrichedFreeArityAlgebrasSpec.forget P ops).forget) ∧
      (modelProjection (F := E) (N := N)).IsEquivalence

/-- The induced presheaf algebra keeps the nerve of the carrier and
transports the action by the comparison of monads. -/
def IsAlgebraLift {D : Type*} [EnrichedCategory V D] {N : EnrichedFunctor V K D}
    {P : MonadData V D} (L : EnrichedMonadRestrictionSpec.Lift N P)
    (ops : AlgebraOperations L.monad) (opsS : AlgebraOperations P)
    (U : letI := ops.enrichment; letI := opsS.enrichment
      EnrichedFunctor V (AlgebraData L.monad) (AlgebraData P)) : Prop :=
  letI := ops.enrichment
  letI := opsS.enrichment
  (∀ X, (U.obj X).carrier = N.obj X.carrier) ∧
  (∀ X, HEq (U.obj X).action (EnrichedMonadSpec.appHom L.comparison.inv X.carrier ≫
    N.forget.map X.action)) ∧
  ∀ X Y, HEq (U.map X Y ≫ EnrichedMonadSpec.proj (U.obj X) (U.obj Y))
    (EnrichedMonadSpec.proj X Y ≫ N.map X.carrier Y.carrier)

/-- The enriched comparison uses the canonical full-label concrete and model
enrichments and preserves both the carrier objects and their hom maps. -/
def FullSemantics {E : Lawvere (A := Ar) Φ} {hI : ArityHypotheses Φ I}
    (S : SmallTheory (smallInclusion hI) E) (h : modelTest S)
    (RA : PresheafRestriction (WeightedLimitsSpec.opposite (smallInclusion hI)))
    (RB : PresheafRestriction S.incl)
    (M : ModelRestriction (fullInclusion (K := K) (Presentable Φ)) I S h RA RB)
    {opsA : Operations V Aᵒᵖ} {opsB : Operations V S.theory.Lᵒᵖᵒᵖ}
    {N : letI := eP opsA; EnrichedFunctor V K (Presheaf V A)}
    (T : Realization S.theory opsA opsB N) : Prop :=
  letI := M.fullConcrete
  letI := M.fullModel
  letI := RB.fullEnrichment
  letI := eP opsA
  letI := eP opsB
  ∃ ops : AlgebraOperations T.lift.monad,
    letI := ops.enrichment
    ∃ (e : EnrichedEquivalence V (Concrete E M.nerveFunctor) (AlgebraData T.lift.monad))
      (d : EnrichedEquivalence V (Concrete E M.nerveFunctor) (Model E)),
      (∀ X, (e.functor.obj X).carrier = ForgetEnrichment.to V X.obj.right) ∧
      (∀ X Y, HEq (e.functor.map X Y ≫ EnrichedMonadSpec.proj (e.functor.obj X) (e.functor.obj Y))
        (M.carrierAction.map X Y)) ∧
      (∀ X, d.functor.obj X = X.obj.left) ∧
      (∀ X Y, HEq (d.functor.map X Y) (M.modelAction.map X Y)) ∧
      ∃ (opsS : AlgebraOperations T.presheaf.monad) (c : T.presheaf.Comparison opsS),
        letI := opsS.enrichment
        ∃ (J : EnrichedFunctor V (Concrete E M.nerveFunctor) (Presheaf V S.theory.Lᵒᵖ))
          (U : EnrichedFunctor V (AlgebraData T.lift.monad) (AlgebraData T.presheaf.monad)),
          IsAlgebraLift T.lift ops opsS U ∧
          (∀ X, onOriginalSource (J.obj X).toEnrichedFunctor =
            modelFunctor ((restrictModels S h).obj X.obj.left)) ∧
          (∀ X Y (d : S.theory.Lᵒᵖᵒᵖ), HEq
            (J.map X Y ≫ EnrichedNaturalHomSpec.proj
              (J.obj X).toEnrichedFunctor (J.obj Y).toEnrichedFunctor d)
            (M.modelAction.map X Y ≫
              (@HomAction.map V _ _ (Model E) (StrictEnrichedFunctor V E.L V) _ _
                M.fullModel RB.fullEnrichment (ObjectProperty.ι _) M.fullForget X.obj.left Y.obj.left) ≫
              RB.families.component X.obj.left.obj Y.obj.left.obj (S.incl.obj d.unop.unop))) ∧
          Nonempty (StrictNatIso (e.functor.comp V U) (J.comp V c.equivalence.functor))

/-- The free-arity construction also allows a label type larger than the
indexing types of the weights. -/
structure FreeArityTheory {D : Type a} [EnrichedCategory V D] (J : EnrichedFunctor V D K)
    (P : MonadData V K) where
  laws : EnrichedFreeArityAlgebrasSpec.ArityLaws P J
  pure : @EnrichedFunctor V _ _ D _ (EnrichedFreeArityAlgebrasSpec.FreeArity P J)
    (laws.enrichment P J)
  labels : WeightedMonadToTheorySpec.OnLabels P J laws pure
  pure_homs : WeightedMonadToTheorySpec.OnPureHoms P J laws pure
  continuous :
    let E := WeightedMonadToTheorySpec.extension P J laws pure labels
    @WeightClassSpec.Continuous V _ _ _ Dᵒᵖ _ _ E.enrichment Φ E.arities

def FreeArityTheory.theory {D : Type a} [EnrichedCategory V D] {J : EnrichedFunctor V D K}
    {P : MonadData V K} (B : FreeArityTheory (Φ := Φ) J P) : Lawvere (A := D) Φ :=
  ⟨WeightedMonadToTheorySpec.extension P J B.laws B.pure B.labels, B.continuous⟩

/-- Full-label comparison. The functor to monads is restriction followed by
the small comparison, and the inverse uses the full free-arity theory. -/
structure FullResult (hI : ArityHypotheses Φ I) {opsA : Operations V Aᵒᵖ}
    {arrows : MonadArrows (V := V) (K := K)} (small : SmallResult (Φ := Φ) I opsA arrows) where
  restriction : Lawvere (A := Ar) Φ ≌ Lawvere (A := A) Φ
  restriction_action : FullWeightedTheoryRestrictionSpec.IsRestriction
    I hI.presentable restriction.functor
  equivalence : Lawvere (A := Ar) Φ ≌ Monads
  forward : equivalence.functor = restriction.functor ⋙ small.equivalence.functor
  free : ∀ P : MonadData V K, FreeArityTheory (Φ := Φ) (fullInclusion (K := K) (Presentable Φ)) P
  inverse_obj : ∀ P, equivalence.inverse.obj P = (free P.obj).theory
  inverse_map : ∀ P Q (p : P ⟶ Q) (a b : Ar),
    HEq ((triangleFunctor (eqToHom (inverse_obj P).symm ≫ equivalence.inverse.map p ≫
        eqToHom (inverse_obj Q))).map (op (Label.mk b)) (op (Label.mk a)))
      (WeightedMonadToTheorySpec.mapHom (arrows.equiv _ _ p.hom)
        (fullInclusion (K := K) (Presentable Φ)) a b)
  models : ModelRestrictions hI restriction.functor
  monad_obj : letI := eP opsA; ∀ E,
    equivalence.functor.obj E = ⟨(small.realize (models.smallTheory E).theory).lift.monad,
      (small.realize (models.smallTheory E).theory).accessible⟩
  /-- Full model precomposition reaches the small triangle whose coend and
  algebra restriction actions are those of the image monad morphism. -/
  semantic_map : letI := eP opsA; ∀ {E F} (f : E ⟶ F)
    (g : (models.smallTheory E).theory ⟶ (models.smallTheory F).theory),
    g = eqToHom (models.theory_eq E) ≫ restriction.functor.map f ≫
      eqToHom (models.theory_eq F).symm →
    Reindexing (small.realize (models.smallTheory E).theory)
      (small.realize (models.smallTheory F).theory) g
      (arrows.equiv _ _ ((eqToHom (monad_obj E).symm ≫ equivalence.functor.map f ≫
        eqToHom (monad_obj F)).hom))
  ordinary_semantics : ∀ E, OrdinarySemantics (E := E) (models.models E).nerveFunctor
    (letI := eP opsA; (small.realize (restriction.functor.obj E)).lift.monad)

/-- The theory comparison, the model restrictions, and their ordinary semantics. -/
def LawvereTheoryComparison : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {K : Type u} [EnrichedCategory V K] (Φ : Class.{w,v,i} V),
    LocallySmall Φ → Saturated Φ → AxiomA Φ → B1 Φ K →
    SmallWeightedCocomplete (V := V) K ∧
    (∃ (A : Type i) (_ : EnrichedCategory V A) (I : EnrichedFunctor V A K), ArityHypotheses Φ I) ∧
    ∀ {A : Type i} [EnrichedCategory V A] (I : EnrichedFunctor V A K)
      (hI : ArityHypotheses Φ I),
      ∃ (cat : Category.{max w u} (MonadData V K)),
        letI := cat
        ∃ (opsA : Operations V Aᵒᵖ) (arrows : MonadArrows (V := V) (K := K))
          (small : SmallResult I opsA arrows), Nonempty (FullResult hI small)

/-- Under Axiom A and B1, both choices of arities give the Lawvere comparison. -/
def LawvereComparison : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {K : Type u} [EnrichedCategory V K] (Φ : Class.{w,v,i} V),
    LocallySmall Φ → Saturated Φ → AxiomA Φ → B1 Φ K →
    SmallWeightedCocomplete (V := V) K ∧
    (∃ (A : Type i) (_ : EnrichedCategory V A) (I : EnrichedFunctor V A K), ArityHypotheses Φ I) ∧
    ∀ {A : Type i} [EnrichedCategory V A] (I : EnrichedFunctor V A K)
      (hI : ArityHypotheses Φ I),
      ∃ (cat : Category.{max w u} (MonadData V K)),
        letI := cat
        ∃ (opsA : Operations V Aᵒᵖ) (arrows : MonadArrows (V := V) (K := K))
          (small : SmallResult I opsA arrows) (full : FullResult hI small),
          ∀ E, FullSemantics (full.models.smallTheory E) (full.models.test E) full.models.arities
            (full.models.presheaves E) (full.models.models E)
            (small.realize (full.models.smallTheory E).theory)

end TopicsUA.EnrichedLawvereComparisonSpec
