import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedArityNerve
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedTheoryDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedPresheafMonad

/-! The monad and semantic comparison for a theory on small weighted arities. -/

noncomputable section

namespace TopicsUA.WeightedTheoryToMonadSpec

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory Opposite BraidedCategory
open scoped MonoidalClosed
open EnrichedNaturalHomSpec (Presheaf proj homObj)
open EnrichedTheorySpec
open WeightedArityNerveSpec
open EnrichedPresheafMonadSpec (Presentation component)
open EnrichedMonadRestrictionSpec (Lift InImage)
open EnrichedMonadSpec (AlgebraData AlgebraOperations HomData appHom)
open WeightedLimitsSpec (Cocone IsColimit leg)
open WeightClassSpec (Operations)

universe w v i u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
  {Φ : WeightClassSpec.Class.{w,v,i} V}

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers

local notation "eP" => EnrichedPointwiseSpec.enrichment

/-- Reverse the theory and identify the double opposite of the arities with the arities. -/
abbrev arity (E : Lawvere (A := A) Φ) : EnrichedFunctor V A E.Lᵒᵖ :=
  dualArity E.obj

/-- Each column of the theory kernel is the restriction of a representable. -/
abbrev kernelPresheaf (E : Lawvere (A := A) Φ) (b : A) : EnrichedFunctor V Aᵒᵖ V :=
  nervePresheaf (arity E) ((arity E).obj b)

/-- The diagram of restricted representables, with postcomposition on all hom-objects. -/
def HasKernelAction (E : Lawvere (A := A) Φ) (opsA : Operations V Aᵒᵖ)
    (H : letI := eP opsA; EnrichedFunctor V A (Presheaf V A)) : Prop :=
  letI := eP opsA
  (∀ b, (H.obj b).toEnrichedFunctor = kernelPresheaf E b) ∧
  ∀ b c (a : Aᵒᵖ), HEq
    (H.map b c ≫ proj (H.obj b).toEnrichedFunctor (H.obj c).toEnrichedFunctor a)
    ((arity E).map b c ≫
      (WeightedLimitsSpec.homFrom (V := V) ((arity E).obj a.unop)).map
        ((arity E).obj b) ((arity E).obj c))

/-- The monad's weighted colimit legs transpose its tensor coend injections. -/
def KernelColimits (E : Lawvere (A := A) Φ) {opsA : Operations V Aᵒᵖ}
    {opsB : Operations V E.Lᵒᵖᵒᵖ} (P : Presentation opsA opsB (arity E))
    (H : letI := eP opsA; EnrichedFunctor V A (Presheaf V A)) : Prop :=
  letI := eP opsA
  ∀ W : Presheaf V A,
    ∃ c : Cocone W.toEnrichedFunctor H (P.monad.functor.obj W),
      IsColimit c ∧ ∀ a b : A, HEq
        (MonoidalClosed.uncurry (leg c (op b) ≫ proj (H.obj b).toEnrichedFunctor
          (P.monad.functor.obj W).toEnrichedFunctor (op a)))
        ((β_ ((arity E).obj a ⟶[V] (arity E).obj b) (W.toEnrichedFunctor.obj (op b))).hom ≫
          P.inclusion W a b)

/-- The data relating the accessible monad on carriers to the coend monad. -/
structure Realization (E : Lawvere (A := A) Φ) (opsA : Operations V Aᵒᵖ)
    (opsB : Operations V E.Lᵒᵖᵒᵖ)
    (N : letI := eP opsA; EnrichedFunctor V K (Presheaf V A)) where
  presheaf : Presentation opsA opsB (arity E)
  formulas : presheaf.MonadFormulas
  kernel : letI := eP opsA; EnrichedFunctor V A (Presheaf V A)
  kernelAction : HasKernelAction E opsA kernel
  continuous (b : A) : WeightClassSpec.Continuous Φ (kernelPresheaf E b)
  colimits : KernelColimits E presheaf kernel
  lift : letI := eP opsA; Lift N presheaf.monad
  accessible : letI := eP opsA; WeightClassSpec.Accessible Φ lift.monad.functor

/-- A theory on the given small arities induces a compatible accessible monad on K. -/
def SmallTheoryMonad : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
    (Φ : WeightClassSpec.Class.{w,v,i} V) (ι : EnrichedFunctor V A K)
    (opsA : Operations V Aᵒᵖ),
    WeightClassSpec.LocallySmall Φ → WeightClassSpec.Saturated Φ → WeightClassSpec.AxiomA Φ →
    SmallWeightedCocomplete (V := V) K → ArityHypotheses Φ ι →
    letI := eP opsA
    ∃ N : EnrichedFunctor V K (Presheaf V A),
      HasNerveAction opsA ι N ∧ EnrichedBasicsSpec.fullyFaithful N ∧
      WeightClassSpec.Accessible Φ N ∧
      (∀ W : Presheaf V A, InImage N W ↔ WeightClassSpec.Continuous Φ W.toEnrichedFunctor) ∧
      ∀ (E : Lawvere (A := A) Φ) (opsB : Operations V E.Lᵒᵖᵒᵖ),
        Nonempty (Realization E opsA opsB N)

/-- The ordinary nerve with its enriched action, using the full natural homs. -/
def IsOrdinaryNerve {opsA : Operations V Aᵒᵖ} (N : letI := eP opsA;
    EnrichedFunctor V K (Presheaf V A))
    (N₀ : ForgetEnrichment V K ⥤ Presheaf V A) : Prop :=
  letI := eP opsA
  (∀ X, N₀.obj (ForgetEnrichment.of V X) = N.obj X) ∧
    ∀ {X Y : K} (f : ForgetEnrichment.of V X ⟶ ForgetEnrichment.of V Y) (a : Aᵒᵖ),
      HEq ((N₀.map f).app a) (ForgetEnrichment.homTo V f ≫ N.map X Y ≫
        proj (N.obj X).toEnrichedFunctor (N.obj Y).toEnrichedFunctor a)

/-- The specified nerve isomorphism identifies the model action with the
algebra action transported to the presheaf monad, on every coend summand. -/
def ModelActionComparison {opsA : Operations V Aᵒᵖ} {E : Lawvere (A := A) Φ}
    {opsB : Operations V E.Lᵒᵖᵒᵖ}
    {N : letI := eP opsA; EnrichedFunctor V K (Presheaf V A)}
    (T : Realization E opsA opsB N)
    (X : letI := eP opsA; AlgebraData T.lift.monad) (M : Model E)
    (g : letI := eP opsA; (restriction E).obj M ⟶ N.obj X.carrier) : Prop :=
  letI := eP opsA
  ∀ a b : A,
    MonoidalClosed.uncurry' (g.app (op b)) ▷ ((arity E).obj a ⟶[V] (arity E).obj b) ≫
      T.presheaf.inclusion (N.obj X.carrier) a b ≫
      component opsA (appHom T.lift.comparison.inv X.carrier ≫ N.forget.map X.action) a =
    MonoidalClosed.uncurry ((modelFunctor M).map
      (E.lawvereArity.obj (op b)) (E.lawvereArity.obj (op a))) ≫
      MonoidalClosed.uncurry' (g.app (op a))

/-- The two semantic equivalences, with the canonical enriched projections. -/
def SemanticComparison {opsA : Operations V Aᵒᵖ} {E : Lawvere (A := A) Φ}
    {opsB : Operations V E.Lᵒᵖᵒᵖ}
    {N : letI := eP opsA; EnrichedFunctor V K (Presheaf V A)}
    (T : Realization E opsA opsB N) : Prop :=
  let P := (letI := eP opsA; T.lift.monad)
  let nerveMap := (letI := eP opsA; fun (X Y : K) ↦ N.map X Y)
  letI : EnrichedOrdinaryCategory V (ForgetEnrichment V K) := inferInstance
  letI : HasLimitsOfSize.{0,0} V := hasLimitsOfSizeShrink V
  ∃ (N₀ : ForgetEnrichment V K ⥤ Presheaf V A),
    ∃ hN₀ : IsOrdinaryNerve N N₀,
    ∃ (eA : EnrichedOrdinaryCategory V (Presheaf V A))
      (eM : EnrichedOrdinaryCategory V (Model E)),
      letI := eA
      letI := eM
      ∃ (hA : ∀ W U : Presheaf V A, (W ⟶[V] U) = homObj W.toEnrichedFunctor U.toEnrichedFunctor)
        (hM : ∀ M Q : Model E, (M ⟶[V] Q) = homObj (modelFunctor M) (modelFunctor Q)),
        (∀ (W U : Presheaf V A) (g : W ⟶ U) a,
          eHomEquiv V g ≫ eqToHom (hA W U) ≫ proj W.toEnrichedFunctor U.toEnrichedFunctor a =
            g.app a) ∧
        (∀ (M Q : Model E) (g : M ⟶ Q) b,
          eHomEquiv V g ≫ eqToHom (hM M Q) ≫ proj (modelFunctor M) (modelFunctor Q) b =
            g.hom.app b) ∧
        ∃ (f : HomAction (V := V) (restriction E)) (n : HomAction (V := V) N₀)
          (ec : EnrichedOrdinaryCategory V (Concrete E N₀)),
          letI := ec
          (∀ M Q : Model E, ∀ a : Aᵒᵖ,
            f.map M Q ≫ eqToHom (hA ((restriction E).obj M) ((restriction E).obj Q)) ≫
              proj ((restriction E).obj M).toEnrichedFunctor
                ((restriction E).obj Q).toEnrichedFunctor a =
            eqToHom (hM M Q) ≫ proj (modelFunctor M) (modelFunctor Q) (E.lawvereArity.obj a)) ∧
          (∀ X Y : K, HEq
            (n.map (ForgetEnrichment.of V X) (ForgetEnrichment.of V Y) ≫
              eqToHom (hA (N₀.obj (ForgetEnrichment.of V X)) (N₀.obj (ForgetEnrichment.of V Y))))
            (nerveMap X Y)) ∧
          ∃ (hc : ∀ M Q : Concrete E N₀, (M ⟶[V] Q) = concreteHom f n M.obj Q.obj),
            (∀ (M Q : Concrete E N₀) (g : M ⟶ Q),
              (eHomEquiv V g ≫ eqToHom (hc M Q) ≫
                concreteModelProjection f n M.obj Q.obj = eHomEquiv V g.hom.left) ∧
              (eHomEquiv V g ≫ eqToHom (hc M Q) ≫
                concreteCarrierProjection f n M.obj Q.obj = eHomEquiv V g.hom.right)) ∧
            ∃ (ops : AlgebraOperations P),
              letI := ops.enrichment
              ∃ (e : EnrichedEquivalence V (AlgebraData P)
                    (Concrete E N₀))
                (d : EnrichedEquivalence V (Concrete E N₀) (Model E)),
                ∃ (carrier_eq : ∀ X, ForgetEnrichment.to V (e.functor.obj X).obj.right = X.carrier)
                  (model_eq : ∀ M, d.functor.obj M = M.obj.left),
                  (∀ X Y, e.functor.map X Y ≫ eqToHom (hc _ _) ≫
                    concreteCarrierProjection f n (e.functor.obj X).obj (e.functor.obj Y).obj ≫
                    eqToHom (congrArg₂ (fun x y : K ↦ x ⟶[V] y) (carrier_eq X) (carrier_eq Y)) = EnrichedMonadSpec.proj X Y) ∧
                  (∀ X, let Y := (e.functor.obj X).obj
                    ModelActionComparison T X Y.left
                      (Y.hom ≫ eqToHom
                        ((congrArg (fun k : K ↦ N₀.obj (ForgetEnrichment.of V k)) (carrier_eq X)).trans
                          (hN₀.1 X.carrier)))) ∧
                  ∀ M Q, d.functor.map M Q ≫ eqToHom (by rw [model_eq, model_eq]) =
                    eqToHom (hc M Q) ≫ concreteModelProjection f n M.obj Q.obj

/-- Algebras are enriched concrete models over K, and forgetting the
presentation gives the models whose arity restrictions are continuous. -/
def SmallTheoryModels : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
    {Φ : WeightClassSpec.Class.{w,v,i} V} {opsA : Operations V Aᵒᵖ}
    {E : Lawvere (A := A) Φ} {opsB : Operations V E.Lᵒᵖᵒᵖ},
    letI := eP opsA
    ∀ {N : EnrichedFunctor V K (Presheaf V A)},
      EnrichedBasicsSpec.fullyFaithful N →
      (∀ W : Presheaf V A, InImage N W ↔ WeightClassSpec.Continuous Φ W.toEnrichedFunctor) →
      ∀ T : Realization E opsA opsB N, SemanticComparison T

/-- A triangle acts by applying its opposite functor on the theory hom factor. -/
abbrev covariantTriangle {E F : Lawvere (A := A) Φ} (t : E ⟶ F) :
    EnrichedFunctor V E.Lᵒᵖ F.Lᵒᵖ :=
  WeightedLimitsSpec.opposite (triangleFunctor t)

/-- Transport of the two arity labels along a commuting triangle. -/
def triangleHom {E F : Lawvere (A := A) Φ} (t : E ⟶ F)
    (h : ∀ a, (covariantTriangle t).obj ((arity E).obj a) = (arity F).obj a) (a b : A) :
    ((arity E).obj a ⟶[V] (arity E).obj b) ⟶ ((arity F).obj a ⟶[V] (arity F).obj b) :=
  (covariantTriangle t).map ((arity E).obj a) ((arity E).obj b) ≫
    eqToHom (by rw [h, h])

/-- Algebra restriction and presheaf precomposition give the same
comparison functor, including its action on enriched hom-objects. -/
def TriangleComparison {opsA : Operations V Aᵒᵖ}
    {E F : Lawvere (A := A) Φ} {opsB : Operations V E.Lᵒᵖᵒᵖ}
    {opsC : Operations V F.Lᵒᵖᵒᵖ}
    {P : Presentation opsA opsB (arity E)} {Q : Presentation opsA opsC (arity F)}
    (t : E ⟶ F) (p : letI := eP opsA; HomData P.monad Q.monad) : Prop :=
  letI := eP opsA
  letI := eP opsB
  letI := eP opsC
  ∀ (opsP : AlgebraOperations P.monad) (opsQ : AlgebraOperations Q.monad)
    (cP : P.Comparison opsP) (cQ : Q.Comparison opsQ),
    letI := opsP.enrichment
    letI := opsQ.enrichment
    ∃ (R : EnrichedFunctor V (AlgebraData Q.monad) (AlgebraData P.monad))
      (H : EnrichedFunctor V (Presheaf V F.Lᵒᵖ) (Presheaf V E.Lᵒᵖ)),
      (∀ X, (R.obj X).carrier = X.carrier ∧
        HEq (R.obj X).action (appHom p.toStrictNatTrans X.carrier ≫ X.action)) ∧
      (∀ X Y, HEq (R.map X Y ≫ EnrichedMonadSpec.proj (R.obj X) (R.obj Y))
        (EnrichedMonadSpec.proj X Y)) ∧
      (∀ M, (H.obj M).toEnrichedFunctor =
        (WeightedLimitsSpec.opposite (covariantTriangle t)).comp V M.toEnrichedFunctor) ∧
      (∀ M N b, HEq
        (H.map M N ≫ proj (H.obj M).toEnrichedFunctor (H.obj N).toEnrichedFunctor b)
        (proj M.toEnrichedFunctor N.toEnrichedFunctor
          ((WeightedLimitsSpec.opposite (covariantTriangle t)).obj b))) ∧
      cQ.equivalence.functor.comp V R = H.comp V cP.equivalence.functor

/-- A theory triangle induces the specified monad maps at both levels. -/
def TheoryTriangle : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
    {Φ : WeightClassSpec.Class.{w,v,i} V} {opsA : Operations V Aᵒᵖ}
    {E F : Lawvere (A := A) Φ} {opsB : Operations V E.Lᵒᵖᵒᵖ}
    {opsC : Operations V F.Lᵒᵖᵒᵖ},
    letI := eP opsA
    ∀ {N : EnrichedFunctor V K (Presheaf V A)}, EnrichedBasicsSpec.fullyFaithful N →
      ∀ (T : Realization E opsA opsB N) (U : Realization F opsA opsC N) (t : E ⟶ F),
        ∃ (h : ∀ a, (covariantTriangle t).obj ((arity E).obj a) = (arity F).obj a)
          (p : HomData T.presheaf.monad U.presheaf.monad)
          (q : HomData T.lift.monad U.lift.monad),
          EnrichedMonadRestrictionSpec.IsInduced T.lift U.lift p q ∧
          TriangleComparison t p ∧
          ∀ (W : Presheaf V A) (a b : A),
            T.presheaf.inclusion W a b ≫ component opsA (appHom p.toStrictNatTrans W) a =
              W.toEnrichedFunctor.obj (op b) ◁ triangleHom t h a b ≫ U.presheaf.inclusion W a b

end TopicsUA.WeightedTheoryToMonadSpec
