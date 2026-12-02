import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedFreeArityAlgebras
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedTheoryDefinitions

/-! The free-arity construction in the enriched Lawvere comparison. -/

noncomputable section

namespace TopicsUA.WeightedMonadToTheorySpec

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open EnrichedMonadSpec (MonadData HomData)
open EnrichedFreeArityAlgebrasSpec (FreeArity ArityLaws pureMap)
open EnrichedTheorySpec (Extension Label Lawvere opLabelEquiv triangleFunctor)
open WeightedLimitsSpec (opposite)

universe w v i a k

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {A : Type a} [EnrichedCategory V A] {K : Type k} [EnrichedCategory V K]

/-- The Kleisli hom action of a monad morphism, with both arities fixed. -/
def mapHom {P Q : MonadData V K} (p : HomData P Q) (ι : EnrichedFunctor V A K)
    (x y : A) :
    (ι.obj x ⟶[V] P.functor.obj (ι.obj y)) ⟶ (ι.obj x ⟶[V] Q.functor.obj (ι.obj y)) :=
  enrichedPostcomp (ι.obj x) (p.toStrictNatTrans.app (ι.obj y))

/-- The free arity enrichment written on the common label type. -/
@[instance_reducible]
def labelEnrichment (P : MonadData V K) (ι : EnrichedFunctor V A K)
    (laws : ArityLaws P ι) : EnrichedCategory V (Label A) where
  Hom x y := EnrichedFreeArityAlgebrasSpec.arityHom P ι ⟨x.arity⟩ ⟨y.arity⟩
  id x := EnrichedFreeArityAlgebrasSpec.arityId P ι ⟨x.arity⟩
  comp x y z := EnrichedFreeArityAlgebrasSpec.arityComp P ι ⟨x.arity⟩ ⟨y.arity⟩ ⟨z.arity⟩
  id_comp x y := laws.id_comp ⟨x.arity⟩ ⟨y.arity⟩
  comp_id x y := laws.comp_id ⟨x.arity⟩ ⟨y.arity⟩
  assoc x y z t := laws.assoc ⟨x.arity⟩ ⟨y.arity⟩ ⟨z.arity⟩ ⟨t.arity⟩

/-- Change the names of the free labels without changing the hom action. -/
def relabel (P : MonadData V K) (ι : EnrichedFunctor V A K) (laws : ArityLaws P ι) :
    @EnrichedFunctor V _ _ (FreeArity P ι) (laws.enrichment P ι)
      (Label A) (labelEnrichment P ι laws) := by
  letI := laws.enrichment P ι
  letI := labelEnrichment P ι laws
  exact
    { obj := fun x ↦ ⟨x.label⟩
      map := fun _ _ ↦ 𝟙 _
      map_id := fun _ ↦ Category.comp_id _
      map_comp := fun _ _ _ ↦ by
        simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
        rfl }

/-- The pure functor preserves the arity labels. -/
def OnLabels (P : MonadData V K) (ι : EnrichedFunctor V A K) (laws : ArityLaws P ι)
    (j : @EnrichedFunctor V _ _ A _ (FreeArity P ι) (laws.enrichment P ι)) : Prop :=
  letI := laws.enrichment P ι
  j.obj = FreeArity.mk

/-- The pure action on entire hom-objects. -/
def OnPureHoms (P : MonadData V K) (ι : EnrichedFunctor V A K) (laws : ArityLaws P ι)
    (j : @EnrichedFunctor V _ _ A _ (FreeArity P ι) (laws.enrichment P ι)) : Prop :=
  letI := laws.enrichment P ι
  ∀ x y, HEq (j.map x y) (pureMap P ι x y)

/-- Take the opposite of the pure functor, on the common theory labels. -/
def extension [SymmetricCategory V] (P : MonadData V K) (ι : EnrichedFunctor V A K)
    (laws : ArityLaws P ι)
    (j : @EnrichedFunctor V _ _ A _ (FreeArity P ι) (laws.enrichment P ι))
    (hj : OnLabels P ι laws j) : Extension (V := V) (opLabelEquiv A) := by
  letI := laws.enrichment P ι
  letI := labelEnrichment P ι laws
  let F := j.comp V (relabel P ι laws)
  exact ⟨inferInstance, opposite F, fun x ↦ by
    change op (Label.mk ((j.obj x.unop).label)) = op (Label.mk x.unop)
    have h : j.obj = FreeArity.mk := hj
    rw [h]⟩

variable [EnrichedBase.{w,v,i} V]

/-- The free algebra functor carries the arity colimits to colimits on the
same free labels, as expressed by preservation for the pure functor. -/
def PurePreservation : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type a} [EnrichedCategory V A] {K : Type k} [EnrichedCategory V K]
    (Φ : WeightClassSpec.Class.{w,v,i} V) (ι : EnrichedFunctor V A K),
    (∀ x y, IsIso (ι.map x y)) → WeightClassSpec.Cocomplete Φ A →
    WeightClassSpec.Cocontinuous Φ ι →
    ∀ (P : MonadData V K) (laws : ArityLaws P ι)
      (j : @EnrichedFunctor V _ _ A _ (FreeArity P ι) (laws.enrichment P ι)),
      OnLabels P ι laws j → OnPureHoms P ι laws j →
      @WeightClassSpec.Cocontinuous V _ _ _ A _ (FreeArity P ι) (laws.enrichment P ι) Φ j

/-- Functoriality on all monads, with its restriction along the full inclusion of
the accessible monads. The displayed hom action is on the opposite labels. -/
def LawvereFunctoriality : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type a} [EnrichedCategory V A] {K : Type k} [EnrichedCategory V K]
    (Φ : WeightClassSpec.Class.{w,v,i} V) (ι : EnrichedFunctor V A K),
    (∀ x y, IsIso (ι.map x y)) → WeightClassSpec.Cocomplete Φ A →
    WeightClassSpec.Cocontinuous Φ ι →
    ∃ cat : Category.{max k w} (MonadData V K),
      letI := cat
      ∃ (e : ∀ P Q : MonadData V K, (P ⟶ Q) ≃ HomData P Q)
        (F : MonadData V K ⥤ Lawvere (A := A) Φ)
        (laws : ∀ P : MonadData V K, ArityLaws P ι)
        (j : ∀ P : MonadData V K,
          @EnrichedFunctor V _ _ A _ (FreeArity P ι) ((laws P).enrichment P ι))
        (hj : ∀ P, OnLabels P ι (laws P) (j P)),
        (∀ P, (e P P (𝟙 P)).toStrictNatTrans = EnrichedBasicsSpec.id P.functor) ∧
        (∀ P Q R (f : P ⟶ Q) (g : Q ⟶ R),
          (e P R (f ≫ g)).toStrictNatTrans =
            EnrichedBasicsSpec.comp (e P Q f).toStrictNatTrans (e Q R g).toStrictNatTrans) ∧
        (∀ P, OnPureHoms P ι (laws P) (j P)) ∧
        (∀ P, (F.obj P).obj = extension P ι (laws P) (j P) (hj P)) ∧
        (∀ (P Q : MonadData V K) (f : P ⟶ Q) (x y : A),
          HEq ((triangleFunctor (F.map f)).map (op (Label.mk y)) (op (Label.mk x)))
            (mapHom (e P Q f) ι x y)) ∧
        let S : ObjectProperty (MonadData V K) := EnrichedTheorySpec.accessibleMonad Φ
        ∃ Fₐ : S.FullSubcategory ⥤ Lawvere (A := A) Φ, Fₐ = S.ι ⋙ F

end TopicsUA.WeightedMonadToTheorySpec
