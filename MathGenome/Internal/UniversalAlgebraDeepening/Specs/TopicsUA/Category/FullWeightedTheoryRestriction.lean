import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.AbsoluteWeightedArityPresentations
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedTheoryDefinitions

/-! Restriction of enriched Lawvere theories from all presentables to a fixed
small generating choice. -/

namespace TopicsUA.FullWeightedTheoryRestrictionSpec

open CategoryTheory Opposite
open EnrichedTheorySpec (Extension Label Lawvere opLabelEquiv triangleFunctor)
open WeightClassSpec (Class B1 LocallySmall Saturated AxiomA Presentable)
open WeightedArityNerveSpec (ArityHypotheses)
open AbsoluteWeightedArityPresentationsSpec (restrictTo)
open WeightedLimitsSpec (opposite)

universe w v i u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A₀ : Type i} [EnrichedCategory V A₀] {K : Type u} [EnrichedCategory V K]
  {Φ : Class.{w,v,i} V} (I : EnrichedFunctor V A₀ K)
  (hI : ∀ a, Presentable Φ (I.obj a))

local notation "Ar" => {a : K // Presentable Φ a}

/-- The full theory label used by a small label. -/
def imageLabel (E : Lawvere (A := Ar) Φ) (x : (Label A₀)ᵒᵖ) : E.L :=
  E.lawvereArity.obj ((opposite (restrictTo I hI)).obj (op x.unop.arity))

/-- Inherit the full theory's hom-objects, identities and composition at those labels. -/
@[instance_reducible]
def restrictedEnrichment (E : Lawvere (A := Ar) Φ) :
    EnrichedCategory V (Label A₀)ᵒᵖ where
  Hom x y := imageLabel I hI E x ⟶[V] imageLabel I hI E y
  id x := eId V (imageLabel I hI E x)
  comp x y z := eComp V (imageLabel I hI E x) (imageLabel I hI E y) (imageLabel I hI E z)
  id_comp x y := e_id_comp V (imageLabel I hI E x) (imageLabel I hI E y)
  comp_id x y := e_comp_id V (imageLabel I hI E x) (imageLabel I hI E y)
  assoc x y z t := e_assoc V (imageLabel I hI E x) (imageLabel I hI E y)
    (imageLabel I hI E z) (imageLabel I hI E t)

/-- The restricted arity map acts by first including the small arities and then
applying the full theory's arity map. -/
def restrictedExtension (E : Lawvere (A := Ar) Φ) :
    Extension (V := V) (opLabelEquiv A₀) where
  enrichment := restrictedEnrichment I hI E
  arities :=
    letI := restrictedEnrichment I hI E
    let F := (opposite (restrictTo I hI)).comp V E.lawvereArity
    { obj := opLabelEquiv A₀
      map := F.map
      map_id := F.map_id
      map_comp := F.map_comp }
  onLabels _ := rfl

/-- The functor of the equivalence is the actual restriction on labels and
the full restriction of every commuting triangle on hom-objects. -/
def IsRestriction
    (R : Lawvere (A := Ar) Φ ⥤ Lawvere (A := A₀) Φ) : Prop :=
  (∀ E, (R.obj E).obj = restrictedExtension I hI E) ∧
  ∀ (E F : Lawvere (A := Ar) Φ) (f : E ⟶ F) (x y : (Label A₀)ᵒᵖ),
    HEq ((triangleFunctor (R.map f)).map x y)
      ((triangleFunctor f).map (imageLabel I hI E x) (imageLabel I hI E y))

/-- Restriction to the given small arity labels is an equivalence of the
categories of labelled theories and commuting triangles. -/
def FullTheoryRestriction : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A₀ : Type i} [EnrichedCategory V A₀] {K : Type u} [EnrichedCategory V K]
    (Φ : Class.{w,v,i} V) (I : EnrichedFunctor V A₀ K),
    LocallySmall Φ → Saturated Φ → AxiomA Φ → B1 Φ K →
    ∀ hI : ArityHypotheses Φ I,
      ∃ e : Lawvere (A := {a : K // Presentable Φ a}) Φ ≌ Lawvere (A := A₀) Φ,
        IsRestriction I hI.presentable e.functor

end TopicsUA.FullWeightedTheoryRestrictionSpec
