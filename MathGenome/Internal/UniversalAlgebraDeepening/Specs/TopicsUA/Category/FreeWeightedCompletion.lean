import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightClass
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedYoneda
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedAdjunction

/-! The small free completion under a locally small saturated class of weights. -/

noncomputable section

namespace TopicsUA.FreeWeightedCompletionSpec

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory
open EnrichedNaturalHomSpec WeightedLimitsSpec
open scoped MonoidalClosed

universe w v i u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {D : Type i} [EnrichedCategory V D]

/-- A small family of representatives of the replete closure in `[D,V]`. -/
structure SmallPresentation (Φ : WeightClassSpec.Class.{w,v,i} V) (D : Type i)
    [EnrichedCategory V D] where
  Carrier : Type i
  rep : Carrier → FunctorCategory V D V
  mem (s : Carrier) : WeightClassSpec.Saturation Φ D (rep s).toEnrichedFunctor
  covers (W : FunctorCategory V D V) :
    WeightClassSpec.Saturation Φ D W.toEnrichedFunctor → ∃ s, Nonempty (rep s ≅ W)

variable {Φ : WeightClassSpec.Class.{w,v,i} V}

/-- The representative category inherits the presheaf homs, identities, and composition. -/
@[instance_reducible]
def SmallPresentation.enrichment (P : SmallPresentation Φ D)
    (ops : WeightClassSpec.Operations V D) : EnrichedCategory V P.Carrier :=
  letI := EnrichedPointwiseSpec.enrichment ops
  { Hom x y := P.rep x ⟶[V] P.rep y
    id x := eId V (P.rep x)
    comp x y z := eComp V (P.rep x) (P.rep y) (P.rep z)
    id_comp x y := e_id_comp V (P.rep x) (P.rep y)
    comp_id x y := e_comp_id V (P.rep x) (P.rep y)
    assoc x y z t := e_assoc V (P.rep x) (P.rep y) (P.rep z) (P.rep t) }

/-- The representative category maps fully faithfully to `[D,V]`. -/
def SmallPresentation.inclusion (P : SmallPresentation Φ D)
    (ops : WeightClassSpec.Operations V D) :
    letI := P.enrichment ops
    letI := EnrichedPointwiseSpec.enrichment ops
    EnrichedFunctor V P.Carrier (FunctorCategory V D V) := by
  letI := P.enrichment ops
  letI := EnrichedPointwiseSpec.enrichment ops
  exact { obj := P.rep
          map _ _ := 𝟙 _
          map_id _ := Category.comp_id _
          map_comp _ _ _ := by
            simp only [Category.comp_id, id_tensorHom_id, Category.id_comp]
            rfl }

/-- The Yoneda embedding with domain `Dᵒᵖ`, characterized on every projection. -/
def IsCovariantYoneda (ops : WeightClassSpec.Operations V D)
    (Y : letI := EnrichedPointwiseSpec.enrichment ops
         EnrichedFunctor V Dᵒᵖ (FunctorCategory V D V)) : Prop :=
  letI := EnrichedPointwiseSpec.enrichment ops
  (∀ a, (Y.obj a).toEnrichedFunctor = homFrom a.unop) ∧
  ∀ a b : Dᵒᵖ, ∀ d : D,
    HEq (Y.map a b ≫ proj (Y.obj a).toEnrichedFunctor (Y.obj b).toEnrichedFunctor d)
      (MonoidalClosed.curry (eComp V (Opposite.op d : Dᵒᵖ) a b))

/-- The colimit-oriented presentation and the lift of Yoneda to it. -/
structure Completion (Φ : WeightClassSpec.Class.{w,v,i} V) (D : Type i)
    [EnrichedCategory V D] (ops : WeightClassSpec.Operations V D) where
  presentation : SmallPresentation Φ D
  yoneda : letI := EnrichedPointwiseSpec.enrichment ops
           EnrichedFunctor V Dᵒᵖ (FunctorCategory V D V)
  isYoneda : IsCovariantYoneda ops yoneda
  liftYoneda : letI := presentation.enrichment ops
               EnrichedFunctor V Dᵒᵖ presentation.Carrier
  factorization : letI := presentation.enrichment ops
                  letI := EnrichedPointwiseSpec.enrichment ops
                  StrictNatIso (liftYoneda.comp V (presentation.inclusion ops)) yoneda

variable {ops : WeightClassSpec.Operations V D} (X : Completion Φ D ops)

/-- Passing to the opposite of the presentation gives the small category `D⁺`. -/
abbrev Completion.LimitCategory := X.presentation.Carrierᵒᵖ

@[instance_reducible]
def Completion.limitEnrichment : EnrichedCategory V X.LimitCategory :=
  letI := X.presentation.enrichment ops
  inferInstanceAs (EnrichedCategory V X.presentation.Carrierᵒᵖ)

/-- The opposite Yoneda inclusion, expressed on the original domain `D`. -/
def Completion.k :
    letI := X.limitEnrichment
    EnrichedFunctor V D X.LimitCategory := by
  letI := X.presentation.enrichment ops
  letI := X.limitEnrichment
  let J := X.liftYoneda
  refine {
    obj d := Opposite.op (J.obj (Opposite.op d))
    map a b := J.map (Opposite.op b) (Opposite.op a)
    map_id a := J.map_id (Opposite.op a)
    map_comp a b c := ?_ }
  have h := (opposite J).map_comp (Opposite.op (Opposite.op a))
    (Opposite.op (Opposite.op b)) (Opposite.op (Opposite.op c))
  have hcomp : eComp V (Opposite.op (Opposite.op a) : Dᵒᵖᵒᵖ)
      (Opposite.op (Opposite.op b)) (Opposite.op (Opposite.op c)) = eComp V a b c := by
    simp only [eComp_op_eq]
    change (β_ (a ⟶[V] b) (b ⟶[V] c)).hom ≫
      (β_ (b ⟶[V] c) (a ⟶[V] b)).hom ≫ _ = _
    rw [SymmetricCategory.symmetry_assoc]
  rw [hcomp] at h
  exact h

/-- The hypotheses supply the representative category and the Yoneda lift. -/
def ExistsCompletion : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {D : Type i} [EnrichedCategory V D] (Φ : WeightClassSpec.Class.{w,v,i} V)
    (ops : WeightClassSpec.Operations V D),
    WeightClassSpec.LocallySmall Φ → Nonempty (Completion Φ D ops)

/-- Completeness and the canonical presentations of the objects of `D⁺`. -/
def CompatibleLimits : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {D : Type i} [EnrichedCategory V D] {Φ : WeightClassSpec.Class.{w,v,i} V}
    {ops : WeightClassSpec.Operations V D} (X : Completion Φ D ops),
    WeightClassSpec.Saturated Φ →
    letI := X.limitEnrichment
    WeightClassSpec.Complete Φ X.LimitCategory ∧
    (∀ a b, IsIso (X.k.map a b)) ∧
    ∀ p : X.LimitCategory,
      ∃ c : Cone (X.presentation.rep p.unop).toEnrichedFunctor X.k p, IsLimit c

section FunctorEnrichment

variable {C : Type u} [EnrichedCategory V C]

attribute [local instance] baseHasEqualizers

private theorem component_ext {F G : EnrichedFunctor V D C} {Z : V}
    {p q : Z ⟶ homObj F G} (hpq : ∀ x, p ≫ proj F G x = q ≫ proj F G x) : p = q := by
  apply equalizer.hom_ext
  apply Pi.hom_ext
  intro x
  simpa only [proj, Category.assoc] using hpq x

/-- The functor category structure determined by the given pointwise operations. -/
@[instance_reducible]
def functorEnrichment (o : PointwiseOperations (V := V) (D := D) (C := C)) :
    EnrichedCategory V (FunctorCategory V D C) where
  Hom F G := homObj F.toEnrichedFunctor G.toEnrichedFunctor
  id := o.identity
  comp := o.compose
  id_comp F G := component_ext fun x ↦ by
    simp only [Category.assoc, o.compose_proj, Category.id_comp,
      whiskerRight_comp_tensorHom_assoc, o.identity_proj,
      leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]
  comp_id F G := component_ext fun x ↦ by
    simp only [Category.assoc, o.compose_proj, Category.id_comp,
      whiskerLeft_comp_tensorHom_assoc, o.identity_proj,
      rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id]
  assoc F G H K := component_ext fun x ↦ by
    simp only [Category.assoc, o.compose_proj,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
    rw [← tensorHom_comp_whiskerLeft_assoc, ← tensorHom_comp_whiskerRight_assoc,
      ← e_assoc, associator_inv_naturality_assoc]

/-- The full subcategory of continuous enriched functors. -/
abbrev ContinuousFunctors (Φ : WeightClassSpec.Class.{w,v,i} V)
    (D : Type i) [EnrichedCategory V D] (C : Type u) [EnrichedCategory V C] :=
  let P : ObjectProperty (FunctorCategory V D C) := fun F ↦
    WeightClassSpec.Continuous Φ F.toEnrichedFunctor
  P.FullSubcategory

@[instance_reducible]
def continuousEnrichment (o : PointwiseOperations (V := V) (D := D) (C := C)) :
    EnrichedCategory V (ContinuousFunctors Φ D C) := by
  letI := functorEnrichment o
  exact WeightClassSpec.fullEnrichment (fun F : FunctorCategory V D C ↦
    WeightClassSpec.Continuous Φ F.toEnrichedFunctor)

end FunctorEnrichment

/-- Restriction along `k` is an enriched equivalence. Its inverse evaluates at a
representative presheaf by the limit weighted by that presheaf. -/
def RestrictionEquivalence : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {D : Type i} [EnrichedCategory V D] {Φ : WeightClassSpec.Class.{w,v,i} V}
    {ops : WeightClassSpec.Operations V D} (X : Completion Φ D ops),
    WeightClassSpec.Saturated Φ →
    ∀ {C : Type u} [EnrichedCategory V C], WeightClassSpec.Complete Φ C →
    letI := X.limitEnrichment
    ∀ (baseOps : PointwiseOperations (V := V) (D := D) (C := C))
      (completionOps : PointwiseOperations (V := V) (D := X.LimitCategory) (C := C)),
      letI := functorEnrichment baseOps
      letI := continuousEnrichment (Φ := Φ) completionOps
      ∃ e : EnrichedEquivalence V (ContinuousFunctors Φ X.LimitCategory C)
          (FunctorCategory V D C),
        (∀ F, (e.functor.obj F).toEnrichedFunctor = X.k.comp V F.obj.toEnrichedFunctor) ∧
        (∀ F G d, HEq
          (e.functor.map F G ≫ proj (e.functor.obj F).toEnrichedFunctor
            (e.functor.obj G).toEnrichedFunctor d)
          (proj F.obj.toEnrichedFunctor G.obj.toEnrichedFunctor (X.k.obj d))) ∧
        ∀ F (p : X.LimitCategory),
          ∃ c : Cone (X.presentation.rep p.unop).toEnrichedFunctor F.toEnrichedFunctor
              ((e.inverse.obj F).obj.toEnrichedFunctor.obj p),
            IsLimit c

/-- For complete `D`, the right adjoint to `k` takes weighted limits of the identity.
The enriched hom-object isomorphisms have naturality in both variables, and the
unit of this same adjunction is invertible. -/
def RightAdjoint : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {D : Type i} [EnrichedCategory V D] {Φ : WeightClassSpec.Class.{w,v,i} V}
    {ops : WeightClassSpec.Operations V D} (X : Completion Φ D ops),
    WeightClassSpec.Saturated Φ → WeightClassSpec.Complete Φ D →
    letI := X.limitEnrichment
    ∃ (r : EnrichedFunctor V X.LimitCategory D)
      (a : EnrichedAdjunctionSpec.HomIsoData X.k r)
      (unitIso : StrictNatIso (EnrichedFunctor.id V D) (X.k.comp V r)),
      (∀ d, unitIso.hom.app d = eId V (X.k.obj d) ≫ (a.homIso d (X.k.obj d)).hom) ∧
      ∀ p : X.LimitCategory,
        ∃ c : Cone (X.presentation.rep p.unop).toEnrichedFunctor
            (EnrichedFunctor.id V D) (r.obj p), IsLimit c

end TopicsUA.FreeWeightedCompletionSpec
