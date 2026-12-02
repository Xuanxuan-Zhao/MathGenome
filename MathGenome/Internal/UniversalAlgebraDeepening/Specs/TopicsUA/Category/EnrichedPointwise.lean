import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedTensorCoend

/-! Pointwise weighted constructions for enriched functors into the base. -/

noncomputable section

namespace TopicsUA.EnrichedPointwiseSpec

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory
open scoped MonoidalClosed
open EnrichedNaturalHomSpec WeightedLimitsSpec EnrichedTensorCoendSpec

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {D E J : Type i} [EnrichedCategory V D] [EnrichedCategory V E] [EnrichedCategory V J]

attribute [local instance] baseHasEqualizers

private theorem proj_ext {F G : EnrichedFunctor V D V} {Z : V} {f g : Z ⟶ homObj F G}
    (h : ∀ d, f ≫ proj F G d = g ≫ proj F G d) : f = g := by
  apply equalizer.hom_ext
  apply Pi.hom_ext
  intro d
  simpa only [proj, Category.assoc] using h d

/-- Interpret the shared pointwise operations as enrichment data. -/
@[instance_reducible]
def enrichment (ops : PointwiseOperations (V := V) (D := D) (C := V)) :
    EnrichedCategory V (FunctorCategory V D V) where
  Hom F G := homObj F.toEnrichedFunctor G.toEnrichedFunctor
  id := ops.identity
  comp := ops.compose
  id_comp F G := by
    apply proj_ext
    intro d
    simp only [Category.assoc, ops.compose_proj, Category.id_comp,
      whiskerRight_comp_tensorHom_assoc, ops.identity_proj,
      leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]
  comp_id F G := by
    apply proj_ext
    intro d
    simp only [Category.assoc, ops.compose_proj, Category.id_comp,
      whiskerLeft_comp_tensorHom_assoc, ops.identity_proj,
      rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id]
  assoc F G H K := by
    apply proj_ext
    intro d
    simp only [Category.assoc, ops.compose_proj,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
    rw [← tensorHom_comp_whiskerLeft_assoc, ← tensorHom_comp_whiskerRight_assoc,
      ← e_assoc, associator_inv_naturality_assoc]

/-- Evaluation in the functor variable uses the specified equalizer projection. -/
def evaluation (ops : PointwiseOperations (V := V) (D := D) (C := V)) (d : D) :
    letI := enrichment ops
    EnrichedFunctor V (FunctorCategory V D V) V := by
  letI := enrichment ops
  exact {
    obj F := F.toEnrichedFunctor.obj d
    map F G := proj F.toEnrichedFunctor G.toEnrichedFunctor d
    map_id F := ops.identity_proj F d
    map_comp F G H := ops.compose_proj F G H d }

def PointwiseColimit : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {J D : Type i} [EnrichedCategory V J] [EnrichedCategory V D]
    (ops : PointwiseOperations (V := V) (D := D) (C := V)),
    letI := enrichment ops
    ∀ (W : EnrichedFunctor V Jᵒᵖ V) (H : EnrichedFunctor V J (FunctorCategory V D V)),
      ∃ (l : FunctorCategory V D V) (c : Cocone W H l)
        (h : ∀ d, l.toEnrichedFunctor.obj d = coend W (H.comp V (evaluation ops d))),
        IsColimit c ∧ ∀ (d : D) (j : Jᵒᵖ),
          MonoidalClosed.uncurry (leg c j ≫ proj (H.obj j.unop).toEnrichedFunctor l.toEnrichedFunctor d) =
            (β_ ((H.obj j.unop).toEnrichedFunctor.obj d) (W.obj j)).hom ≫
              ι W (H.comp V (evaluation ops d)) j.unop ≫ eqToHom (h d).symm

def PointwiseLimit : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {J D : Type i} [EnrichedCategory V J] [EnrichedCategory V D]
    (ops : PointwiseOperations (V := V) (D := D) (C := V)),
    letI := enrichment ops
    ∀ (U : EnrichedFunctor V J V) (H : EnrichedFunctor V J (FunctorCategory V D V)),
      ∃ (l : FunctorCategory V D V) (c : Cone U H l)
        (h : ∀ d, l.toEnrichedFunctor.obj d = limitObj U (H.comp V (evaluation ops d))),
        IsLimit c ∧ ∀ (d : D) (j : J),
          MonoidalClosed.uncurry (leg c j ≫ proj l.toEnrichedFunctor (H.obj j).toEnrichedFunctor d) =
            (eqToHom (h d) ▷ U.obj j) ≫
              (β_ (limitObj U (H.comp V (evaluation ops d))) (U.obj j)).hom ≫
              MonoidalClosed.uncurry (proj U (H.comp V (evaluation ops d)) j)

def ColimitIffPointwise : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {J D : Type i} [EnrichedCategory V J] [EnrichedCategory V D]
    (ops : PointwiseOperations (V := V) (D := D) (C := V)),
    letI := enrichment ops
    ∀ {W : EnrichedFunctor V Jᵒᵖ V} {H : EnrichedFunctor V J (FunctorCategory V D V)}
      {l : FunctorCategory V D V} (c : Cocone W H l),
      IsColimit c ↔ ∀ d, ∃ c' : Cocone W (H.comp V (evaluation ops d)) (l.toEnrichedFunctor.obj d),
        IsColimit c' ∧ ∀ j, leg c' j =
          leg c j ≫ proj (H.obj j.unop).toEnrichedFunctor l.toEnrichedFunctor d

def LimitIffPointwise : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {J D : Type i} [EnrichedCategory V J] [EnrichedCategory V D]
    (ops : PointwiseOperations (V := V) (D := D) (C := V)),
    letI := enrichment ops
    ∀ {U : EnrichedFunctor V J V} {H : EnrichedFunctor V J (FunctorCategory V D V)}
      {l : FunctorCategory V D V} (c : Cone U H l),
      IsLimit c ↔ ∀ d, ∃ c' : Cone U (H.comp V (evaluation ops d)) (l.toEnrichedFunctor.obj d),
        IsLimit c' ∧ ∀ j, leg c' j =
          leg c j ≫ proj l.toEnrichedFunctor (H.obj j).toEnrichedFunctor d

def RestrictionPreserves : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {D E : Type i} [EnrichedCategory V D] [EnrichedCategory V E]
    (opsD : PointwiseOperations (V := V) (D := D) (C := V))
    (opsE : PointwiseOperations (V := V) (D := E) (C := V)),
    letI := enrichment opsD
    letI := enrichment opsE
    ∀ S : EnrichedFunctor V E D,
      ∃ R : EnrichedFunctor V (FunctorCategory V D V) (FunctorCategory V E V),
        (∀ F, (R.obj F).toEnrichedFunctor = S.comp V F.toEnrichedFunctor) ∧
        (∀ F G e, HEq (R.map F G ≫ proj (R.obj F).toEnrichedFunctor (R.obj G).toEnrichedFunctor e)
          (proj F.toEnrichedFunctor G.toEnrichedFunctor (S.obj e))) ∧
        ∀ {J : Type i} [EnrichedCategory V J],
          (∀ W : EnrichedFunctor V Jᵒᵖ V, PreservesColimitsOfWeight R W) ∧
          (∀ U : EnrichedFunctor V J V, PreservesLimitsOfWeight R U)

end TopicsUA.EnrichedPointwiseSpec
