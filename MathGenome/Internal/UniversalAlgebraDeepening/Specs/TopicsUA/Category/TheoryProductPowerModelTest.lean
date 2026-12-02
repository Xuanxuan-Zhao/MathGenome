import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedTheoryDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.AbsoluteWeightedArityPresentations
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-! The product and power criterion for models of a weighted Lawvere theory (CA10). -/

noncomputable section

namespace TopicsUA.TheoryProductPowerModelTestSpec

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open EnrichedTheorySpec WeightClassSpec WeightedArityNerveSpec WeightedLimitsSpec
open AbsoluteWeightedArityPresentationsSpec

universe w v i u

section Discrete

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]

local instance : HasInitial V := by
  let : HasColimitsOfSize.{0,0} V := hasColimitsOfSizeShrink V
  infer_instance

private def initialTensor (X : V) : IsInitial ((⊥_ V) ⊗ X) :=
  (initialIsInitial.isInitialObj (tensorLeft X)).ofIso (β_ X (⊥_ V))

private def tensorInitial (X : V) : IsInitial (X ⊗ (⊥_ V)) :=
  initialIsInitial.isInitialObj (tensorLeft X)

open Classical in
/-- The hom-objects of a free discrete enriched category. -/
def discreteHom {D : Type i} (a b : D) : V :=
  if a = b then 𝟙_ V else ⊥_ V

@[simp]
theorem discreteHom_self {D : Type i} (a : D) : discreteHom (V := V) a a = 𝟙_ V := by
  simp [discreteHom]

theorem discreteHom_ne {D : Type i} {a b : D} (h : a ≠ b) :
    discreteHom (V := V) a b = ⊥_ V := by
  simp [discreteHom, h]

def discreteOffDiagonal {D : Type i} {a b : D} (h : a ≠ b) :
    IsInitial (discreteHom (V := V) a b) :=
  initialIsInitial.ofIso (eqToIso (discreteHom_ne h).symm)

private def initialTensorLeft {X : V} (h : IsInitial X) (Y : V) : IsInitial (X ⊗ Y) :=
  (initialTensor Y).ofIso (tensorIso (initialIsInitial.uniqueUpToIso h) (Iso.refl Y))

def initialTensorRight (X : V) {Y : V} (h : IsInitial Y) : IsInitial (X ⊗ Y) :=
  (tensorInitial X).ofIso (tensorIso (Iso.refl X) (initialIsInitial.uniqueUpToIso h))

private def unitComp {X : V} (h : X = 𝟙_ V) : X ⊗ X ⟶ X :=
  (eqToHom h ⊗ₘ eqToHom h) ≫ (λ_ (𝟙_ V)).hom ≫ eqToHom h.symm

omit [EnrichedBase V] in
private theorem unitComp_id_left {X : V} (h : X = 𝟙_ V) :
    (λ_ X).inv ≫ eqToHom h.symm ▷ X ≫ unitComp h = 𝟙 X := by
  subst X
  simp [unitComp]

omit [EnrichedBase V] in
private theorem unitComp_id_right {X : V} (h : X = 𝟙_ V) :
    (ρ_ X).inv ≫ X ◁ eqToHom h.symm ≫ unitComp h = 𝟙 X := by
  subst X
  simp [unitComp, unitors_equal]

omit [EnrichedBase V] in
private theorem unitComp_assoc {X : V} (h : X = 𝟙_ V) :
    (α_ X X X).inv ≫ unitComp h ▷ X ≫ unitComp h = X ◁ unitComp h ≫ unitComp h := by
  subst X
  simp only [unitComp, eqToHom_refl, id_tensorHom_id, Category.id_comp, Category.comp_id]
  monoidal

open Classical in
private def discreteComp {D : Type i} (a b c : D) :
    (discreteHom (V := V) a b ⊗ discreteHom b c) ⟶ discreteHom a c := by
  by_cases h₁ : a = b
  · subst b
    by_cases h₂ : a = c
    · subst c
      exact unitComp (discreteHom_self a)
    · exact (initialTensorRight _ (discreteOffDiagonal h₂)).to _
  · exact (initialTensorLeft (discreteOffDiagonal h₁) _).to _

private theorem discreteComp_self {D : Type i} (a : D) :
    discreteComp (V := V) a a a = unitComp (discreteHom_self a) := by
  simp [discreteComp]

/-- The free enriched category on a set of labels, using the initial object off the diagonal. -/
@[instance_reducible]
def discreteEnrichment (D : Type i) : EnrichedCategory V D where
  Hom := discreteHom
  id a := eqToHom (discreteHom_self a).symm
  comp := discreteComp
  id_comp a b := by
    by_cases h : a = b
    · subst b
      rw [discreteComp_self]
      exact unitComp_id_left _
    · exact (discreteOffDiagonal h).hom_ext _ _
  comp_id a b := by
    by_cases h : a = b
    · subst b
      rw [discreteComp_self]
      exact unitComp_id_right _
    · exact (discreteOffDiagonal h).hom_ext _ _
  assoc a b c d := by
    by_cases h₁ : a = b
    · subst b
      by_cases h₂ : a = c
      · subst c
        by_cases h₃ : a = d
        · subst d
          simp only [discreteComp_self]
          exact unitComp_assoc _
        · exact (initialTensorRight _ (initialTensorRight _ (discreteOffDiagonal h₃))).hom_ext _ _
      · exact (initialTensorRight _ (initialTensorLeft (discreteOffDiagonal h₂) _)).hom_ext _ _
    · exact (initialTensorLeft (discreteOffDiagonal h₁) _).hom_ext _ _

local instance (D : Type i) : EnrichedCategory V D := discreteEnrichment D

theorem discreteId {D : Type i} (a : D) :
    eId V a = eqToHom (discreteHom_self a).symm := rfl

omit [EnrichedBase V] in
private theorem unitComp_map {X : V} (h : X = 𝟙_ V)
    {K : Type*} [EnrichedCategory V K] (x : K) :
    unitComp h ≫ eqToHom h ≫ eId V x =
      ((eqToHom h ≫ eId V x) ⊗ₘ (eqToHom h ≫ eId V x)) ≫ eComp V x x x := by
  have he : (eId V x ⊗ₘ eId V x) ≫ eComp V x x x = (λ_ (𝟙_ V)).hom ≫ eId V x := by
    rw [tensorHom_def'_assoc, ← cancel_epi (λ_ (𝟙_ V)).inv,
      ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [unitComp, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← tensorHom_comp_tensorHom_assoc, he]

open Classical in
private def discreteMap {D : Type i} {K : Type*} [EnrichedCategory V K] (f : D → K) (a b : D) :
    discreteHom a b ⟶ f a ⟶[V] f b := by
  by_cases h : a = b
  · subst b
    exact eqToHom (discreteHom_self a) ≫ eId V (f a)
  · exact (discreteOffDiagonal h).to _

private theorem discreteMap_self {D : Type i} {K : Type*} [EnrichedCategory V K]
    (f : D → K) (a : D) :
    discreteMap f a a = eqToHom (discreteHom_self a) ≫ eId V (f a) := by simp [discreteMap]

/-- An enriched diagram on the free discrete category with the selected objects. -/
abbrev discreteDiagram {D : Type i} {K : Type*} [EnrichedCategory V K] (f : D → K) :
    EnrichedFunctor V D K where
  obj := f
  map := discreteMap f
  map_id a := by
    rw [discreteId, discreteMap_self, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  map_comp a b c := by
    by_cases h₁ : a = b
    · subst b
      by_cases h₂ : a = c
      · subst c
        change discreteComp a a a ≫ _ = _
        rw [discreteComp_self, discreteMap_self]
        exact unitComp_map _ _
      · exact (initialTensorRight _ (discreteOffDiagonal h₂)).hom_ext _ _
    · exact (initialTensorLeft (discreteOffDiagonal h₁) _).hom_ext _ _

/-- The constant-unit weight on a discrete finite family, including the empty family. -/
abbrev finiteProductWeight (n : ℕ) : EnrichedFunctor V (ULift.{i} (Fin n)) V :=
  discreteDiagram fun _ ↦ 𝟙_ V

/-- The weight with value C on the one-object free enriched category. -/
abbrev powerWeight (C : V) : EnrichedFunctor V PUnit.{i+1} V :=
  discreteDiagram fun _ ↦ C

/-- The chosen generators. Products may be enabled independently of the family of powers. -/
inductive Generator (products : Prop) (powers : V → Prop) :
    ∀ (D : Type i) [EnrichedCategory V D], EnrichedFunctor V D V → Prop
  | product (h : products) (n : ℕ) : Generator products powers _ (finiteProductWeight n)
  | power (C : V) (h : powers C) : Generator products powers _ (powerWeight C)

end Discrete

section Criterion

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type*} [EnrichedCategory V A]

/-- A functor arises as the underlying functor of a model. -/
def IsModel {Φ : Class.{w,v,i} V} (E : Lawvere (A := A) Φ)
    (M : EnrichedFunctor V E.L V) : Prop :=
  ∃ N : Model E, modelFunctor N = M

/-- The restriction test for an arbitrary class of weights. -/
def RestrictionCriterion (Φ : Class.{w,v,i} V) : Prop :=
  ∀ (E : Lawvere (A := A) Φ) (M : EnrichedFunctor V E.L V),
    IsModel E M ↔ Continuous Φ (E.lawvereArity.comp V M)

/-- The criterion stated on the given category of theory labels. -/
def GeneratorCriterion (Φ Ψ : Class.{w,v,i} V) : Prop :=
  ∀ (E : Lawvere (A := A) Φ) (M : EnrichedFunctor V E.L V),
    IsModel E M ↔ Continuous Ψ M

/-- The general model test and the product and power criterion for both arity choices. -/
def ProductPowerModelTest : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {K : Type u} [EnrichedCategory V K] (Φ : Class.{w,v,i} V),
    LocallySmall Φ → Saturated Φ → AxiomA Φ → B1 Φ K →
    (∀ {A : Type i} [EnrichedCategory V A] (I : EnrichedFunctor V A K),
      ArityHypotheses Φ I → RestrictionCriterion (A := A) Φ) ∧
    RestrictionCriterion (A := {x : K // Presentable Φ x}) Φ ∧
    (∀ (products : Prop) (powers : V → Prop), Φ = Saturation (Generator products powers) →
      (∀ {A : Type i} [EnrichedCategory V A] (I : EnrichedFunctor V A K),
        ArityHypotheses Φ I → GeneratorCriterion (A := A) Φ (Generator products powers)) ∧
      GeneratorCriterion (A := {x : K // Presentable Φ x}) Φ (Generator products powers))

end Criterion

end TopicsUA.TheoryProductPowerModelTestSpec
