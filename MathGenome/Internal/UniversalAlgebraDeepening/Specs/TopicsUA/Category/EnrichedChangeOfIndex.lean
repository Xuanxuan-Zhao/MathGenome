import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedAdjunction
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedYoneda

/-! Pointwise enriched change of index and its enriched adjunction. -/

noncomputable section

namespace TopicsUA.EnrichedChangeOfIndexSpec

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open MonoidalClosed (uncurry)
open EnrichedNaturalHomSpec WeightedLimitsSpec EnrichedTensorCoendSpec

universe w v i u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A : Type i} [EnrichedCategory V A] {B : Type u} [EnrichedCategory V B]

/-- The covariant diagram in the coend for a fixed target object. -/
abbrev kernel (j : EnrichedFunctor V A B) (b : B) : EnrichedFunctor V A V :=
  j.comp V (homFrom b)

/-- Presheaf restriction along the enriched opposite. -/
abbrev restrict (j : EnrichedFunctor V A B) (M : EnrichedFunctor V Bᵒᵖ V) :
    EnrichedFunctor V Aᵒᵖ V :=
  (opposite j).comp V M

/-- The objectwise coends and the extended presheaf action on their summands. -/
structure PointwiseFormula (j : EnrichedFunctor V A B) (W : EnrichedFunctor V Aᵒᵖ V)
    (F : EnrichedFunctor V Bᵒᵖ V) where
  obj_eq (b : B) : F.obj (Opposite.op b) = coend W (kernel j b)
  action (b c : B) (a : A) :
    (ι W (kernel j b) a ≫ eqToHom (obj_eq b).symm) ▷ (c ⟶[V] b) ≫
        uncurry (F.map (Opposite.op b) (Opposite.op c)) =
      (α_ _ _ _).hom ≫ W.obj (Opposite.op a) ◁
        uncurry ((homTo (j.obj a)).map (Opposite.op b) (Opposite.op c)) ≫
        ι W (kernel j c) a ≫ eqToHom (obj_eq c).symm

variable {j : EnrichedFunctor V A B} {W : EnrichedFunctor V Aᵒᵖ V}
  {F : EnrichedFunctor V Bᵒᵖ V}

def PointwiseFormula.inclusion (p : PointwiseFormula j W F) (b : B) (a : A) :
    W.obj (Opposite.op a) ⊗ (b ⟶[V] j.obj a) ⟶ F.obj (Opposite.op b) :=
  ι W (kernel j b) a ≫ eqToHom (p.obj_eq b).symm

/-- The canonical unit at an index object inserts the identity of its image. -/
def insertUnit (p : PointwiseFormula j W F) (a : A) :
    W.obj (Opposite.op a) ⟶ F.obj (Opposite.op (j.obj a)) :=
  (ρ_ _).inv ≫ W.obj (Opposite.op a) ◁ eId V (j.obj a) ≫ p.inclusion (j.obj a) a

/-- The extension of a parametrized component on a summand, by the target action. -/
def extendSummand (M : EnrichedFunctor V Bᵒᵖ V) {Z : V} (b : B) (a : A)
    (s : Z ⟶ (ihom (W.obj (Opposite.op a))).obj (M.obj (Opposite.op (j.obj a)))) :
    (W.obj (Opposite.op a) ⊗ (b ⟶[V] j.obj a)) ⊗ Z ⟶ M.obj (Opposite.op b) :=
  (α_ _ _ _).hom ≫ W.obj (Opposite.op a) ◁ (β_ (b ⟶[V] j.obj a) Z).hom ≫
    (α_ _ _ _).inv ≫ uncurry s ▷ (b ⟶[V] j.obj a) ≫
      uncurry (M.map (Opposite.op (j.obj a)) (Opposite.op b))

/-- A family on the extended presheaf, with an arbitrary parameter in the base. -/
abbrev NaturalFamily {D : Type*} [EnrichedCategory V D] (F G : EnrichedFunctor V D V) (Z : V) :=
  {s : ∀ d, Z ⟶ (ihom (F.obj d)).obj (G.obj d) // IsNatural F G s}

/-- The universal property uses only the small domain coends and families on the
target. In particular, it is meaningful without the target functor-category end. -/
def PointwiseUniversal (p : PointwiseFormula j W F) : Prop :=
  ∀ (M : EnrichedFunctor V Bᵒᵖ V) (Z : V),
    ∃ e : NaturalFamily F M Z ≃ NaturalFamily W (restrict j M) Z,
      (∀ (s : NaturalFamily F M Z) (a : A),
        uncurry ((e s).val (Opposite.op a)) =
          insertUnit p a ▷ Z ≫ uncurry (s.val (Opposite.op (j.obj a)))) ∧
      (∀ (t : NaturalFamily W (restrict j M) Z) (b : B) (a : A),
        p.inclusion b a ▷ Z ≫ uncurry ((e.symm t).val (Opposite.op b)) =
          extendSummand (j := j) (W := W) M b a (t.val (Opposite.op a)))

/-- The presheaf extension works at an arbitrary object universe for the target. -/
def PresheafExtension : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A : Type i} [EnrichedCategory V A] {B : Type u} [EnrichedCategory V B]
    (j : EnrichedFunctor V A B) (W : EnrichedFunctor V Aᵒᵖ V),
    ∃ (F : EnrichedFunctor V Bᵒᵖ V) (p : PointwiseFormula j W F), PointwiseUniversal p

/-- A covariant diagram regarded as a presheaf on the enriched opposite.
Symmetry identifies its two successive opposite hom-object compositions. -/
def asOppositePresheaf {D : Type*} [EnrichedCategory V D] (H : EnrichedFunctor V D V) :
    EnrichedFunctor V Dᵒᵖᵒᵖ V where
  obj d := H.obj d.unop.unop
  map d e := H.map d.unop.unop e.unop.unop
  map_id d := H.map_id d.unop.unop
  map_comp d e f := by
    rw [← H.map_comp]
    congr 1
    simp only [eComp_op_eq]
    change (β_ (d.unop.unop ⟶[V] e.unop.unop) (e.unop.unop ⟶[V] f.unop.unop)).hom ≫
      (β_ (e.unop.unop ⟶[V] f.unop.unop) (d.unop.unop ⟶[V] e.unop.unop)).hom ≫
        eComp V d.unop.unop e.unop.unop f.unop.unop = _
    rw [SymmetricCategory.symmetry_assoc]

/-- Covariant left Kan extension along j. The formula is written using the
presheaf convention over the small category Aᵒᵖ, so its summands at b are
H(a) ⊗ B(ja,b). Its universal property transposes arbitrary base parameters. -/
def CovariantKanExtension : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A : Type i} [EnrichedCategory V A] {B : Type u} [EnrichedCategory V B]
    (j : EnrichedFunctor V A B) (H : EnrichedFunctor V A V),
    ∃ (L : EnrichedFunctor V B V)
      (p : PointwiseFormula (opposite j) (asOppositePresheaf H) (asOppositePresheaf L)),
      PointwiseUniversal p

/-- For small A and B the pointwise extension is an enriched functor, left
adjoint to restriction. The hom-object transposition has the unit and action
formulas on projections and coend summands. -/
def PresheafAdjunction : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
    (opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V))
    (opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V)),
    letI := EnrichedPointwiseSpec.enrichment opsA
    letI := EnrichedPointwiseSpec.enrichment opsB
    ∀ j : EnrichedFunctor V A B,
    ∃ (L : EnrichedFunctor V (Presheaf V A) (Presheaf V B))
      (R : EnrichedFunctor V (Presheaf V B) (Presheaf V A))
      (p : ∀ W, PointwiseFormula j W.toEnrichedFunctor (L.obj W).toEnrichedFunctor)
      (hR : ∀ M, (R.obj M).toEnrichedFunctor = restrict j M.toEnrichedFunctor)
      (adj : EnrichedAdjunctionSpec.HomIsoData L R),
      (∀ M N a, HEq (R.map M N ≫ proj (R.obj M).toEnrichedFunctor
        (R.obj N).toEnrichedFunctor (Opposite.op a))
        (proj M.toEnrichedFunctor N.toEnrichedFunctor (Opposite.op (j.obj a)))) ∧
      (∀ (W U : Presheaf V A) (b : B) (a : A),
        (p W).inclusion b a ▷ homObj W.toEnrichedFunctor U.toEnrichedFunctor ≫
          uncurry (L.map W U ≫ proj (L.obj W).toEnrichedFunctor (L.obj U).toEnrichedFunctor
            (Opposite.op b)) =
        (α_ _ _ _).hom ≫ W.toEnrichedFunctor.obj (Opposite.op a) ◁
            (β_ (b ⟶[V] j.obj a) (homObj W.toEnrichedFunctor U.toEnrichedFunctor)).hom ≫
          (α_ _ _ _).inv ≫ uncurry (proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op a)) ▷
            (b ⟶[V] j.obj a) ≫ (p U).inclusion b a) ∧
      (∀ (W : Presheaf V A) (M : Presheaf V B) (a : A),
        uncurry ((adj.homIso W M).hom ≫
          eqToHom (congrArg (homObj W.toEnrichedFunctor) (hR M)) ≫
          proj W.toEnrichedFunctor (restrict j M.toEnrichedFunctor) (Opposite.op a)) =
        insertUnit (p W) a ▷ homObj (L.obj W).toEnrichedFunctor M.toEnrichedFunctor ≫
          uncurry (proj (L.obj W).toEnrichedFunctor M.toEnrichedFunctor
            (Opposite.op (j.obj a)))) ∧
      (∀ (W : Presheaf V A) (M : Presheaf V B) (b : B) (a : A),
        (p W).inclusion b a ▷ homObj W.toEnrichedFunctor (restrict j M.toEnrichedFunctor) ≫
          uncurry (eqToHom (congrArg (homObj W.toEnrichedFunctor) (hR M)).symm ≫
            (adj.homIso W M).inv ≫ proj (L.obj W).toEnrichedFunctor M.toEnrichedFunctor
              (Opposite.op b)) =
        extendSummand (j := j) (W := W.toEnrichedFunctor) M.toEnrichedFunctor b a
          (proj W.toEnrichedFunctor (restrict j M.toEnrichedFunctor) (Opposite.op a)))

/-- The canonical enriched Yoneda isomorphisms, their naturality, and weighted density. -/
def WeightedYoneda : Prop :=
  EnrichedYonedaSpec.CoendEvaluation.{w, v, i} ∧
  EnrichedYonedaSpec.CoendNaturality.{w, v, i} ∧
  EnrichedYonedaSpec.EmbeddingAndDensity.{w, v, i} ∧
  EnrichedYonedaSpec.EvaluationIso.{w, v, i} ∧
  EnrichedYonedaSpec.EvaluationNaturality.{w, v, i}

end TopicsUA.EnrichedChangeOfIndexSpec
