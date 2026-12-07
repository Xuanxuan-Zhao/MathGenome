import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalSchemes
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.CategoryTheory.Opposites

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace SchemeFoundations.Specs.IntegralCurves

universe u

/-- An integral scheme of finite type and dimension one over the specified field. -/
def isCurve {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) : Prop :=
  IsIntegral X ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧ topologicalKrullDim X = 1

def isCurveType := ∀ {k : Type u} [Field k] {X : Scheme.{u}}, (X ⟶ Spec (.of k)) → Prop

/-- A morphism whose underlying point map takes at least two distinct values. -/
def nonconstant {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ x y : X, f x ≠ f y

def nonconstantType := ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Prop

/-- Normal proper curves with their specified structural morphisms. -/
structure NormalProperCurve (k : Type u) [Field k] where
  scheme : Scheme.{u}
  structureMap : scheme ⟶ Spec (.of k)
  isCurve : isCurve structureMap
  normal : Specs.SchemeFoundations.NormalSchemes.isNormal scheme
  [proper : IsProper structureMap]

attribute [instance] NormalProperCurve.proper

instance {k : Type u} [Field k] (X : NormalProperCurve k) : IsIntegral X.scheme :=
  X.isCurve.1

def normalProperCurveType := (k : Type u) → [Field k] → Type (u + 1)

abbrev normalProperCurve : normalProperCurveType.{u} := NormalProperCurve

/-- Dominant morphisms over the ground field. On proper curves these are
exactly the nonconstant morphisms over the ground field. -/
def curveHom {k : Type u} [Field k] (X Y : NormalProperCurve k) :=
  {f : X.scheme ⟶ Y.scheme // f ≫ Y.structureMap = X.structureMap ∧ IsDominant f}

def curveHomType :=
  ∀ {k : Type u} [Field k], NormalProperCurve k → NormalProperCurve k → Type u

instance {k : Type u} [Field k] : Category (NormalProperCurve k) where
  Hom := curveHom
  id X := ⟨𝟙 X.scheme, Category.id_comp _, inferInstance⟩
  comp f g := ⟨f.val ≫ g.val, by rw [Category.assoc, g.property.1, f.property.1], by
    let := f.property.2
    let := g.property.2
    infer_instance⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- A finitely generated field extension of transcendence degree one. -/
structure FieldExtension (k : Type u) [Field k] where
  carrier : Type u
  [field : Field carrier]
  [algebra : Algebra k carrier]
  fg : (⊤ : IntermediateField k carrier).FG
  trdeg : Algebra.trdeg k carrier = 1

attribute [instance] FieldExtension.field FieldExtension.algebra

def fieldExtensionType := (k : Type u) → [Field k] → Type (u + 1)

abbrev fieldExtension : fieldExtensionType.{u} := FieldExtension

def fieldHom {k : Type u} [Field k] (K L : FieldExtension k) :=
  K.carrier →ₐ[k] L.carrier

def fieldHomType :=
  ∀ {k : Type u} [Field k], FieldExtension k → FieldExtension k → Type u

instance {k : Type u} [Field k] : Category (FieldExtension k) where
  Hom := fieldHom
  id K := AlgHom.id k K.carrier
  comp f g := AlgHom.comp g f
  id_comp _ := AlgHom.ext fun _ ↦ rfl
  comp_id _ := AlgHom.ext fun _ ↦ rfl
  assoc _ _ _ := AlgHom.ext fun _ ↦ rfl

def nonconstantDominantType : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y),
    topologicalKrullDim Y = 1 → nonconstant f → IsDominant f

def dominantIffNonconstantType : Prop :=
  ∀ {k : Type u} [Field k] (X Y : NormalProperCurve k) (f : X.scheme ⟶ Y.scheme),
    f ≫ Y.structureMap = X.structureMap → (IsDominant f ↔ nonconstant f)

open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)

def functionFieldTrdegType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType p] [QuasiCompact p],
    letI := functionFieldAlgebra p
    topologicalKrullDim X = 1 ↔ Algebra.trdeg k X.functionField = 1

def functionFieldFGType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType p],
    letI := functionFieldAlgebra p
    (⊤ : IntermediateField k X.functionField).FG

/-- A dominant map sends the generic point of an integral scheme to the
generic point of its integral target. -/
theorem map_genericPoint {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  apply IsGenericPoint.eq _ (genericPoint_spec Y)
  simpa only [Set.image_univ, f.denseRange.closure_range] using
    (genericPoint_spec X).image f.continuous

/-- Pullback along the map on stalks at the generic points. -/
noncomputable def genericStalkMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : Y.functionField ⟶ X.functionField :=
  (Y.presheaf.stalkCongr (Inseparable.of_eq (map_genericPoint f).symm)).hom ≫
    f.stalkMap (genericPoint X)

def genericStalkMapType :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f],
    Y.functionField ⟶ X.functionField

/-- The generic stalk with the structural algebra induced by the curve. -/
noncomputable def genericExtension {k : Type u} [Field k] (X : NormalProperCurve k)
    (hfg : letI := functionFieldAlgebra X.structureMap
           (⊤ : IntermediateField k X.scheme.functionField).FG)
    (ht : letI := functionFieldAlgebra X.structureMap
          Algebra.trdeg k X.scheme.functionField = 1) : FieldExtension k where
  carrier := X.scheme.functionField
  field := inferInstance
  algebra := functionFieldAlgebra X.structureMap
  fg := hfg
  trdeg := ht

/-- The object and morphism formulas for the canonical contravariant functor. -/
def IsFunctionFieldFunctor {k : Type u} [Field k]
    (F : (NormalProperCurve k)ᵒᵖ ⥤ FieldExtension k) : Prop :=
  (∀ X, ∃ hfg ht, F.obj (op X) = genericExtension X hfg ht) ∧
  (∀ {X Y : NormalProperCurve k} (f : X ⟶ Y),
    letI := f.property.2
    HEq (show _ →ₐ[k] _ from F.map f.op).toRingHom (genericStalkMap f.val).hom)

def functionFieldFunctorExistsType : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ F : (NormalProperCurve k)ᵒᵖ ⥤ FieldExtension k, IsFunctionFieldFunctor F

end SchemeFoundations.Specs.IntegralCurves
