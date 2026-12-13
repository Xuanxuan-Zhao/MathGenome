import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory MonoidalCategory Opposite MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotYonedaFree
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion

open Transport SSet
namespace Interchange
variable {A B C J E : SSet.{u}}

abbrev TotalElements (i : A ⟶ C) (f : J ⟶ C) :=
  paths (fst A J ≫ i) (snd A J ≫ f)

variable (i : A ⟶ C) (f : J ⟶ C)
abbrev obj : TotalElements i f ⟶ A := first _ _ ≫ fst _ _
abbrev index : TotalElements i f ⟶ J := first _ _ ≫ snd _ _
abbrev arrow : TotalElements i f ⟶ Mapping Δ[1] C := second _ _

structure ComparisonData (c : Vertex (Mot.cocones f)) where
  restrict : TotalElements i f ⟶ elements i c.val.1
  over : restrict ≫ objects i _ = obj i f
  triangle : TotalElements i f ⟶ Mapping Δ[2] C
  left : triangle ≫ edgeRestriction C 2 = arrow i f
  right : triangle ≫ edgeRestriction C 0 = index i f ≫ Mot.legs _ c
  composite : triangle ≫ edgeRestriction C 1 = restrict ≫ arrows i _


namespace Expected

/-- The induced map takes a family of edges to its postcomposition by q. -/
def induced (q : A ⟶ B) (x y : Vertex A) :
    mappingSpace x y ⟶ mappingSpace (q.app _ x) (q.app _ y) where
  app n := ↾fun z => ⟨(PUnit.unit, ((ihom Δ[1]).map q).app n z.val.2), by
    have ev (k : Fin 2) : (ihom Δ[1]).map q ≫ evalAt B 1 k = evalAt A 1 k ≫ q := by
      have e {X : SSet.{u}} (p : Mapping Δ[1] A ⟶ Mapping Δ[1] X) :
          MappingCore.atEnd k _ ≫ uncurry p = p ≫ evalAt X 1 k := by
        have h := uncurry_natural_left p (𝟙 (Mapping Δ[1] X))
        rw [Category.comp_id] at h
        rw [h, ← Category.assoc]
        rfl
      rw [← e, ← Category.id_comp (evalAt A 1 k), ← e, Category.assoc,
        ← uncurry_natural_right, Category.id_comp]
    apply Prod.ext
    · have a := congrArg Prod.fst z.property
      have b := ConcreteCategory.congr_hom (NatTrans.congr_app (ev 0) n) z.val.2
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (const_comp (X := 𝟙_ SSet) x q) n) z.val.1).symm.trans
        ((congrArg (q.app n) a).trans b.symm)
    · have a := congrArg Prod.snd z.property
      have b := ConcreteCategory.congr_hom (NatTrans.congr_app (ev 1) n) z.val.2
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (const_comp (X := 𝟙_ SSet) y q) n) z.val.1).symm.trans
        ((congrArg (q.app n) a).trans b.symm)⟩
  naturality := by
    intro n m a
    ext z
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact NatTrans.naturality_apply ((ihom Δ[1]).map q) a z.val.2

/-- Restriction need only induce equivalences for transformations into constants. -/
def RestrictionTest (r : B ⟶ A) (f : A ⟶ E) : Prop :=
  ∀ y : Vertex E, WeakEquivalence
    (induced ((MonoidalClosed.pre r).app E) (Named f) ((diagonal A E).app _ y))

/-- Precompose a transformation into a constant by the structure arrow over r. -/
def AssemblyTest (r : A ⟶ J) (g : A ⟶ E) (h : J ⟶ E)
    (e : Vertex (Mapping Δ[1] (Mapping A E))) : Prop :=
  ∀ y : Vertex E,
    ∃ (b : mappingSpace (Named h) ((diagonal J E).app _ y) ⟶
        mappingSpace (Named g) ((diagonal A E).app _ y))
      (s : mappingSpace (Named h) ((diagonal J E).app _ y) ⟶ Mapping Δ[2] (Mapping A E)),
      WeakEquivalence b ∧ s ≫ edgeRestriction _ 2 = SSet.const e ∧
      s ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map ((MonoidalClosed.pre r).app E) ∧
      s ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _
abbrev diagram (p : C ⟶ E) := (obj i f ≫ i) ≫ p

abbrev structureEdge (p : C ⟶ E) :=
  Named (curry ((β_ _ _).hom ≫ uncurry (arrow i f ≫ (ihom Δ[1]).map p)))

def comparison : Prop :=
  ∀ {A C J : SSet.{u}} (i : A ⟶ C) (f : J ⟶ C) [C.Quasicategory]
    (c : Vertex (Mot.cocones f)), Nonempty (ComparisonData i f c)

def preservesOfTests : Prop :=
  ∀ {A C E : SSet.{u}} (i : A ⟶ C) [C.Quasicategory] [E.Quasicategory]
    (p : C ⟶ E) (hp : PointwiseExtension i p)
    (restriction : ∀ (J : SSet.{u}), Small.{v} J.N → ∀ (f : J ⟶ C)
      (c : Vertex (Mot.cocones f)), IsColimit _ c → ∀ D : ComparisonData i f c,
      RestrictionTest D.restrict ((objects i c.val.1 ≫ i) ≫ p))
    (assembly : ∀ (J : SSet.{u}), Small.{v} J.N → ∀ f : J ⟶ C,
      AssemblyTest (index i f) (diagram i f p) (f ≫ p) (structureEdge i f p)),
    preserves.{v,u} (Named p)

end Expected
end Interchange
end GeoVolumeTwo.MotYonedaFree
