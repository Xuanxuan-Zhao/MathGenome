import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelationsTransfer

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Relations

variable {C D E : SSet.{u}}

abbrev Arrow (C : SSet.{u}) := C _⦋1⦌

/-- Precomposition with a, witnessed by a coherent family of triangles. -/
def Restriction (a : Arrow C) (z : Vertex C)
    (p : mappingSpace (C.δ 0 a) z ⟶ mappingSpace (C.δ 1 a) z) : Prop :=
  ∃ h : mappingSpace (C.δ 0 a) z ⟶ Mapping Δ[2] C,
    h ≫ edgeRestriction C 2 = SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
    h ≫ edgeRestriction C 0 = forgetEndpoints _ _ ∧
    h ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _

abbrev Orthogonal (a : Arrow C) (z : Vertex C) : Prop :=
  CellTests.Orthogonal a z

def Local (S : Set (Arrow C)) (z : Vertex C) : Prop :=
  ∀ a ∈ S, Orthogonal a z

def Inverts (S : Set (Arrow C)) (F : C ⟶ D) : Prop :=
  ∀ a ∈ S, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (F.app _ a)))

def Preserves (F : C ⟶ D) : Prop :=
  ∀ (J : SSet.{u}), Small.{v} J.N → ∀ (f : J ⟶ C) c, IsColimit f c →
    ∃ d, Diagram.imageCocone F f c d ∧ IsColimit _ d

def PreservesFiltered (κ : Cardinal.{v}) (F : C ⟶ D) : Prop :=
  ∀ (J : SSet.{u}), Small.{v} J.N → FilteredAt κ J →
    ∀ (f : J ⟶ C) c, IsColimit f c →
      ∃ d, Diagram.imageCocone F f c d ∧ IsColimit _ d

/-- Identify D with the full simplicial subset on the local vertices. -/
def LocalImage (S : Set (Arrow C)) (i : D ⟶ C) : Prop :=
  (∀ x : Vertex D, Local S (i.app _ x)) ∧
  ∀ (T : SSet.{u}) (f : T ⟶ C), (∀ t : Vertex T, Local S (f.app _ t)) →
    ∃! g : T ⟶ D, g ≫ i = f

def component (H : C ⟶ Mapping Δ[1] D) (x : Vertex C) : Arrow D :=
  (uncurry (SSet.const (X := 𝟙_ SSet) (H.app _ x))).app _
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), PUnit.unit)

def UnitProperty (S : Set (Arrow C)) (L : C ⟶ D) (i : D ⟶ C) : Prop :=
  ∃ H : C ⟶ Mapping Δ[1] C, H ≫ evalAt _ 1 0 = 𝟙 _ ∧ H ≫ evalAt _ 1 1 = L ≫ i ∧
    ∀ x z, Local S z → Orthogonal (component H x) z

/-- All coherent transformations, with the actual restriction map. -/
def FullyFaithfulOn (L : C ⟶ D) (F G : D ⟶ E) : Prop :=
  ∃ p : mappingSpace (Named F) (Named G) ⟶ mappingSpace (Named (L ≫ F)) (Named (L ≫ G)),
    p ≫ forgetEndpoints _ _ =
      forgetEndpoints _ _ ≫ (ihom Δ[1]).map ((pre L).app E) ∧ WeakEquivalence p

def Universal (S : Set (Arrow C)) (L : C ⟶ D) : Prop :=
  ∀ (Y : SSet.{u}) [Y.Quasicategory],
    (∀ F : D ⟶ Y, Preserves.{u,v} F →
      Preserves.{u,v} (L ≫ F) ∧ Inverts S (L ≫ F)) ∧
    (∀ F : C ⟶ Y, Preserves.{u,v} F → Inverts S F →
      ∃ G : D ⟶ Y, Preserves.{u,v} G ∧ NaturallyEquivalent (L ≫ G) F) ∧
    ∀ F G : D ⟶ Y, Preserves.{u,v} F → Preserves.{u,v} G → FullyFaithfulOn L F G

namespace Expected

def commonRank : Prop :=
  ∀ (C : SSet.{u}), Presentable.{u,v} C → ∀ S : Set (Arrow C), Small.{v} S →
    ∃ κ : Cardinal.{v}, κ.IsRegular ∧ Cardinal.aleph0 < κ ∧
      (∃ G : Set (Vertex C), Small.{v} G ∧ (∀ x ∈ G, CompactAt κ x) ∧
        ∀ y : Vertex C, ∃ J : SSet.{u}, Small.{v} J.N ∧
          ∃ f : J ⟶ C, (∀ j : Vertex J, f.app _ j ∈ G) ∧
            ∃ c, IsColimit f c ∧ apex f c = y) ∧
      ∀ a ∈ S, CompactAt κ (C.δ 1 a) ∧ CompactAt κ (C.δ 0 a)

def reflection : Prop :=
  ∀ (C : SSet.{u}), Presentable.{u,v} C → ∀ S : Set (Arrow C), Small.{v} S →
    ∃ (D : SSet.{u}) (L : C ⟶ D) (i : D ⟶ C),
      Presentable.{u,v} D ∧ LocalImage S i ∧ UnitProperty S L i ∧
      Preserves.{u,v} L ∧ Inverts S L ∧
      (∃ κ : Cardinal.{v}, κ.IsRegular ∧ AccessibleAt κ C ∧ AccessibleAt κ D ∧
        PreservesFiltered κ i ∧ PreservesFiltered κ (L ≫ i) ∧
        ∀ a ∈ S, CompactAt κ (C.δ 1 a) ∧ CompactAt κ (C.δ 0 a)) ∧
      Universal.{u,v} S L

end Expected
end GeoVolumeTwo.Mot.Relations
