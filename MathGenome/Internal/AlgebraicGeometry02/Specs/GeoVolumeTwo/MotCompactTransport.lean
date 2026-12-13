import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactTests

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotCompactTransport
open Mot SSet MotCompactTests.Expected
variable {J C K U W : SSet.{u}} (f : J ⟶ C) (c : Vertex (cocones f))
abbrev E (C : SSet.{u}) := Mapping Δ[1] C
abbrev post {A B : SSet.{u}} (g : A ⟶ B) := (ihom Δ[1]).map g
abbrev startD (D : K ⟶ C) := Named (D ≫ diagonal Δ[1] C)
abbrev finishD (K : SSet.{u}) := legs f c ≫ diagonal K (E C)
abbrev X (D : K ⟶ C) := paths (SSet.const (startD D)) (finishD f c K)
abbrev π (D : K ⟶ C) : X f c D ⟶ J := first _ _
abbrev edge (D : K ⟶ C) : X f c D ⟶ E (Mapping K (E C)) := second _ _
abbrev V (D : K ⟶ C) (j : Vertex J) := mappingSpace (startD D) ((finishD f c K).app _ j)
abbrev Y (D : K ⟶ C) := mappingSpace (Named D) ((diagonal K C).app _ (apex f c))
abbrev forgetV (D : K ⟶ C) (j : Vertex J) : V f c D j ⟶ E (Mapping K (E C)) := forgetEndpoints _ _
abbrev forgetY (D : K ⟶ C) : Y f c D ⟶ E (Mapping K C) := forgetEndpoints _ _
abbrev proj (K C : SSet.{u}) := (ihom K).map (evalAt C 1 1)

structure Data where
  q : ∀ {K : SSet.{u}} (D : K ⟶ C), X f c D ⟶ Y f c D
  inc : ∀ {K : SSet.{u}} (D : K ⟶ C) (j : Vertex J), V f c D j ⟶ X f c D
  rx : ∀ {K U : SSet.{u}} (D : K ⟶ C) (i : U ⟶ K), X f c D ⟶ X f c (i ≫ D)
  rv : ∀ {K U : SSet.{u}} (D : K ⟶ C) (i : U ⟶ K) (j : Vertex J), V f c D j ⟶ V f c (i ≫ D) j
  ry : ∀ {K U : SSet.{u}} (D : K ⟶ C) (i : U ⟶ K), Y f c D ⟶ Y f c (i ≫ D)

variable {f c} (s : Data f c)
abbrev Data.stage (D : K ⟶ C) (j : Vertex J) := s.inc D j ≫ s.q D

def Bridge (D : K ⟶ C) : Prop :=
  ∃ d : Vertex (cocones (f ≫ diagonal K C)), MappingPointwise.imageCocone (diagonal K C) f c d ∧
    ∃ e : paths (SSet.const ((diagonal Δ[1] (Mapping K C)).app _ (Named D)))
        (legs (f ≫ diagonal K C) d) ≅ X f c D,
      e.hom ≫ π f c D = first _ _ ∧
      e.hom ≫ s.q D ≫ forgetY f c D = second _ _ ≫ post (evalAt (Mapping K C) 1 1)

def Natural : Prop :=
  (∀ {K : SSet.{u}} (D : K ⟶ C),
    s.q D ≫ forgetY f c D = edge f c D ≫ post (proj K C) ∧
    s.rx D (𝟙 K) = 𝟙 _ ∧ s.ry D (𝟙 K) = 𝟙 _ ∧
    ∀ j, s.inc D j ≫ π f c D = SSet.const j ∧ s.inc D j ≫ edge f c D = forgetV f c D j ∧
      s.rv D (𝟙 K) j = 𝟙 _ ∧
      ∀ {T : SSet.{u}} (a : T ⟶ X f c D), a ≫ π f c D = SSet.const j →
        ∃! b : T ⟶ V f c D j, b ≫ s.inc D j = a) ∧
  ∀ {K U : SSet.{u}} (D : K ⟶ C) (i : U ⟶ K),
    s.rx D i ≫ π f c _ = π f c D ∧
    s.rx D i ≫ edge f c _ = edge f c D ≫ post ((pre i).app (E C)) ∧
    s.ry D i ≫ forgetY f c _ = forgetY f c D ≫ post ((pre i).app C) ∧
    s.rx D i ≫ s.q _ = s.q D ≫ s.ry D i ∧
    (∀ j, s.rv D i j ≫ s.inc _ j = s.inc D j ≫ s.rx D i) ∧
    ∀ {W : SSet.{u}} (h : W ⟶ U),
      s.rx D i ≫ s.rx (i ≫ D) h = s.rx D (h ≫ i) ∧
      s.ry D i ≫ s.ry (i ≫ D) h = s.ry D (h ≫ i) ∧
      ∀ j, s.rv D i j ≫ s.rv (i ≫ D) h j = s.rv D (h ≫ i) j

def Geometry : Prop :=
  ∀ {K : SSet.{u}} (D : K ⟶ C), Bridge s D ∧ (Y f c D).KanComplex ∧
    ∀ j, (V f c D j).KanComplex ∧ CanMove (s.stage D j) ∧
      ∀ {U : SSet.{u}} (i : U ⟶ K) [Mono i],
        ∃ r : V f c D j ⟶ fiberProduct (s.stage (i ≫ D) j) (s.ry D i),
          r ≫ first _ _ = s.rv D i j ∧ r ≫ second _ _ = s.stage D j ∧ CanMove r

abbrev Piece (R : J.Subcomplex) (D : K ⟶ C) := fiberProduct R.ι (π f c D)
def Transport : Prop :=
  ∀ (R : J.Subcomplex) (a : Vertex (cocones R.ι)),
    ∃ t : ∀ {K : SSet.{u}} (D : K ⟶ C), Piece (f := f) (c := c) R D ⟶ V f c D (apex R.ι a),
      ∀ {K : SSet.{u}} (D : K ⟶ C),
        t D ≫ s.stage D (apex R.ι a) = second _ _ ≫ s.q D ∧
        Slide (s.q D) (second R.ι (π f c D)) (t D ≫ s.inc D (apex R.ι a)) ∧
        ∀ {U : SSet.{u}} (i : U ⟶ K) {T : SSet.{u}}
          (b : T ⟶ Piece (f := f) (c := c) R D) (d : T ⟶ Piece (f := f) (c := c) R (i ≫ D)),
          b ≫ first _ _ = d ≫ first _ _ → b ≫ second _ _ ≫ s.rx D i = d ≫ second _ _ →
          b ≫ t D ≫ s.rv D i (apex R.ι a) = d ≫ t (i ≫ D)

def expected : Prop :=
  ∀ {J C : SSet.{u}} [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cocones f)),
    ∃ s : Data f c, Natural s ∧ Geometry s ∧ Transport s
end GeoVolumeTwo.MotCompactTransport
