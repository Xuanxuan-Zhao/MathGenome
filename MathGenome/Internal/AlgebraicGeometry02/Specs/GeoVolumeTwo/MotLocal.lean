import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompact
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelations
import Mathlib.AlgebraicGeometry.AffineSpace

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped Simplicial AlgebraicGeometry
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Motivic
open MotSite Yoneda Relations
variable (k : Type u) [Field k]
abbrev B := nerve (Site k)
abbrev P := presheaves (B k)
abbrev Span : SSet.{u+1} := Λ[2,0]
abbrev Void : SSet.{u+1} := ∂Δ[0]

variable {k}
def branch (i : Fin 3) (h : i ≠ 0) : Δ[1] ⟶ Span.{u} :=
  SSet.horn.ι 0 i h

/-- Index by all elementary squares written as a span and a coherent cocone
in the nerve. Face 2 is W → U, face 1 is W → V. -/
def Square {f : Span ⟶ B k} (d : Vertex (cocones f)) : Prop :=
  ∃ (W U V X : Site k) (a : W ⟶ U) (b : W ⟶ V) (j : U ⟶ X) (p : V ⟶ X),
    Elementary (MotSite.arrow j) (MotSite.arrow p) ∧ IsPullback (MotSite.arrow a) (MotSite.arrow b) (MotSite.arrow j) (MotSite.arrow p) ∧
    apex f d = nerveEquiv.symm X ∧
    SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = (nerve.edgeMk a).edge ∧
    SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = (nerve.edgeMk b).edge ∧
    component (legs f d) ((branch 2 (by decide)).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) =
      (nerve.edgeMk j).edge ∧
    component (legs f d) ((branch 1 (by decide)).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) =
      (nerve.edgeMk p).edge

def EmptyValue {f : Void ⟶ B k} (d : Vertex (cocones f)) : Prop :=
  IsEmpty (obj (nerveEquiv (apex f d))).left

def Line (e : Arrow (B k)) : Prop :=
  ∃ (Y X : Site k) (p : Y ⟶ X), e = (nerve.edgeMk p).edge ∧
    ∃ i : (obj Y).left ≅ 𝔸(PUnit.{u+1}; (obj X).left),
      i.hom ≫ (𝔸(PUnit.{u+1}; (obj X).left) ↘ (obj X).left) = MotSite.arrow p

variable {J C : SSet.{u+1}}
/-- A chosen comparison from the homotopy colimit, including the
factorization of the given cocone through it. -/
structure Comparison (j : B k ⟶ P k) (f : J ⟶ B k) (d : Vertex (cocones f)) where
  target : Vertex (cocones (f ≫ j))
  image : Diagram.imageCocone j f d target
  source : Vertex (cocones (f ≫ j))
  colimit : IsColimit _ source
  factor : SSet.Edge source target

def Comparison.map {j : B k ⟶ P k} {f : J ⟶ B k} {d : Vertex (cocones f)}
    (c : Comparison j f d) : Arrow (P k) :=
  (c.factor.map (first _ _)).edge

/-- The space of coherent cocones to Z is the homotopy pullback of
the three represented values for the span, and the point for the empty
diagram. Test the composite into this space using the colimit comparison. -/
def Descent {j : B k ⟶ P k} {f : J ⟶ B k} {d : Vertex (cocones f)}
    (c : Comparison j f d) (Z : Vertex (P k)) : Prop :=
  ∃ (p : mappingSpace ((P k).δ 0 c.map) Z ⟶ mappingSpace ((P k).δ 1 c.map) Z)
    (q : mappingSpace ((P k).δ 1 c.map) Z ⟶
      mappingSpace (Named (f ≫ j)) ((diagonal J (P k)).app _ Z))
    (h : mappingSpace ((P k).δ 1 c.map) Z ⟶ Mapping Δ[2] (Mapping J (P k))),
    Restriction c.map Z p ∧ WeakEquivalence q ∧ WeakEquivalence (p ≫ q) ∧
    h ≫ edgeRestriction _ 2 = SSet.const c.source.val.2 ∧
    h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map (diagonal J (P k)) ∧
    h ≫ edgeRestriction _ 1 = q ≫ forgetEndpoints _ _

abbrev Tests (j : B k ⟶ P k) (J : SSet.{u+1})
    (T : ∀ {f : J ⟶ B k}, Vertex (cocones f) → Prop) :=
  ∀ (f : J ⟶ B k) (d : Vertex (cocones f)), T d → Comparison j f d

def maps {j : B k ⟶ P k} {T : ∀ {f : J ⟶ B k}, Vertex (cocones f) → Prop}
    (t : Tests j J T) : Set (Arrow (P k)) :=
  {a | ∃ f d h, (t f d h).map = a}

def projections (j : B k ⟶ C) : Set (Arrow C) :=
  j.app _ '' {e | Line e}

/-- Values on the second site are represented by the reflected
representables. Test restriction along every represented projection. -/
def Invariant (j : B k ⟶ C) (Z : Vertex C) : Prop :=
  ∀ e, Line e → ∃ p, Restriction (j.app _ e) Z p ∧ WeakEquivalence p

structure Stage (C : SSet.{u+1}) (S : Set (Arrow C)) (G : Vertex C → Prop) where
  D : SSet.{u+1}
  L : C ⟶ D
  R : D ⟶ C
  full : LocalImage S R
  unit : UnitProperty S L R
  preserves : Preserves.{u+1,u} L
  inverts : Inverts S L
  universal : Universal.{u+1,u} S L
  filtered : CompactGeneration.PreservesFiltered R
  generated : CompactGeneration.Conclusion D (CompactGeneration.Image G L)
  compact : ∀ x, Compact.{u+1,u} x → Compact.{u+1,u} (L.app _ x)

structure Model (k : Type u) [Field k] where
  j : B k ⟶ P k
  yoneda : represents j
  faithful : fullyFaithful j
  ambient : CompactGeneration.Conclusion (P k) (CompactGeneration.FiniteColimitOf j)
  empty : Tests j Void EmptyValue
  squares : Tests j Span Square
  nis : Stage (P k) (maps empty ∪ maps squares) (CompactGeneration.FiniteColimitOf j)
  descent : ∀ Z, Local (maps empty ∪ maps squares) Z ↔
    (∀ f d h, Descent (empty f d h) Z) ∧ (∀ f d h, Descent (squares f d h) Z)
  line : Stage nis.D (projections (j ≫ nis.L))
    (CompactGeneration.Image (CompactGeneration.FiniteColimitOf j) nis.L)
  invariant : ∀ Z, Local (projections (j ≫ nis.L)) Z ↔ Invariant (j ≫ nis.L) Z

abbrev H (M : Model k) := M.line.D
def localization (M : Model k) : P k ⟶ H M := M.nis.L ≫ M.line.L
def inclusion (M : Model k) : H M ⟶ P k := M.line.R ≫ M.nis.R

def Expected.construction : Prop := ∀ (k : Type u) [Field k], Nonempty (Model k)
end GeoVolumeTwo.Mot.Motivic
