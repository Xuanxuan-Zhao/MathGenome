import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Rotation

abbrev Arr (C : SSet.{u}) := Mapping Δ[1] C
abbrev src (C : SSet.{u}) := evalAt C 1 0
abbrev tgt (C : SSet.{u}) := evalAt C 1 1
variable {C : SSet.{u}}

def Zero (z : Vertex C) : Prop :=
  ∀ x, Contractible (mappingSpace z x) ∧ Contractible (mappingSpace x z)

def FiniteComplete (C : SSet.{u}) : Prop :=
  ∀ J : SSet.{u}, Finite J.N → ∀ f : J ⟶ C,
    (∃ c, IsLimit f c) ∧ (∃ c, IsColimit f c)

/-- A square is a path of horizontal arrows. Fix its incoming (or outgoing)
two edges, retaining the diagonal and both triangles as part of a completion. -/
def restriction (C : SSet.{u}) (i : Fin 2) : Arr (Arr C) ⟶ Arr C ⊗ Arr C :=
  ends (evalAt (Arr C) 1 i) ((ihom Δ[1]).map (evalAt C 1 i))

def completions (s : Vertex (Arr (Arr C))) (i : Fin 2) :=
  fiberProduct (restriction C i)
    (SSet.const (X := 𝟙_ SSet) ((restriction C i).app _ s))

def chosen (s : Vertex (Arr (Arr C))) (i : Fin 2) : Vertex (completions s i) :=
  ⟨(s, PUnit.unit), by
    change _ = (Arr C ⊗ Arr C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ((restriction C i).app _ s)
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext x; simp, op_id, CategoryTheory.Functor.map_id]; rfl⟩

def Pushout (s : Vertex (Arr (Arr C))) : Prop :=
  ∀ d, Contractible (mappingSpace (chosen s 0) d)

def Pullback (s : Vertex (Arr (Arr C))) : Prop :=
  ∀ d, Contractible (mappingSpace d (chosen s 1))

abbrev rightSide (C : SSet.{u}) := (ihom Δ[1]).map (tgt C)
abbrev leftSide (C : SSet.{u}) := (ihom Δ[1]).map (src C)

def Suspension (z : Vertex C) (S : C ⟶ C) : Prop :=
  ∃ H : C ⟶ Arr (Arr C),
    H ≫ src (Arr C) ≫ src C = 𝟙 C ∧ H ≫ src (Arr C) ≫ tgt C = SSet.const z ∧
    H ≫ tgt (Arr C) ≫ src C = SSet.const z ∧ H ≫ tgt (Arr C) ≫ tgt C = S ∧
    ∀ x, Pushout (H.app _ x)

def CofiberRotation (z : Vertex C) (R : Arr C ⟶ Arr C) : Prop :=
  ∃ H : Arr C ⟶ Arr (Arr C),
    H ≫ src (Arr C) = 𝟙 _ ∧ H ≫ tgt (Arr C) ≫ src C = SSet.const z ∧
    H ≫ rightSide C = R ∧ ∀ x, Pushout (H.app _ x)

def FiberRotation (z : Vertex C) (F : Arr C ⟶ Arr C) : Prop :=
  ∃ H : Arr C ⟶ Arr (Arr C),
    H ≫ rightSide C = 𝟙 _ ∧ H ≫ tgt (Arr C) ≫ src C = SSet.const z ∧
    H ≫ src (Arr C) = F ∧ ∀ x, Pullback (H.app _ x)

/-- An edge equivalent in the arrow category to an identity. -/
def Invertible (f : Δ[1] ⟶ C) : Prop :=
  ∃ x : Vertex C, NaturallyEquivalent f (SSet.const x)

def Stable (C : SSet.{u}) : Prop :=
  ∀ s : Vertex (Arr (Arr C)), Pushout s ↔ Pullback s

def Calculation (z : Vertex C) (S : C ⟶ C) : Prop :=
  ∃ R F : Arr C ⟶ Arr C, CofiberRotation z R ∧ FiberRotation z F ∧
    NaturallyEquivalent (R ≫ R ≫ R) ((ihom Δ[1]).map S) ∧
    NaturallyEquivalent (R ≫ F) (𝟙 _) ∧ NaturallyEquivalent (F ≫ R) (𝟙 _) ∧
    NaturallyEquivalent (F ≫ src C ≫ S) (R ≫ tgt C) ∧
    ∀ q : Δ[1] ⟶ Arr C,
      (Pushout (Named q) ↔ Invertible (q ≫ R ≫ tgt C)) ∧
      (Pullback (Named q) ↔ Invertible (q ≫ F ≫ src C))

def Expected.criterion : Prop :=
  ∀ {C : SSet.{u}} [C.Quasicategory], FiniteComplete C →
    ∀ (z : Vertex C), Zero z → ∀ S : C ⟶ C, Suspension z S →
      CategoricalEquivalence S → Calculation z S ∧ Stable C

end GeoVolumeTwo.Mot.Rotation
