import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.WideKan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_A02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cells

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.WideComposition
universe u
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : SSet.{u}} {a b c : X _⦋0⦌}

def side {T : SSet.{u}} (i : Fin 3) (d : T ⊗ Δ[2] ⟶ X) :=
  T ◁ stdSimplex.δ i ≫ d

def tests (a b c : X _⦋0⦌) : Tests X where
  shape := {
    obj i := Std i ⊗ Δ[2]
    map h := stdSimplex.map h ▷ Δ[2]
    map_id _ := by simp
    map_comp _ _ := by simp }
  holds i d := (wideTests a b).holds i (side 2 d) ∧
    (wideTests b c).holds i (side 0 d) ∧ (wideTests a c).holds i (side 1 d)
  stable := by
    intro i j h d e
    have eq (k : Fin 3) : side k (stdSimplex.map h ▷ Δ[2] ≫ d) =
        stdSimplex.map h ▷ Δ[1] ≫ side k d := by
      unfold side
      rw [whisker_exchange_assoc]
    change (wideTests a b).holds i (side 2 (stdSimplex.map h ▷ Δ[2] ≫ d)) ∧
      (wideTests b c).holds i (side 0 (stdSimplex.map h ▷ Δ[2] ≫ d)) ∧
      (wideTests a c).holds i (side 1 (stdSimplex.map h ▷ Δ[2] ≫ d))
    rw [eq,eq,eq]
    exact ⟨(wideTests a b).stable h _ e.1, (wideTests b c).stable h _ e.2.1,
      (wideTests a c).stable h _ e.2.2⟩

abbrev Tri (a b c : X _⦋0⦌) := (tests a b c).space
abbrev Pair (a b c : X _⦋0⦌) := WideMap a b ⊗ WideMap b c

def short (a b c : X _⦋0⦌) : Tri a b c ⟶ Pair a b c where
  app _ := TypeCat.ofHom fun d => (⟨_,d.property.1⟩,⟨_,d.property.2.1⟩)
  naturality i j h := by
    apply ConcreteCategory.hom_ext
    intro d
    apply Prod.ext <;> apply Subtype.ext <;> rfl

def long (a b c : X _⦋0⦌) : Tri a b c ⟶ WideMap a c where
  app _ := TypeCat.ofHom fun d => ⟨_,d.property.2.2⟩
  naturality i j h := by
    apply ConcreteCategory.hom_ext
    intro d
    apply Subtype.ext
    rfl

structure Theory where
  edges : EdgeTheory.{u}
  trivial {X : SSet.{u}} [Quasicategory X] (a b c : X _⦋0⦌) :
    IsTrivialKanFibration (short a b c)
  sectionMap {X : SSet.{u}} [Quasicategory X] (a b c : X _⦋0⦌) :
    Pair a b c ⟶ Tri a b c
  rightInv {X : SSet.{u}} [Quasicategory X] (a b c : X _⦋0⦌) :
    sectionMap a b c ≫ short a b c = 𝟙 _
  leftInv {X : SSet.{u}} [Quasicategory X] (a b c : X _⦋0⦌) :
    ∃ H : Tri a b c ⊗ Δ[1] ⟶ Tri a b c,
      ι₀ ≫ H = short a b c ≫ sectionMap a b c ∧ ι₁ ≫ H = 𝟙 _ ∧
      H ≫ short a b c = fst _ _ ≫ short a b c
  point {X : SSet.{u}} (a b : X _⦋0⦌) : Edge a b ≃ (WideMap a b) _⦋0⦌
  value {X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) :
    (point a b e).val = snd _ _ ≫ yonedaEquiv.symm e.edge
  classes {X : SSet.{u}} [Quasicategory X] (a b : X _⦋0⦌) :
    π₀ (WideMap a b) ≃ (vertex a ⟶ vertex b)
  represents {X : SSet.{u}} [Quasicategory X] {a b : X _⦋0⦌} (e : Edge a b) :
    classes a b (π₀.mk (point a b e)) = edgeClass e
  triangle {X : SSet.{u}} [Quasicategory X] {a b c : X _⦋0⦌} (d : (Tri a b c) _⦋0⦌) :
    classes a c (π₀.mk ((long a b c).app _ d)) =
      classes a b (π₀.mk ((short a b c).app _ d).1) ≫
      classes b c (π₀.mk ((short a b c).app _ d).2)

def Theory.compose (W : Theory.{u}) [Quasicategory X] (a b c : X _⦋0⦌) :=
  W.sectionMap a b c ≫ long a b c

/-- Vertices determine maps into a discrete simplicial set. The last equality
therefore keeps the entire homotopy over each prescribed pair of base arrows. -/
def Natural (W : Theory.{u}) : Prop :=
  ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y)
    (a b c : X _⦋0⦌) (s : Pair a b c ⟶ Tri a b c), s ≫ short a b c = 𝟙 _ →
    ∃ H : Pair a b c ⊗ Δ[1] ⟶ WideMap (p.app _ a) (p.app _ c),
      ι₀ ≫ H = (WideMapPost a b p ⊗ₘ WideMapPost b c p) ≫
        W.compose (p.app _ a) (p.app _ b) (p.app _ c) ∧
      ι₁ ≫ H = s ≫ long a b c ≫ WideMapPost a c p ∧
      ∀ {Z : SSet.{u}} [Quasicategory Z] (q : Y ⟶ Z)
        (x : (WideMap a b) _⦋0⦌) (y : (WideMap b c) _⦋0⦌) (t : Δ[1] _⦋0⦌),
        W.edges.push q (W.classes _ _ (π₀.mk (H.app _ ((x,y),t)))) =
          W.edges.push (p ≫ q) (W.classes a b (π₀.mk x)) ≫
          W.edges.push (p ≫ q) (W.classes b c (π₀.mk y))

def result : Prop := ∃ W : Theory.{u}, Natural W ∧
  ∀ {X : SSet.{u}} [Quasicategory X] (a b c : X _⦋0⦌)
    (x : (WideMap a b) _⦋0⦌) (y : (WideMap b c) _⦋0⦌),
    W.classes a c (π₀.mk ((W.compose a b c).app _ (x,y))) =
      W.classes a b (π₀.mk x) ≫ W.classes b c (π₀.mk y)

end Specs.JointFoundations.FND08.WideComposition
