import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cones
import Mathlib.CategoryTheory.Functor.Hom
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Prod
namespace Specs.JointFoundations.FND08.Ends
noncomputable section
universe i j u v w t

variable {A : Type i} [Category.{j} A] {C : Type u} [Category.{v} C]
  (H : Aᵒᵖ × A ⥤ C)

abbrev diag (a : A) := H.obj (op a, a)
abbrev targets (f : Σ a b : A, a ⟶ b) := H.obj (op f.1, f.2.1)
abbrev sources (f : Σ a b : A, a ⟶ b) := H.obj (op f.2.1, f.1)

def wedge {E : C} (p : ∀ a, E ⟶ diag H a) : Prop :=
  ∀ (a b : A) (f : a ⟶ b),
    p a ≫ H.map (𝟙 (op a) ×ₘ f) = p b ≫ H.map (f.op ×ₘ 𝟙 b)

def cowedge {Q : C} (p : ∀ a, diag H a ⟶ Q) : Prop :=
  ∀ (a b : A) (f : a ⟶ b),
    H.map (f.op ×ₘ 𝟙 a) ≫ p a = H.map (𝟙 (op b) ×ₘ f) ≫ p b

def isEnd {E : C} (p : ∀ a, E ⟶ diag H a) : Prop :=
  wedge H p ∧ ∀ (X : C) (q : ∀ a, X ⟶ diag H a), wedge H q →
    ∃! k : X ⟶ E, ∀ a, k ≫ p a = q a

def isCoend {Q : C} (p : ∀ a, diag H a ⟶ Q) : Prop :=
  cowedge H p ∧ ∀ (X : C) (q : ∀ a, diag H a ⟶ X), cowedge H q →
    ∃! k : Q ⟶ X, ∀ a, p a ≫ k = q a

section
variable [HasProduct (diag H)] [HasProduct (targets H)]

def left : ∏ᶜ diag H ⟶ ∏ᶜ targets H :=
  Pi.lift fun f => Pi.π (diag H) f.1 ≫ H.map (𝟙 (op f.1) ×ₘ f.2.2)

def right : ∏ᶜ diag H ⟶ ∏ᶜ targets H :=
  Pi.lift fun f => Pi.π (diag H) f.2.1 ≫ H.map (f.2.2.op ×ₘ 𝟙 f.2.1)

def endFormula : Prop :=
  ∀ {A : Type i} [Category.{j} A] {C : Type u} [Category.{v} C]
    (H : Aᵒᵖ × A ⥤ C) [HasProduct (diag H)] [HasProduct (targets H)]
    [HasEqualizer (left H) (right H)],
    isEnd H (fun a => equalizer.ι (left H) (right H) ≫ Pi.π (diag H) a)
end

section
variable [HasCoproduct (diag H)] [HasCoproduct (sources H)]

def coLeft : ∐ sources H ⟶ ∐ diag H :=
  Sigma.desc fun f => H.map (f.2.2.op ×ₘ 𝟙 f.1) ≫ Sigma.ι (diag H) f.1

def coRight : ∐ sources H ⟶ ∐ diag H :=
  Sigma.desc fun f => H.map (𝟙 (op f.2.1) ×ₘ f.2.2) ≫ Sigma.ι (diag H) f.2.1

def coendFormula : Prop :=
  ∀ {A : Type i} [Category.{j} A] {C : Type u} [Category.{v} C]
    (H : Aᵒᵖ × A ⥤ C) [HasCoproduct (diag H)] [HasCoproduct (sources H)]
    [HasCoequalizer (coLeft H) (coRight H)],
    isCoend H (fun a => Sigma.ι (diag H) a ≫ coequalizer.π (coLeft H) (coRight H))
end

abbrev homPair (F G : A ⥤ C) := F.op.prod G ⋙ Functor.hom C

/-- The Set wedge equations evaluated at each point of the test set.
The test universe is independent of the size bound on the end. -/
def homEnd : Prop :=
  ∀ {A : Type i} [Category.{j} A] {C : Type u} [Category.{v} C]
    [Small.{w} A] [LocallySmall.{w} C] (F G : A ⥤ C),
    Small.{w} (F ⟶ G) ∧
    ∀ (X : Type t) (p : ∀ a, X → (F.obj a ⟶ G.obj a)),
      (∀ (a b : A) (f : a ⟶ b) (x : X),
        (homPair F G).map (𝟙 (op a) ×ₘ f) (p a x) =
        (homPair F G).map (f.op ×ₘ 𝟙 b) (p b x)) ↔
      ∃! k : X → (F ⟶ G), ∀ a x, (k x).app a = p a x

end
end Specs.JointFoundations.FND08.Ends
