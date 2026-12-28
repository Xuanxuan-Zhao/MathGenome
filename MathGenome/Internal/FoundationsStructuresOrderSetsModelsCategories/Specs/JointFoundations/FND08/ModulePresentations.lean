import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Presentability
import Mathlib.Algebra.Module.Presentation.Finite
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.Creates

open CategoryTheory Limits Cardinal
attribute [local instance] Cardinal.fact_isRegular_aleph0
noncomputable section
namespace Specs.JointFoundations.FND08.ModulePresentations
universe u

variable {A : Type u} [Ring A]

abbrev Stage (D : Module.Relations.{u,u} A) :=
  { p : Finset D.G × Finset D.R // ∀ r ∈ p.2, (D.relation r).support ⊆ p.1 }

def part (D : Module.Relations.{u,u} A) (i : Stage D) : Module.Relations.{u,u} A where
  G := ↥i.val.1
  R := ↥i.val.2
  relation r := (D.relation r.val).subtypeDomain (· ∈ i.val.1)

def inc {D : Module.Relations.{u,u} A} {i j : Stage D} (a : i ⟶ j) :
    (part D i).G → (part D j).G :=
  fun x => ⟨x.val, (leOfHom a).1 x.property⟩

def fp (A : Type u) [Ring A] : ObjectProperty (ModuleCat.{u} A) :=
  fun M => Module.FinitePresentation A M

def cocomplete : Prop :=
  ∀ (A : Type u) [Ring A], HasColimitsOfSize.{u,u} (ModuleCat.{u} A)

def creates : Prop :=
  ∀ (A : Type u) [Ring A] (J : Type u) [SmallCategory J] [IsFiltered J]
    (F : J ⥤ ModuleCat.{u} A), Nonempty (CreatesColimit F (forget (ModuleCat A)))

def presentable : Prop :=
  ∀ (A : Type u) [Ring A] (M : ModuleCat.{u} A), Module.FinitePresentation A M →
    IsCardinalPresentable M (aleph0.{u})

def finiteDiagram : Prop :=
  ∀ (A : Type u) [Ring A] (M : ModuleCat.{u} A) (P : Module.Presentation.{u,u} A M),
    IsFiltered (Stage P.toRelations) ∧
    ∃ (c : ColimitPresentation (Stage P.toRelations) M)
      (s : ∀ i, (part P.toRelations i).Solution (c.diag.obj i)),
      (∀ i, (s i).IsPresentation) ∧
      (∀ i j (a : i ⟶ j) x, c.diag.map a ((s i).var x) = (s j).var (inc a x)) ∧
      (∀ i x, c.ι.app i ((s i).var x) = P.var x.val)

def smallModels : Prop :=
  ∀ (A : Type u) [Ring A], ObjectProperty.EssentiallySmall.{u} (fp A)

def locally : Prop :=
  ∀ (A : Type u) [Ring A], IsCardinalLocallyPresentable (ModuleCat.{u} A) (aleph0.{u})

end Specs.JointFoundations.FND08.ModulePresentations
