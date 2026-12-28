import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Giraud
import Mathlib.CategoryTheory.EffectiveEpi.Basic

open CategoryTheory CategoryTheory.Limits
namespace Specs.JointFoundations.FND08

universe w v u

def ImageQuotient : Prop :=
  ∀ (E : Type u) [Category.{v} E], GiraudIntrinsic.{w} E →
    ∀ {X Y : E} (f : X ⟶ Y), ∃ (R I : E) (a b : R ⟶ X) (e : X ⟶ I) (m : I ⟶ Y)
      (h : a ≫ e = b ≫ e), IsKernelPair f a b ∧ IsKernelPair e a b ∧
      IsUniversalColimit (Cofork.ofπ e h) ∧ EffectiveEpi e ∧ Mono m ∧ e ≫ m = f ∧
      ∀ {T P : E} (p : P ⟶ T) (q : P ⟶ X) (g : T ⟶ I), IsPullback p q g e → Epi p

def EpicMonoIso : Prop :=
  ∀ (E : Type u) [Category.{v} E], GiraudIntrinsic.{w} E →
    ∀ {X Y : E} (f : X ⟶ Y) [Mono f] [Epi f], IsIso f

def StableEffectiveEpi : Prop :=
  ∀ (E : Type u) [Category.{v} E], GiraudIntrinsic.{w} E →
    ∀ {X Y : E} (f : X ⟶ Y) [Epi f], EffectiveEpi f ∧
      ∀ {T P : E} (p : P ⟶ T) (q : P ⟶ X) (g : T ⟶ Y), IsPullback p q g f → EffectiveEpi p

end Specs.JointFoundations.FND08
