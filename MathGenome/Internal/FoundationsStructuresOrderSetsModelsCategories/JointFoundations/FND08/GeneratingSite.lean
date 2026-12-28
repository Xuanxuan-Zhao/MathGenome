import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.GeneratingSite
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.EffectiveEpis
import Mathlib.CategoryTheory.EffectiveEpi.Coproduct
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits
open Specs.JointFoundations.FND08 (EpicCover)
open private JointFoundations.FND08.Blocks.splitEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.EffectiveEpis

namespace JointFoundations.FND08
universe w u
namespace GeneratingSite
variable {E : Type u} [Category.{w} E] [HasCoproducts.{w} E]
  {I : Type w} {X Y Z : E} {D : I → E}

private theorem totalEpi (f : ∀ i, D i ⟶ X)
    (h : ∀ (Z : E) (a b : X ⟶ Z), (∀ i, f i ≫ a = f i ≫ b) → a = b) :
    Epi (Sigma.desc f) := by
  constructor
  intro Z a b e
  apply h Z a b
  intro i
  simpa using congrArg (fun k => Sigma.ι D i ≫ k) e

private theorem cancelFamily (f : ∀ i, D i ⟶ X) (hf : Epi (Sigma.desc f))
    {a b : X ⟶ Z} (e : ∀ i, f i ≫ a = f i ≫ b) : a = b := by
  apply (cancel_epi (Sigma.desc f)).mp
  apply Sigma.hom_ext
  intro i
  simpa using e i

variable [HasFiniteLimits E] (H : GiraudIntrinsic.{w} E)
include H

-- First pull back the total epi, then split its domain along the summands.
theorem pullbackTotalEpi (f : ∀ i, D i ⟶ X) (hf : Epi (Sigma.desc f)) (g : Y ⟶ X) :
    Epi (Sigma.desc fun i => pullback.fst g (f i)) := by
  apply totalEpi
  intro Z a b e
  have := (stableEffectiveEpi E H (Sigma.desc f)).2 _ _ g
    (IsPullback.of_hasPullback g (Sigma.desc f))
  apply (cancel_epi (pullback.fst g (Sigma.desc f))).mp
  apply JointFoundations.FND08.Blocks.splitEq H D (pullback.snd g (Sigma.desc f))
  intro U p i x hp
  have eq : (p ≫ pullback.fst g (Sigma.desc f)) ≫ g = x ≫ f i := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hp]
    simp
  simpa using congrArg (fun k => pullback.lift _ _ eq ≫ k) (e i)

def topology (H : GiraudIntrinsic.{w} E) : GrothendieckTopology E where
  sieves X := {S | EpicCover S}
  top_mem' X := by
    refine ⟨PUnit.{w+1}, fun _ => X, fun _ => 𝟙 X, fun _ => trivial, totalEpi _ ?_⟩
    intro Z a b e
    simpa using e PUnit.unit
  pullback_stable' := by
    rintro X Y S g ⟨I,D,f,hs,hf⟩
    refine ⟨I, fun i => pullback g (f i), fun i => pullback.fst g (f i), ?_,
      pullbackTotalEpi H f hf g⟩
    intro i
    change S (pullback.fst g (f i) ≫ g)
    rw [pullback.condition]
    exact S.downward_closed (hs i) _
  transitive' := by
    rintro X S ⟨I,D,f,hs,hf⟩ R h
    choose K A g hg he using fun i => show EpicCover (R.pullback (f i)) from h (hs i)
    refine ⟨Σ i, K i, fun j => A j.1 j.2, fun j => g j.1 j.2 ≫ f j.1,
      fun j => hg j.1 j.2, totalEpi _ ?_⟩
    intro Z a b e
    apply cancelFamily f hf
    intro i
    apply cancelFamily (g i) (he i)
    intro k
    simpa only [Category.assoc] using e ⟨i,k⟩

-- Descent for the total map tests both legs after splitting along coproduct
-- injections. The resulting pairs are precisely the overlap tests.
theorem effectiveFamily (f : ∀ i, D i ⟶ X) (hf : Epi (Sigma.desc f)) :
    EffectiveEpiFamily D f := by
  have := (stableEffectiveEpi E H (Sigma.desc f)).1
  have hsplit : ∀ {T : E} (g : T ⟶ ∐ D),
      Epi (Sigma.desc fun i => pullback.fst g (Sigma.ι D i)) := by
    intro T g
    apply totalEpi
    intro Z a b e
    apply JointFoundations.FND08.Blocks.splitEq H D g
    intro U p i x hp
    simpa using congrArg (fun k => pullback.lift p x hp ≫ k) (e i)
  exact ⟨⟨effectiveEpiFamilyStructOfEffectiveEpiDesc D f⟩⟩

theorem subcanonical : (topology H).Subcanonical := by
  apply GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj
  rintro Z X S ⟨I,D,f,hs,hf⟩ x hx
  have := effectiveFamily H f hf
  let e : ∀ i, D i ⟶ Z := fun i => x (f i) (hs i)
  have he : ∀ {T : E} (i j : I) (p : T ⟶ D i) (q : T ⟶ D j),
      p ≫ f i = q ≫ f j → p ≫ e i = q ≫ e j :=
    fun i j p q h => hx p q (hs i) (hs j) h
  refine ⟨EffectiveEpiFamily.desc D f e he, ?_, ?_⟩
  · intro Y g hg
    change g ≫ EffectiveEpiFamily.desc D f e he = (x g hg : Y ⟶ Z)
    apply cancelFamily _ (pullbackTotalEpi H f hf g)
    intro i
    rw [← Category.assoc, pullback.condition, Category.assoc, EffectiveEpiFamily.fac]
    exact hx _ _ (hs i) hg pullback.condition.symm
  · intro m hm
    exact EffectiveEpiFamily.uniq D f e he m (fun i => hm _ (hs i))

omit H [HasFiniteLimits E] in
theorem dense (J : GrothendieckTopology E)
    (hJ : ∀ (X : E) (S : Sieve X), S ∈ J X ↔ EpicCover S)
    (G : I → E) (h : ∀ (X Y : E) (f g : X ⟶ Y),
      (∀ i (k : G i ⟶ X), k ≫ f = k ≫ g) → f = g) :
    (inducedFunctor G).IsCoverDense J := by
  constructor
  intro X
  apply (hJ _ _).mpr
  refine ⟨Σ i, G i ⟶ X, fun j => G j.1, fun j => j.2,
    fun j => Presieve.in_coverByImage (inducedFunctor G) (Y := j.1) j.2, totalEpi _ ?_⟩
  intro Y f g e
  exact h X Y f g (fun i k => e ⟨i,k⟩)

end GeneratingSite

theorem generatingSite : Specs.JointFoundations.FND08.GeneratingSite.{w,u} := by
  intro E _ H
  let := H.1
  let := H.2.1
  refine ⟨GeneratingSite.topology H, fun _ _ => Iff.rfl, GeneratingSite.subcanonical H, ?_⟩
  intro I G h
  have hd := GeneratingSite.dense (GeneratingSite.topology H) (fun _ _ => Iff.rfl) G h
  exact ⟨hd, fun _ S => Functor.mem_inducedTopology_iff_of_isCoverDense _ _ S⟩

end JointFoundations.FND08
