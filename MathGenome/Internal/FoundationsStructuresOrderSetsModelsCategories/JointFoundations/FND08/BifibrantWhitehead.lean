import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.BifibrantWhitehead
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Models
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Model.Homotopy

open CategoryTheory CategoryTheory.MorphismProperty HomotopicalAlgebra
open DerivedFormalization.Model

namespace JointFoundations.FND08

universe v u

private theorem strictRetraction {C : Type u} [Category.{v} C] [ModelCategory C]
    {A Z : C} [IsCofibrant A] [IsFibrant A] [IsCofibrant Z]
    (i : A ⟶ Z) [Cofibration i] (s : Z ⟶ A) (h : LeftHomotopic (i ≫ s) (𝟙 A)) :
    ∃ r : Z ⟶ A, i ≫ r = 𝟙 A ∧ LeftHomotopic s r := by
  obtain ⟨P, k, hk, hk'⟩ := (leftHomotopic_iff_rightHomotopic _ _).mp h
  have he := (pathObjectEvaluations P).1
  have : Fibration P.val.p₀ := (fibration_iff _).mpr he.1
  have : WeakEquivalence P.val.p₀ := (weakEquivalence_iff _).mpr he.2
  have sq : CommSq k i P.val.p₀ s := ⟨hk⟩
  refine ⟨sq.lift ≫ P.val.p₁, ?_, (leftHomotopic_iff_rightHomotopic _ _).mpr
    ⟨P, sq.lift, sq.fac_right, rfl⟩⟩
  rw [← Category.assoc, sq.fac_left, hk']

theorem bifibrantWhitehead :
    Specs.JointFoundations.FND08.bifibrantWhiteheadType.{v,u} := by
  intro C _ _ A B _ _ _ _ f
  constructor
  · intro hf
    have : WeakEquivalence f := (weakEquivalence_iff f).mpr hf
    obtain ⟨g, ha, hb⟩ := LeftHomotopyClass.whitehead f
    exact ⟨g, (leftHomotopic_iff_leftHomotopyRel _ _).mpr ha,
      (leftHomotopic_iff_leftHomotopyRel _ _).mpr hb⟩
  · rintro ⟨g, ha, hb⟩
    let d := factorizationData (cofibrations C) (trivialFibrations C) f
    have : Cofibration d.i := (cofibration_iff _).mpr d.hi
    have : IsCofibrant d.Z := isCofibrant_of_cofibration d.i
    obtain ⟨r, hr, hs⟩ := strictRetraction d.i (d.p ≫ g) (by
      rw [← Category.assoc, d.fac]
      exact ha)
    -- The corrected composite is homotopic to the trivial fibration.
    have e := (homotopyEquivalence d.Z B).1
    have h : LeftHomotopic (r ≫ f) d.p := by
      refine e.trans (e.symm (leftHomotopic_postcomp hs f)) ?_
      simpa only [Category.assoc, Category.comp_id] using leftHomotopic_precomp hb d.p
    -- Retract f directly, keeping the codomain B fixed.
    have R : RetractArrow f (r ≫ f) :=
      { i := Arrow.homMk d.i (𝟙 B) (by
          change d.i ≫ (r ≫ f) = f ≫ 𝟙 B
          rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])
        r := Arrow.homMk r (𝟙 B) ((Category.comp_id _).symm)
        retract := Arrow.hom_ext _ _ hr (Category.id_comp _) }
    exact of_retract R ((leftHomotopic_weakEquivalence_iff h).mpr d.hp.2)

end JointFoundations.FND08
