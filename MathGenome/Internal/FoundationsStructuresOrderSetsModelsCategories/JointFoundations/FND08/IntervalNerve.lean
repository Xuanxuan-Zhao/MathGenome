import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IntervalNerve
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.IntervalHom
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CoherentDiscrete
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CoherentLifts

noncomputable section
open CategoryTheory
namespace JointFoundations.FND08.IntervalNerve
open Specs.JointFoundations.FND08.SOp
open Specs.JointFoundations.FND08.IntervalHom
open Specs.JointFoundations.FND08.IntervalNerve
open IntervalHom
universe w
set_option backward.isDefEq.respectTransparency false
attribute [local instance] base

lemma baseDiscrete : Specs.JointFoundations.FND08.HC.DiscreteHoms.{w} Specs.JointFoundations.FND08.FinStar :=
  fun _ _ _ x => ⟨x, rfl⟩

lemma assDiscrete : Specs.JointFoundations.FND08.HC.DiscreteHoms.{w} (Obj target.{w}) :=
  fun _ _ _ x => ⟨x, rfl⟩

lemma canonical {A : Type} [S : SimplicialCategory.{w} A] (h : Specs.JointFoundations.FND08.HC.DiscreteHoms A) :
    Canonical (HCDiscrete.comparison A h) :=
  fun _ _ => ⟨rfl, fun _ _ _ _ _ => HEq.rfl⟩

lemma projects (P : SimplicialOperad.{0,w,w}) : Projects P (SOp.projection P) :=
  ⟨rfl, fun _ _ _ => HEq.rfl⟩

lemma quasi (n : ℕ) (h : 1 ≤ n) :
    IsQuasicategory (CoherentNerve (Obj (cubes.{w} n))) :=
  coherentQuasicategory _ (IntervalHom.localKan n h).2.2

theorem construction : Specs.JointFoundations.FND08.IntervalNerve.construction.{w} := by
  refine ⟨_, canonical baseDiscrete, ?_⟩
  intro n hn
  exact ⟨_, SOp.realizes _, quasi n hn, _, projects _, _, rfl⟩

/-- Each target hom is a retract of the Kan complex of interval operators. -/
lemma assKan : LocallyKan.{w} (Obj target.{w}) := by
  intro X Y
  have : SSet.KanComplex (hom (cubes.{w} 1) X Y) := (IntervalHom.localKan 1 le_rfl).2.2 X Y
  let D := totalSplit X Y orderMap opSplit
  change SSet.KanComplex (hom target.{w} X Y)
  apply SSet.KanComplex.iff.mpr
  intro n i f hf
  obtain ⟨a,ha⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ D.s)
  refine ⟨a ≫ totalMap orderMap X Y, fun j hj => ?_⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, ← Category.assoc _ a,
    ← ha, Category.assoc, D.right, Category.comp_id, hf.ι_desc]

lemma lifts : IsTrivialKanFibration (CoherentNerveMap (SOp.induced orderMap.{w})) := by
  apply coherentTrivial _ (IntervalHom.localKan 1 le_rfl).2.2 assKan
  · exact fun x => ⟨x, rfl⟩
  intro X Y
  have : SSet.KanComplex (hom (cubes.{w} 1) X Y) := (IntervalHom.localKan 1 le_rfl).2.2 X Y
  exact Split.lifts (T := Σ f : X.1 ⟶ Y.1, Specs.JointFoundations.FND08.Operators.Over
    Specs.JointFoundations.FND08.assValue.{w} f X.2 Y.2)
    (p := totalMap orderMap X Y) (totalSplit X Y orderMap opSplit)

theorem comparison : Specs.JointFoundations.FND08.IntervalNerve.comparison.{w} := by
  refine ⟨_, _, SOp.realizes _, SOp.realizes _, _, _, SOp.induced orderMap, orderMap,
    _, _, projects _, projects _, canonical baseDiscrete, canonical assDiscrete,
    fun I _ d x t => orderSame (I := I) x (point d) t, rfl,
    fun _ _ _ => HEq.rfl, quasi 1 le_rfl, _, rfl, ?_, ?_⟩
  · let e := HCDiscrete.comparison _ baseDiscrete.{w}
    have h := HCDiscrete.natural assDiscrete.{w} baseDiscrete (SOp.projection target)
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, ← h, Category.assoc, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, ← coherentNerveLaws.2, SOp.overBase]
  · intro n
    have := lifts.{w} n
    infer_instance

end JointFoundations.FND08.IntervalNerve
