import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels_SuspensionGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels_SuspensionRectification
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels_SuspensionStableComparison
import Mathlib.CategoryTheory.Whiskering

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels_SuspensionRectification
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableModels.SuspensionGeometry
  (suspensionReflection_involutive tensorTransition)

universe u

namespace JointGeometry.StableModels.SuspensionStableComparison

private abbrev next (n : ℕ) : n ⟶ n + 1 := homOfLE (Nat.le_add_right n 1)

/-- Two alternating families whose composites are the successive transitions
induce inverse maps on sequential colimits. -/
private theorem colimit_iso_of_interleaving {C : Type*} [Category* C]
    (D F : ℕ ⥤ C) [HasColimit D] [HasColimit F]
    (a : ∀ n, D.obj n ⟶ F.obj n) (b : ∀ n, F.obj n ⟶ D.obj (n + 1))
    (hab : ∀ n, a n ≫ b n = D.map (next n))
    (hba : ∀ n, b n ≫ a (n + 1) = F.map (next n)) :
    ∃ e : colimit D ≅ colimit F, ∀ n, colimit.ι D n ≫ e.hom = a n ≫ colimit.ι F n := by
  let forward : D ⟶ F := NatTrans.ofSequence a (fun n => by
    rw [← hab n, ← hba n, Category.assoc])
  let inverseCocone : Cocone F :=
    ⟨colimit D, NatTrans.ofSequence (fun n => b n ≫ colimit.ι D (n + 1)) (fun n => by
      change F.map (next n) ≫ b (n + 1) ≫ colimit.ι D (n + 2) =
        (b n ≫ colimit.ι D (n + 1)) ≫ 𝟙 _
      rw [Category.comp_id, ← hba n, Category.assoc, ← Category.assoc (a (n + 1)),
        hab (n + 1), colimit.w])⟩
  have hinv (n : ℕ) : colimit.ι F n ≫ colimit.desc F inverseCocone =
      b n ≫ colimit.ι D (n + 1) := colimit.ι_desc inverseCocone n
  have hfwd (n : ℕ) : colimit.ι D n ≫ colimMap forward = a n ≫ colimit.ι F n :=
    ι_colimMap forward n
  refine ⟨⟨colimMap forward, colimit.desc F inverseCocone, ?_, ?_⟩, hfwd⟩
  · apply colimit.hom_ext
    intro n
    rw [← Category.assoc, hfwd, Category.assoc, hinv, ← Category.assoc, hab,
      colimit.w, Category.comp_id]
  · apply colimit.hom_ext
    intro n
    rw [← Category.assoc, hinv, Category.assoc, hfwd, ← Category.assoc, hba,
      colimit.w, Category.comp_id]

private theorem piMap_eq_of_homotopicRel {X Y : BasedSpace.{u}} {f g : BasedMap X Y}
    (h : f.hom.HomotopicRel g.hom {X.point}) (d : ℕ) :
    piMap f d = piMap g d := by
  obtain ⟨H⟩ := h
  apply MonoidHom.ext
  rintro ⟨p⟩
  apply Quotient.sound
  refine ⟨{
    toFun := fun y => H (y.1, p y.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
    map_zero_left := fun x => H.apply_zero (p x)
    map_one_left := fun x => H.apply_one (p x)
    prop' := ?_ }⟩
  intro t x hx
  exact H.eq_fst t (Set.mem_singleton_iff.mpr (p.property x hx))

private abbrev suspensionDiagram (E : ConvenientSpectrum.{u}) (j : ℤ) :=
  stablePiDiagram (suspensionFunctor.obj E).obj j

private abbrev shiftDiagram (E : ConvenientSpectrum.{u}) (j : ℤ) :=
  stablePiDiagram (forwardShiftFunctor.obj E).obj j

private def stageComparison (E : ConvenientSpectrum.{u}) (j : ℤ) (n : ℕ) :
    (suspensionDiagram E j).obj n ⟶ (shiftDiagram E j).obj n :=
  AddCommGrpCat.ofHom
    (piMap (suspensionShiftLevel E (tailStart j + n)) (excessDegree j + n)).toAdditive

private def stageReturn (E : ConvenientSpectrum.{u}) (j : ℤ) (n : ℕ) :
    (shiftDiagram E j).obj n ⟶ (suspensionDiagram E j).obj (n + 1) :=
  AddCommGrpCat.ofHom
    ((piMap (suspensionReflection (E.obj.stage (tailStart j + (n + 1)))
        (tailStart j + (n + 1))) (excessDegree j + n + 1)).comp
      (suspendPi ((forwardShiftFunctor.obj E).obj.stage (tailStart j + n))
        (excessDegree j + n))).toAdditive

private theorem stageReturn_comparison (E : ConvenientSpectrum.{u}) (j : ℤ) (n : ℕ) :
    stageReturn E j n ≫ stageComparison E j (n + 1) = (shiftDiagram E j).map (next n) := by
  simp only [shiftDiagram, stablePiDiagram, next, Functor.ofSequence_map_homOfLE_succ]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  rintro ⟨p⟩
  apply congrArg Quotient.mk'
  apply GenLoop.ext
  intro x
  exact congrArg (E.obj.structureMap (tailStart j + (n + 1)))
    (suspensionReflection_involutive _ _ (suspendLoop p x))

private theorem stageComparison_return (E : ConvenientSpectrum.{u}) (j : ℤ) (n : ℕ) :
    stageComparison E j n ≫ stageReturn E j n = (suspensionDiagram E j).map (next n) := by
  simp only [suspensionDiagram, stablePiDiagram, next, Functor.ofSequence_map_homOfLE_succ]
  rw [piMap_eq_of_homotopicRel ⟨tensorTransition E (tailStart j + n)⟩]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  rintro ⟨p⟩
  apply congrArg Quotient.mk'
  exact GenLoop.ext _ _ (fun _ => rfl)

private theorem stable_right_leg {P : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}}
    (p : P ⟶ suspensionFunctor) (q : P ⟶ forwardShiftFunctor)
    (hp : ∀ E, stableEquivalence (p.app E).hom)
    (h : ∀ (E : ConvenientSpectrum.{u}) (n : ℕ),
      ((q.app E).hom.level n).hom.HomotopicRel
        ((suspensionShiftLevel E n).comp ((p.app E).hom.level n)).hom
        {((P.obj E).obj.stage n).point})
    (E : ConvenientSpectrum.{u}) : stableEquivalence (q.app E).hom := by
  intro j
  obtain ⟨e, he⟩ := colimit_iso_of_interleaving (suspensionDiagram E j) (shiftDiagram E j)
    (stageComparison E j) (stageReturn E j)
    (stageComparison_return E j) (stageReturn_comparison E j)
  have hcomp : stablePiMap (q.app E).hom j = stablePiMap (p.app E).hom j ≫ e.hom := by
    apply colimit.hom_ext
    intro n
    change colimit.ι _ n ≫ colimMap (stablePiNatTrans (q.app E).hom j) =
      colimit.ι _ n ≫ colimMap (stablePiNatTrans (p.app E).hom j) ≫ e.hom
    rw [ι_colimMap, ι_colimMap_assoc, he, ← Category.assoc]
    congr 1
    change AddCommGrpCat.ofHom
      (piMap ((q.app E).hom.level (tailStart j + n)) (excessDegree j + n)).toAdditive = _
    rw [piMap_eq_of_homotopicRel (h E (tailStart j + n))]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨a⟩
    rfl
  rw [hcomp]
  exact IsIso.comp_isIso' (hp E j) e.isIso_hom

/-- The rectified comparison yields the natural suspension isomorphism after localization. -/
theorem suspensionLocalizationIso_conditional
    (rectified : SuspensionRectification.Specs.Expected.rectifiedComparison.{u}) :
    Specs.Expected.suspensionLocalizationIso.{u} := by
  obtain ⟨P, p, q, hp, hq⟩ := rectified
  let lp := Functor.whiskerRight p stableLocalization
  let lq := Functor.whiskerRight q stableLocalization
  have (E : ConvenientSpectrum.{u}) : IsIso (lp.app E) :=
    convenientStableEquivalence.Q_inverts _ (hp E)
  have (E : ConvenientSpectrum.{u}) : IsIso (lq.app E) :=
    convenientStableEquivalence.Q_inverts _ (stable_right_leg p q hp hq E)
  have : IsIso lp := NatIso.isIso_of_isIso_app lp
  have : IsIso lq := NatIso.isIso_of_isIso_app lq
  exact ⟨(asIso lp).symm ≪≫ asIso lq⟩

end JointGeometry.StableModels.SuspensionStableComparison

universe v8_closure_93e16ca5509c7412_u0
theorem _root_.«JointGeometry».«StableModels».«SuspensionStableComparison».«suspensionLocalizationIso» : _root_.«JointGeometry».«StableModels».«SuspensionStableComparison».«Specs».«Expected».«suspensionLocalizationIso».{v8_closure_93e16ca5509c7412_u0} :=
  @_root_.«JointGeometry».«StableModels».«SuspensionStableComparison».«suspensionLocalizationIso_conditional».{v8_closure_93e16ca5509c7412_u0} (@_root_.«JointGeometry».«StableModels».«SuspensionRectification».«rectifiedComparison».{v8_closure_93e16ca5509c7412_u0})
