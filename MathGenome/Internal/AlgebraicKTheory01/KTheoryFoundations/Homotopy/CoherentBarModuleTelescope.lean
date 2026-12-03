import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.CoherentBarModuleTelescope
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Types.Monomorphisms
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial Topology

universe u

set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.CoherentBarModuleTelescope

open ReducedBarSpec CoherentBarModuleTelescopeSpec

variable {X : ReducedSimplicialBar.{u}}

private abbrev Slice (X : ReducedSimplicialBar.{u}) := Over X.rows

private abbrev asOver (P : LeftModule X) : Slice X := Over.mk P.augmentation

private abbrev asModule (P : Slice X) : LeftModule X := ⟨P.left, P.hom⟩

private def toOver {P Q : LeftModule X} (f : OverMap P Q) : asOver P ⟶ asOver Q :=
  Over.homMk f.map (by
    change f.map ≫ Q.augmentation = P.augmentation
    exact f.over.trans (Category.comp_id _))

private abbrev fromOver {P Q : Slice X} (f : P ⟶ Q) : OverMap (asModule P) (asModule Q) :=
  ⟨f.left, (Over.w f).trans (Category.comp_id _).symm⟩

private def overCylinder (P : LeftModule X) : Slice X :=
  Over.mk (cylinderProjection P.rows ≫ P.augmentation)

private def overEndZero (P : LeftModule X) : asOver P ⟶ overCylinder P :=
  Over.homMk (endZero P.rows) (by
    apply NatTrans.ext
    funext i
    exact SSet.ι₀_fst_assoc (P.rows.obj i) (P.augmentation.app i))

private def overEndOne (P : LeftModule X) : asOver P ⟶ overCylinder P :=
  Over.homMk (endOne P.rows) (by
    apply NatTrans.ext
    funext i
    exact SSet.ι₁_fst_assoc (P.rows.obj i) (P.augmentation.app i))

variable (S : SpanSequence X)

private abbrev outgoingCylinder (n : ℕ) : Slice X :=
  pushout (overEndOne (S.bridges n)) (toOver (S.outgoing n))

private abbrev cylinderIn (n : ℕ) : overCylinder (S.bridges n) ⟶ outgoingCylinder S n :=
  pushout.inl _ _

private abbrev targetIn (n : ℕ) : asOver (S.stages (n + 1)) ⟶ outgoingCylinder S n :=
  pushout.inr _ _

private abbrev openEnd (n : ℕ) : asOver (S.bridges n) ⟶ outgoingCylinder S n :=
  overEndZero _ ≫ cylinderIn S n

/-- The finite portion of the telescope ending in the indicated stage and
its inclusion of that final stage. -/
private def partialStage (n : ℕ) : Σ V : Slice X, asOver (S.stages n) ⟶ V :=
  match n with
  | 0 => ⟨asOver (S.stages 0), 𝟙 _⟩
  | n + 1 =>
    let V := partialStage n
    let a := toOver (S.incoming n) ≫ V.2
    ⟨pushout (openEnd S n) a, targetIn S n ≫ pushout.inl _ _⟩

private abbrev stageObject (n : ℕ) : Slice X := (partialStage S n).1

private abbrev lastIn (n : ℕ) : asOver (S.stages n) ⟶ stageObject S n := (partialStage S n).2

private def step (n : ℕ) : stageObject S n ⟶ stageObject S (n + 1) :=
  pushout.inr (openEnd S n) (toOver (S.incoming n) ≫ lastIn S n)

private abbrev partialDiagram : ℕ ⥤ Slice X := Functor.ofSequence (step S)

private abbrev output : Slice X := colimit (partialDiagram S)

private abbrev stageLeg (n : ℕ) : stageObject S n ⟶ output S :=
  colimit.ι (partialDiagram S) n

private lemma step_stageLeg (n : ℕ) : step S n ≫ stageLeg S (n + 1) = stageLeg S n := by
  have h := colimit.w (partialDiagram S) (homOfLE (Nat.le_succ n))
  rw [Functor.ofSequence_map_homOfLE_succ] at h
  exact h

private def cylinderLeg (n : ℕ) : overCylinder (S.bridges n) ⟶ output S :=
  cylinderIn S n ≫
    pushout.inl (openEnd S n) (toOver (S.incoming n) ≫ lastIn S n) ≫ stageLeg S (n + 1)

private lemma cylinderLeg_zero (n : ℕ) :
    overEndZero (S.bridges n) ≫ cylinderLeg S n =
      toOver (S.incoming n) ≫ lastIn S n ≫ stageLeg S n := by
  have h := pushout.condition (f := openEnd S n) (g := toOver (S.incoming n) ≫ lastIn S n)
  calc
    _ = (openEnd S n ≫ pushout.inl _ _) ≫ stageLeg S (n + 1) := by
      simp only [cylinderLeg, Category.assoc]
    _ = ((toOver (S.incoming n) ≫ lastIn S n) ≫ step S n) ≫ stageLeg S (n + 1) :=
      congrArg (fun f ↦ f ≫ stageLeg S (n + 1)) h
    _ = _ := by simp only [Category.assoc, step_stageLeg]

private lemma cylinderLeg_one (n : ℕ) :
    overEndOne (S.bridges n) ≫ cylinderLeg S n =
      toOver (S.outgoing n) ≫ lastIn S (n + 1) ≫ stageLeg S (n + 1) := by
  unfold cylinderLeg
  rw [← Category.assoc (overEndOne _), pushout.condition]
  simp only [Category.assoc]
  rfl

/-- The sequential union of double mapping cylinders, in the category over the
base bar. The structure maps use the two original legs of every span. -/
def moduleTelescope : CylinderCocone S where
  module := asModule (output S)
  stage n := fromOver (lastIn S n ≫ stageLeg S n)
  bridge n := (cylinderLeg S n).left
  zero n := congrArg (fun (f : asOver (S.bridges n) ⟶ output S) ↦ f.left)
    (cylinderLeg_zero S n)
  one n := congrArg (fun (f : asOver (S.bridges n) ⟶ output S) ↦ f.left)
    (cylinderLeg_one S n)
  over n := Over.w (cylinderLeg S n)


section UniversalProperty

variable (D : CylinderCocone S)

private abbrev descStage (n : ℕ) : asOver (S.stages n) ⟶ asOver D.module :=
  toOver (D.stage n)

private def descBridge (n : ℕ) : overCylinder (S.bridges n) ⟶ asOver D.module :=
  Over.homMk (D.bridge n) (D.over n)

private lemma descBridge_zero (n : ℕ) :
    overEndZero (S.bridges n) ≫ descBridge S D n = toOver (S.incoming n) ≫ descStage S D n :=
  Over.OverMorphism.ext (D.zero n)

private lemma descBridge_one (n : ℕ) :
    overEndOne (S.bridges n) ≫ descBridge S D n =
      toOver (S.outgoing n) ≫ descStage S D (n + 1) :=
  Over.OverMorphism.ext (D.one n)

private def descCylinder (n : ℕ) : outgoingCylinder S n ⟶ asOver D.module :=
  pushout.desc (descBridge S D n) (descStage S D (n + 1)) (descBridge_one S D n)

private lemma openEnd_descCylinder (n : ℕ) :
    openEnd S n ≫ descCylinder S D n = toOver (S.incoming n) ≫ descStage S D n := by
  simp only [openEnd, Category.assoc, descCylinder, pushout.inl_desc,
    descBridge_zero]

private def descPartial (n : ℕ) :
    {f : stageObject S n ⟶ asOver D.module // lastIn S n ≫ f = descStage S D n} :=
  match n with
  | 0 => ⟨descStage S D 0, Category.id_comp _⟩
  | n + 1 =>
    let f := descPartial n
    let d := pushout.desc (descCylinder S D n) f.val (by
      rw [openEnd_descCylinder, Category.assoc, f.property])
    ⟨d, by
      change (targetIn S n ≫ pushout.inl _ _) ≫ d = _
      rw [Category.assoc]
      dsimp only [d]
      rw [pushout.inl_desc]
      exact pushout.inr_desc _ _ _⟩

private lemma step_descPartial (n : ℕ) :
    step S n ≫ (descPartial S D (n + 1)).val = (descPartial S D n).val :=
  pushout.inr_desc _ _ _

private def descCocone : Cocone (partialDiagram S) :=
  Cocone.mk (asOver D.module) (NatTrans.ofSequence (fun n ↦ (descPartial S D n).val) (by
    intro n
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (step_descPartial S D n).trans (Category.comp_id _).symm))

private def desc : output S ⟶ asOver D.module :=
  colimit.desc (partialDiagram S) (descCocone S D)

private lemma stageLeg_desc (n : ℕ) :
    stageLeg S n ≫ desc S D = (descPartial S D n).val :=
  colimit.ι_desc _ _

private lemma lastIn_stageLeg_desc (n : ℕ) :
    (lastIn S n ≫ stageLeg S n) ≫ desc S D = descStage S D n := by
  rw [Category.assoc, stageLeg_desc]
  exact (descPartial S D n).property

private lemma cylinderLeg_desc (n : ℕ) :
    cylinderLeg S n ≫ desc S D = descBridge S D n := by
  unfold cylinderLeg
  simp only [Category.assoc, stageLeg_desc]
  change cylinderIn S n ≫ pushout.inl _ _ ≫ pushout.desc _ _ _ = _
  rw [pushout.inl_desc]
  exact pushout.inl_desc _ _ _

private lemma desc_unique (f : output S ⟶ asOver D.module)
    (hf : ∀ n, (lastIn S n ≫ stageLeg S n) ≫ f = descStage S D n)
    (hg : ∀ n, cylinderLeg S n ≫ f = descBridge S D n) : f = desc S D := by
  apply colimit.hom_ext
  intro n
  induction n with
  | zero => simpa only [lastIn, partialStage, Category.id_comp] using
      (hf 0).trans (lastIn_stageLeg_desc S D 0).symm
  | succ n ih =>
    apply pushout.hom_ext
    · apply pushout.hom_ext
      · simpa only [cylinderLeg, Category.assoc] using
          (hg n).trans (cylinderLeg_desc S D n).symm
      · exact (hf (n + 1)).trans (lastIn_stageLeg_desc S D (n + 1)).symm
    · simpa only [← Category.assoc, show pushout.inr (openEnd S n)
        (toOver (S.incoming n) ≫ lastIn S n) = step S n from rfl, step_stageLeg] using ih

theorem moduleTelescope_isTelescope : (moduleTelescope S).IsTelescope := by
  intro D
  refine ⟨fromOver (desc S D), ⟨?_, ?_⟩, ?_⟩
  · intro n
    exact congrArg (fun (f : asOver (S.stages n) ⟶ asOver D.module) ↦ f.left)
      (lastIn_stageLeg_desc S D n)
  · intro n
    exact congrArg (fun (f : overCylinder (S.bridges n) ⟶ asOver D.module) ↦ f.left)
      (cylinderLeg_desc S D n)
  · intro f hf
    cases f with
    | mk f h =>
      have hw : f ≫ (asOver D.module).hom = (output S).hom :=
        h.trans (Category.comp_id _)
      let F : output S ⟶ asOver D.module := Over.homMk f hw
      have hF : F = desc S D := desc_unique S D F
        (fun n ↦ Over.OverMorphism.ext (hf.1 n))
        (fun n ↦ Over.OverMorphism.ext (hf.2 n))
      congr
      exact congrArg (fun (g : output S ⟶ asOver D.module) ↦ g.left) hF

theorem cylinderCoconeExists : CoherentBarModuleTelescopeSpec.cylinderCoconeExists.{u} :=
  fun _ S ↦ ⟨moduleTelescope S, moduleTelescope_isTelescope S⟩

end UniversalProperty

open TopologyModelSpec (IsWeakEquivalence realization)
open private cylinderSource cylinderSource_mono cylinderProjection_weak
  cylinderTarget cylinderTarget_projection weak_comp weak_cancel_right weak_cancel_left weakTop_iso weakEquivalence_of_homotopyInverse
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private abbrev Weak {A B : SSet.{u}} (f : A ⟶ B) := IsWeakEquivalence (realization.map f).hom

private abbrev row (i : SimplexCategoryᵒᵖ) : Slice X ⥤ SSet.{u} :=
  Over.forget X.rows ⋙ (evaluation _ _).obj i

private lemma weakIso {A B : SSet.{u}} (e : A ≅ B) : Weak e.hom :=
  weakTop_iso (realization.mapIso e)

private lemma weakId (A : SSet.{u}) : Weak (𝟙 A) :=
  weakIso (Iso.refl A)

private theorem levelCylinderPushout (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    IsPushout
      (SSet.ι₁ : (S.bridges n).rows.obj i ⟶ _)
      ((S.outgoing n).map.app i)
      ((cylinderIn S n).left.app i)
      ((targetIn S n).left.app i) :=
  (row (X := X) i).map_isPushout
    (IsPushout.of_hasPushout (overEndOne (S.bridges n)) (toOver (S.outgoing n)))

private def levelCylinderIso (n : ℕ) (i : SimplexCategoryᵒᵖ) :=
  (levelCylinderPushout S n i).isoIsPushout _ _
    (IsPushout.of_hasPushout (SSet.ι₁ : (S.bridges n).rows.obj i ⟶ _)
      ((S.outgoing n).map.app i))

private lemma levelOpenEnd_mono (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    Mono ((openEnd S n).left.app i) := by
  let E := levelCylinderIso S n i
  have he : (openEnd S n).left.app i ≫ E.hom = cylinderSource ((S.outgoing n).map.app i) := by
    change (SSet.ι₀ ≫ (cylinderIn S n).left.app i) ≫ E.hom = _
    rw [Category.assoc]
    exact congrArg (fun f ↦ SSet.ι₀ ≫ f)
      ((levelCylinderPushout S n i).inl_isoIsPushout_hom _ _
        (IsPushout.of_hasPushout SSet.ι₁ ((S.outgoing n).map.app i)))
  have : Mono ((openEnd S n).left.app i ≫ E.hom) := he ▸
    cylinderSource_mono ((S.outgoing n).map.app i)
  exact mono_of_mono ((openEnd S n).left.app i) E.hom

private lemma levelTargetIn_weak (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    Weak ((targetIn S n).left.app i) := by
  let E := levelCylinderIso S n i
  apply weak_cancel_right (weakIso E)
  have he : (targetIn S n).left.app i ≫ E.hom = cylinderTarget ((S.outgoing n).map.app i) :=
    (levelCylinderPushout S n i).inr_isoIsPushout_hom _ _
      (IsPushout.of_hasPushout SSet.ι₁ ((S.outgoing n).map.app i))
  rw [he]
  change Weak (cylinderTarget ((S.outgoing n).map.app i))
  exact weak_cancel_right (cylinderProjection_weak _) (by
    rw [cylinderTarget_projection]; exact weakId _)

private theorem levelStepPushout (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    IsPushout ((row (X := X) i).map (openEnd S n))
      ((row (X := X) i).map (toOver (S.incoming n) ≫ lastIn S n))
      ((row (X := X) i).map (pushout.inl (openEnd S n) (toOver (S.incoming n) ≫ lastIn S n)))
      ((row (X := X) i).map (step S n)) :=
  (row (X := X) i).map_isPushout
    (IsPushout.of_hasPushout (openEnd S n) (toOver (S.incoming n) ≫ lastIn S n))

private lemma levelLastIn_weak
    (h : ∀ n i, Weak ((S.incoming n).map.app i)) (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    Weak ((lastIn S n).left.app i) := by
  induction n with
  | zero => exact weakId _
  | succ n ih =>
    have : Mono ((row (X := X) i).map (openEnd S n)) := levelOpenEnd_mono S n i
    have hk := Topology.realizationWeakEquivalenceAlongMono (levelStepPushout S n i)
      (weak_comp (h n i) ih)
    exact weak_comp (levelTargetIn_weak S n i) hk


private lemma monoPushoutRight {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {a : B ⟶ D} {b : C ⟶ D} (Q : IsPushout f g a b) [Mono f] : Mono b := by
  rw [NatTrans.mono_iff_mono_app]
  intro j
  have := ((NatTrans.mono_iff_mono_app f).mp (inferInstance : Mono f)) j
  exact Types.pushoutCocone_inr_mono_of_isColimit
    (((evaluation _ _).obj j).map_isPushout Q).isColimit

private lemma levelStep_mono (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    Mono ((row (X := X) i).map (step S n)) := by
  have : Mono ((row (X := X) i).map (openEnd S n)) := levelOpenEnd_mono S n i
  exact monoPushoutRight (levelStepPushout S n i)

private def rowCocone (i : SimplexCategoryᵒᵖ) :
    Cocone (partialDiagram S ⋙ row (X := X) i) :=
  (row (X := X) i).mapCocone (colimit.cocone (partialDiagram S))

private def rowColimit (i : SimplexCategoryᵒᵖ) : IsColimit (rowCocone S i) :=
  isColimitOfPreserves (row i) (colimit.isColimit (partialDiagram S))

private lemma sequence_map_mono {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {A : ℕ → C} (f : ∀ n, A n ⟶ A (n + 1))
    (hf : ∀ n, Mono (G.map (f n))) {n m : ℕ} (a : n ⟶ m) :
    Mono (G.map ((Functor.ofSequence f).map a)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom a)
  induction k with
  | zero =>
    have ha : a = 𝟙 n := Subsingleton.elim _ _
    rw [ha, (Functor.ofSequence f).map_id, G.map_id]
    infer_instance
  | succ k ih =>
    let b : n ⟶ n + k := homOfLE (Nat.le_add_right _ _)
    let c : n + k ⟶ n + k + 1 := homOfLE (Nat.le_succ _)
    have ha : a = b ≫ c := Subsingleton.elim _ _
    rw [ha, (Functor.ofSequence f).map_comp, G.map_comp]
    have := ih b
    have : Mono (G.map ((Functor.ofSequence f).map c)) := by
      change Mono (G.map ((Functor.ofSequence f).map (homOfLE (Nat.le_add_right (n+k) 1))))
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact hf _
    infer_instance

private lemma rowMap_mono (i : SimplexCategoryᵒᵖ) {n m : ℕ} (a : n ⟶ m) :
    Mono ((row (X := X) i).map ((partialDiagram S).map a)) :=
  sequence_map_mono (row i) (step S) (fun n ↦ levelStep_mono S n i) a

private lemma colimitLeg_mono {D : ℕ ⥤ SSet.{u}} {c : Cocone D}
    (hc : IsColimit c) (hD : ∀ {n m : ℕ} (a : n ⟶ m), Mono (D.map a))
    (n : ℕ) : Mono (c.ι.app n) := by
  rw [NatTrans.mono_iff_mono_app]
  intro j
  apply (mono_iff_injective _).mpr
  intro x y eq
  let e : SSet.{u} ⥤ Type u := (evaluation _ _).obj j
  let hc' := isColimitOfPreserves e hc
  obtain ⟨m, a, h⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc' x y).mp eq
  exact (mono_iff_injective _).mp (((NatTrans.mono_iff_mono_app (D.map a)).mp (hD a)) j) h

private lemma rowLeg_mono (i : SimplexCategoryᵒᵖ) (n : ℕ) :
    Mono ((rowCocone S i).ι.app n) :=
  colimitLeg_mono (rowColimit S i) (rowMap_mono S i) n

private lemma rowLeg_surjective (i j : SimplexCategoryᵒᵖ) (x : ((rowCocone S i).pt).obj j) :
    ∃ n y, ((rowCocone S i).ι.app n).app j y = x :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj j) (rowColimit S i)) x


private lemma range_increasing {D : ℕ ⥤ SSet.{u}} (c : Cocone D) :
    Monotone (fun n ↦ SSet.Subcomplex.range (c.ι.app n)) := by
  intro n m h j x hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨(D.map (homOfLE h)).app j y,
    CategoryTheory.congr_fun (congrArg (fun (f : D.obj n ⟶ c.pt) ↦ f.app j) (c.w (homOfLE h))) y⟩

private lemma tensorRightLeg_mono {A B : SSet.{u}} (K : SSet.{u}) (f : A ⟶ B)
    [Mono f] : Mono (K ◁ f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro j
  apply (mono_iff_injective _).mpr
  intro a b h
  change (a.1, f.app j a.2) = (b.1, f.app j b.2) at h
  apply Prod.ext
  · exact congrArg (fun p : K.obj j × B.obj j ↦ p.1) h
  · exact (mono_iff_injective _).mp
      (((NatTrans.mono_iff_mono_app f).mp (inferInstance : Mono f)) j) (congrArg (fun p : K.obj j × B.obj j ↦ p.2) h)

private lemma weakOfRanges
    {A B : SSet.{u}} {A₀ B₀ : ℕ → SSet.{u}} (f : A ⟶ B)
    (a : ∀ n, A₀ n ⟶ A) (b : ∀ n, B₀ n ⟶ B)
    (ha : ∀ n, Mono (a n)) (hb : ∀ n, Mono (b n))
    (hAm : Monotone (fun n ↦ SSet.Subcomplex.range (a n)))
    (hBm : Monotone (fun n ↦ SSet.Subcomplex.range (b n)))
    (hA : ∀ j (x : A _⦋j⦌), ∃ n, x ∈ (SSet.Subcomplex.range (a n)).obj _)
    (hB : ∀ j (x : B _⦋j⦌), ∃ n, x ∈ (SSet.Subcomplex.range (b n)).obj _)
    (g : ∀ n, A₀ n ⟶ B₀ n) (h : ∀ n, a n ≫ f = g n ≫ b n)
    (hw : ∀ n, Weak (g n)) : Weak f := by
  let fa n := SSet.Subcomplex.toRange (a n)
  let fb n := SSet.Subcomplex.toRange (b n)
  have ea n : IsIso (fa n) := by have := ha n; infer_instance
  have eb n : IsIso (fb n) := by have := hb n; infer_instance
  let g' n := inv (fa n) ≫ g n ≫ fb n
  refine Topology.realizationWeakEquivalenceOfStages f _ _ hAm hBm hA hB g' ?_ ?_
  · intro n
    apply (cancel_epi (fa n)).mp
    simp only [g', Category.assoc, IsIso.hom_inv_id_assoc]
    change (SSet.Subcomplex.toRange (a n)) ≫ (SSet.Subcomplex.range (a n)).ι ≫ f =
      g n ≫ SSet.Subcomplex.toRange (b n) ≫ (SSet.Subcomplex.range (b n)).ι
    rw [SSet.Subcomplex.toRange_ι_assoc, SSet.Subcomplex.toRange_ι, h]
  · intro n
    exact weak_comp (weakIso (asIso (fa n)).symm)
      (weak_comp (hw n) (weakIso (asIso (fb n))))

private lemma spineChart_natural {P Q : LeftModule X} (f : OverMap P Q) (j : ℕ) :
    f.map.app (op ⦋j⦌) ≫ Q.spineChart j =
      P.spineChart j ≫ (segalTarget X j ◁ f.map.app (op ⦋0⦌)) := by
  unfold BarModuleDiagram.spineChart BarModuleDiagram.chart
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerLeft_fst, whiskerRight_fst, lift_fst_assoc]
    have h := f.app_over (op ⦋j⦌)
    rw [NatTrans.id_app, Category.comp_id] at h
    rw [← Category.assoc, h]
  · simp only [Category.assoc, whiskerLeft_snd, whiskerRight_snd, lift_snd]
    exact f.app_vertex _

private lemma finiteStage_segal (hS : ∀ n, (S.stages n).IsSegal)
    (h : ∀ n i, Weak ((S.incoming n).map.app i)) (n : ℕ) :
    (asModule (stageObject S n)).IsSegal := by
  intro j
  let f := fromOver (lastIn S n)
  have H := spineChart_natural f j
  apply weak_cancel_left (levelLastIn_weak S h n (op ⦋j⦌))
  change Weak (f.map.app (op ⦋j⦌) ≫ _)
  rw [H]
  exact weak_comp (hS n j) (Topology.realizationWeakEquivalenceOfProduct
    (𝟙 (segalTarget X j)) (f.map.app (op ⦋0⦌)) (weakId _) (levelLastIn_weak S h n _))

theorem moduleTelescope_isSegal (hS : ∀ n, (S.stages n).IsSegal)
    (h : ∀ n i, Weak ((S.incoming n).map.app i)) : (moduleTelescope S).module.IsSegal := by
  intro j
  let V n := asModule (stageObject S n)
  let A := rowCocone S (op ⦋j⦌)
  let B := rowCocone S (op ⦋0⦌)
  let K := segalTarget X j
  refine weakOfRanges ((moduleTelescope S).module.spineChart j) (fun n ↦ A.ι.app n)
    (fun n ↦ K ◁ B.ι.app n) (rowLeg_mono S _) (fun n ↦ ?_)
    (range_increasing A) ?_ ?_ ?_ (fun n ↦ (V n).spineChart j) ?_ ?_
  · have := rowLeg_mono S (op ⦋0⦌) n
    exact tensorRightLeg_mono K (B.ι.app n)
  · intro n m hnm d x hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨z, hz⟩ := (range_increasing B hnm d) (show x.2 ∈
      (SSet.Subcomplex.range (B.ι.app n)).obj d from
        ⟨y.2, congrArg Prod.snd hy⟩)
    exact ⟨(x.1, z), Prod.ext rfl hz⟩
  · intro d x
    exact rowLeg_surjective S _ _ x
  · intro d x
    obtain ⟨n, y, hy⟩ := rowLeg_surjective S (op ⦋0⦌) _ x.2
    exact ⟨n, (x.1, y), Prod.ext rfl hy⟩
  · intro n
    exact spineChart_natural (fromOver (stageLeg S n)) j
  · exact fun n ↦ finiteStage_segal S hS h n j


open TopologyModelSpec (bisimplicialDiagonal kification)
open TopologyBisimplicialSpec (simplicialSpaceRealization)
open DerivedBarSegalComparisonSpec (kRealization)
open private compactlyGenerated_prod_of_compact from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
open private continuous_fromKification from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models

private def chartIso (D : SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (i : SimplexCategoryᵒᵖ) (j : SimplexCategory) :
    kProd ((D ⋙ kRealization).obj i) (simplex.obj j) ≅
      TopCat.of ((D ⋙ realization).obj i × simplex.obj j) := by
  let A := (D ⋙ realization).obj i
  let B := simplex.obj j
  let P := TopCat.of (A × B)
  let Q := kProd (kification A) B
  let : CompactlyGeneratedSpace A := Topology.compactlyGeneratedRealization _
  let : T2Space (Convexity.StdSimplex ℝ (Fin (j.len + 1))) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let e : B ≃ₜ Convexity.StdSimplex ℝ (Fin (j.len + 1)) := Homeomorph.ulift
  let : T2Space B := e.isEmbedding.t2Space
  let : CompactSpace B := e.symm.compactSpace
  let : CompactlyGeneratedSpace P := compactlyGenerated_prod_of_compact
  let f : Q ⟶ P := @TopCat.ofHom _ _ Q.str P.str ⟨id,
    (((continuous_fromKification A).comp continuous_fst).prodMk continuous_snd).comp
      (continuous_fromKification (TopCat.of (kification A × B)))⟩
  let g : P ⟶ Q := @TopCat.ofHom _ _ P.str Q.str ⟨id, by
    apply (Topology.compactlyGeneratedProductContinuity P (kification A) B id).mpr
    exact ⟨(Topology.kificationContinuity P A Prod.fst).mpr continuous_fst, continuous_snd⟩⟩
  exact ⟨f, g, by ext x : 1; rfl, by ext x : 1; rfl⟩

private def iteratedIso (D : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    realize (D ⋙ kRealization) ≅ simplicialSpaceRealization.obj (D ⋙ realization) :=
  (coendFunctor _ _).mapIso
    (NatIso.ofComponents (fun n ↦
      NatIso.ofComponents (chartIso D n) (by
        intro m m' g
        ext p : 1
        change (p.1, simplex.map g p.2) = ((D ⋙ realization).map (𝟙 n) p.1, simplex.map g p.2)
        exact congrArg (fun f : (D ⋙ realization).obj n ⟶ _ ↦ (f p.1, simplex.map g p.2))
          ((D ⋙ realization).map_id n).symm)) (by
      intro n n' g
      ext m p : 2
      change ((D ⋙ realization).map g p.1, p.2) =
        ((D ⋙ realization).map g p.1, simplex.map (𝟙 m) p.2)
      exact congrArg (fun f : simplex.obj m ⟶ _ ↦ ((D ⋙ realization).map g p.1, f p.2))
        (simplex.map_id m).symm))

private abbrev diagonalRows : (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} :=
  Functor.uncurry ⋙ bisimplicialDiagonal

private def moduleDiagonalIso (D : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    realize (D ⋙ kRealization) ≅ realization.obj (diagonalRows.obj D) := by
  let e := Classical.choose Topology.diagonalIteratedComparison.{u}
  exact iteratedIso D ≪≫
    simplicialSpaceRealization.mapIso (Functor.isoWhiskerRight (Functor.currying.unitIso.app D)
      realization) ≪≫ (e.app (Functor.uncurry.obj D)).symm

private lemma contractible_congr {A B : TopCat.{u}} (e : A ≅ B) :
    Contractible A ↔ Contractible B := by
  have hA : Contractible A ↔ ContractibleSpace A := by
    rw [contractible_iff_id_nullhomotopic]
    exact ⟨fun ⟨a, h⟩ ↦ ⟨a, h.symm⟩, fun ⟨a, h⟩ ↦ ⟨a, h.symm⟩⟩
  have hB : Contractible B ↔ ContractibleSpace B := by
    rw [contractible_iff_id_nullhomotopic]
    exact ⟨fun ⟨a, h⟩ ↦ ⟨a, h.symm⟩, fun ⟨a, h⟩ ↦ ⟨a, h.symm⟩⟩
  rw [hA, hB]
  exact (TopCat.homeoOfIso e).contractibleSpace_iff

private lemma weakSSet_of_contractible {A B : SSet.{u}} (f : A ⟶ B)
    (hA : Contractible (realization.obj A)) (hB : Contractible (realization.obj B)) :
    Weak f := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  let g := ContinuousMap.const (realization.obj B) a
  let F := (realization.map f).hom
  have h₁ : (g.comp F).Homotopic (ContinuousMap.id _) := ha
  have h₂ : (F.comp g).Homotopic (ContinuousMap.id _) := by
    have h := hb.comp (.refl (ContinuousMap.const (realization.obj B) (F a)))
    exact h.symm.trans hb
  exact weakEquivalence_of_homotopyInverse _ ⟨g, h₁, h₂⟩

private lemma contractible_of_weakSSet {A B : SSet.{u}} (f : A ⟶ B)
    (hf : Weak f) (hB : Contractible (realization.obj B)) : Contractible (realization.obj A) := by
  obtain ⟨g, h₁, _⟩ := Topology.realizationWhitehead _ hf
  obtain ⟨b, hb⟩ := hB
  refine ⟨g b, ?_⟩
  have h := (ContinuousMap.Homotopic.refl g).comp
    (hb.comp (.refl (realization.map f).hom))
  exact (show (ContinuousMap.const _ (g b)).Homotopic (g.comp (realization.map f).hom) by
    simpa only [ContinuousMap.id_comp, ContinuousMap.const_comp, ContinuousMap.comp_const]
      using h).trans h₁

theorem moduleTelescope_contractible
    (h : ∀ n i, Weak ((S.incoming n).map.app i))
    (hS : ∀ n, Contractible (realizedModule (S.stages n))) :
    Contractible (realizedModule (moduleTelescope S).module) := by
  let D := partialDiagram S ⋙ Over.forget X.rows ⋙ diagonalRows
  let A := (Over.forget X.rows ⋙ diagonalRows).mapCocone (colimit.cocone (partialDiagram S))
  let K : SSet.{u} := Δ[0]
  let top := SSet.stdSimplex.isTerminalObj₀.{u}
  have hK : Contractible (realization.obj K) := by
    have : Unique (realization.obj K) := inferInstanceAs (Unique |(Δ[0] : SSet.{u})|)
    obtain ⟨p, hp⟩ := id_nullhomotopic (realization.obj K)
    exact ⟨p, hp.symm⟩
  have hw n : Weak (diagonalRows.map (lastIn S n).left) := by
    apply Topology.bisimplicialWeakEquivalence (Functor.uncurry.map (lastIn S n).left)
    left
    intro i
    let E := (Functor.currying (C := SimplexCategoryᵒᵖ) (D := SimplexCategoryᵒᵖ)
      (E := Type u)).unitIso
    change Weak ((Functor.curry.map (Functor.uncurry.map (lastIn S n).left)).app i)
    have he := congrArg (fun (f : (S.stages n).rows ⟶ _) ↦ f.app i)
      (E.hom.naturality (lastIn S n).left)
    change (lastIn S n).left.app i ≫ (E.hom.app (stageObject S n).left).app i =
      (E.hom.app (S.stages n).rows).app i ≫ _ at he
    exact weak_cancel_left (weakIso ((E.app (S.stages n).rows).app i))
      (he ▸ weak_comp (levelLastIn_weak S h n i)
        (weakIso ((E.app (stageObject S n).left).app i)))
  have hD n : Weak (top.from (D.obj n)) := by
    let f := diagonalRows.map (lastIn S n).left
    have hf : Weak (f ≫ top.from (D.obj n)) := weakSSet_of_contractible _
      ((contractible_congr (moduleDiagonalIso (S.stages n).rows)).mp (hS n)) hK
    exact weak_cancel_left (hw n) hf
  apply (contractible_congr (moduleDiagonalIso (moduleTelescope S).module.rows)).mpr
  apply contractible_of_weakSSet (top.from A.pt) _ hK
  refine weakOfRanges (top.from A.pt) (fun n ↦ A.ι.app n) (fun _ ↦ 𝟙 K)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun n ↦ top.from (D.obj n)) (fun n ↦ top.hom_ext _ _) hD
  · intro n
    rw [NatTrans.mono_iff_mono_app]
    intro j
    exact (NatTrans.mono_iff_mono_app _).mp (rowLeg_mono S j n) j
  · intro n
    infer_instance
  · exact range_increasing A
  · exact monotone_const
  · intro j x
    exact rowLeg_surjective S _ _ x
  · intro j x
    exact ⟨0, x, rfl⟩


private abbrev IntModule := ModuleCat.{u} ℤ

/-- Exactness of filtered colimits compares the actual homology legs of the short
complex colimit with the colimit legs of its homology. -/
private def shortHomologyColimit {F : ℕ ⥤ ShortComplex (IntModule.{u})}
    {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((ShortComplex.homologyFunctor _).mapCocone c) := by
  let M := IntModule.{u}
  let Q := (ShortComplex.functorEquivalence ℕ M).inverse.obj F
  let ev (n : ℕ) := (evaluation ℕ M).obj n
  let L : (ℕ ⥤ M) ⥤ M := colim
  letI : HasExactColimitsOfShape ℕ M :=
    HasExactColimitsOfShape.domain_of_functor ℕ (forget₂ M AddCommGrpCat.{u})
  letI : PreservesFiniteLimits L := inferInstanceAs (PreservesFiniteLimits (colim (J := ℕ) (C := M)))
  letI : PreservesColimitsOfSize.{0,0} L := (colimConstAdj (J := ℕ) (C := M)).leftAdjoint_preservesColimits
  letI : PreservesFiniteColimits L := PreservesColimitsOfSize.preservesFiniteColimits.{0,0} L
  let h := ShortComplex.homologyFunctor M
  let s (n : ℕ) : F.obj n ≅ Q.map (ev n) :=
    ((ShortComplex.functorEquivalence ℕ M).counitIso.app F).symm.app n
  let g : F ⋙ h ≅ Q.homology :=
    NatIso.ofComponents (fun n ↦ h.mapIso (s n) ≪≫ Q.mapHomologyIso (ev n)) (by
      intro i j f
      have h₁ := ((ShortComplex.functorEquivalence ℕ M).counitIso.app F).inv.naturality f
      change F.map f ≫ (s j).hom = (s i).hom ≫ Q.mapNatTrans ((evaluation ℕ M).map f) at h₁
      have h₂ := Q.homologyMap_mapNatTrans ((evaluation ℕ M).map f)
      change h.map (F.map f) ≫ h.map (s j).hom ≫ (Q.mapHomologyIso (ev j)).hom =
        (h.map (s i).hom ≫ (Q.mapHomologyIso (ev i)).hom) ≫ Q.homology.map f
      rw [← Functor.map_comp_assoc, h₁, Functor.map_comp, Category.assoc]
      change h.map (s i).hom ≫ ShortComplex.homologyMap _ ≫ _ = _
      rw [h₂]
      simp [ev, Category.assoc])
  let cQ := ShortComplex.colimitCocone F
  let e := (ShortComplex.isColimitColimitCocone F).coconePointUniqueUpToIso hc
  let eH : (h.mapCocone cQ).pt ≅ colimit Q.homology := Q.mapHomologyIso L
  have hcQ : IsColimit (h.mapCocone cQ) := by
    let cH := (Cocone.precompose g.hom).obj (colimit.cocone Q.homology)
    have hH : IsColimit cH := (IsColimit.precomposeHomEquiv g _).2 (colimit.isColimit _)
    refine IsColimit.ofIsoColimit hH (Cocone.ext eH.symm (fun n ↦ ?_))
    let a : ev n ⟶ L := colim.ι n
    have hs : cQ.ι.app n = (s n).hom ≫ Q.mapNatTrans a := by
      ext <;> simp [cQ, ShortComplex.colimitCocone, s, Q, a, ev] <;> rfl
    change ((g.hom.app n ≫ colimit.ι Q.homology n) ≫ eH.inv) = h.map (cQ.ι.app n)
    rw [hs, Functor.map_comp]
    change _ = h.map (s n).hom ≫ ShortComplex.homologyMap _
    rw [Q.homologyMap_mapNatTrans a]
    simp [g, eH, a, Category.assoc]
  refine IsColimit.ofIsoColimit hcQ (Cocone.ext (h.mapIso e) (fun n ↦ ?_))
  change h.map (cQ.ι.app n) ≫ h.map e.hom = h.map (c.ι.app n)
  rw [← Functor.map_comp, IsColimit.comp_coconePointUniqueUpToIso_hom]

private def chainHomologyColimit
    {F : ℕ ⥤ ChainComplex (IntModule.{u}) ℤ} {c : Cocone F} (hc : IsColimit c) (k : ℤ) :
    IsColimit ((HomologicalComplex.homologyFunctor _ _ k).mapCocone c) := by
  let SC := HomologicalComplex.shortComplexFunctor (IntModule.{u}) (ComplexShape.down ℤ) k
  let c' := SC.mapCocone c
  have hc' : IsColimit c' := ShortComplex.isColimitOfIsColimitπ c'
    (isColimitOfPreserves (HomologicalComplex.eval _ _ ((ComplexShape.down ℤ).prev k)) hc)
    (isColimitOfPreserves (HomologicalComplex.eval _ _ k) hc)
    (isColimitOfPreserves (HomologicalComplex.eval _ _ ((ComplexShape.down ℤ).next k)) hc)
  exact shortHomologyColimit hc'


private def isColimitMapOfNatIso
    {J A B : Type*} [Category* J] [Category* A] [Category* B]
    {F : J ⥤ A} {c : Cocone F} {G H : A ⥤ B} (e : G ≅ H)
    (hc : IsColimit (H.mapCocone c)) : IsColimit (G.mapCocone c) := by
  let E := Functor.isoWhiskerLeft F e
  apply IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv E _).2 hc)
  exact Cocone.ext (e.symm.app c.pt) (fun n ↦ by
    change (e.hom.app (F.obj n) ≫ H.map (c.ι.app n)) ≫ e.inv.app c.pt = G.map (c.ι.app n)
    rw [← e.hom.naturality, Category.assoc]
    simp only [Functor.const_obj_obj, e.hom_inv_id_app, Category.comp_id])

open TopologyModelSpec (integralChains integralHomology)
open P202Specs.SingularChains (chainFunctor degreeEmbedding finsuppFunctor)
open private finsupp_isLeftAdjoint integralCoeffLiftIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology

private def ordinaryChainColimit {F : ℕ ⥤ TopCat.{u}} (c : Cocone F)
    (hc : IsColimit (TopCat.toSSet.mapCocone c)) :
    IsColimit (integralChains.mapCocone c) := by
  let M := IntModule.{u}
  let C := chainFunctor.{0,0,u} ℤ ℤ
  let E := degreeEmbedding 0
  let G := E.extendFunctor M
  have hC : IsColimit (C.mapCocone c) := by
    refine HomologicalComplex.isColimitOfEval _ _ (fun n ↦ ?_)
    let FF := finsuppFunctor.{0,u,u} ℤ (ULift.{u} ℤ)
    have : FF.IsLeftAdjoint := finsupp_isLeftAdjoint (ModuleCat.of ℤ (ULift.{u} ℤ))
    change IsColimit ((finsuppFunctor.{0,0,u} ℤ ℤ).mapCocone
      (((evaluation _ _).obj (op ⦋n⦌)).mapCocone (TopCat.toSSet.mapCocone c)))
    exact isColimitMapOfNatIso integralCoeffLiftIso.{u}
      (isColimitOfPreserves FF (isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) hc))
  refine HomologicalComplex.isColimitOfEval _ _ (fun k ↦ ?_)
  change IsColimit ((G ⋙ HomologicalComplex.eval _ _ k).mapCocone (C.mapCocone c))
  by_cases hk : 0 ≤ k
  · let n := k.toNat
    have hn : E.f n = k := by
      change (0 : ℤ) + (n : ℤ) = k
      exact (zero_add _).trans (Int.toNat_of_nonneg hk)
    exact isColimitMapOfNatIso (E.extendFunctorCompEvalIso M hn)
      (isColimitOfPreserves (HomologicalComplex.eval _ _ n) hC)
  · have hk' (n : ℕ) : E.f n ≠ k := by
      change (0 : ℤ) + (n : ℤ) ≠ k
      omega
    change IsColimit ((HomologicalComplex.eval _ _ k).mapCocone (G.mapCocone (C.mapCocone c)))
    refine
      { desc := fun _ ↦ 0
        fac := fun _ n ↦ ((C.obj (F.obj n)).isZero_extend_X E k hk').eq_of_src _ _
        uniq := fun _ f _ ↦ ((C.obj c.pt).isZero_extend_X E k hk').eq_of_src f _ }

private def integralHomologyColimit {F : ℕ ⥤ TopCat.{u}} (c : Cocone F)
    (hc : IsColimit (TopCat.toSSet.mapCocone c)) (k : ℤ) :
    IsColimit ((integralHomology k).mapCocone c) :=
  chainHomologyColimit (ordinaryChainColimit c hc) k


open private realizationMonoHomeomorph realizationMonoHomeomorph_apply
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
open private realizationIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison

private lemma realizedLeg_injective (i : SimplexCategoryᵒᵖ) (n : ℕ) :
    Function.Injective (kRealization.map ((rowCocone S i).ι.app n)) := by
  let f := (rowCocone S i).ι.app n
  have : Mono f := rowLeg_mono S i n
  let E := realizationMonoHomeomorph f
  intro x y h
  apply E.injective
  apply Subtype.ext
  rw [realizationMonoHomeomorph_apply, realizationMonoHomeomorph_apply]
  exact h

private lemma compactLiftsToRow (i : SimplexCategoryᵒᵖ) {T : Type*}
    [TopologicalSpace T] [CompactSpace T] (f : C(T, kRealization.obj (rowCocone S i).pt)) :
    ∃ (n : ℕ) (g : C(T, kRealization.obj ((partialDiagram S ⋙ row (X := X) i).obj n))),
      (kRealization.map ((rowCocone S i).ι.app n)).hom.comp g = f := by
  let c := rowCocone S i
  let f' := (realizationIso c.pt).hom.hom.comp f
  obtain ⟨n, hn⟩ := Topology.compactSubsetOfRealization_in_stage
    (fun n ↦ SSet.Subcomplex.range (c.ι.app n)) (range_increasing c)
    (fun j x ↦ rowLeg_surjective S i (op ⦋j⦌) x)
    (Set.range f') (isCompact_range f'.continuous)
  let ι := c.ι.app n
  have : Mono ι := rowLeg_mono S i n
  let a := SSet.Subcomplex.toRange ι
  let A := SSet.Subcomplex.range ι
  let e := (Topology.realizationSubcomplexClosedEmbedding A).isEmbedding.toHomeomorph
  let g₀ : C(T, Set.range (realization.map A.ι)) :=
    ⟨fun t ↦ ⟨f' t, hn (Set.mem_range_self _)⟩, f'.continuous.subtype_mk _⟩
  let g₁ : C(T, realization.obj (A : SSet)) :=
    (e.symm : C(_, _)).comp g₀
  let g := (realizationIso _).inv.hom.comp ((realization.map (inv a)).hom.comp g₁)
  refine ⟨n, g, ?_⟩
  ext t
  have ht := congrArg Subtype.val (e.apply_symm_apply (g₀ t))
  have he : inv a ≫ ι = A.ι := IsIso.inv_hom_id_assoc a A.ι
  have hs : realization.map (inv a) ≫ realization.map ι = realization.map A.ι := by
    rw [← realization.map_comp, he]
  exact (CategoryTheory.congr_fun hs (g₁ t)).trans ht

private abbrev zeroFunctor : Slice X ⥤ TopCat.{u} :=
  row (op ⦋0⦌) ⋙ kRealization

private def fiberFunctor (b : firstBase X) : Slice X ⥤ TopCat.{u} where
  obj V := firstFiber (asModule V) b
  map f := firstFiberMap (fromOver f) b
  map_id V := by
    ext p : 1
    apply Subtype.ext
    apply Prod.ext
    · change kRealization.map (𝟙 (V.left.obj (op ⦋1⦌))) p.val.1 = p.val.1
      rw [kRealization.map_id]
      rfl
    · rfl
  map_comp f g := by
    ext p : 1
    apply Subtype.ext
    apply Prod.ext
    · change kRealization.map (f.left.app (op ⦋1⦌) ≫ g.left.app (op ⦋1⦌)) p.val.1 =
        kRealization.map (g.left.app (op ⦋1⦌)) (kRealization.map (f.left.app (op ⦋1⦌)) p.val.1)
      rw [kRealization.map_comp]
      rfl
    · rfl

private lemma compactLiftsToFiber (b : firstBase X) {T : Type*}
    [TopologicalSpace T] [CompactSpace T]
    (f : C(T, (fiberFunctor b).obj (output S))) :
    ∃ (n : ℕ) (g : C(T, (fiberFunctor b).obj (stageObject S n))),
      ((fiberFunctor b).map (stageLeg S n)).hom.comp g = f := by
  let u : C(T, kRealization.obj (rowCocone S (op ⦋1⦌)).pt) :=
    ⟨fun t ↦ (f t).val.1, continuous_fst.comp (continuous_subtype_val.comp f.continuous)⟩
  obtain ⟨n, v, hv⟩ := compactLiftsToRow S (op ⦋1⦌) u
  let P := asModule (stageObject S n)
  let Q := asModule (output S)
  let a := fromOver (stageLeg S n)
  let v₁ : C(T, _) := ⟨fun t ↦ (f t).val.2,
    continuous_snd.comp (continuous_subtype_val.comp f.continuous)⟩
  have he (t : T) : P.realizedAugmentation.app (op ⦋1⦌) (v t) =
      Q.realizedAugmentation.app (op ⦋1⦌) (u t) := by
    have h := a.realizedMap_app_over (op ⦋1⦌)
    change a.realizedMap.app (op ⦋1⦌) ≫ Q.realizedAugmentation.app (op ⦋1⦌) =
      P.realizedAugmentation.app (op ⦋1⦌) ≫ kRealization.map (𝟙 (X.rows.obj (op ⦋1⦌))) at h
    rw [kRealization.map_id] at h
    have ht := DFunLike.congr_fun hv t
    exact (CategoryTheory.congr_fun h (v t)).symm.trans
      (congrArg (Q.realizedAugmentation.app (op ⦋1⦌)) ht)
  let g : C(T, (fiberFunctor b).obj (stageObject S n)) :=
    ⟨fun t ↦ ⟨(v t, v₁ t), (f t).property.1.trans (he t).symm, (f t).property.2⟩,
      (v.continuous.prodMk v₁.continuous).subtype_mk _⟩
  refine ⟨n, g, ?_⟩
  ext t
  exact Subtype.ext (Prod.ext (DFunLike.congr_fun hv t) rfl)

private def singularColimitOfCompactLifts {D : ℕ ⥤ TopCat.{u}} (c : Cocone D)
    (hinj : ∀ n, Function.Injective (c.ι.app n))
    (hlift : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (f : C(T, c.pt)),
      ∃ (n : ℕ) (g : C(T, D.obj n)), (c.ι.app n).hom.comp g = f) :
    IsColimit (TopCat.toSSet.mapCocone c) := by
  apply evaluationJointlyReflectsColimits
  intro i
  let c' := ((evaluation _ _).obj i).mapCocone (TopCat.toSSet.mapCocone c)
  have hleg (n : ℕ) (x : (TopCat.toSSet.obj (D.obj n)).obj i) :
      (c.pt.toSSetObjEquiv i) (c'.ι.app n x) =
        (c.ι.app n).hom.comp ((D.obj n).toSSetObjEquiv i x) := rfl
  refine Types.FilteredColimit.isColimitOf' _ c' (fun x ↦ ?_) (fun n x y he ↦ ?_)
  · obtain ⟨n, g, hg⟩ := hlift _ (c.pt.toSSetObjEquiv i x)
    refine ⟨n, ((D.obj n).toSSetObjEquiv i).symm g, (c.pt.toSSetObjEquiv i).injective ?_⟩
    rw [hleg, Equiv.apply_symm_apply, hg]
  · have he' := congrArg (c.pt.toSSetObjEquiv i) he
    rw [hleg, hleg] at he'
    have hxy : x = y := by
      apply ((D.obj n).toSSetObjEquiv i).injective
      ext t
      exact hinj n (DFunLike.congr_fun he' t)
    exact ⟨n, 𝟙 n, congrArg _ hxy⟩

private def evaluationCocone (G : Slice X ⥤ TopCat.{u}) :=
  G.mapCocone (colimit.cocone (partialDiagram S))

private def zeroEvaluationHomologyColimit (k : ℤ) :
    IsColimit ((integralHomology k).mapCocone (evaluationCocone S zeroFunctor)) := by
  apply integralHomologyColimit
  exact singularColimitOfCompactLifts _ (realizedLeg_injective S (op ⦋0⦌))
    (fun _ _ _ f ↦ compactLiftsToRow S (op ⦋0⦌) f)

private def fiberEvaluationHomologyColimit (b : firstBase X) (k : ℤ) :
    IsColimit ((integralHomology k).mapCocone (evaluationCocone S (fiberFunctor b))) := by
  apply integralHomologyColimit
  refine singularColimitOfCompactLifts _ (fun n p q h ↦ ?_)
    (fun _ _ _ f ↦ compactLiftsToFiber S b f)
  apply Subtype.ext
  have h₁ := congrArg Subtype.val h
  change (kRealization.map ((rowCocone S (op ⦋1⦌)).ι.app n) p.val.1, p.val.2) =
    (kRealization.map ((rowCocone S (op ⦋1⦌)).ι.app n) q.val.1, q.val.2) at h₁
  exact Prod.ext (realizedLeg_injective S (op ⦋1⦌) n (congrArg Prod.fst h₁))
    (congrArg (fun v : (kRealization.obj (rowCocone S (op ⦋1⦌)).pt) × C(unitInterval, firstBase X) ↦ v.2) h₁)


open scoped unitInterval
open private exists_realizationCylinderIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private abbrev finiteBridge (n : ℕ) : overCylinder (S.bridges n) ⟶ stageObject S (n + 1) :=
  cylinderIn S n ≫ pushout.inl (openEnd S n) (toOver (S.incoming n) ≫ lastIn S n)

private lemma finiteBridge_zero (n : ℕ) :
    overEndZero (S.bridges n) ≫ finiteBridge S n =
      toOver (S.incoming n) ≫ lastIn S n ≫ step S n := by
  have := pushout.condition (f := openEnd S n) (g := toOver (S.incoming n) ≫ lastIn S n)
  exact ((Category.assoc _ _ _).symm.trans this).trans (Category.assoc _ _ _)

private lemma finiteBridge_one (n : ℕ) :
    overEndOne (S.bridges n) ≫ finiteBridge S n = toOver (S.outgoing n) ≫ lastIn S (n + 1) := by
  rw [← Category.assoc, pushout.condition, Category.assoc]
  rfl

private lemma realized_finiteBridge (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    ∃ H : C(I × kRealization.obj ((S.bridges n).rows.obj i),
        kRealization.obj ((stageObject S (n + 1)).left.obj i)),
      (∀ a, H (0, a) = kRealization.map
        ((toOver (S.incoming n) ≫ lastIn S n ≫ step S n).left.app i) a) ∧
      (∀ a, H (1, a) = kRealization.map
        ((toOver (S.outgoing n) ≫ lastIn S (n + 1)).left.app i) a) ∧
      (∀ t a, kRealization.map ((stageObject S (n + 1)).hom.app i) (H (t, a)) =
        kRealization.map ((S.bridges n).augmentation.app i) a) := by
  let A := (S.bridges n).rows.obj i
  let B := (stageObject S (n + 1)).left.obj i
  let h : A ⊗ Δ[1] ⟶ B := (finiteBridge S n).left.app i
  obtain ⟨e, h₀, h₁, hπ⟩ := exists_realizationCylinderIso A
  let H₀ : C(I × kRealization.obj A, TopCat.of (realization.obj A × I)) :=
    ⟨fun p ↦ ((realizationIso A).hom p.2, p.1),
      ((realizationIso A).hom.hom.continuous.comp continuous_snd).prodMk continuous_fst⟩
  let H : C(I × kRealization.obj A, kRealization.obj B) :=
    (kRealization.map h).hom.comp
      ((realizationIso (A ⊗ Δ[1])).inv.hom.comp (e.inv.hom.comp H₀))
  have hstart (x : kRealization.obj A) :
      e.inv (H₀ (0, x)) = realization.map (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) x := by
    apply (TopCat.homeoOfIso e).injective
    exact (e.inv_hom_id_apply _).trans (CategoryTheory.congr_fun h₀ x).symm
  have hend (x : kRealization.obj A) :
      e.inv (H₀ (1, x)) = realization.map (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) x := by
    apply (TopCat.homeoOfIso e).injective
    exact (e.inv_hom_id_apply _).trans (CategoryTheory.congr_fun h₁ x).symm
  have hproj (t : I) (x : kRealization.obj A) :
      (kRealization.map (fst A Δ[1])) (e.inv (H₀ (t, x))) = x :=
    (CategoryTheory.congr_fun hπ (e.inv (H₀ (t, x)))).symm.trans
      (congrArg Prod.fst (e.inv_hom_id_apply _))
  have ha₀ : (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ≫ h =
      (toOver (S.incoming n) ≫ lastIn S n ≫ step S n).left.app i :=
    congrArg (fun (f : asOver (S.bridges n) ⟶ stageObject S (n + 1)) ↦ f.left.app i)
      (finiteBridge_zero S n)
  have ha₁ : (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≫ h =
      (toOver (S.outgoing n) ≫ lastIn S (n + 1)).left.app i :=
    congrArg (fun (f : asOver (S.bridges n) ⟶ stageObject S (n + 1)) ↦ f.left.app i)
      (finiteBridge_one S n)
  have hap : h ≫ (stageObject S (n + 1)).hom.app i =
      fst A Δ[1] ≫ (S.bridges n).augmentation.app i :=
    congrArg (fun (f : (overCylinder (S.bridges n)).left ⟶ X.rows) ↦ f.app i)
      (Over.w (finiteBridge S n))
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x
    have hx := congrArg (fun y ↦ kRealization.map h y) (hstart x)
    change H (0, x) = (kRealization.map SSet.ι₀ ≫ kRealization.map h) x at hx
    rw [← kRealization.map_comp, ha₀] at hx
    exact hx
  · intro x
    have hx := congrArg (fun y ↦ kRealization.map h y) (hend x)
    change H (1, x) = (kRealization.map SSet.ι₁ ≫ kRealization.map h) x at hx
    rw [← kRealization.map_comp, ha₁] at hx
    exact hx
  · intro t x
    let y := e.inv (H₀ (t, x))
    change kRealization.map ((stageObject S (n + 1)).hom.app i) (kRealization.map h y) = _
    have hw := CategoryTheory.congr_fun (kRealization.congr_map hap) y
    simp only [kRealization.map_comp, TopCat.comp_app] at hw
    rw [hw, hproj]

private theorem zeroHomologyIsoOfWeak {P Q : Slice X} (f : P ⟶ Q)
    (hf : Weak (f.left.app (op ⦋0⦌))) (k : ℤ) :
    IsIso (((zeroFunctor (X := X)) ⋙ integralHomology k).map f) := by
  let A := P.left.obj (op ⦋0⦌)
  let B := Q.left.obj (op ⦋0⦌)
  let a := f.left.app (op ⦋0⦌)
  obtain ⟨r, h₁, h₂⟩ := Topology.realizationWhitehead _ hf
  have h := (P202.PrismHomotopy.homologyIso ℤ ℤ (realization.map a) (TopCat.ofHom r)
    h₁.some h₂.some k).1
  have he : kRealization.map a = (realizationIso A).hom ≫ realization.map a ≫
      (realizationIso B).inv := by ext x : 1; rfl
  change IsIso ((integralHomology k).map (kRealization.map a))
  rw [he, (integralHomology k).map_comp, (integralHomology k).map_comp]
  infer_instance

private lemma zeroHomologySpan (n : ℕ) (k : ℤ) :
    (zeroFunctor ⋙ integralHomology k).map (toOver (S.incoming n) ≫ lastIn S n ≫ step S n) =
      (zeroFunctor ⋙ integralHomology k).map (toOver (S.outgoing n) ≫ lastIn S (n + 1)) := by
  obtain ⟨H, h₀, h₁, _⟩ := realized_finiteBridge S n (op ⦋0⦌)
  let a := zeroFunctor.map (toOver (S.incoming n) ≫ lastIn S n ≫ step S n)
  let c := zeroFunctor.map (toOver (S.outgoing n) ≫ lastIn S (n + 1))
  let K : TopCat.Homotopy a c := ⟨H, h₀, h₁⟩
  exact (P202.PrismHomotopy.homology ℤ ℤ K k).1

private lemma fiberHomologySpan (b : firstBase X) (n : ℕ) (k : ℤ) :
    (fiberFunctor b ⋙ integralHomology k).map (toOver (S.incoming n) ≫ lastIn S n ≫ step S n) =
      (fiberFunctor b ⋙ integralHomology k).map (toOver (S.outgoing n) ≫ lastIn S (n + 1)) := by
  obtain ⟨H, h₀, h₁, hp⟩ := realized_finiteBridge S n (op ⦋1⦌)
  let T := I × (fiberFunctor b).obj (asOver (S.bridges n))
  let g : C(T, (fiberFunctor b).obj (stageObject S (n + 1))) :=
    ⟨fun p ↦ ⟨(H (p.1, p.2.val.1), p.2.val.2),
        p.2.property.1.trans (hp p.1 p.2.val.1).symm, p.2.property.2⟩, by
      apply Continuous.subtype_mk
      exact (H.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩
  let a := (fiberFunctor b).map (toOver (S.incoming n) ≫ lastIn S n ≫ step S n)
  let c := (fiberFunctor b).map (toOver (S.outgoing n) ≫ lastIn S (n + 1))
  let K : TopCat.Homotopy a c :=
    ⟨g, fun p ↦ Subtype.ext (Prod.ext (h₀ p.val.1) rfl),
      fun p ↦ Subtype.ext (Prod.ext (h₁ p.val.1) rfl)⟩
  exact (P202.PrismHomotopy.homology ℤ ℤ K k).1


/-- Transfer a colimit on the finite portions of the telescope along the
homology isomorphisms from the final vertices of those portions. -/
private def comparisonOfPartialStages (G : Slice X ⥤ TopCat.{u}) (k : ℤ)
    (hi : ∀ n, IsIso ((G ⋙ integralHomology k).map (toOver (S.incoming n))))
    (he : ∀ n, IsIso ((G ⋙ integralHomology k).map (lastIn S n)))
    (hs : ∀ n, (G ⋙ integralHomology k).map (toOver (S.incoming n) ≫ lastIn S n ≫ step S n) =
      (G ⋙ integralHomology k).map (toOver (S.outgoing n) ≫ lastIn S (n + 1)))
    (hc : IsColimit ((integralHomology k).mapCocone (evaluationCocone S G))) :
    HomologyComparison (moduleTelescope S) k (fun P ↦ G.obj (asOver P))
      (fun f ↦ G.map (toOver f)) := by
  let H := G ⋙ integralHomology k
  let E n := H.map (lastIn S n)
  have hE (n : ℕ) : IsIso (E n) := he n
  let t n := E n ≫ H.map (step S n) ≫ inv (E (n + 1))
  let α : Functor.ofSequence t ⟶ partialDiagram S ⋙ H :=
    NatTrans.ofSequence E (by
      intro n
      change (Functor.ofSequence t).map (homOfLE (n.le_add_right 1)) ≫ E (n + 1) =
        E n ≫ H.map ((partialDiagram S).map (homOfLE (n.le_add_right 1)))
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
      simp only [t, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  have hα (n : ℕ) : IsIso (α.app n) := hE n
  have : IsIso α := NatIso.isIso_of_isIso_app α
  let c := H.mapCocone (colimit.cocone (partialDiagram S))
  let c' := (Cocone.precompose α).obj c
  refine ⟨t, hi, ?_, c'.ι, ?_, ?_⟩
  · intro n
    change H.map (toOver (S.incoming n)) ≫ t n = H.map (toOver (S.outgoing n))
    apply (cancel_mono (E (n + 1))).mp
    simp only [t, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have h : H.map (toOver (S.incoming n) ≫ lastIn S n ≫ step S n) =
      H.map (toOver (S.outgoing n) ≫ lastIn S (n + 1)) := hs n
    simpa only [E, H.map_comp, Category.assoc] using h
  · intro n
    change E n ≫ H.map (stageLeg S n) = H.map (lastIn S n ≫ stageLeg S n)
    exact (H.map_comp _ _).symm
  · exact (IsColimit.precomposeHomEquiv (asIso α) c).2 hc

private def zeroComparison (k : ℤ) (h : ∀ n i, Weak ((S.incoming n).map.app i)) :
    HomologyComparison (moduleTelescope S) k zeroSpace (fun f ↦ zeroMap f) :=
  comparisonOfPartialStages S zeroFunctor k
    (fun n ↦ zeroHomologyIsoOfWeak _ (h n _) k)
    (fun n ↦ zeroHomologyIsoOfWeak _ (levelLastIn_weak S h n _) k)
    (fun n ↦ zeroHomologySpan S n k) (zeroEvaluationHomologyColimit S k)

private theorem fiberVertex_naturality {P Q : LeftModule X} (f : OverMap P Q)
    (b : firstBase X) (i : Fin 2) :
    firstFiberMap f b ≫ fiberVertex Q b i = fiberVertex P b i ≫ zeroMap f := by
  ext x : 1
  have h := CategoryTheory.congr_fun (kRealization.congr_map (f.app_vertex i)) x.val.1
  simp only [kRealization.map_comp, TopCat.comp_app] at h
  exact h

private theorem vertexTransition_naturality {k : ℤ} {b : firstBase X}
    (Z : HomologyComparison (moduleTelescope S) k zeroSpace (fun f ↦ zeroMap f))
    (F : HomologyComparison (moduleTelescope S) k (fun P ↦ firstFiber P b)
      (fun f ↦ firstFiberMap f b))
    (i : Fin 2) (n : ℕ) :
    F.transition n ≫ (integralHomology k).map (fiberVertex (S.stages (n + 1)) b i) =
      (integralHomology k).map (fiberVertex (S.stages n) b i) ≫ Z.transition n := by
  let H := integralHomology k
  have : IsIso (H.map (firstFiberMap (S.incoming n) b)) := F.incomingIso n
  apply (cancel_epi (H.map (firstFiberMap (S.incoming n) b))).mp
  have Hf {P Q : LeftModule X} (f : OverMap P Q) :
      H.map (firstFiberMap f b) ≫ H.map (fiberVertex Q b i) =
        H.map (fiberVertex P b i) ≫ H.map (zeroMap f) := by
    rw [← H.map_comp, fiberVertex_naturality, H.map_comp]
  change H.map (firstFiberMap (S.incoming n) b) ≫
    F.transition n ≫ H.map (fiberVertex (S.stages (n + 1)) b i) =
    H.map (firstFiberMap (S.incoming n) b) ≫
      H.map (fiberVertex (S.stages n) b i) ≫ Z.transition n
  rw [← Category.assoc, F.transition_eq, Hf (S.outgoing n),
    ← Category.assoc, Hf (S.incoming n), Category.assoc, Z.transition_eq]

private def fiberComparisonOfIsomorphisms (k : ℤ) (b : firstBase X)
    (hi : ∀ n, IsIso ((fiberFunctor b ⋙ integralHomology k).map (toOver (S.incoming n))))
    (he : ∀ n, IsIso ((fiberFunctor b ⋙ integralHomology k).map (lastIn S n))) :
    HomologyComparison (moduleTelescope S) k (fun P ↦ firstFiber P b)
      (fun f ↦ firstFiberMap f b) :=
  comparisonOfPartialStages S (fiberFunctor b) k hi he
    (fun n ↦ fiberHomologySpan S b n k) (fiberEvaluationHomologyColimit S b k)


open TopologyModelSpec (HomotopyFiber fiberMap)
open private realizationMono_deformation cylinderProjection cylinderSource_projection
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private abbrev fiberSpace {A Z : TopCat.{u}} (p : A ⟶ Z) (z : Z) : TopCat.{u} :=
  @TopCat.of (HomotopyFiber p.hom z) (TopologyModelSpec.instTopologicalSpaceHomotopyFiber p.hom z)

private def fixedBaseFiberMap {A B Z : TopCat.{u}} {p : A ⟶ Z} {q : B ⟶ Z}
    (f : A ⟶ B) (hf : f ≫ q = p) (z : Z) : fiberSpace p z ⟶ fiberSpace q z :=
  @TopCat.ofHom (fiberSpace p z) (fiberSpace q z) (fiberSpace p z).str (fiberSpace q z).str
    (fiberMap f.hom (ContinuousMap.id Z) (ContinuousMap.ext fun x ↦ (CategoryTheory.congr_fun hf x).symm) z)

/-- Move the source of a path by the deformation, running back along the
deformation before traversing the original path. The inserted time grows
continuously from zero to one half. -/
private def deformingPath {B Z : TopCat.{u}} (q : B ⟶ Z) {z : Z}
    (H : C(B × I, B)) (h₀ : ∀ b, H (b, 0) = b) :
    C(I × fiberSpace q z, C(I, Z)) := by
  let T := I × fiberSpace q z
  let a : T × I → ℝ := fun p ↦ (p.1.1 : ℝ) / 2
  let b : T × I → ℝ := fun p ↦ p.2
  have ha : Continuous a := by dsimp [a, T]; fun_prop
  have hb : Continuous b := continuous_subtype_val.comp continuous_snd
  let c := fun p : T × I ↦ Set.projIcc 0 1 zero_le_one (2 * (a p - b p))
  let d := fun p : T × I ↦ Set.projIcc 0 1 zero_le_one ((b p - a p) / (1 - a p))
  have hc : Continuous c := continuous_projIcc.comp (continuous_const.mul (ha.sub hb))
  have hd : Continuous d := continuous_projIcc.comp ((hb.sub ha).div (continuous_const.sub ha)
    (fun p ↦ by dsimp [a]; have hp := unitInterval.le_one p.1.1; linarith))
  refine (⟨fun p : T × I ↦ if b p ≤ a p then q (H (p.1.2.val.1, c p)) else p.1.2.val.2 (d p),
    Continuous.if_le ?_ ?_ hb ha ?_⟩ : C(T × I, Z)).curry
  · exact q.hom.continuous.comp (H.continuous.comp
      ((continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk hc))
  · exact continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk hd)
  · intro p hp
    have hc0 : c p = 0 := by
      dsimp [c]
      rw [hp, sub_self, mul_zero]
      exact Set.projIcc_val zero_le_one (0 : I)
    have hd0 : d p = 0 := by
      dsimp [d]
      rw [hp, sub_self, zero_div]
      exact Set.projIcc_val zero_le_one (0 : I)
    rw [hc0, hd0, h₀]
    exact p.1.2.property.1.symm

private theorem deformingPath_source {B Z : TopCat.{u}} (q : B ⟶ Z) {z : Z}
    (H : C(B × I, B)) (h₀ : ∀ b, H (b, 0) = b) (t : I) (x : fiberSpace q z) :
    deformingPath q H h₀ (t, x) 0 = q (H (x.val.1, t)) := by
  change (if (0 : ℝ) ≤ (t : ℝ) / 2 then
    q (H (x.val.1, Set.projIcc 0 1 zero_le_one (2 * ((t : ℝ) / 2 - 0)))) else _) = _
  rw [ite_eq_left (div_nonneg (unitInterval.nonneg t) (by norm_num)), sub_zero, show 2 * ((t : ℝ) / 2) = t by ring]
  rw [Set.projIcc_val]

private theorem deformingPath_target {B Z : TopCat.{u}} (q : B ⟶ Z) {z : Z}
    (H : C(B × I, B)) (h₀ : ∀ b, H (b, 0) = b) (t : I) (x : fiberSpace q z) :
    deformingPath q H h₀ (t, x) 1 = z := by
  have ht : (t : ℝ) / 2 < 1 := by have := unitInterval.le_one t; linarith
  change (if (1 : ℝ) ≤ (t : ℝ) / 2 then _ else
    x.val.2 (Set.projIcc 0 1 zero_le_one ((1 - (t : ℝ) / 2) / (1 - (t : ℝ) / 2)))) = _
  rw [ite_eq_right (not_le.mpr ht), div_self (sub_ne_zero.mpr ht.ne.symm),
    show Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) from Set.projIcc_val zero_le_one (1 : I)]
  exact x.property.2

private theorem deformingPath_zero {B Z : TopCat.{u}} (q : B ⟶ Z) {z : Z}
    (H : C(B × I, B)) (h₀ : ∀ b, H (b, 0) = b) (x : fiberSpace q z) :
    deformingPath q H h₀ (0, x) = x.val.2 := by
  ext t
  change (if (t : ℝ) ≤ 0 / 2 then
    q (H (x.val.1, Set.projIcc 0 1 zero_le_one (2 * (0 / 2 - (t : ℝ))))) else
    x.val.2 (Set.projIcc 0 1 zero_le_one (((t : ℝ) - 0 / 2) / (1 - 0 / 2)))) = x.val.2 t
  simp only [zero_div, sub_zero, div_one]
  by_cases ht : (t : ℝ) ≤ 0
  · have : t = 0 := Subtype.ext (le_antisymm ht (unitInterval.nonneg t))
    subst t
    simpa [h₀] using x.property.1.symm
  · rw [ite_eq_right ht, Set.projIcc_val]

private theorem fiberHomotopyInverseOfDeformation {A B Z : TopCat.{u}}
    {p : A ⟶ Z} {q : B ⟶ Z} (f : A ⟶ B) (hf : f ≫ q = p) (z : Z)
    (r : C(B, A)) (H : C(B × I, B))
    (hr : ∀ a, r (f a) = a) (h₀ : ∀ b, H (b, 0) = b)
    (h₁ : ∀ b, H (b, 1) = f (r b)) (hfix : ∀ a t, H (f a, t) = f a) :
    P202Specs.Topology.HasHomotopyInverse (fixedBaseFiberMap f hf z).hom := by
  let F := fixedBaseFiberMap f hf z
  let α := deformingPath (z := z) q H h₀
  let inv : C(fiberSpace q z, fiberSpace p z) :=
    ⟨fun x ↦ ⟨(r x.val.1, α (1, x)), by
        rw [deformingPath_source, h₁]
        exact CategoryTheory.congr_fun hf _, deformingPath_target q H h₀ 1 x⟩,
      ((r.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (α.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine ⟨inv, ?_, ?_⟩
  · apply ContinuousMap.Homotopic.symm
    refine ⟨⟨⟨fun x ↦ ⟨(x.2.val.1, α (x.1, F x.2)), by
        rw [deformingPath_source]
        change q (H (f x.2.val.1, x.1)) = _
        rw [hfix]
        exact CategoryTheory.congr_fun hf _, deformingPath_target q H h₀ _ _⟩,
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          (α.continuous.comp (continuous_fst.prodMk (F.hom.continuous.comp continuous_snd)))).subtype_mk _⟩,
      ?_, ?_⟩⟩
    · intro x
      exact Subtype.ext (Prod.ext rfl ((deformingPath_zero q H h₀ (F x)).trans
        (ContinuousMap.id_comp _)))
    · intro x
      exact Subtype.ext (Prod.ext (hr x.val.1).symm rfl)
  · apply ContinuousMap.Homotopic.symm
    refine ⟨⟨⟨fun x ↦ ⟨(H (x.2.val.1, x.1), α x),
        deformingPath_source q H h₀ _ _, deformingPath_target q H h₀ _ _⟩,
        ((H.continuous.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          continuous_fst)).prodMk α.continuous).subtype_mk _⟩,
      ?_, ?_⟩⟩
    · intro x
      exact Subtype.ext (Prod.ext (h₀ x.val.1) (deformingPath_zero q H h₀ x))
    · intro x
      exact Subtype.ext (Prod.ext (h₁ x.val.1) (ContinuousMap.id_comp _).symm)


private theorem fiberHomologyIsoOfMono {A B Z : SSet.{u}}
    {p : A ⟶ Z} {q : B ⟶ Z} (f : A ⟶ B) [Mono f] (h : f ≫ q = p) (hw : Weak f)
    (k : ℤ) (z : kRealization.obj Z) :
    IsIso ((integralHomology k).map (fixedBaseFiberMap (kRealization.map f)
      (by rw [← kRealization.map_comp, h]) z)) := by
  let P := kRealization.map p
  let Q := kRealization.map q
  let a := kRealization.map f
  have ha : a ≫ Q = P := by
    change kRealization.map f ≫ kRealization.map q = kRealization.map p
    rw [← kRealization.map_comp, h]
  obtain ⟨r, H, hr, h₀, h₁, hfix⟩ := realizationMono_deformation f hw
  let r' : C(kRealization.obj B, kRealization.obj A) :=
    (realizationIso A).inv.hom.comp (r.comp (realizationIso B).hom.hom)
  let H' : C(kRealization.obj B × I, kRealization.obj B) :=
    (realizationIso B).inv.hom.comp
      (H.comp ((realizationIso B).hom.hom.prodMap (ContinuousMap.id I)))
  let F := fixedBaseFiberMap a ha z
  obtain ⟨g, hg₁, hg₂⟩ := fiberHomotopyInverseOfDeformation a ha z r' H' hr h₀ h₁ hfix
  let G := @TopCat.ofHom _ _ (fiberSpace Q z).str (fiberSpace P z).str g
  exact (P202.PrismHomotopy.homologyIso ℤ ℤ F G hg₁.some hg₂.some k).1

/-- The mapping cylinder writes a simplicial weak equivalence as the free-end
inclusion followed by the retraction. Both endpoint inclusions are simplicial
monomorphisms and weak equivalences, so their maps on path fibers have homotopy
inverses by the relative deformation-retraction theorem. -/
private theorem realizedFiberHomologyIso {A B Z : SSet.{u}}
    {p : A ⟶ Z} {q : B ⟶ Z} (f : A ⟶ B) (h : f ≫ q = p) (hw : Weak f)
    (k : ℤ) (z : kRealization.obj Z) :
    IsIso ((integralHomology k).map (fixedBaseFiberMap (kRealization.map f)
      (by rw [← kRealization.map_comp, h]) z)) := by
  let i := cylinderSource f
  let j := cylinderTarget f
  let r := cylinderProjection f
  let m := r ≫ q
  have hi : i ≫ m = p := by
    change i ≫ r ≫ q = p
    rw [← Category.assoc, cylinderSource_projection, h]
  have hj : j ≫ m = q := by
    change j ≫ r ≫ q = q
    rw [← Category.assoc, cylinderTarget_projection, Category.id_comp]
  have wi : Weak i := weak_cancel_right (cylinderProjection_weak f) (by
    change Weak (cylinderSource f ≫ cylinderProjection f)
    rw [cylinderSource_projection]
    exact hw)
  have wj : Weak j := weak_cancel_right (cylinderProjection_weak f) (by
    change Weak (cylinderTarget f ≫ cylinderProjection f)
    rw [cylinderTarget_projection]
    exact weakId _)
  have : Mono i := cylinderSource_mono f
  have : Mono j := mono_of_mono_fac (cylinderTarget_projection f)
  let P := kRealization.map p
  let Q := kRealization.map q
  let M := kRealization.map m
  let a := kRealization.map i
  let b := kRealization.map j
  let c := kRealization.map r
  have ha : a ≫ M = P := by change kRealization.map i ≫ kRealization.map m = _; rw [← kRealization.map_comp, hi]
  have hb : b ≫ M = Q := by change kRealization.map j ≫ kRealization.map m = _; rw [← kRealization.map_comp, hj]
  have hc : c ≫ Q = M := kRealization.map_comp r q |>.symm
  let ai := fixedBaseFiberMap a ha z
  let bi := fixedBaseFiberMap b hb z
  let ci := fixedBaseFiberMap c hc z
  have haᵢ : IsIso ((integralHomology k).map ai) := fiberHomologyIsoOfMono i hi wi k z
  have hbᵢ : IsIso ((integralHomology k).map bi) := fiberHomologyIsoOfMono j hj wj k z
  have hr₁ : b ≫ c = 𝟙 (kRealization.obj B) := by
    change kRealization.map j ≫ kRealization.map r = _
    rw [← kRealization.map_comp, cylinderTarget_projection, kRealization.map_id]
  have hr₂ : a ≫ c = kRealization.map f := by
    change kRealization.map i ≫ kRealization.map r = _
    rw [← kRealization.map_comp, cylinderSource_projection]
  have hid : bi ≫ ci = 𝟙 (fiberSpace Q z) := by
    ext x : 1
    apply Subtype.ext
    exact Prod.ext (CategoryTheory.congr_fun hr₁ x.val.1) (by
      change (ContinuousMap.id _).comp ((ContinuousMap.id _).comp x.val.2) = x.val.2
      rw [ContinuousMap.id_comp, ContinuousMap.id_comp])
  have hi' : ai ≫ ci = fixedBaseFiberMap (kRealization.map f)
      (by rw [← kRealization.map_comp, h]) z := by
    ext x : 1
    apply Subtype.ext
    exact Prod.ext (CategoryTheory.congr_fun hr₂ x.val.1) (by
      change (ContinuousMap.id _).comp ((ContinuousMap.id _).comp x.val.2) =
        (ContinuousMap.id _).comp x.val.2
      rw [ContinuousMap.id_comp])
  have hcᵢ : IsIso ((integralHomology k).map ci) := isIso_of_hom_comp_eq_id
    ((integralHomology k).map bi) (by
      rw [← Functor.map_comp, hid]
      exact (integralHomology k).map_id _)
  rw [← hi', Functor.map_comp]
  infer_instance

private theorem fiberMapHomologyIso {P Q : Slice X} (f : P ⟶ Q)
    (h : Weak (f.left.app (op ⦋1⦌))) (k : ℤ) (b : firstBase X) :
    IsIso (((fiberFunctor b) ⋙ integralHomology k).map f) := by
  let j := op ⦋1⦌
  have hw : f.left.app j ≫ Q.hom.app j = P.hom.app j :=
    congrArg (fun (g : P.left ⟶ X.rows) ↦ g.app j) (Over.w f)
  have e : (fiberFunctor b).map f = fixedBaseFiberMap (kRealization.map (f.left.app j))
      (by change kRealization.map _ ≫ kRealization.map _ = kRealization.map _;
          rw [← kRealization.map_comp, hw]) b := by
    ext x : 1
    exact Subtype.ext (Prod.ext rfl (ContinuousMap.id_comp _).symm)
  change IsIso ((integralHomology k).map ((fiberFunctor b).map f))
  rw [e]
  exact realizedFiberHomologyIso (f.left.app j) hw h k b

/-- The sequential telescope, with its universal property, the two actual
vertex comparisons, and the homology and contraction of its realizations. -/
theorem telescope : CoherentBarModuleTelescopeSpec.telescope.{u} := by
  intro X S _ hSegal hWeak
  refine ⟨moduleTelescope S, moduleTelescope_isTelescope S,
    moduleTelescope_isSegal S hSegal hWeak, moduleTelescope_contractible S hWeak, ?_⟩
  intro k
  let Z := zeroComparison S k hWeak
  refine ⟨Z, fun b ↦ ?_⟩
  let F := fiberComparisonOfIsomorphisms S k b
    (fun n ↦ fiberMapHomologyIso _ (hWeak n _) k b)
    (fun n ↦ fiberMapHomologyIso _ (levelLastIn_weak S hWeak n _) k b)
  refine ⟨F, vertexTransition_naturality S Z F, ?_⟩
  intro i n
  rw [F.legs_eq, Z.legs_eq, ← Functor.map_comp, fiberVertex_naturality, Functor.map_comp]

end KTheoryFoundations.CoherentBarModuleTelescope
