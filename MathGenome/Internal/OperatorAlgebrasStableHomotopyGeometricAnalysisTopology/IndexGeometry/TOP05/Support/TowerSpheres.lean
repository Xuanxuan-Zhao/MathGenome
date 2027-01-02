import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Shift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.TowerSpheres
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.TowerSpheres
open TheoriesSpec AdamsSpec Sequential TowerSpec
open private onSequential from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams
universe u
set_option maxHeartbeats 1500000

variable {P : Presentation.{u}} {A B T : Ho.{u}}

theorem transport {j : ℤ} {a : group A j} (h : Universal A j a) (v : A ≅ B) :
    Universal B j ((homotopy j).map v.hom a) := by
  intro X
  have eq : (fun f : B ⟶ X => (homotopy j).map f ((homotopy j).map v.hom a)) =
      (fun f : A ⟶ X => (homotopy j).map f a) ∘ (v.symm.homCongr (Iso.refl X)) := by
    funext f
    change _ = (homotopy j).map (v.hom ≫ f ≫ 𝟙 X) a
    rw [Category.comp_id,Functor.map_comp,ConcreteCategory.comp_apply]
  rw [eq]
  exact (h X).comp (Equiv.bijective _)

theorem identify {j : ℤ} {a : group A j} {b : group B j}
    (ha : Universal A j a) (hb : Universal B j b) :
    ∃ v : A ≅ B, (homotopy j).map v.hom a = b := by
  obtain ⟨f,hf⟩ := (ha B).2 b
  obtain ⟨g,hg⟩ := (hb A).2 a
  change (homotopy j).map f a = b at hf
  change (homotopy j).map g b = a at hg
  refine ⟨⟨f,g,(ha A).1 ?_,(hb B).1 ?_⟩,hf⟩
  all_goals
    simp only [Functor.map_comp,ConcreteCategory.comp_apply,hf,hg]
    rw [CategoryTheory.Functor.map_id]
    rfl

local instance : localizeSpectrum.{u}.IsLocalization stableEquivalences :=
  inferInstanceAs (stableEquivalences.{u}.Q.IsLocalization stableEquivalences)

open Functor in
def calibrate (P : Presentation.{u}) (T : Ho.{u})
    (h : HS.{u}) (e : ∀ j, seq P ⋙ homotopy j ≅ stableGroupFunctor j)
    (c : letI := P.derived; seq P ⋙ tensorLeft T ≅ suspensionFunctor ⋙ seq P) :
    Calibration P T := by
  letI := P.derived
  let d (j : ℤ) : stableGroupFunctor j ≅ suspensionFunctor ⋙ stableGroupFunctor (j+1) :=
    NatIso.ofComponents (fun U => h.choose U.obj j) (fun f => h.choose_spec.1 f.hom j)
  let t (j : ℤ) : seq P ⋙ homotopy j ≅ seq P ⋙ tensorLeft T ⋙ homotopy (j+1) :=
    e j ≪≫ d j ≪≫ isoWhiskerLeft suspensionFunctor (e (j+1)).symm ≪≫
      isoWhiskerRight c.symm (homotopy (j+1))
  refine ⟨h,e,c,fun j => Localization.liftNatIso (seq P) stableEquivalences
    (seq P ⋙ homotopy j) (seq P ⋙ tensorLeft T ⋙ homotopy (j+1)) _ _ (t j), ?_⟩
  intro U j
  rw [Localization.liftNatIso_hom,Localization.liftNatTrans_app]
  change (𝟙 _ ≫ ((e j).hom.app U ≫ (h.choose U.obj j).hom ≫
    (e (j+1)).inv.app (suspensionFunctor.obj U) ≫ (homotopy (j+1)).map (c.inv.app U)) ≫ 𝟙 _) ≫
    _ ≫ _ = _
  erw [Category.id_comp,Category.comp_id,Category.assoc,Category.assoc,Category.assoc,
    ← Functor.map_comp_assoc,Iso.inv_hom_id_app,CategoryTheory.Functor.map_id,Category.id_comp,
    Iso.inv_hom_id_app,Category.comp_id]
  rfl

def firstCoordinate (P : Presentation.{u}) (T : Ho.{u})
    (c : letI := P.derived; seq P ⋙ tensorLeft T ≅ suspensionFunctor ⋙ seq P) :
    Calibration P T :=
  calibrate P T JointGeometry.StableExact.homotopyCofiberExact.{u}.1 (onSequential P) c

variable {C : Ho.{u}} {f : A ⟶ B} {g : B ⟶ C}

def connecting (K : Calibration P T) (W : TowerSpec.Cone P f g) :
    C ⟶ smash P T A := by
  letI := P.derived
  exact W.c.hom ≫ (seq P).map (convenientBoundary W.w) ≫
    K.compare.inv.app W.U ≫ (tensorLeft T).map W.a.inv

theorem readDelta (K : Calibration P T) (W : TowerSpec.Cone P f g) (j : ℤ) :
    delta W K.hs K.e (j+1) j rfl ≫ (K.shift j).hom.app A =
    (homotopy (j+1)).map (connecting K W) := by
  letI := P.derived
  let F := homotopy (j+1)
  have norm := K.normalized W.U j
  have undo : (K.hs.choose W.U.obj j).inv ≫ (K.e j).inv.app W.U ≫
      (K.shift j).hom.app ((seq P).obj W.U) =
      (K.e (j+1)).inv.app (suspensionFunctor.obj W.U) ≫ F.map (K.compare.inv.app W.U) := by
    apply (cancel_mono (F.map (K.compare.hom.app W.U) ≫ (K.e (j+1)).hom.app _)).mp
    erw [Category.assoc, Category.assoc, norm, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id,
      Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id_app, F.map_id, Category.id_comp,
      Iso.inv_hom_id_app]
    rfl
  unfold delta connecting
  simp only [Iso.trans_hom,Iso.trans_inv,Functor.mapIso_hom,Functor.mapIso_inv,
    Iso.app_hom,Iso.app_inv,Category.assoc,Functor.map_comp]
  erw [Category.assoc, Category.assoc, Category.assoc, (K.shift j).hom.naturality,
    ← Category.assoc _ ((K.shift j).hom.app _) _, ← Category.assoc _ (_ ≫ (K.shift j).hom.app _) _,
    undo, Category.assoc, ← (K.e (j+1)).hom.naturality_assoc (convenientBoundary W.w),
    Iso.hom_inv_id_app_assoc, F.map_comp]
  rfl

open Functor in
theorem tensorEquivalence (K : Calibration P T) :
    letI := P.derived
    (tensorLeft T).IsEquivalence := by
  letI := P.derived
  obtain ⟨E, ⟨α⟩, _⟩ := Triangles.suspensionEquivalence.{u}
  let G := P.comparison.symm.trans (E.trans P.comparison)
  let u : localizeSpectrum ⋙ E.functor ⋙ P.comparison.functor ≅ seq P ⋙ G.functor :=
    isoWhiskerLeft localizeSpectrum
      ((Functor.leftUnitor _).symm ≪≫ isoWhiskerRight P.comparison.unitIso
        (E.functor ⋙ P.comparison.functor))
  let v : seq P ⋙ tensorLeft T ≅ seq P ⋙ G.functor :=
    K.compare ≪≫ isoWhiskerRight α P.comparison.functor ≪≫ u
  exact Functor.isEquivalence_of_iso (Localization.liftNatIso (seq P) stableEquivalences
    (seq P ⋙ tensorLeft T) (seq P ⋙ G.functor) (tensorLeft T) G.functor v).symm

theorem shiftRep (K : Calibration P T) (A : Ho.{u}) (i : ℤ) :
    Triangles.represents (homotopy i) A ↔
      Triangles.represents (homotopy (i+1)) (smash P T A) := by
  letI := P.derived
  letI := tensorEquivalence K
  exact Triangles.repShift (tensorLeft T).asEquivalence (Iso.refl _) (K.shift i)

theorem sumTests (K : Calibration P T) (S : ℤ → Ho.{u})
    (a : ∀ i, group (S i) i) (ha : ∀ i, Universal (S i) i (a i))
    (z : S 0 ≅ sphere P) (i j : ℤ) :
    ∃ v : S (i+j) ≅ smash P (S i) (S j),
      Universal _ (i+j) ((homotopy (i+j)).map v.hom (a (i+j))) := by
  letI := P.derived
  have succ (n : ℤ) : Nonempty (smash P T (S n) ≅ S (n+1)) := by
    obtain ⟨x,hx⟩ := (shiftRep K (S n) n).mp ⟨a n,ha n⟩
    exact ⟨(identify hx (ha _)).choose⟩
  let R (n : ℤ) := Triangles.represents (homotopy (n+j)) (smash P (S n) (S j))
  have stepR (n : ℤ) : R n ↔ R (n+1) := by
    let v : (T ⊗ (S n ⊗ S j)) ≅ (S (n+1) ⊗ S j) :=
      (α_ T (S n) (S j)).symm ≪≫ tensorIso (succ n).some (Iso.refl _)
    unfold R
    rw [show n+1+j = n+j+1 by omega]
    letI := tensorEquivalence K
    exact Triangles.repShift (tensorLeft T).asEquivalence v (K.shift (n+j))
  have hi : R i := by
    induction i using Int.induction_on with
    | zero =>
      unfold R
      rw [zero_add]
      let v : S j ≅ (S 0 ⊗ S j) := (λ_ (S j)).symm ≪≫ tensorIso z.symm (Iso.refl _)
      exact ⟨_, transport (ha j) v⟩
    | succ n ih => exact (stepR _).mp ih
    | pred n ih =>
      apply (stepR _).mpr
      rw [sub_add_cancel]
      exact ih
  obtain ⟨x,hx⟩ := hi
  obtain ⟨v,_⟩ := identify (ha (i+j)) hx
  exact ⟨v,transport (ha _) v⟩

section Unit
open JointGeometry.StableModels.Specs OrthogonalSpec OrthogonalComparison LevelSpec ConvolutionSpec
open scoped OnePoint

def strictZero (P : Presentation.{u}) := letI := P.strict; 𝟙_ Sp.{u}

theorem seqPoint (S : SequentialSpectrum.{u}) (hs : S.obj = sphereSpectrum)
    :
    ∃ t : S.obj.stage 0, ∀ X : SequentialSpectrum.{u}, Function.Bijective (fun f : S ⟶ X => f.hom.level 0 t) := by
  rcases S with ⟨S,hS⟩
  change S = _ at hs
  subst S
  refine ⟨ULift.up true, fun X => ⟨?_, ?_⟩⟩
  · intro f g e
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n
    induction n with
    | zero =>
      rintro ⟨_|_⟩
      · exact (f.hom.level 0).point_eq.trans (g.hom.level 0).point_eq.symm
      · exact e
    | succ n ih =>
      intro z
      induction z using Quot.inductionOn with
      | h p =>
        exact (f.hom.commute n p.1 p.2).trans
          ((congrArg (fun x => X.obj.structureMap n (suspMk _ p.1 x)) (ih p.2)).trans
            (g.hom.commute n p.1 p.2).symm)
  · intro x
    let a : BasedMap (sphereSpectrum.{u}.stage 0) (X.obj.stage 0) :=
      ⟨⟨fun b => if b.down then x else (X.obj.stage 0).point,
        by letI : DiscreteTopology (sphereSpectrum.{u}.stage 0) := inferInstanceAs (DiscreteTopology (ULift.{u} Bool)); exact continuous_of_discreteTopology⟩, rfl⟩
    exact ⟨⟨suspensionSpectrumExtension (E := X.obj) (X := sphereSpectrum.stage 0) a⟩,rfl⟩

theorem orthPoint (P : Presentation.{u}) (X : Sp.{u}) :
    Function.Bijective (fun f : strictZero P ⟶ X =>
      (show Map _ _ from f).level 0 (P.s 0 ⟨OrthogonalSpec.unit 0⟩)) := by
  letI := P.strict
  constructor
  · intro f g e
    apply Map.ext
    funext n
    apply BasedMap.ext
    intro z
    obtain ⟨⟨k⟩,rfl⟩ := (P.s n).surjective z
    let t := P.s 0 ⟨OrthogonalSpec.unit 0⟩
    have ht : (strictZero P).val.act k t = P.s n ⟨k⟩ := by
      erw [P.action, OrthogonalSpec.compose_unit]
    erw [← ht, Map.natural, Map.natural]
    exact congrArg (X.val.act k) e
  · intro x
    let f : Map (strictZero P) X := {
      level n := ⟨⟨fun z => X.val.act ((P.s n).symm z).down x,
        (X.property.continuous 0 n).comp
          ((Homeomorph.ulift.continuous.comp (P.s n).symm.continuous).prodMk continuous_const)⟩, by
            change X.val.act ((P.s n).symm _).down x = _
            erw [← P.base n,Homeomorph.symm_apply_apply]
            exact X.property.infinity _ _ _⟩
      natural := by
        intro m n j z
        obtain ⟨⟨k⟩,rfl⟩ := (P.s m).surjective z
        change X.val.act ((P.s n).symm _).down x = X.val.act j (X.val.act ((P.s m).symm _).down x)
        erw [P.action,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
        exact X.property.composition _ _ _ }
    refine ⟨f,?_⟩
    change X.val.act ((P.s 0).symm (P.s 0 _)).down x = x
    erw [Homeomorph.symm_apply_apply]
    exact X.property.identity _ _

theorem prolongZero (P : Presentation.{u}) {S : SequentialSpectrum.{u}}
    (hs : S.obj = sphereSpectrum) {L : SequentialSpectrum.{u} ⥤ Sp.{u}}
    (a : L ⊣ restriction) : Nonempty (L.obj S ≅ strictZero P) := by
  obtain ⟨t,ht⟩ := seqPoint S hs
  let q (X : Sp.{u}) (f : L.obj S ⟶ X) := (a.homEquiv S X f).hom.level 0 t
  have hq (X : Sp.{u}) : Function.Bijective (q X) :=
    (ht _).comp (a.homEquiv S X).bijective
  let p := P.s 0 ⟨OrthogonalSpec.unit 0⟩
  obtain ⟨f,hf⟩ := (hq (strictZero P)).2 p
  obtain ⟨g,hg⟩ := (orthPoint P (L.obj S)).2 (q (L.obj S) (𝟙 _))
  change (show Map _ _ from g).level 0 p = _ at hg
  have nat {X Y : Sp.{u}} (b : L.obj S ⟶ X) (c : X ⟶ Y) :
      q Y (b ≫ c) = (show Map _ _ from c).level 0 (q X b) := by
    unfold q
    rw [a.homEquiv_naturality_right]
    rfl
  refine ⟨⟨f,g,(hq _).1 ?_,(orthPoint P _).1 ?_⟩⟩
  · rw [nat,hf,hg]
  · change (show Map _ _ from f).level 0 ((show Map _ _ from g).level 0 p) = p
    rw [hg,← nat,Category.id_comp,hf]

open HomotopicalAlgebra
def unitDescent (P : Presentation.{u}) : sphere P ≅ orthQ.obj (strictZero P) := by
  letI := P.model
  letI := P.strict
  letI := P.sym
  letI := P.closedCof
  letI := P.derived
  letI := P.braiding
  letI := P.descent
  exact Functor.Monoidal.εIso (CofibrantObject.ι ⋙ orthQ)

open Limits

theorem cofZero {S : SequentialSpectrum.{u}} (hs : S.obj = sphereSpectrum)
    [HasInitial SequentialSpectrum.{u}]
    (surj : ∀ {X Y : SequentialSpectrum.{u}} (p : X ⟶ Y),
      (fib LevelSpec.seq ⊓ weak LevelSpec.seq) p → Function.Surjective (p.hom.level 0)) :
    QuillenSpec.cofibrant S := by
  obtain ⟨t,ht⟩ := seqPoint S hs
  refine ⟨_,⟨initialIsInitial⟩,initial.to S,?_⟩
  intro X Y p hp
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨x,hx⟩ := surj p hp (b.hom.level 0 t)
  obtain ⟨l,hl⟩ := (ht X).2 x
  refine ⟨⟨l,initialIsInitial.hom_ext _ _,(ht Y).1 ?_⟩⟩
  change p.hom.level 0 (l.hom.level 0 t) = _
  exact (congrArg (p.hom.level 0) hl).trans hx

theorem compareZero (P : Presentation.{u}) {S : SequentialSpectrum.{u}}
    (hs : S.obj = sphereSpectrum) (hc : QuillenSpec.cofibrant S)
    (cmp : QuillenSpec.comparison.{u}) :
    Nonempty ((TowerSpec.seq P).obj S ≅ sphere P) := by
  obtain ⟨L,a,_,_,_,_,_,hsu⟩ := cmp
  obtain ⟨v⟩ := prolongZero P hs a
  haveI : IsIso (localizeSpectrum.map (a.unit.app S)) :=
    Localization.inverts localizeSpectrum stableEquivalences _ (hsu S hc).1
  let w := asIso (localizeSpectrum.map (a.unit.app S)) ≪≫
    (restriction ⋙ localizeSpectrum).mapIso v ≪≫ (P.restricts.some.app (strictZero P)).symm
  exact ⟨P.comparison.functor.mapIso w ≪≫ P.comparison.counitIso.app _ ≪≫ (unitDescent P).symm⟩

theorem unitTest (P : Presentation.{u}) (ht : sphereTests.{u}) :
    ∃ x : group (sphere P) 0, Universal _ 0 x := by
  obtain ⟨S,hs,x,hx⟩ := ht P 0
  have := LevelModel.seqColimits.{u}
  have hc : QuillenSpec.cofibrant S := by
    apply cofZero hs
    intro X Y p hp y
    obtain ⟨q,_,eq⟩ := StableModel.diskTest LevelModel.seqConcrete hp 0 0
      (ContinuousMap.const _ (X.obj.stage 0).point) (ContinuousMap.const _ y) (by
        apply ContinuousMap.ext
        intro z
        obtain ⟨i,_⟩ := z.property
        exact Fin.elim0 i)
    exact ⟨q (fun _ => 0), DFunLike.congr_fun eq (fun _ => 0)⟩
  obtain ⟨v⟩ := compareZero P hs hc Quillen.comparison
  exact ⟨_,transport hx v⟩

end Unit

theorem basicSpheres (P : Presentation.{u}) (ht : sphereTests.{u}) :
    ∃ (S : ℤ → Ho.{u}) (a : ∀ i, group (S i) i),
      (∀ i, Universal (S i) i (a i)) ∧ Nonempty (S 0 ≅ sphere P) := by
  have existsTest (i : ℤ) : ∃ (A : Ho.{u}) (x : group A i), Universal A i x := by
    obtain ⟨_,_,x,hx⟩ := ht P i
    exact ⟨_,x,hx⟩
  choose S a ha using existsTest
  obtain ⟨_,hu⟩ := unitTest P ht
  exact ⟨S,a,ha,⟨(identify (ha 0) hu).choose⟩⟩

/-- Suspension preserves the specified generator, not merely representability. -/
theorem shiftedUniversal (K : Calibration P T) {i : ℤ} {x : group A i}
    (hx : Universal A i x) :
    Universal (smash P T A) (i+1) ((K.shift i).hom.app A x) := by
  letI := P.derived
  letI := tensorEquivalence K
  let E := (tensorLeft T).asEquivalence
  let y := (K.shift i).hom.app A x
  have h (X : Ho.{u}) : Function.Bijective
      (fun f : E.functor.obj A ⟶ E.functor.obj X => (homotopy (i+1)).map f y) := by
    let b := E.fullyFaithfulFunctor.homEquiv (X := A) (Y := X)
    rw [← b.bijective.of_comp_iff]
    have eq : (fun f : E.functor.obj A ⟶ E.functor.obj X => (homotopy (i+1)).map f y) ∘ b =
        (K.shift i).hom.app X ∘ (fun f : A ⟶ X => (homotopy i).map f x) := by
      funext f
      exact ConcreteCategory.congr_hom ((K.shift i).hom.naturality f).symm x
    rw [eq]
    exact ((ConcreteCategory.isIso_iff_bijective _).mp ((K.shift i).app X).isIso_hom).comp (hx _)
  exact fun X => Triangles.atIso (homotopy (i+1)) _ y (E.counitIso.app X) (h _)

theorem orientedSuccessor (K : Calibration P T) (S : ℤ → Ho.{u})
    (a : ∀ i, group (S i) i) (ha : ∀ i, Universal (S i) i (a i)) (i : ℤ) :
    ∃ v : S (i+1) ≅ smash P T (S i),
      (homotopy (i+1)).map v.hom (a (i+1)) = (K.shift i).hom.app (S i) (a i) :=
  identify (ha _) (shiftedUniversal K (ha _))

/-- The normalization on the test object determines the action on all representatives. -/
theorem suspendMap (K : Calibration P T) {i : ℤ} {x : group A i}
    {y : group B (i+1)} (v : B ≅ smash P T A)
    (hv : (homotopy (i+1)).map v.hom y = (K.shift i).hom.app A x)
    (d : A ⟶ C) :
    letI := P.derived
    (K.shift i).hom.app C ((homotopy i).map d x) =
      (homotopy (i+1)).map (v.hom ≫ T ◁ d) y := by
  letI := P.derived
  erw [Functor.map_comp,ConcreteCategory.comp_apply,hv]
  exact ConcreteCategory.congr_hom ((K.shift i).hom.naturality d) x

theorem rightSuspension (D : SphereSystem P) (i : ℤ) (d : D.S i ⟶ C) :
    letI := P.derived
    letI := P.braiding
    (homotopy (i+1)).map (β_ (D.S 1) C).hom
      ((D.cal.shift i).hom.app C ((homotopy i).map d (D.a i))) =
    Products.sign i ((homotopy (i+1)).map
      ((D.split i 1 (i+1) rfl).hom ≫ d ▷ D.S 1) (D.a (i+1))) := by
  letI := P.derived
  letI := P.braiding
  have h := ConcreteCategory.congr_hom ((D.cal.shift i).hom.naturality d) (D.a i)
  change (D.cal.shift i).hom.app C ((homotopy i).map d (D.a i)) =
    (homotopy (i+1)).map (D.S 1 ◁ d) ((D.cal.shift i).hom.app (D.S i) (D.a i)) at h
  rw [h, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    BraidedCategory.braiding_naturality_right, Functor.map_comp, ConcreteCategory.comp_apply,
    D.interchange, Functor.map_comp, ConcreteCategory.comp_apply]
  unfold Products.sign
  split
  · rfl
  · exact map_neg _ _

open HomotopicalAlgebra OrthogonalComparison OrthogonalSpec ConvolutionSpec

def cofRestriction (P : Presentation.{u}) : (letI := P.model;
    CofibrantObject Sp.{u} ⥤ SequentialSpectrum.{u}) := by
  letI := P.model
  exact CofibrantObject.ι ⋙ restriction

open Functor in
def fromCofibrants (P : Presentation.{u}) (T : Ho.{u})
    (b : letI := P.model; letI := P.derived
         cofRestriction P ⋙ seq P ⋙ tensorLeft T ≅
         cofRestriction P ⋙ suspensionFunctor ⋙ seq P)
    (sus : TriangleSpec.suspensionEquivalence.{u}) :
    letI := P.derived
    seq P ⋙ tensorLeft T ≅ suspensionFunctor ⋙ seq P := by
  letI := P.model
  letI := P.derived
  haveI : orthQ.{u}.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  let L := CofibrantObject.ι ⋙ orthQ.{u}
  let W := weakEquivalences (CofibrantObject Sp.{u})
  let r : restriction ⋙ seq P ≅ orthQ :=
    isoWhiskerRight P.restricts.some.symm P.comparison.functor ≪≫
    isoWhiskerLeft orthQ P.comparison.counitIso ≪≫ orthQ.rightUnitor
  let w : cofRestriction P ⋙ seq P ≅ L := isoWhiskerLeft CofibrantObject.ι r
  let E := sus.choose
  let α := sus.choose_spec.1.some
  let G := P.comparison.symm.trans (E.trans P.comparison)
  let u : localizeSpectrum ⋙ E.functor ⋙ P.comparison.functor ≅ seq P ⋙ G.functor :=
    isoWhiskerLeft localizeSpectrum
      ((Functor.leftUnitor _).symm ≪≫ isoWhiskerRight P.comparison.unitIso
        (E.functor ⋙ P.comparison.functor))
  let v : suspensionFunctor ⋙ seq P ≅ seq P ⋙ G.functor :=
    isoWhiskerRight α P.comparison.functor ≪≫ u
  let m : L ⋙ tensorLeft T ≅ L ⋙ G.functor :=
    isoWhiskerRight w.symm (tensorLeft T) ≪≫ b ≪≫
      isoWhiskerLeft (cofRestriction P) v ≪≫ isoWhiskerRight w G.functor
  let n := Localization.liftNatIso L W (L ⋙ tensorLeft T) (L ⋙ G.functor)
    (tensorLeft T) G.functor m
  exact isoWhiskerLeft (seq P) n ≪≫ v.symm

open Functor in
def strictComparison (P : Presentation.{u}) (R : Sp.{u})
    (hr : letI := P.model; IsCofibrant R)
    (t : letI := P.strict; tensorRight R ⋙ restriction ≅ restriction ⋙ suspensionFunctor)
    (sus : TriangleSpec.suspensionEquivalence.{u}) :
    letI := P.derived
    seq P ⋙ tensorLeft (orthQ.obj R) ≅ suspensionFunctor ⋙ seq P := by
  letI := P.model
  letI := P.strict
  letI := P.sym
  letI := P.closedCof
  letI := P.derived
  letI := P.braiding
  letI := P.descent
  let L := CofibrantObject.ι ⋙ orthQ.{u}
  let r : restriction ⋙ seq P ≅ orthQ :=
    isoWhiskerRight P.restricts.some.symm P.comparison.functor ≪≫
    isoWhiskerLeft orthQ P.comparison.counitIso ≪≫ orthQ.rightUnitor
  let w : cofRestriction P ⋙ seq P ≅ L := isoWhiskerLeft CofibrantObject.ι r
  let v : tensorRight R ⋙ orthQ ≅ restriction ⋙ suspensionFunctor ⋙ seq P :=
    isoWhiskerLeft (tensorRight R) r.symm ≪≫ isoWhiskerRight t (seq P)
  exact fromCofibrants P _ (isoWhiskerRight w (tensorLeft (orthQ.obj R)) ≪≫
    isoWhiskerLeft L (BraidedCategory.tensorLeftIsoTensorRight (orthQ.obj R)) ≪≫
    Functor.Monoidal.commTensorRight L ⟨R,hr⟩ ≪≫ isoWhiskerLeft CofibrantObject.ι v) sus

open scoped unitInterval
open JointGeometry.CWReplacement.Specs
open LevelSpec
def circleObject : Spaces.Objects.{u} := ⟨SpaceBridge.circle, by
  change UCompactlyGeneratedSpace.{u} (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧ WeakHausdorff.{u} (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
  let : FirstCountableTopology (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := Homeomorph.ulift.isEmbedding.firstCountableTopology
  exact ⟨inferInstance, weakHausdorff_of_t2⟩⟩

theorem liftCircle (ct : Shift.circleTensors.{u}) {X Y : BasedSpace.{u}}
    (p : BasedMap X Y) (hp : lifts (bd 1) p.hom) (f : BasedMap SpaceBridge.circle Y) :
    ∃ l : BasedMap SpaceBridge.circle X, p.comp l = f := by
  obtain ⟨q,hq,hb,hf,_⟩ := ct
  let b : C(Disk 1,Y) := ⟨fun d => f (q (d 0)),
    f.hom.continuous.comp (q.continuous.comp (continuous_apply 0))⟩
  obtain ⟨a,ha,he⟩ := hp (ContinuousMap.const _ X.point) b (by
    apply ContinuousMap.ext
    intro d
    obtain ⟨i,hi⟩ := d.property
    have hz : i = 0 := Subsingleton.elim _ _
    subst i
    change p X.point = f (q (d.val 0))
    rw [(hb _).mpr hi,p.point_eq,f.point_eq])
  let g : C(I,X) := ⟨fun t => a (fun _ => t), a.continuous.comp (continuous_pi fun _ => continuous_id)⟩
  have base (t : I) (ht : q t = SpaceBridge.circle.point) : g t = X.point :=
    DFunLike.congr_fun ha ⟨fun _ => t,0,(hb t).mp ht⟩
  have fac : Function.FactorsThrough g q := by
    intro x y e
    rcases hf x y e with rfl|h
    · rfl
    · exact (base x h).trans (base y (e.symm.trans h)).symm
  have ev (t : I) : hq.lift g fac (q t) = g t := DFunLike.congr_fun (hq.lift_comp g fac) t
  have h0 := (hb 0).mpr (.inl rfl)
  refine ⟨⟨hq.lift g fac, by rw [← h0,ev,base _ h0]⟩,?_⟩
  apply BasedMap.ext
  intro y
  obtain ⟨t,rfl⟩ := hq.surjective y
  change p (hq.lift g fac (q t)) = _
  rw [ev]
  exact DFunLike.congr_fun he (fun _ => t)

def freeCircle (h : IsSpectrum (free 0 circleObject.{u})) : Sp.{u} := ⟨_,h⟩

theorem circleCofibrant (P : Presentation.{u}) (h : IsSpectrum (free 0 circleObject.{u}))
    (ct : Shift.circleTensors.{u}) (law : EnrichedSpec.freeLaw.{u})
    (test : ∀ {X Y : Sp.{u}} (p : X ⟶ Y), (fib orth ⊓ weak orth) p →
      lifts (bd 1) ((show Map _ _ from p).level 0).hom) :
    letI := P.model
    IsCofibrant (freeCircle h) := by
  letI := P.model
  rw [isCofibrant_iff,cofibration_iff,P.cof_eq]
  intro X Y p hp
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨_,w⟩ := law 0 circleObject
  obtain ⟨e,he,_⟩ := w X
  obtain ⟨d,hd,_⟩ := w Y
  obtain ⟨l,hl⟩ := liftCircle ct _ (test p hp) (d b)
  obtain ⟨f,hf⟩ := e.surjective l
  refine ⟨⟨f,Limits.initialIsInitial.hom_ext _ _,d.injective ?_⟩⟩
  apply BasedMap.ext
  intro x
  erw [hd,← hl]
  change (show Map _ _ from p).level 0 (f.level 0 (EnrichedSpec.gen 0 circleObject x)) =
    (show Map _ _ from p).level 0 (l x)
  erw [← he,hf]
  rfl

structure CircleModel (P : Presentation.{u}) (h : IsSpectrum (free 0 circleObject.{u})) where
  q : C(I,SpaceBridge.circle.{u})
  quotient : Topology.IsQuotientMap q
  base : ∀ t, q t = SpaceBridge.circle.point ↔ t = 0 ∨ t = 1
  fibers : ∀ s t, q s = q t → s = t ∨ q s = SpaceBridge.circle.point
  r : suspension circleObject.val ≃ₜ JointGeometry.Spectra.Specs.smash circleObject.val circleObject.val
  rb : r (suspension circleObject.val).point =
    (JointGeometry.Spectra.Specs.smash circleObject.val circleObject.val).point
  rule : ∀ t x, r (suspMk _ t x) = SpaceBridge.smashPoint _ _ x (q t)
  iso : letI := P.strict; tensorRight (freeCircle h) ⋙ restriction ≅ restriction ⋙ suspensionFunctor
  coordinate : ∀ (A : Sp.{u}) n t x, (iso.inv.app A).hom.level n (suspMk _ t x) =
    (P.d A (freeCircle h)).p n 0 x (EnrichedSpec.gen 0 circleObject (q t))

theorem strictCircle (P : Presentation.{u}) (h : IsSpectrum (free 0 circleObject.{u}))
    (ct : Shift.circleTensors.{u}) (ten : ConvolutionSpec.tensor.{u})
    (act : ∀ {A B D : Sp.{u}} (d : Day A B D) {m n} (k : J m n) x y,
      d.p n 0 (A.val.act k x) y = D.val.act k (d.p m 0 x y))
    (base : ∀ {A B D : Sp.{u}} (d : Day A B D) n y,
      d.p n 0 (A.val.level n).point y = (D.val.level n).point) :
    Nonempty (CircleModel P h) := by
  letI := P.strict
  let R := freeCircle h
  obtain ⟨q,hq,hb,hf,H⟩ := ct
  have eh (A : Sp.{u}) (n : ℕ) :
      ∃ e : suspension (A.val.level n) ≃ₜ (A ⊗ R).val.level n,
        ∀ t x, e (suspMk _ t x) = (P.d A R).p n 0 x (EnrichedSpec.gen 0 circleObject (q t)) := by
    obtain ⟨l,r,_,_,hr⟩ := H _ (A.property.convenient n)
    obtain ⟨_,w⟩ := ten A circleObject
    obtain ⟨v,hv⟩ := w (A ⊗ R) (P.d A R)
    refine ⟨r.trans (v n),fun t x => ?_⟩
    change v n (r _) = _
    rw [(hr t x).2]
    exact hv _ _ _
  choose e he using eh
  have ep (A : Sp.{u}) (n : ℕ) :
      e A n (suspension _).point = ((A ⊗ R).val.level n).point := by
    rw [← suspMk_eq_point (X := A.val.level n) (t := 0) (x := (A.val.level n).point)
      (.inr (.inr rfl)),he]
    exact base _ _ _
  have ec (A : Sp.{u}) (n : ℕ) (t s : I) (x : A.val.level n) :
      e A (n+1) (suspMk _ s (A.val.act (OrthogonalSpec.circle n t) x)) =
        (A ⊗ R).val.act (OrthogonalSpec.circle n t) (e A n (suspMk _ s x)) := by
    rw [he,he]
    exact act _ _ _ _
  let F := restriction ⋙ suspensionFunctor
  let G := tensorRight R ⋙ restriction
  let m (A : Sp.{u}) : F.obj A ⟶ G.obj A := ObjectProperty.homMk {
    level n := ⟨⟨e A n,(e A n).continuous⟩,ep A n⟩
    commute n t z := by
      induction z using Quot.inductionOn with
      | h p => exact ec A n t p.1 p.2 }
  let l (A : Sp.{u}) : G.obj A ⟶ F.obj A := ObjectProperty.homMk {
    level n := ⟨⟨(e A n).symm,(e A n).symm.continuous⟩,(e A n).symm_apply_eq.mpr (ep A n).symm⟩
    commute n t z := by
      obtain ⟨y,rfl⟩ := (e A n).surjective z
      change (e A (n+1)).symm ((A ⊗ R).val.act (OrthogonalSpec.circle n t) (e A n y)) =
        (F.obj A).obj.structureMap n (suspMk _ t ((e A n).symm (e A n y)))
      rw [Homeomorph.symm_apply_apply]
      induction y using Quot.inductionOn with
      | h p => exact (e A (n+1)).symm_apply_eq.mpr (ec A n t p.1 p.2).symm }
  let iso (A : Sp.{u}) : F.obj A ≅ G.obj A := {
    hom := m A
    inv := l A
    hom_inv_id := ObjectProperty.hom_ext _ (SpectrumMap.ext fun n x => (e A n).symm_apply_apply x)
    inv_hom_id := ObjectProperty.hom_ext _ (SpectrumMap.ext fun n x => (e A n).apply_symm_apply x) }
  obtain ⟨_,r,_,rb,hr⟩ := H _ circleObject.property
  refine ⟨⟨q,hq,hb,hf,r,rb,fun t x => (hr t x).2,
    (NatIso.ofComponents (F := F) (G := G) iso ?_).symm,he⟩⟩
  intro A B f
  apply ObjectProperty.hom_ext
  apply SpectrumMap.ext
  intro n z
  induction z using Quot.inductionOn with
  | h p =>
    change e B n (suspMk _ p.1 ((show Map _ _ from f).level n p.2)) =
      (show Map _ _ from f ▷ R).level n (e A n (suspMk _ p.1 p.2))
    erw [he,he,← tensorHom_id]
    exact (P.maps f (𝟙 R) n 0 p.2 (EnrichedSpec.gen 0 circleObject (q p.1))).symm

theorem calibratedCircle (P : Presentation.{u}) :
    ∃ T : Ho.{u}, Nonempty (Calibration P T) := by
  let h := Enriched.freeSpec circleObject.{u} 0
  have hc := circleCofibrant P h suspensionCircleTensors Enriched.freeLaw
    (fun _ hp => StableModel.diskTest LevelModel.orthConcrete hp 0 1)
  have ht := strictCircle P h suspensionCircleTensors Convolution.tensor (by
    intro A B D d m n k x y
    have he := (Convolution.pairing d).nat k (OrthogonalSpec.unit 0) x y
    rw [B.property.identity, Convolution.dsZero] at he
    exact he) (fun d n y => (Convolution.pairing d).left n 0 y)
  exact ⟨_,⟨firstCoordinate P _ (strictComparison P (freeCircle h) hc ht.some.iso
    Triangles.suspensionEquivalence)⟩⟩


/-- A choice of integer spheres with normalized successor identifications.
The identification in degree one is based at the right unitor. -/
structure Oriented (P : Presentation.{u}) where
  S : ℤ → Ho.{u}
  a : ∀ i, group (S i) i
  universal : ∀ i, Universal (S i) i (a i)
  zero : S 0 ≅ sphere P
  cal : Calibration P (S 1)
  up : ∀ i, S (i+1) ≅ AdamsSpec.smash P (S 1) (S i)
  norm : ∀ i, (homotopy (i+1)).map (up i).hom (a (i+1)) = (cal.shift i).hom.app (S i) (a i)
  origin : letI := P.derived; (up 0).hom ≫ S 1 ◁ zero.hom = (ρ_ (S 1)).inv

theorem oriented (P : Presentation.{u}) (ht : sphereTests.{u}) : Nonempty (Oriented P) := by
  letI := P.derived
  obtain ⟨S,b,hb,⟨z⟩⟩ := basicSpheres P ht
  obtain ⟨T,⟨K⟩⟩ := calibratedCircle P
  obtain ⟨v,_⟩ := orientedSuccessor K S b hb 0
  let t : S 1 ≅ T := v ≪≫ (tensorLeft T).mapIso z ≪≫ ρ_ T
  let k := firstCoordinate P (S 1)
    (Functor.isoWhiskerLeft (TowerSpec.seq P) ((curriedTensor Ho).mapIso t) ≪≫ K.compare)
  let w : S 1 ≅ (S 1 ⊗ S 0) := (ρ_ (S 1)).symm ≪≫ (tensorLeft (S 1)).mapIso z.symm
  let x := (homotopy 1).map w.inv ((k.shift 0).hom.app (S 0) (b 0))
  have hx : Universal (S 1) 1 x := transport (shiftedUniversal k (hb 0)) w.symm
  let a (i : ℤ) : group (S i) i := if h : i = 1 then h.symm ▸ x else b i
  have ha (i : ℤ) : Universal (S i) i (a i) := by
    by_cases e : i = 1
    · subst i
      exact hx
    · simp only [a,dif_neg e]; exact hb i
  choose u hu using orientedSuccessor k S a ha
  refine ⟨⟨S,a,ha,z,k,u,hu,?_⟩⟩
  have hw : (u 0).hom = w.hom := by
    apply (ha 1 _).1
    change (homotopy 1).map (u 0).hom (a 1) = (homotopy 1).map w.hom x
    erw [hu 0]
    unfold x
    erw [← ConcreteCategory.comp_apply, ← Functor.map_comp, w.inv_hom_id,
      CategoryTheory.Functor.map_id]
    rfl
  erw [hw]
  change ((ρ_ (S 1)).inv ≫ S 1 ◁ z.inv) ≫ S 1 ◁ z.hom = _
  erw [Category.assoc,← MonoidalCategory.whiskerLeft_comp,z.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem Oriented.splits (D : Oriented P) (i j k : ℤ) (e : k = i+j) :
    ∃ v : D.S k ≅ AdamsSpec.smash P (D.S i) (D.S j),
      Universal _ k ((homotopy k).map v.hom (D.a k)) := by
  subst k
  exact sumTests D.cal D.S D.a D.universal D.zero i j

theorem propagate {X : ℤ → Type*} (d : ∀ i, X i ≃ X (i+1)) (x : X 0) :
    ∃ y : ∀ i, X i, y 0 = x ∧ ∀ i, y (i+1) = d i (y i) := by
  let pos : ∀ n : ℕ, X n := fun n => Nat.rec (motive := fun m => X m) x
    (fun m z => d m z) n
  let neg : ∀ n : ℕ, X (-↑n) := fun n => Nat.rec (motive := fun m => X (-↑m)) x
    (fun m z => (d (-↑(m+1 : ℕ))).symm (by rw [show -↑(m+1 : ℕ) + (1 : ℤ) = -↑m by omega]; exact z)) n
  let y : ∀ i, X i
    | .ofNat n => pos n
    | .negSucc n => neg (n+1)
  refine ⟨y,rfl,?_⟩
  intro i
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    have hn (m : ℕ) : y (-↑m) = neg m := by cases m <;> rfl
    change y (-↑(n+1 : ℕ) + 1) = d (-↑(n+1 : ℕ)) (neg (n+1))
    rw [show neg (n+1) = (d (-↑(n+1 : ℕ))).symm (by
      rw [show -↑(n+1 : ℕ) + (1 : ℤ) = -↑n by omega]; exact neg n) by rfl,
      Equiv.apply_symm_apply]
    have move (k : ℤ) (hk : k = -↑n) : y k = (congrArg X hk).mpr (neg n) := by
      subst k
      exact hn n
    exact move _ (by omega)

section Powers
open CategoryTheory MonoidalCategory
variable {V : Type*} [Category* V] [MonoidalCategory V]
    (S : ℤ → V) (z : S 0 ≅ 𝟙_ V)
    (u : ∀ i, S (i+1) ≅ (S 1 ⊗ S i))

structure Splitting where
  cut : ∀ i j k : ℤ, k = i+j → (S k ≅ (S i ⊗ S j))
  left : ∀ j, (cut 0 j j (by omega)).hom ≫ z.hom ▷ S j = (λ_ (S j)).inv
  step : ∀ i j k (h : k = i+j),
    (cut (i+1) j (k+1) (by omega)).hom ≫ (u i).hom ▷ S j ≫ (α_ (S 1) (S i) (S j)).hom =
    (u k).hom ≫ S 1 ◁ (cut i j k h).hom

theorem makeSplitting [(tensorLeft (S 1)).IsEquivalence] : Nonempty (Splitting S z u) := by
  let X (j i : ℤ) := S (i+j) ≅ (S i ⊗ S j)
  let d (j i : ℤ) : X j i ≃ X j (i+1) :=
    (Functor.FullyFaithful.ofFullyFaithful (tensorLeft (S 1))).isoEquiv.trans
      (Iso.isoCongr ((u (i+j)).symm ≪≫ eqToIso (congrArg S (by omega)))
        ((α_ (S 1) (S i) (S j)).symm ≪≫ (tensorRight (S j)).mapIso (u i).symm))
  let v (j : ℤ) : X j 0 := eqToIso (congrArg S (zero_add j)) ≪≫
    (λ_ (S j)).symm ≪≫ (tensorRight (S j)).mapIso z.symm
  choose y hy0 hy using fun j => propagate (d j) (v j)
  let c (i j k : ℤ) (h : k = i+j) : S k ≅ (S i ⊗ S j) :=
    eqToIso (congrArg S h) ≪≫ y j i
  refine ⟨⟨c,?_,?_⟩⟩
  · intro j
    simp [c,hy0,v]
  · intro i j k h
    subst k
    unfold c
    rw [hy]
    change (eqToHom (congrArg S (by omega)) ≫ (eqToHom (congrArg S (by omega)) ≫ (u _).hom) ≫ S 1 ◁ (y j i).hom ≫
      (α_ _ _ _).inv ≫ (u i).inv ▷ S j) ≫ _ ≫ _ = _
    simp
variable {S z u} (d : Splitting S z u)
include d

theorem Splitting.one (origin : (u 0).hom ≫ S 1 ◁ z.hom = (ρ_ (S 1)).inv) (j : ℤ) :
    (d.cut 1 j (j+1) (by omega)).hom = (u j).hom := by
  have h := d.step 0 j j (zero_add j).symm
  apply (cancel_mono ((u 0).hom ▷ S j ≫ (α_ (S 1) (S 0) (S j)).hom ≫
    S 1 ◁ (z.hom ▷ S j))).mp
  erw [← Category.assoc _ (α_ _ _ _).hom, ← Category.assoc, h, Category.assoc,
    ← whiskerLeft_comp, d.left]
  erw [Category.assoc,← associator_naturality_middle, ← comp_whiskerRight_assoc,origin,
    triangle_assoc_comp_right_inv]
  rfl

theorem Splitting.right [(tensorLeft (S 1)).IsEquivalence] (i : ℤ) :
    (d.cut i 0 i (by omega)).hom ≫ S i ◁ z.hom = (ρ_ (S i)).inv := by
  let H (n : ℤ) := (d.cut n 0 n (by omega)).hom ≫ S n ◁ z.hom = (ρ_ (S n)).inv
  have step (n : ℤ) : H (n+1) ↔ H n := by
    unfold H
    rw [← (cancel_mono ((u n).hom ▷ (𝟙_ V) ≫ (α_ (S 1) (S n) (𝟙_ V)).hom))]
    rw [Category.assoc,whisker_exchange_assoc,associator_naturality_right,
      ← Category.assoc _ (α_ _ _ _).hom, ← Category.assoc, d.step n 0 n (add_zero _).symm]
    rw [Category.assoc,← whiskerLeft_comp,← rightUnitor_inv_naturality_assoc,
      rightUnitor_tensor_inv,Category.assoc,Iso.inv_hom_id,Category.comp_id,cancel_epi]
    exact (tensorLeft (S 1)).map_injective.eq_iff
  change H i
  induction i using Int.induction_on with
  | zero =>
    unfold H
    rw [← cancel_mono (z.hom ▷ (𝟙_ V)),Category.assoc,whisker_exchange,← Category.assoc,d.left,
      ← leftUnitor_inv_naturality,← rightUnitor_inv_naturality]
    simp [unitors_inv_equal]
  | succ n ih => exact (step _).mpr ih
  | pred n ih => apply (step _).mp; rw [sub_add_cancel]; exact ih

attribute [reassoc] Splitting.step

theorem Splitting.assoc [(tensorLeft (S 1)).IsEquivalence] (i j k : ℤ) :
    (d.cut (i+j) k (i+j+k) rfl).hom ≫ (d.cut i j (i+j) rfl).hom ▷ S k ≫
      (α_ (S i) (S j) (S k)).hom =
    (d.cut i (j+k) (i+j+k) (by omega)).hom ≫ S i ◁ (d.cut j k (j+k) rfl).hom := by
  let H (a m n : ℤ) (h : m = a+j) (e : n = m+k) :=
    (d.cut m k n e).hom ≫ (d.cut a j m h).hom ▷ S k ≫ (α_ (S a) (S j) (S k)).hom =
    (d.cut a (j+k) n (by omega)).hom ≫ S a ◁ (d.cut j k (j+k) rfl).hom
  have st (a m n : ℤ) (h : m = a+j) (e : n = m+k) :
      H (a+1) (m+1) (n+1) (by omega) (by omega) ↔ H a m n h e := by
    unfold H
    rw [← cancel_mono ((u a).hom ▷ (S j ⊗ S k) ≫ (α_ (S 1) (S a) (S j ⊗ S k)).hom)]
    simp only [Category.assoc]
    rw [← associator_naturality_left_assoc, ← pentagon, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, Category.assoc _ ((u a).hom ▷ S j), d.step a j m h, comp_whiskerRight,
      Category.assoc,associator_naturality_middle_assoc, d.step_assoc m k n e]
    rw [whisker_exchange_assoc,associator_naturality_right,d.step_assoc a (j+k) n (by omega),
      ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, cancel_epi]
    exact (tensorLeft (S 1)).map_injective.eq_iff
  let R (a : ℤ) := H a (a+j) (a+j+k) rfl rfl
  have recR (a : ℤ) : R (a+1) ↔ R a := by
    unfold R
    convert st a (a+j) (a+j+k) rfl rfl using 2
  change R i
  induction i using Int.induction_on with
  | zero =>
    have b : H 0 j (j+k) (by omega) rfl := by
      unfold H
      rw [← cancel_mono (z.hom ▷ (S j ⊗ S k))]
      simp only [Category.assoc]
      rw [← associator_naturality_left,← comp_whiskerRight_assoc,d.left,
        whisker_exchange,← Category.assoc _ (z.hom ▷ S (j+k)),d.left,
        ← leftUnitor_inv_naturality,leftUnitor_tensor_inv]
    unfold R
    convert b using 1
  | succ a ih => exact (recR _).mpr ih
  | pred a ih => apply (recR _).mp; rw [sub_add_cancel]; exact ih

theorem Splitting.invertible (i : ℤ) : (tensorRight (S i)).IsEquivalence := by
  let pair (j k : ℤ) (h : 0 = j+k) : tensorRight (S j) ⋙ tensorRight (S k) ≅ 𝟭 V :=
    (tensorRightTensor _ _).symm ≪≫ (curriedTensor V).flip.mapIso
      ((d.cut j k 0 h).symm ≪≫ z) ≪≫ rightUnitorNatIso V
  let e := CategoryTheory.Equivalence.mk (tensorRight (S i)) (tensorRight (S (-i)))
    (pair _ _ (by omega)).symm (pair _ _ (by omega))
  exact e.isEquivalence_functor

variable [Preadditive V] [Limits.HasBinaryProducts V] [SymmetricCategory V]
  [(tensorLeft (S 1)).IsEquivalence]
open BraidedCategory
theorem Splitting.sign (origin : (u 0).hom ≫ S 1 ◁ z.hom = (ρ_ (S 1)).inv)
    (odd : (β_ (S 1) (S 1)).hom = -𝟙 _) (i : ℤ) :
    (u i).hom ≫ (β_ (S 1) (S i)).hom =
      if Even i then (d.cut i 1 (i+1) rfl).hom else -(d.cut i 1 (i+1) rfl).hom := by
  let H (n : ℤ) := (u n).hom ≫ (β_ (S 1) (S n)).hom =
      if Even n then (d.cut n 1 (n+1) rfl).hom else -(d.cut n 1 (n+1) rfl).hom
  have step (n : ℤ) : H (n+1) ↔ H n := by
    letI := d.invertible n
    letI := Functor.additive_of_preserves_binary_products (tensorRight (S n))
    letI := Functor.additive_of_preserves_binary_products (tensorLeft (S 1))
    have neg : (β_ (S 1) (S 1)).hom ▷ S n = -𝟙 _ := by
      rw [odd]
      exact ((tensorRight (S n)).map_neg (f := 𝟙 (S 1 ⊗ S 1))).trans
        (congrArg Neg.neg ((tensorRight (S n)).map_id _))
    unfold H
    rw [← cancel_mono ((u n).hom ▷ S 1 ≫ (α_ (S 1) (S n) (S 1)).hom),
      Category.assoc, ← braiding_naturality_right_assoc, braiding_tensor_right_hom,
      neg]
    simp only [Category.assoc,Preadditive.neg_comp,Preadditive.comp_neg,Category.id_comp,
      Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id,← whiskerLeft_comp,Int.even_add_one]
    have mn (f : S (n+1) ⟶ S n ⊗ S 1) : S 1 ◁ (-f) = -(S 1 ◁ f) :=
      (tensorLeft (S 1)).map_neg
    by_cases h : Even n <;> simp only [h,not_true_eq_false,not_false_eq_true,if_true,if_false,
      Preadditive.neg_comp,d.step n 1 (n+1) rfl,← Preadditive.comp_neg,
      cancel_epi,← mn]
    all_goals
      refine (tensorLeft (S 1)).map_injective.eq_iff.trans ?_
      simp only [Preadditive.comp_neg,neg_neg,neg_eq_iff_eq_neg]
  change H i
  induction i using Int.induction_on with
  | zero =>
    unfold H
    rw [if_pos (by simp : Even (0 : ℤ))]
    apply (cancel_mono (z.hom ▷ S 1)).mp
    erw [Category.assoc,← braiding_naturality_right,← Category.assoc,origin,
      braiding_tensorUnit_right, Iso.inv_hom_id_assoc,d.left]
  | succ a ih => exact (step _).mpr ih
  | pred a ih => apply (step _).mp; rw [sub_add_cancel]; exact ih
end Powers

open Limits in
theorem assemble (D : Oriented P) [Preadditive Ho.{u}] [HasBinaryBiproducts Ho.{u}]
    (odd : letI := P.derived; letI := P.braiding
           (β_ (D.S 1) (D.S 1)).hom = -𝟙 _) :
    Nonempty (SphereSystem P) := by
  letI := P.derived
  letI := P.braiding
  letI := tensorEquivalence D.cal
  obtain ⟨d⟩ := makeSplitting D.S D.zero D.up
  refine ⟨⟨D.S,D.a,D.universal,D.zero,d.cut,fun i j k h => transport (D.universal k)
    (d.cut i j k h), d.left,d.right,d.assoc,D.cal,?_,?_⟩⟩
  · intro i
    rw [d.one D.origin]
    exact (D.norm i).symm
  · intro i
    let l : (D.S (i+1) ⟶ (D.S i ⊗ D.S 1)) ≃+ group (D.S i ⊗ D.S 1) (i+1) :=
      { toEquiv := Equiv.ofBijective _ (D.universal (i+1) _)
        map_add' := Triangles.addEval (homotopy (i+1)) _ _ (D.universal (i+1)) _ }
    erw [← D.norm,← ConcreteCategory.comp_apply,← Functor.map_comp,d.sign D.origin odd]
    unfold Products.sign
    split
    · rfl
    · exact l.map_neg _

open JointGeometry.StableModels.Specs Topology
open private quarterTurn quarterTurn_zero quarterTurn_one quarterTurn_boundary from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels_SuspensionGeometry
open private reflectCoordinate suspended_id_has_inverse stablePreadditiveStructure from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Additivity
section
variable (quarterTurn : C(I × I × I, I × I))
 (quarterTurn_zero : ∀ p, quarterTurn (0,p) = p)
 (quarterTurn_one : ∀ p, quarterTurn (1,p) = (p.2,unitInterval.symm p.1))
 (quarterTurn_boundary : ∀ r p, (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) →
   (quarterTurn (r,p)).1 = 0 ∨ (quarterTurn (r,p)).1 = 1 ∨
   (quarterTurn (r,p)).2 = 0 ∨ (quarterTurn (r,p)).2 = 1)
include quarterTurn_zero quarterTurn_one quarterTurn_boundary
set_option maxHeartbeats 300000
theorem squareSwap {X Y : BasedSpace.{u}} (q : C(I,X)) (hq : IsQuotientMap q)
    (hb : ∀ t, q t = X.point ↔ t = 0 ∨ t = 1)
    (hf : ∀ s t, q s = q t → s = t ∨ q s = X.point)
    (f g : BasedMap (suspension X) Y)
    (hg : ∀ s t, f (suspMk X t (q (unitInterval.symm s))) = g (suspMk X s (q t))) :
    f.hom.HomotopicRel g.hom {(suspension X).point} := by
  let a (r s t : I) := f (suspMk X (quarterTurn (r,s,t)).1 (q (quarterTurn (r,s,t)).2))
  have base (r s t : I) (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) : a r s t = Y.point := by
    refine Eq.trans ?_ f.point_eq
    apply congrArg f
    apply suspMk_eq_point
    exact (quarterTurn_boundary r (s,t) h).imp_right (Or.imp_right (hb _).mpr)
  choose b eb using hq.surjective
  let k (p : I × I × X) := a p.1 p.2.1 (b p.2.2)
  have val (r s t : I) : k (r,s,q t) = a r s t := by
    unfold k
    rcases hf _ t (eb (q t)) with h|h
    · exact congrArg (a r s) h
    · exact (base _ _ _ (.inr (.inr ((hb _).mp h)))).trans
        (base _ _ _ (.inr (.inr ((hb _).mp ((eb _).symm.trans h))))).symm
  have ck : Continuous k := by
    have c : Continuous (fun p : (I × I) × X => k (p.1.1,p.1.2,p.2)) := by
      apply hq.continuous_lift_prod_right
      simp only [val]
      unfold a
      have c := quarterTurn.continuous.comp (continuous_fst.fst.prodMk
        (continuous_fst.snd.prodMk continuous_snd) : Continuous (fun p : (I × I) × I => (p.1.1,p.1.2,p.2)))
      exact f.hom.continuous.comp ((continuous_suspMk X).comp (c.fst.prodMk (q.continuous.comp c.snd)))
    exact c.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)
  have bk (r : I) (p : I × X) (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point) :
      k (r,p) = Y.point :=
    base _ _ _ (h.imp_right (Or.imp_right fun e => (hb _).mp ((eb _).trans e)))
  let H : C(I × suspension X,Y) := liftInterval (r := collapseRel
    (fun p : I × X => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point)) ⟨k,ck⟩
    (fun r p v h => (bk r p h.1).trans (bk r v h.2).symm)
  refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro z
    induction z using Quot.inductionOn with
    | h p =>
      obtain ⟨s,x⟩ := p
      obtain ⟨t,rfl⟩ := hq.surjective x
      change k (0,s,q t) = _
      rw [val]
      unfold a
      rw [quarterTurn_zero]
      rfl
  · intro z
    induction z using Quot.inductionOn with
    | h p =>
      obtain ⟨s,x⟩ := p
      obtain ⟨t,rfl⟩ := hq.surjective x
      change k (1,s,q t) = _
      rw [val]
      unfold a
      rw [quarterTurn_one]
      exact hg s t
  · intro r z hz
    obtain rfl : z = (suspension X).point := hz
    exact (bk r (0,X.point) (.inl rfl)).trans f.point_eq.symm
end
open JointGeometry.StableExact.Additivity
open CategoryTheory.Limits
theorem negRef (E : SequentialSpectrum.{u})
    (hs : ∀ {A B : SequentialSpectrum.{u}} (f : A ⟶ B),
       stableEquivalences f → stableEquivalences (suspensionFunctor.map f)) :
    letI := stablePreadditiveStructure.{u}
    localizeSpectrum.map (reflectCoordinate E) = -𝟙 _ := by
  letI := stablePreadditiveStructure.{u}
  obtain ⟨C,f,hC,_,hf⟩ := JointGeometry.CWReplacement.cwReplacement E
  have hn : localizeSpectrum.map (reflectCoordinate C) = -𝟙 _ :=
    eq_neg_of_add_eq_zero_left (show localizeSpectrum.map (reflectCoordinate C) + 𝟙 _ = 0 by
      rw [add_comm]; exact suspended_id_has_inverse C hC)
  have natural : suspensionFunctor.map f ≫ reflectCoordinate E =
      reflectCoordinate C ≫ suspensionFunctor.map f := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n z
    exact Quot.inductionOn z fun _ => rfl
  haveI : IsIso (localizeSpectrum.map (suspensionFunctor.map f)) :=
    Localization.inverts localizeSpectrum stableEquivalences _ (hs f hf)
  apply (cancel_epi (localizeSpectrum.map (suspensionFunctor.map f))).mp
  rw [← Functor.map_comp,natural,Functor.map_comp,hn,Preadditive.neg_comp,
    Preadditive.comp_neg,Category.comp_id,Category.id_comp]

def suspendedCircle : Spaces.Objects.{u} :=
  ⟨suspension circleObject.val,suspension_isCGWH _ circleObject.property⟩

abbrev R := Enriched.F circleObject.{u} 0
abbrev circleProof := Enriched.freeSpec circleObject.{u} 0

theorem circleModel (P : Presentation.{u}) : Nonempty (CircleModel P circleProof) := by
  apply strictCircle P _ suspensionCircleTensors Convolution.tensor
  · intro A B D d m n k x y
    have he := (Convolution.pairing d).nat k (OrthogonalSpec.unit 0) x y
    rw [B.property.identity, Convolution.dsZero] at he
    exact he
  · exact fun d n y => (Convolution.pairing d).left n 0 y

abbrev gen (x : SpaceBridge.circle.{u}) := EnrichedSpec.gen 0 circleObject x

theorem doubleFree (M : CircleModel P circleProof) :
    letI := P.strict
    ∃ v : suspensionSpectrumOf suspendedCircle ≅ restriction.obj (R ⊗ R),
      ∀ s t, v.hom.hom.level 0 (suspMk circleObject.val s (M.q t)) =
        (P.d R R).p 0 0 (gen (M.q t)) (gen (M.q s)) := by
  letI := P.strict
  let K := Convolution.spaceSmash circleObject.{u} circleObject
  let X := suspensionSpectrumOf suspendedCircle.{u}
  let Y := restriction.obj (Enriched.F K 0)
  let j := Enriched.generator K 0
  let r : BasedMap suspendedCircle.val K.val := ⟨⟨M.r,M.r.continuous⟩,M.rb⟩
  let l : BasedMap K.val suspendedCircle.val :=
    ⟨⟨M.r.symm,M.r.symm.continuous⟩,M.r.symm_apply_eq.mpr M.rb.symm⟩
  obtain ⟨f,hf⟩ := (Enriched.seqZero suspendedCircle Y).2 (j.comp r)
  obtain ⟨g,hg⟩ := (Enriched.restrictedFree K X).2 l
  have ef (x : suspendedCircle.val) : f.hom.level 0 x = j (r x) :=
    congrArg (fun b : BasedMap suspendedCircle.val (Y.obj.stage 0) => b x) hf
  have eg (x : K.val) : g.hom.level 0 (j x) = l x :=
    congrArg (fun b : BasedMap K.val (X.obj.stage 0) => b x) hg
  let e : X ≅ Y := {
    hom := f
    inv := g
    hom_inv_id := by
      apply (Enriched.seqZero suspendedCircle X).1
      apply BasedMap.ext
      intro x
      exact (congrArg (g.hom.level 0) (ef x)).trans
        ((eg (r x)).trans (M.r.symm_apply_apply x))
    inv_hom_id := by
      apply (Enriched.restrictedFree K Y).1
      apply BasedMap.ext
      intro x
      exact (congrArg (f.hom.level 0) (eg x)).trans
        ((ef (l x)).trans (congrArg j (M.r.apply_symm_apply x))) }
  let w := Convolution.freeIso (K := circleObject) (N := circleObject)
    (a := 0) (b := 0) (P.d R R)
  refine ⟨e ≪≫ restriction.mapIso w.symm,?_⟩
  intro s t
  let x : suspendedCircle.val := suspMk circleObject.val s (M.q t)
  change (show Map _ _ from w.inv).level 0 (f.hom.level 0 x) = _
  erw [ef]
  have rx : r x = SpaceBridge.smashPoint _ _ (M.q t) (M.q s) := M.rule s _
  erw [rx]
  exact (R ⊗ R).property.identity 0 _


open private jzero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
open scoped OnePoint

theorem strictOdd (P : Presentation.{u}) :
    letI := P.strict
    letI := P.sym
    letI := stablePreadditiveStructure.{u}
    (restriction ⋙ localizeSpectrum).map (β_ R R).hom = -𝟙 _ := by
  letI := P.strict
  letI := P.sym
  letI := stablePreadditiveStructure.{u}
  obtain ⟨M⟩ := circleModel P
  obtain ⟨v,hv⟩ := doubleFree M
  let A := restriction.obj R.{u}
  let B := restriction.obj (R.{u} ⊗ R)
  let X := suspensionSpectrumOf suspendedCircle.{u}
  let w : suspensionFunctor.obj A ≅ B := (M.iso.app R).symm
  let b : B ⟶ B := restriction.map (β_ R R).hom
  let p (s t : I) := (P.d R R).p 0 0 (gen (M.q t)) (gen (M.q s))
  let x (s t : I) : X.obj.stage 0 := suspMk circleObject.val s (M.q t)
  let y (s t : I) : (suspensionFunctor.obj A).obj.stage 0 := suspMk _ s (gen (M.q t))
  have hw (s t) : w.hom.hom.level 0 (y s t) = p s t := M.coordinate R 0 s _
  have vb (s t) : b.hom.level 0 (p s t) = p t s := by
    obtain ⟨j,hj,he⟩ := P.braid 0 0
    rcases jzero j with h|h
    · obtain ⟨a,ha,_⟩ := hj 0 0
      rw [h] at ha
      cases ha
    · subst j
      exact (he R R (gen (M.q t)) (gen (M.q s))).trans ((R ⊗ R).property.identity 0 _)
  let f : X ⟶ B := v.hom ≫ b
  let g : X ⟶ B := v.hom ≫ w.inv ≫ reflectCoordinate A ≫ w.hom
  have vi (s t) : w.inv.hom.level 0 (p s t) = y s t := by
    rw [← hw]
    exact congrArg (fun a : suspensionFunctor.obj A ⟶ suspensionFunctor.obj A =>
      a.hom.level 0 (y s t)) w.hom_inv_id
  have eq (s t) : f.hom.level 0 (x t (unitInterval.symm s)) = g.hom.level 0 (x s t) := by
    have ev (r l) : v.hom.hom.level 0 (x r l) = p r l := hv r l
    change b.hom.level 0 (v.hom.hom.level 0 _) = w.hom.hom.level 0
      ((reflectCoordinate A).hom.level 0 (w.inv.hom.level 0 (v.hom.hom.level 0 _)))
    erw [ev,ev,vb,vi]
    exact (hw (unitInterval.symm s) t).symm
  have H := squareSwap quarterTurn quarterTurn_zero quarterTurn_one quarterTurn_boundary
    M.q M.quotient M.base M.fibers (f.hom.level 0) (g.hom.level 0) eq
  obtain ⟨a⟩ := (JointGeometry.StableModels.suspensionSpectrum_homotopy_iff
    (X := suspendedCircle.val) (E := B.obj) (f := f.hom) (g := g.hom)).mpr H
  have he : localizeSpectrum.map f = localizeSpectrum.map g :=
    JointGeometry.StableModels.localized_maps_eq_of_homotopy (f := f) (g := g) a
  have neg := negRef A (fun f => (Quillen.stableSusp f).mpr)
  change localizeSpectrum.map b = -𝟙 _
  unfold f g at he
  erw [Functor.map_comp,Functor.map_comp,cancel_epi,Functor.map_comp,Functor.map_comp,neg,
    Preadditive.neg_comp,Preadditive.comp_neg,Category.id_comp,← Functor.map_comp,
    w.inv_hom_id,CategoryTheory.Functor.map_id] at he
  exact he

open Functor.LaxMonoidal in
theorem derivedOdd (P : Presentation.{u}) :
    letI := P.derived
    letI := P.braiding
    letI := stablePreadditiveStructure.{u}
    letI := Preadditive.ofFullyFaithful P.comparison.fullyFaithfulInverse
    (β_ (orthQ.obj R) (orthQ.obj R)).hom = -𝟙 _ := by
  letI := P.model
  letI := P.strict
  letI := P.sym
  letI := P.closedCof
  letI := P.derived
  letI := P.braiding
  letI := P.descent
  letI := stablePreadditiveStructure.{u}
  letI := Preadditive.ofFullyFaithful P.comparison.fullyFaithfulInverse
  letI := P.comparison.fullyFaithfulInverse.additive_ofFullyFaithful
  let a : CofibrantObject Sp.{u} :=
    ⟨R,circleCofibrant P circleProof suspensionCircleTensors Enriched.freeLaw
      (fun _ hp => StableModel.diskTest LevelModel.orthConcrete hp 0 1)⟩
  let L := CofibrantObject.ι ⋙ orthQ.{u}
  have m : L.map (β_ a a).hom = -𝟙 _ := by
    apply P.comparison.inverse.map_injective
    rw [Functor.map_neg,P.comparison.inverse.map_id]
    change (orthQ ⋙ P.comparison.inverse).map (β_ R R).hom = -𝟙 _
    apply (cancel_mono (P.restricts.some.hom.app (R ⊗ R))).mp
    rw [P.restricts.some.hom.naturality,strictOdd P,Preadditive.comp_neg,
      Preadditive.neg_comp,Category.id_comp,Category.comp_id]
  change (β_ (L.obj a) (L.obj a)).hom = -𝟙 _
  apply (cancel_mono (μ L a a)).mp
  rw [← Functor.Braided.braided,m,Preadditive.comp_neg,Preadditive.neg_comp,
    Category.id_comp,Category.comp_id]

theorem sphereSystems : TowerSpec.sphereSystems.{u} := by
  intro P ht _
  letI := P.derived
  letI := P.braiding
  letI := stablePreadditiveStructure.{u}
  letI := Preadditive.ofFullyFaithful P.comparison.fullyFaithfulInverse
  letI : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  letI : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  letI : HasBinaryProducts Ho.{u} := Adjunction.hasLimitsOfShape_of_equivalence P.comparison.inverse
  letI : HasBinaryBiproducts Ho.{u} := HasBinaryBiproducts.of_hasBinaryProducts
  obtain ⟨D⟩ := oriented P ht
  have hc := circleCofibrant P circleProof suspensionCircleTensors Enriched.freeLaw
    (fun _ hp => StableModel.diskTest LevelModel.orthConcrete hp 0 1)
  let K := firstCoordinate P (orthQ.obj R)
    (strictComparison P R hc (circleModel P).some.iso Triangles.suspensionEquivalence)
  obtain ⟨v,_⟩ := orientedSuccessor K D.S D.a D.universal 0
  let t : D.S 1 ≅ orthQ.obj R :=
    v ≪≫ (tensorLeft (orthQ.obj R)).mapIso D.zero ≪≫ ρ_ _
  apply assemble D
  apply (cancel_mono (t.hom ⊗ₘ t.hom)).mp
  erw [← BraidedCategory.braiding_naturality,derivedOdd P, Preadditive.neg_comp,
    Preadditive.comp_neg,Category.id_comp,Category.comp_id]

end IndexGeometry.TOP05.TowerSpheres
