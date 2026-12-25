import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels_SuspensionGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels_SuspensionStableComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.QuillenLocalization
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.EqToHom
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels_SuspensionStableComparison
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs
open JointGeometry.StableModels.Specs

universe u

namespace JointGeometry.StableModels

section Homotopy

variable {E F : Spectrum.{u}} {f g h : E ⟶ F}

def SpectrumHomotopy.refl (f : E ⟶ F) : SpectrumHomotopy f f where
  level n := ContinuousMap.HomotopyRel.refl (f.level n).hom _
  commute n _ t x := f.commute n t x

def SpectrumHomotopy.symm (H : SpectrumHomotopy f g) : SpectrumHomotopy g f where
  level n := (H.level n).symm
  commute n s t x := H.commute n (unitInterval.symm s) t x

def SpectrumHomotopy.trans (H : SpectrumHomotopy f g) (K : SpectrumHomotopy g h) :
    SpectrumHomotopy f h where
  level n := (H.level n).trans (K.level n)
  commute n s t x := by
    simp only [ContinuousMap.HomotopyRel.trans_apply]
    split
    · exact H.commute n _ t x
    · exact K.commute n _ t x

private theorem piMap_eq_of_basedHomotopy {X Y : BasedSpace.{u}} {a b : BasedMap X Y}
    (H : a.hom.HomotopyRel b.hom {X.point}) (n : ℕ) :
    piMap a n = piMap b n := by
  ext v : 1
  refine Quotient.inductionOn v fun p => ?_
  apply Quotient.sound
  refine ⟨{
    toFun := fun y => H (y.1, p y.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
    map_zero_left := fun x => H.apply_zero (p x)
    map_one_left := fun x => H.apply_one (p x)
    prop' := ?_ }⟩
  intro t x hx
  change H (t, p x) = a (p x)
  exact H.eq_fst t (Set.mem_singleton_iff.mpr (p.property x hx))

theorem stablePiMap_eq_of_homotopy (H : SpectrumHomotopy f g) (j : ℤ) :
    stablePiMap f j = stablePiMap g j := by
  apply congrArg colimMap
  apply NatTrans.ext
  funext n
  change AddCommGrpCat.ofHom (piMap (f.level (tailStart j + n)) (excessDegree j + n)).toAdditive =
    AddCommGrpCat.ofHom (piMap (g.level (tailStart j + n)) (excessDegree j + n)).toAdditive
  rw [piMap_eq_of_basedHomotopy (H.level (tailStart j + n))]

end Homotopy

section SuspensionAdjunction

variable {X : BasedSpace.{u}} {E : Spectrum.{u}}

@[simp] theorem extension_level_zero (a : BasedMap X (E.stage 0)) :
    (suspensionSpectrumExtension a).level 0 = a := rfl

@[simp] theorem extension_level_succ (a : BasedMap X (E.stage 0)) (n : ℕ) (t : I)
    (x : (suspensionSpectrum X).stage n) :
    (suspensionSpectrumExtension a).level (n + 1) (suspMk _ t x) =
      E.structureMap n (suspMk _ t ((suspensionSpectrumExtension a).level n x)) := rfl

theorem extension_of_level_zero (f : suspensionSpectrum X ⟶ E) :
    suspensionSpectrumExtension (X := X) (f.level 0) = f := by
  apply SpectrumMap.ext
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro y
    refine Quot.inductionOn y fun p => ?_
    rcases p with ⟨t, x⟩
    change (suspensionSpectrumExtension (X := X) (f.level 0)).level (n + 1) (suspMk _ t x) =
      f.level (n + 1) (suspMk _ t x)
    calc
      _ = E.structureMap n (suspMk _ t ((suspensionSpectrumExtension (X := X)
          (f.level 0)).level n x)) := rfl
      _ = E.structureMap n (suspMk _ t (f.level n x)) :=
        congrArg (fun z => E.structureMap n (suspMk _ t z)) (ih x)
      _ = _ := (f.commute n t x).symm

/-- Evaluation at level zero is inverse to strict extension. -/
def suspensionSpectrumStrictAdjunction (X : BasedSpace.{u}) (E : Spectrum.{u}) :
    (suspensionSpectrum X ⟶ E) ≃ BasedMap X (E.stage 0) where
  toFun f := f.level 0
  invFun := suspensionSpectrumExtension
  left_inv := extension_of_level_zero
  right_inv _ := rfl

private def extendSuspensionHomotopy {U V W : BasedSpace.{u}} {a b : BasedMap U V}
    (H : a.hom.HomotopyRel b.hom {U.point}) (k : BasedMap (suspension V) W) :
    (k.comp (suspMap a)).hom.HomotopyRel (k.comp (suspMap b)).hom
      {(suspension U).point} where
  toFun := liftInterval
    ⟨fun p : I × (I × U) => k (suspMk V p.2.1 (H (p.1, p.2.2))), by
      exact k.hom.continuous.comp ((continuous_suspMk V).comp
        (continuous_snd.fst.prodMk (H.continuous.comp (continuous_fst.prodMk
          continuous_snd.snd))))⟩
    (by
      intro s x y hx
      have eq (p : I × U) (hp : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = U.point) :
          suspMk V p.1 (H (s, p.2)) = (suspension V).point := by
        apply suspMk_eq_point
        rcases hp with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · apply Or.inr ∘ Or.inr
          rw [h]
          exact (H.eq_fst s (Set.mem_singleton U.point)).trans a.point_eq
      exact congrArg k ((eq x hx.1).trans (eq y hx.2).symm))
  continuous_toFun := (liftInterval _ _).continuous
  map_zero_left y := by
    refine Quot.inductionOn y fun p => ?_
    change k (suspMk V p.1 (H (0, p.2))) = k (suspMk V p.1 (a p.2))
    rw [H.apply_zero]
  map_one_left y := by
    refine Quot.inductionOn y fun p => ?_
    change k (suspMk V p.1 (H (1, p.2))) = k (suspMk V p.1 (b p.2))
    rw [H.apply_one]
  prop' s y hy := by
    rw [Set.mem_singleton_iff.mp hy]
    change k (suspMk V 0 (H (s, U.point))) = k (suspMk V 0 (a U.point))
    rw [suspMk_eq_point (Or.inl rfl), suspMk_eq_point (Or.inl rfl)]

/-- A based homotopy at level zero extends through the structure maps. -/
def suspensionSpectrumExtensionHomotopy {a b : BasedMap X (E.stage 0)}
    (H : a.hom.HomotopyRel b.hom {X.point}) :
    SpectrumHomotopy (suspensionSpectrumExtension a) (suspensionSpectrumExtension b) where
  level := fun n => Nat.rec (motive := fun k =>
    ((suspensionSpectrumExtension a).level k).hom.HomotopyRel
      ((suspensionSpectrumExtension b).level k).hom {((suspensionSpectrum X).stage k).point})
    H (fun k h => extendSuspensionHomotopy h (E.structureMap k)) n
  commute _ _ _ _ := rfl

theorem suspensionSpectrum_homotopy_iff {f g : suspensionSpectrum X ⟶ E} :
    Nonempty (SpectrumHomotopy f g) ↔ (f.level 0).hom.HomotopicRel (g.level 0).hom {X.point} :=
  ⟨fun ⟨H⟩ => ⟨H.level 0⟩, fun ⟨H⟩ => by
    rw [← extension_of_level_zero f, ← extension_of_level_zero g]
    exact ⟨suspensionSpectrumExtensionHomotopy H⟩⟩

end SuspensionAdjunction


section Cylinder

open private compactlyGenerated_interval_prod weakHausdorff_prod collapse_isCGWH isClosed_point
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private def cylinder (X : BasedSpace.{u}) : BasedSpace.{u} :=
  based (Quot (collapseRel fun p : I × X => p.2 = X.point)) (Quot.mk _ (0, X.point))

private def cylinderMk (X : BasedSpace.{u}) (t : I) (x : X) : cylinder X :=
  Quot.mk _ (t, x)

private theorem continuous_cylinderMk (X : BasedSpace.{u}) :
    Continuous (fun p : I × X => cylinderMk X p.1 p.2) := continuous_quot_mk

private theorem cylinderMk_point (X : BasedSpace.{u}) (t : I) :
    cylinderMk X t X.point = (cylinder X).point :=
  Quot.sound ⟨rfl, rfl⟩

private theorem cylinder_isCGWH (X : BasedSpace.{u}) (hX : IsCGWH X) :
    IsCGWH (cylinder X) := by
  let := hX.1
  let : UCompactlyGeneratedSpace.{u} (I × X) := compactlyGenerated_interval_prod
  exact collapse_isCGWH (weakHausdorff_prod weakHausdorff_of_t2 hX.2)
    ((isClosed_point hX.2 X.point).preimage continuous_snd)

private def cylinderDesc {X Y : BasedSpace.{u}} (f : C(I × X, Y))
    (h : ∀ t, f (t, X.point) = Y.point) : BasedMap (cylinder X) Y where
  hom := ⟨Quot.lift f (by
    rintro ⟨s, x⟩ ⟨t, y⟩ ⟨hx, hy⟩
    change x = X.point at hx
    change y = X.point at hy
    rw [hx, hy, h, h]), continuous_quot_lift _ f.continuous⟩
  point_eq := h 0

private def cylinderStructureOnProduct (E : Spectrum.{u}) (n : ℕ) :
    C(I × cylinder (E.stage n), cylinder (E.stage (n + 1))) :=
  liftInterval
    ⟨fun p : I × (I × E.stage n) =>
        cylinderMk _ p.2.1 (E.structureMap n (suspMk _ p.1 p.2.2)),
      (continuous_cylinderMk _).comp (continuous_snd.fst.prodMk
        ((E.structureMap n).hom.continuous.comp ((continuous_suspMk _).comp
          (continuous_fst.prodMk continuous_snd.snd))))⟩
    (by
      rintro t ⟨s, x⟩ ⟨w, y⟩ ⟨hx, hy⟩
      change x = (E.stage n).point at hx
      change y = (E.stage n).point at hy
      subst x
      subst y
      change cylinderMk _ s (E.structureMap n (suspMk _ t (E.stage n).point)) =
        cylinderMk _ w (E.structureMap n (suspMk _ t (E.stage n).point))
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq,
        cylinderMk_point, cylinderMk_point])

private def cylinderSpectrum (E : Spectrum.{u}) : Spectrum.{u} where
  stage n := cylinder (E.stage n)
  structureMap n := suspDesc (cylinderStructureOnProduct E n) (by
    rintro ⟨t, y⟩ h
    revert h
    refine Quot.inductionOn y fun x h => ?_
    change cylinderMk _ x.1 (E.structureMap n (suspMk _ t x.2)) = _
    rcases h with h | h | h
    · rw [suspMk_eq_point (Or.inl h), BasedMap.point_eq, cylinderMk_point]
    · rw [suspMk_eq_point (Or.inr (Or.inl h)), BasedMap.point_eq, cylinderMk_point]
    · change Quot.mk _ x = Quot.mk _ (0, (E.stage n).point) at h
      exact (congrArg (fun z => cylinderStructureOnProduct E n (t, z)) h).trans
        (show cylinderMk _ 0 (E.structureMap n (suspMk _ t (E.stage n).point)) = _ by
          rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq, cylinderMk_point]))

private def convenientCylinder (E : ConvenientSpectrum.{u}) : ConvenientSpectrum.{u} :=
  ⟨cylinderSpectrum E.obj, fun n => cylinder_isCGWH _ (E.property n)⟩

private def cylinderEndpoint (E : ConvenientSpectrum.{u}) (t : I) :
    E ⟶ convenientCylinder E :=
  ⟨{
    level _n := ⟨⟨cylinderMk _ t,
      (continuous_cylinderMk _).comp (continuous_const.prodMk continuous_id)⟩,
      cylinderMk_point _ _⟩
    commute _ _ _ := rfl }⟩

private def cylinderProjection (E : ConvenientSpectrum.{u}) : convenientCylinder E ⟶ E :=
  ⟨{
    level _ := cylinderDesc ⟨Prod.snd, continuous_snd⟩ (fun _ => rfl)
    commute _n _t x := Quot.inductionOn x (fun _ => rfl) }⟩

private theorem cylinderEndpoint_projection (E : ConvenientSpectrum.{u}) (t : I) :
    cylinderEndpoint E t ≫ cylinderProjection E = 𝟙 E := by
  apply ObjectProperty.hom_ext convenientStages
  exact SpectrumMap.ext (fun _ _ => rfl)

private def segmentProduct (s t : I) : I :=
  ⟨(s : ℝ) * (t : ℝ), mul_nonneg s.2.1 t.2.1,
    (mul_le_mul_of_nonneg_right s.2.2 t.2.1).trans (by simpa using t.2.2)⟩

private def cylinder_projection_homotopy (E : ConvenientSpectrum.{u}) :
    SpectrumHomotopy ((cylinderProjection E ≫ cylinderEndpoint E 0).hom)
      (𝟙 (cylinderSpectrum E.obj)) where
  level n :=
    let c : C(I × cylinder (E.obj.stage n), cylinder (E.obj.stage n)) :=
      liftInterval
        ⟨fun p : I × (I × E.obj.stage n) =>
            cylinderMk _ (segmentProduct p.1 p.2.1) p.2.2,
          (continuous_cylinderMk _).comp
            (((continuous_subtype_val.comp continuous_fst).mul
                (continuous_subtype_val.comp continuous_snd.fst)).subtype_mk _
              |>.prodMk continuous_snd.snd)⟩
        (by
          rintro s ⟨t, x⟩ ⟨r, y⟩ ⟨hx, hy⟩
          change x = (E.obj.stage n).point at hx
          change y = (E.obj.stage n).point at hy
          exact Quot.sound ⟨hx, hy⟩)
    {
      toFun := c
      continuous_toFun := c.continuous
      map_zero_left y := by
        refine Quot.inductionOn y fun p => ?_
        change cylinderMk _ (segmentProduct 0 p.1) p.2 = cylinderMk _ 0 p.2
        congr 1
        apply Subtype.ext
        exact zero_mul _
      map_one_left y := by
        refine Quot.inductionOn y fun p => ?_
        change cylinderMk _ (segmentProduct 1 p.1) p.2 = cylinderMk _ p.1 p.2
        congr 1
        apply Subtype.ext
        exact one_mul _
      prop' s y hy := by
        rw [Set.mem_singleton_iff.mp hy]
        exact Quot.sound ⟨rfl, rfl⟩ }
  commute n s t y := Quot.inductionOn y (fun _ => rfl)

private theorem cylinderProjection_stable (E : ConvenientSpectrum.{u}) :
    convenientStableEquivalence (cylinderProjection E) := by
  intro j
  let P := stablePiFunctor j
  change IsIso (P.map (cylinderProjection E).hom)
  refine ⟨⟨P.map (cylinderEndpoint E 0).hom, ?_, ?_⟩⟩
  · rw [← P.map_comp]
    exact (stablePiMap_eq_of_homotopy (cylinder_projection_homotopy E) j).trans (P.map_id _)
  · rw [← P.map_comp]
    have h := congrArg InducedCategory.Hom.hom (cylinderEndpoint_projection E 0)
    change (cylinderEndpoint E 0).hom ≫ (cylinderProjection E).hom = 𝟙 _ at h
    rw [h, P.map_id]

private def homotopyFromCylinder {E F : ConvenientSpectrum.{u}} {f g : E ⟶ F}
    (H : SpectrumHomotopy f.hom g.hom) : convenientCylinder E ⟶ F :=
  ⟨{
    level n := cylinderDesc (H.level n).toContinuousMap
      (fun t => ((H.level n).eq_fst t (Set.mem_singleton _)).trans (f.hom.level n).point_eq)
    commute n s x := Quot.inductionOn x (fun p => H.commute n p.1 s p.2) }⟩

/-- A based spectrum homotopy makes the two maps equal in the stable localization. -/
theorem localized_maps_eq_of_homotopy {E F : ConvenientSpectrum.{u}} {f g : E ⟶ F}
    (H : SpectrumHomotopy f.hom g.hom) : stableLocalization.map f = stableLocalization.map g := by
  let L := stableLocalization.{u}
  let P := cylinderProjection E
  have : IsIso (L.map P) := convenientStableEquivalence.Q_inverts _ (cylinderProjection_stable E)
  have endpoints : L.map (cylinderEndpoint E 0) = L.map (cylinderEndpoint E 1) := by
    apply (cancel_mono (L.map P)).mp
    rw [← L.map_comp, ← L.map_comp, cylinderEndpoint_projection, cylinderEndpoint_projection]
  have h₀ : cylinderEndpoint E 0 ≫ homotopyFromCylinder H = f := by
    apply ObjectProperty.hom_ext convenientStages
    exact SpectrumMap.ext (fun n x => (H.level n).apply_zero x)
  have h₁ : cylinderEndpoint E 1 ≫ homotopyFromCylinder H = g := by
    apply ObjectProperty.hom_ext convenientStages
    exact SpectrumMap.ext (fun n x => (H.level n).apply_one x)
  change L.map f = L.map g
  calc
    L.map f = L.map (cylinderEndpoint E 0 ≫ homotopyFromCylinder H) :=
      congrArg L.map h₀.symm
    _ = L.map (cylinderEndpoint E 1 ≫ homotopyFromCylinder H) := by
      rw [L.map_comp, L.map_comp, endpoints]
    _ = L.map g := congrArg L.map h₁

end Cylinder


section Shift

open private zeroSpace_isCGWH from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

open SuspensionGeometry (suspensionFunctor forwardShiftFunctor)
open private forwardMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels_SuspensionGeometry

private def backwardMap {E F : Spectrum.{u}} (f : E ⟶ F) :
    backwardShift E ⟶ backwardShift F where
  level
    | 0 => BasedMap.id _
    | n + 1 => f.level n
  commute
    | 0 => fun _ _ => (f.level 0).point_eq
    | n + 1 => f.commute n

/-- Insert a point at level zero of a sequential spectrum. -/
def backwardShiftFunctor : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u} where
  obj E := ⟨backwardShift E.obj, fun
    | 0 => zeroSpace_isCGWH
    | n + 1 => E.property n⟩
  map f := ⟨backwardMap f.hom⟩
  map_id E := by
    apply ObjectProperty.hom_ext convenientStages
    exact SpectrumMap.ext (fun n => match n with | 0 => fun _ => rfl | _ + 1 => fun _ => rfl)
  map_comp f g := by
    apply ObjectProperty.hom_ext convenientStages
    exact SpectrumMap.ext (fun n => match n with | 0 => fun _ => rfl | _ + 1 => fun _ => rfl)

private def backwardForwardMap (E : ConvenientSpectrum.{u}) :
    (forwardShiftFunctor ⋙ backwardShiftFunctor).obj E ⟶ E :=
  ⟨{
    level
      | 0 => BasedMap.const _ _
      | n + 1 => BasedMap.id (E.obj.stage (n + 1))
    commute
      | 0 => fun t x => by
        change (E.obj.stage 1).point =
          E.obj.structureMap 0 (suspMk _ t (E.obj.stage 0).point)
        rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
      | _ + 1 => fun _ _ => rfl }⟩

private def backwardForwardComparison :
    forwardShiftFunctor.{u} ⋙ backwardShiftFunctor.{u} ⟶ 𝟭 _ where
  app := backwardForwardMap
  naturality E F f := by
    apply ObjectProperty.hom_ext convenientStages
    apply SpectrumMap.ext
    intro n x
    cases n with
    | zero => exact (f.hom.level 0).point_eq.symm
    | succ n => rfl

private def forwardBackwardIso :
    backwardShiftFunctor.{u} ⋙ forwardShiftFunctor.{u} ≅ 𝟭 _ :=
  NatIso.ofComponents (fun E => by
    have h : (backwardShiftFunctor ⋙ forwardShiftFunctor).obj E = E := by
      cases E
      rfl
    exact eqToIso h)
    (by
      rintro ⟨E, hE⟩ ⟨F, hF⟩ f
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      apply ObjectProperty.hom_ext convenientStages
      exact SpectrumMap.ext (fun _ _ => rfl))


private def stagePi (E : Spectrum.{u}) (k d : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (Additive (HomotopyGroup.Pi (d + 2) (E.stage k) (E.stage k).point))

private def stageStep (E : Spectrum.{u}) (k d : ℕ) :
    stagePi E k d ⟶ stagePi E (k + 1) (d + 1) :=
  AddCommGrpCat.ofHom
    (((piMap (E.structureMap k) (d + 1)).comp (suspendPi (E.stage k) d)).toAdditive)

private def stageMap {E F : Spectrum.{u}} (f : E ⟶ F) (k d : ℕ) :
    stagePi E k d ⟶ stagePi F k d :=
  AddCommGrpCat.ofHom (piMap (f.level k) d).toAdditive

private def piWindow (E : Spectrum.{u}) (k d : ℕ) : ℕ ⥤ AddCommGrpCat.{u} :=
  Functor.ofSequence (X := fun n => stagePi E (k + n) (d + n))
    (fun n => stageStep E (k + n) (d + n))

private def piWindowMap {E F : Spectrum.{u}} (f : E ⟶ F) (k d : ℕ) :
    piWindow E k d ⟶ piWindow F k d :=
  NatTrans.ofSequence (fun n => stageMap f (k + n) (d + n))
    (by
      intro n
      simp only [piWindow, Functor.ofSequence_map_homOfLE_succ]
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨a⟩
      apply congrArg Quotient.mk'
      apply GenLoop.ext
      intro v
      exact f.commute (k + n) (v (Fin.last _)) (a (Fin.init v)))

private abbrev nextIndex : ℕ ⥤ ℕ :=
  (show Monotone Nat.succ from fun _ _ => Nat.succ_le_succ).functor

private instance : nextIndex.Final :=
  (Monotone.final_functor_iff (show Monotone Nat.succ from fun _ _ => Nat.succ_le_succ)).2
    (fun n => ⟨n, Nat.le_succ n⟩)

private theorem nextIndex_map_succ (n : ℕ) :
    nextIndex.map (homOfLE (Nat.le_succ n)) = homOfLE (Nat.le_succ (n + 1)) :=
  Subsingleton.elim _ _

private theorem shift_index (k n : ℕ) : (k + n) + 1 = (k + 1) + n := by omega

private theorem forwardWindow_obj (E : Spectrum.{u}) (k d n : ℕ) :
    (piWindow (forwardShift E) k d).obj n = (piWindow E (k + 1) d).obj n :=
  congrArg (fun l => stagePi E l (d + n)) (shift_index k n)

private theorem nextWindow_obj (E : Spectrum.{u}) (k d n : ℕ) :
    (nextIndex ⋙ piWindow E k d).obj n = (piWindow E (k + 1) (d + 1)).obj n :=
  congrArg₂ (stagePi E) (shift_index k n) (shift_index d n)

private theorem stageStep_heq (E : Spectrum.{u}) {k d k' d' : ℕ}
    (hk : k = k') (hd : d = d') :
    HEq (stageStep E k d) (stageStep E k' d') := by subst k'; subst d'; rfl

private theorem stageMap_heq {E F : Spectrum.{u}} (f : E ⟶ F) {k d k' d' : ℕ}
    (hk : k = k') (hd : d = d') :
    HEq (stageMap f k d) (stageMap f k' d') := by subst k'; subst d'; rfl

private theorem naturality_of_heq {A B C D : AddCommGrpCat.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (h₀ : A = C) (h₁ : B = D) (h : HEq f g) :
    f ≫ eqToHom h₁ = eqToHom h₀ ≫ g := by
  subst C
  subst D
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using eq_of_heq h

private def forwardWindowComparison (E : Spectrum.{u}) (k d : ℕ) :
    piWindow (forwardShift E) k d ⟶ piWindow E (k + 1) d :=
  NatTrans.ofSequence (fun n => eqToHom (forwardWindow_obj E k d n)) (by
    intro n
    apply naturality_of_heq
    simp only [piWindow, Functor.ofSequence_map_homOfLE_succ]
    exact stageStep_heq E (shift_index k n) rfl)

private def nextWindowComparison (E : Spectrum.{u}) (k d : ℕ) :
    nextIndex ⋙ piWindow E k d ⟶ piWindow E (k + 1) (d + 1) :=
  NatTrans.ofSequence (fun n => eqToHom (nextWindow_obj E k d n)) (by
    intro n
    apply naturality_of_heq
    simp only [Functor.comp_map, nextIndex_map_succ, piWindow, Functor.ofSequence_map_homOfLE_succ]
    exact stageStep_heq E (shift_index k n) (shift_index d n))

private theorem forwardWindowComparison_naturality {E F : Spectrum.{u}} (f : E ⟶ F)
    (k d : ℕ) :
    piWindowMap (forwardMap f) k d ≫ forwardWindowComparison F k d =
      forwardWindowComparison E k d ≫ piWindowMap f (k + 1) d := by
  apply NatTrans.ext
  funext n
  exact naturality_of_heq (forwardWindow_obj E k d n) (forwardWindow_obj F k d n)
    (stageMap_heq f (shift_index k n) rfl)

private theorem nextWindowComparison_naturality {E F : Spectrum.{u}} (f : E ⟶ F)
    (k d : ℕ) :
    Functor.whiskerLeft nextIndex (piWindowMap f k d) ≫ nextWindowComparison F k d =
      nextWindowComparison E k d ≫ piWindowMap f (k + 1) (d + 1) := by
  apply NatTrans.ext
  funext n
  exact naturality_of_heq (nextWindow_obj E k d n) (nextWindow_obj F k d n)
    (stageMap_heq f (shift_index k n) (shift_index d n))

private theorem isIso_iff_of_square {C : Type*} [Category* C] {A B D E : C}
    (f : A ⟶ B) (g : D ⟶ E) (a : A ⟶ D) (b : B ⟶ E)
    [IsIso a] [IsIso b] (h : f ≫ b = a ≫ g) : IsIso f ↔ IsIso g := by
  constructor
  · intro i
    have : IsIso (a ≫ g) := h ▸ inferInstanceAs (IsIso (f ≫ b))
    exact IsIso.of_isIso_comp_left a g
  · intro i
    have : IsIso (f ≫ b) := h.symm ▸ inferInstanceAs (IsIso (a ≫ g))
    exact IsIso.of_isIso_comp_right f b

private theorem forwardWindow_isIso_iff {E F : Spectrum.{u}} (f : E ⟶ F) (k d : ℕ) :
    IsIso (colimMap (piWindowMap (forwardMap f) k d)) ↔
      IsIso (colimMap (piWindowMap f (k + 1) d)) := by
  have appIso (X : Spectrum.{u}) (n : ℕ) :
      IsIso ((forwardWindowComparison X k d).app n) := by
    change IsIso (eqToHom (forwardWindow_obj X k d n))
    infer_instance
  have (X : Spectrum.{u}) : IsIso (forwardWindowComparison X k d) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_iff_of_square _ _ (colimMap (forwardWindowComparison E k d))
    (colimMap (forwardWindowComparison F k d)) (by
      change colim.map (piWindowMap (forwardMap f) k d) ≫ colim.map
        (forwardWindowComparison F k d) = colim.map (forwardWindowComparison E k d) ≫
        colim.map (piWindowMap f (k + 1) d)
      rw [← Functor.map_comp, ← Functor.map_comp, forwardWindowComparison_naturality])

private theorem nextWindow_isIso_iff {E F : Spectrum.{u}} (f : E ⟶ F) (k d : ℕ) :
    IsIso (colimMap (piWindowMap f (k + 1) (d + 1))) ↔
      IsIso (colimMap (piWindowMap f k d)) := by
  have appIso (X : Spectrum.{u}) (n : ℕ) :
      IsIso ((nextWindowComparison X k d).app n) := by
    change IsIso (eqToHom (nextWindow_obj X k d n))
    infer_instance
  have (X : Spectrum.{u}) : IsIso (nextWindowComparison X k d) :=
    NatIso.isIso_of_isIso_app _
  let f' := colimMap (Functor.whiskerLeft nextIndex (piWindowMap f k d))
  have h₁ := isIso_iff_of_square f' (colimMap (piWindowMap f (k + 1) (d + 1)))
    (colimMap (nextWindowComparison E k d)) (colimMap (nextWindowComparison F k d))
    (by
      change colim.map (Functor.whiskerLeft nextIndex (piWindowMap f k d)) ≫ colim.map
        (nextWindowComparison F k d) = colim.map (nextWindowComparison E k d) ≫
        colim.map (piWindowMap f (k + 1) (d + 1))
      rw [← Functor.map_comp, ← Functor.map_comp, nextWindowComparison_naturality])
  have h₂ := isIso_iff_of_square f' (colimMap (piWindowMap f k d))
    (colimit.pre (piWindow E k d) nextIndex) (colimit.pre (piWindow F k d) nextIndex)
    (by
      apply colimit.hom_ext
      intro n
      simp only [f', ι_colimMap_assoc, colimit.ι_pre, colimit.ι_pre_assoc, Functor.whiskerLeft_app]
      rw [ι_colimMap])
  exact h₁.symm.trans h₂

/-- Advancing the level shifts stable homotopy degree by one, at the level of
the induced isomorphism test for any strict map. -/
theorem forwardShift_isIso_stablePiMap_iff {E F : Spectrum.{u}} (f : E ⟶ F) (j : ℤ) :
    IsIso (stablePiMap (forwardMap f) j) ↔ IsIso (stablePiMap f (j - 1)) := by
  change IsIso (colimMap (piWindowMap (forwardMap f) (tailStart j) (excessDegree j))) ↔
    IsIso (colimMap (piWindowMap f (tailStart (j - 1)) (excessDegree (j - 1))))
  rw [forwardWindow_isIso_iff]
  by_cases hj : j ≤ 2
  · have hk : tailStart (j - 1) = tailStart j + 1 := by unfold tailStart; omega
    have hd : excessDegree (j - 1) = excessDegree j := by unfold excessDegree; omega
    rw [hk, hd]
  · have hk : tailStart j = 0 := by unfold tailStart; omega
    have hk' : tailStart (j - 1) = 0 := by unfold tailStart; omega
    have hd : excessDegree j = excessDegree (j - 1) + 1 := by unfold excessDegree; omega
    rw [hk, hk', hd, nextWindow_isIso_iff]

theorem forwardShift_stableEquivalence_iff {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    convenientStableEquivalence (forwardShiftFunctor.map f) ↔ convenientStableEquivalence f := by
  constructor
  · intro h j
    have he : j + 1 - 1 = j := by omega
    have hh := (forwardShift_isIso_stablePiMap_iff f.hom (j + 1)).1 (h (j + 1))
    exact Eq.mp (congrArg (fun q => IsIso (stablePiMap f.hom q)) he) hh
  · intro h j
    exact (forwardShift_isIso_stablePiMap_iff f.hom j).2 (h (j - 1))

private theorem backwardShift_stableEquivalence_iff {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    convenientStableEquivalence (backwardShiftFunctor.map f) ↔ convenientStableEquivalence f := by
  rw [← forwardShift_stableEquivalence_iff]
  rfl

private theorem backwardForwardMap_stable (E : ConvenientSpectrum.{u}) :
    convenientStableEquivalence (backwardForwardMap E) := by
  apply (forwardShift_stableEquivalence_iff _).1
  intro j
  have h : (forwardShiftFunctor.map (backwardForwardMap E)).hom = 𝟙 (forwardShift E.obj) :=
    SpectrumMap.ext fun _ _ => rfl
  change IsIso ((stablePiFunctor j).map (forwardShiftFunctor.map (backwardForwardMap E)).hom)
  have hi : IsIso ((stablePiFunctor j).map (𝟙 (forwardShift E.obj))) :=
    Functor.map_isIso _ _
  exact (congrArg (stablePiFunctor j).map h).symm ▸ hi


private theorem forwardLocalization_inverts :
    convenientStableEquivalence.{u}.IsInvertedBy (forwardShiftFunctor ⋙ stableLocalization) := by
  intro E F f hf
  exact convenientStableEquivalence.Q_inverts _ ((forwardShift_stableEquivalence_iff f).2 hf)

private theorem backwardLocalization_inverts :
    convenientStableEquivalence.{u}.IsInvertedBy (backwardShiftFunctor ⋙ stableLocalization) := by
  intro E F f hf
  exact convenientStableEquivalence.Q_inverts _ ((backwardShift_stableEquivalence_iff f).2 hf)

private def localizedForward : stableCategory.{u} ⥤ stableCategory.{u} :=
  Localization.Construction.lift _ forwardLocalization_inverts

private def localizedBackward : stableCategory.{u} ⥤ stableCategory.{u} :=
  Localization.Construction.lift _ backwardLocalization_inverts

private theorem localizedForward_fac :
    stableLocalization.{u} ⋙ localizedForward = forwardShiftFunctor ⋙ stableLocalization :=
  Localization.Construction.fac _ _

private theorem localizedBackward_fac :
    stableLocalization.{u} ⋙ localizedBackward = backwardShiftFunctor ⋙ stableLocalization :=
  Localization.Construction.fac _ _

private def backwardForwardLocalizedIso :
    (forwardShiftFunctor.{u} ⋙ backwardShiftFunctor) ⋙ stableLocalization ≅ stableLocalization :=
  NatIso.ofComponents
    (fun E => by
      have : IsIso (stableLocalization.map (backwardForwardMap E)) :=
        convenientStableEquivalence.Q_inverts _ (backwardForwardMap_stable E)
      exact asIso (stableLocalization.map (backwardForwardMap E))) (by
    intro E F f
    change stableLocalization.map ((forwardShiftFunctor ⋙ backwardShiftFunctor).map f) ≫
      stableLocalization.map (backwardForwardMap F) =
      stableLocalization.map (backwardForwardMap E) ≫ stableLocalization.map f
    rw [← stableLocalization.map_comp, ← stableLocalization.map_comp]
    exact congrArg stableLocalization.map (backwardForwardComparison.naturality f))

private def descendShiftIso (A B : stableCategory.{u} ⥤ stableCategory.{u})
    (e : stableLocalization ⋙ A ≅ stableLocalization ⋙ B) : A ≅ B :=
  NatIso.ofComponents
    (fun X => (eqToIso (congrArg A.obj
        ((Localization.Construction.objEquiv convenientStableEquivalence).right_inv X))).symm ≪≫
      e.app ((Localization.Construction.objEquiv convenientStableEquivalence).symm X) ≪≫
      eqToIso (congrArg B.obj
        ((Localization.Construction.objEquiv convenientStableEquivalence).right_inv X)))
    (by
      intro X Y f
      exact (Localization.Construction.natTransExtension e.hom).naturality f)

/-- On the stable localization the forward and backward shifts are inverse
equivalences. -/
def stableShiftEquivalence : stableCategory.{u} ≌ stableCategory.{u} :=
  CategoryTheory.Equivalence.mk localizedForward localizedBackward
    ((descendShiftIso (localizedForward ⋙ localizedBackward) (𝟭 _)
      (by
        change (stableLocalization ⋙ localizedForward) ⋙ localizedBackward ≅ stableLocalization
        rw [localizedForward_fac]
        change forwardShiftFunctor ⋙ (stableLocalization ⋙ localizedBackward) ≅ stableLocalization
        rw [localizedBackward_fac]
        exact backwardForwardLocalizedIso)).symm)
    (descendShiftIso (localizedBackward ⋙ localizedForward) (𝟭 _)
      (by
        change (stableLocalization ⋙ localizedBackward) ⋙ localizedForward ≅ stableLocalization
        rw [localizedBackward_fac]
        change backwardShiftFunctor ⋙ (stableLocalization ⋙ localizedForward) ≅ stableLocalization
        rw [localizedForward_fac]
        exact Functor.isoWhiskerRight forwardBackwardIso stableLocalization))

theorem stableShiftEquivalence_forward :
    Nonempty ((forwardShiftFunctor.{u} ⋙ stableLocalization) ≅
      stableLocalization ⋙ stableShiftEquivalence.functor) :=
  ⟨eqToIso localizedForward_fac.symm⟩

theorem stableShiftEquivalence_backward :
    Nonempty ((backwardShiftFunctor.{u} ⋙ stableLocalization) ≅
      stableLocalization ⋙ stableShiftEquivalence.inverse) :=
  ⟨eqToIso localizedBackward_fac.symm⟩

/-- The tensor suspension represents the forward shift in the stable category. -/
theorem suspensionShiftEquivalence_conditional
    (comparison : SuspensionStableComparison.Specs.Expected.suspensionLocalizationIso.{u}) :
    Expected.suspensionShiftEquivalence.{u} := by
  obtain ⟨suspensionToShift⟩ := comparison
  obtain ⟨shiftToEquivalence⟩ := stableShiftEquivalence_forward.{u}
  exact ⟨suspensionFunctor, forwardShiftFunctor, backwardShiftFunctor,
    fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun {_ _} _ _ => HEq.rfl, fun {_ _} _ _ => HEq.rfl, fun {_ _} _ _ => HEq.rfl,
    stableShiftEquivalence, ⟨suspensionToShift ≪≫ shiftToEquivalence⟩,
    ⟨shiftToEquivalence⟩, stableShiftEquivalence_backward⟩

section Omega

open JointGeometry.CWReplacement.Specs
open private loopPiMulEquiv from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope
open private higherInduced_bijective_at from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_Cellular

private theorem piMap_bijective_of_weakEquivalence {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (hf : P202Specs.Topology.IsWeakHomotopyEquivalence f.hom) (d : ℕ) :
    Function.Bijective (piMap f d) := by
  have hh := higherInduced_bijective_at f.hom hf f.point_eq (d + 1)
  have heq :
      (fun x => MulOpposite.op (piMap f d x)) =
      (fun x => P202Specs.Topology.higherInduced (d + 1)
        ⟨f.hom, f.point_eq⟩ (MulOpposite.op x)) := by
    funext x
    exact Quotient.inductionOn x (fun _ => rfl)
  have h' : Function.Bijective (fun x => MulOpposite.op (piMap f d x)) := by
    rw [heq]
    exact hh.comp MulOpposite.opEquiv.bijective
  exact ⟨fun _ _ h => h'.1 (congrArg MulOpposite.op h), fun y => by
    obtain ⟨x, hx⟩ := h'.2 (MulOpposite.op y)
    exact ⟨x, MulOpposite.op_injective hx⟩⟩

private theorem stageStep_isIso_of_omega (E : Spectrum.{u}) (hE : IsOmegaSpectrum E)
    (n d : ℕ) : IsIso (stageStep E n d) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  have h := (loopPiMulEquiv (E.stage (n + 1)) d).bijective.comp
    (piMap_bijective_of_weakEquivalence (adjoint (E.structureMap n)) (hE n) d)
  have he : (fun x => stageStep E n d x) =
      (fun x => loopPiMulEquiv (E.stage (n + 1)) d (piMap (adjoint (E.structureMap n)) d x)) := by
    funext x
    refine Quotient.inductionOn x fun p => ?_
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun _ => rfl
  exact Eq.mp (congrArg Function.Bijective he.symm) h

private theorem omegaWindow_map_isIso (E : Spectrum.{u}) (hE : IsOmegaSpectrum E)
    (k d : ℕ) {i j : ℕ} (a : i ⟶ j) : IsIso ((piWindow E k d).map a) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (leOfHom a)
  subst j
  revert a
  induction m with
  | zero =>
    intro a
    have h : a = 𝟙 i := Subsingleton.elim _ _
    rw [h]
    exact Functor.map_isIso _ _
  | succ m ih =>
    intro a
    let b : i ⟶ i + m := homOfLE (Nat.le_add_right i m)
    let c : i + m ⟶ i + m + 1 := homOfLE (Nat.le_succ _)
    have h : a = b ≫ c := Subsingleton.elim _ _
    have := ih b
    have hc : IsIso ((piWindow E k d).map c) := by
      change IsIso ((piWindow E k d).map (homOfLE (Nat.le_succ (i + m))))
      simp only [piWindow, Functor.ofSequence_map_homOfLE_succ]
      exact stageStep_isIso_of_omega E hE _ _
    rw [h, Functor.map_comp]
    infer_instance

private theorem omegaWindow_ι_isIso (E : Spectrum.{u}) (hE : IsOmegaSpectrum E)
    (k d m : ℕ) : IsIso (colimit.ι (piWindow E k d) m) := by
  let D := piWindow E k d
  let a : ∀ n : ℕ, 0 ⟶ n := fun n => homOfLE (Nat.zero_le n)
  have hi (n : ℕ) : IsIso (D.map (a n)) := omegaWindow_map_isIso E hE k d (a n)
  let c : Cocone D :=
    { pt := D.obj 0
      ι :=
        { app n := inv (D.map (a n))
          naturality n n' f := by
            apply (cancel_epi (D.map (a n))).mp
            calc
              _ = (D.map (a n) ≫ D.map f) ≫ inv (D.map (a n')) :=
                (Category.assoc _ _ _).symm
              _ = 𝟙 _ := by
                rw [← D.map_comp, Subsingleton.elim (a n ≫ f) (a n'), IsIso.hom_inv_id]
              _ = _ := by
                change 𝟙 _ = D.map (a n) ≫ inv (D.map (a n)) ≫ 𝟙 _
                rw [Category.comp_id, IsIso.hom_inv_id] } }
  have hc : ∀ n, D.map (a n) ≫ colimit.ι D n = colimit.ι D 0 :=
    fun n => colimit.w D (a n)
  have hz : IsIso (colimit.ι D 0) := by
    refine ⟨⟨colimit.desc D c, ?_, ?_⟩⟩
    · rw [colimit.ι_desc]
      change inv (D.map (a 0)) = 𝟙 _
      have h0 : D.map (a 0) = 𝟙 _ :=
        (congrArg D.map (Subsingleton.elim (a 0) (𝟙 0))).trans (D.map_id 0)
      have hh := IsIso.hom_inv_id (D.map (a 0))
      exact ((Category.id_comp _).symm.trans
        ((congrArg (fun p => p ≫ inv (D.map (a 0))) h0.symm).trans hh))
    · apply colimit.hom_ext
      intro n
      rw [colimit.ι_desc_assoc, Category.comp_id]
      change inv (D.map (a n)) ≫ colimit.ι D 0 = colimit.ι D n
      rw [← hc n, IsIso.inv_hom_id_assoc]
  change IsIso (colimit.ι D m)
  have : IsIso (D.map (a m) ≫ colimit.ι D m) := (hc m).symm ▸ hz
  exact IsIso.of_isIso_comp_left (D.map (a m)) (colimit.ι D m)

/-- Stable equivalences between Ω-spectra induce isomorphisms in the
abelian range of based homotopy at every level. -/
theorem omegaLevel_piMap_bijective {E F : Spectrum.{u}} (f : E ⟶ F)
    (hE : IsOmegaSpectrum E) (hF : IsOmegaSpectrum F) (hf : stableEquivalence f)
    (n d : ℕ) : Function.Bijective (piMap (f.level n) d) := by
  let j : ℤ := (d : ℤ) + 2 - n
  let m := min n d
  have hn : tailStart j + m = n := by
    unfold j m tailStart
    omega
  have hd : excessDegree j + m = d := by
    unfold j m excessDegree
    omega
  let τ := piWindowMap f (tailStart j) (excessDegree j)
  have hiE : IsIso (colimit.ι (piWindow E (tailStart j) (excessDegree j)) m) :=
    omegaWindow_ι_isIso E hE _ _ m
  have hiF : IsIso (colimit.ι (piWindow F (tailStart j) (excessDegree j)) m) :=
    omegaWindow_ι_isIso F hF _ _ m
  have ht : IsIso (colimMap τ) := hf j
  have ha : IsIso (τ.app m) :=
    (isIso_iff_of_square _ _ (colimit.ι _ m) (colimit.ι _ m) (ι_colimMap τ m).symm).2 ht
  change IsIso (stageMap f (tailStart j + m) (excessDegree j + m)) at ha
  rw [hn, hd] at ha
  exact (ConcreteCategory.isIso_iff_bijective (stageMap f n d)).1 ha

def basedPiMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) (d : ℕ) :
    HomotopyGroup.Pi d X X.point → HomotopyGroup.Pi d Y Y.point :=
  Quotient.map (mapLoop f) (fun _ _ => mapLoop_homotopic f)

private theorem basedPiMap_bijective_of_weakEquivalence {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (hf : P202Specs.Topology.IsWeakHomotopyEquivalence f.hom) (d : ℕ) :
    Function.Bijective (basedPiMap f d) := by
  cases d with
  | zero =>
    let eX := HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := X.point)
    let eY := HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := Y.point)
    have h : eY ∘ basedPiMap f 0 = P202Specs.Topology.componentMap f.hom ∘ eX := by
      funext x
      exact Quotient.inductionOn x (fun _ => rfl)
    apply (eY.bijective.of_comp_iff' (basedPiMap f 0)).1
    rw [h]
    exact hf.1.comp eX.bijective
  | succ d =>
    have h := higherInduced_bijective_at f.hom hf f.point_eq d
    have heq :
        MulOpposite.op ∘ basedPiMap f (d + 1) =
        P202Specs.Topology.higherInduced d ⟨f.hom, f.point_eq⟩ ∘ MulOpposite.op := by
      funext x
      exact Quotient.inductionOn x (fun _ => rfl)
    apply (MulOpposite.opEquiv.bijective.of_comp_iff' (basedPiMap f (d + 1))).1
    change Function.Bijective (MulOpposite.op ∘ basedPiMap f (d + 1))
    rw [heq]
    exact h.comp MulOpposite.opEquiv.bijective

open JointGeometry.CWReplacement JointGeometry.CWReplacement.LoopTelescopeModel in
private theorem omegaLevel_bijective_of_succ {E F : Spectrum.{u}} (f : E ⟶ F)
    (hE : IsOmegaSpectrum E) (hF : IsOmegaSpectrum F) (n d : ℕ)
    (h : Function.Bijective (basedPiMap (f.level (n + 1)) (d + 1))) :
    Function.Bijective (basedPiMap (f.level n) d) := by
  let a (S : Spectrum.{u}) := loopPiEquiv (S.stage (n + 1)) d ∘
    basedPiMap (adjoint (S.structureMap n)) d
  have ha (S : Spectrum.{u}) (hS : IsOmegaSpectrum S) : Function.Bijective (a S) :=
    (loopPiEquiv _ _).bijective.comp (basedPiMap_bijective_of_weakEquivalence _ (hS n) d)
  have hs : a F ∘ basedPiMap (f.level n) d =
      basedPiMap (f.level (n + 1)) (d + 1) ∘ a E := by
    funext x
    refine Quotient.inductionOn x fun p => ?_
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro v
    exact (f.commute n (v (Fin.last _)) (p (Fin.init v))).symm
  apply ((ha F hF).of_comp_iff' (basedPiMap (f.level n) d)).1
  rw [hs]
  exact h.comp (ha E hE)

/-- Stable equivalences between Ω-spectra induce bijections on every
based cubical homotopy set, also in degrees zero and one. -/
theorem omegaLevel_basedPiMap_bijective {E F : Spectrum.{u}} (f : E ⟶ F)
    (hE : IsOmegaSpectrum E) (hF : IsOmegaSpectrum F) (hf : stableEquivalence f)
    (n d : ℕ) : Function.Bijective (basedPiMap (f.level n) d) := by
  rcases d with _ | _ | d
  · exact omegaLevel_bijective_of_succ f hE hF n 0
      (omegaLevel_bijective_of_succ f hE hF (n + 1) 1
        (omegaLevel_piMap_bijective f hE hF hf (n + 2) 0))
  · exact omegaLevel_bijective_of_succ f hE hF n 1
      (omegaLevel_piMap_bijective f hE hF hf (n + 1) 0)
  · exact omegaLevel_piMap_bijective f hE hF hf n d

theorem omegaLevel_componentMap_bijective {E F : Spectrum.{u}} (f : E ⟶ F)
    (hE : IsOmegaSpectrum E) (hF : IsOmegaSpectrum F) (hf : stableEquivalence f)
    (n : ℕ) : Function.Bijective (P202Specs.Topology.componentMap (f.level n).hom) := by
  let eE := HomotopyGroup.pi0EquivZerothHomotopy (X := E.stage n) (x := (E.stage n).point)
  let eF := HomotopyGroup.pi0EquivZerothHomotopy (X := F.stage n) (x := (F.stage n).point)
  have hs : P202Specs.Topology.componentMap (f.level n).hom ∘ eE =
      eF ∘ basedPiMap (f.level n) 0 := by
    funext x
    exact Quotient.inductionOn x (fun _ => rfl)
  have h : Function.Bijective (P202Specs.Topology.componentMap (f.level n).hom ∘ eE) :=
    hs.symm ▸ eF.bijective.comp (omegaLevel_basedPiMap_bijective f hE hF hf n 0)
  exact (eE.bijective.of_comp_iff (P202Specs.Topology.componentMap (f.level n).hom)).1 h

section LoopTranslation

open JointGeometry.CWReplacement.LoopTelescopeModel
open P202Specs.Topology
open private translateLoop translateLoop_weak bijective_along_path
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.QuillenLocalization

private theorem higher_bijective_of_basedPiMap {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (d : ℕ) (h : Function.Bijective (basedPiMap f (d + 1))) :
    Function.Bijective (higherInduced d (⟨f.hom, f.point_eq⟩ : PointedMap X Y X.point Y.point)) := by
  have he :
      higherInduced d (⟨f.hom, f.point_eq⟩ : PointedMap X Y X.point Y.point) =
        MulOpposite.op ∘ basedPiMap f (d + 1) ∘ MulOpposite.unop := by
    funext x
    exact Quotient.inductionOn (MulOpposite.unop x) (fun _ => rfl)
  rw [he]
  exact MulOpposite.opEquiv.bijective.comp (h.comp MulOpposite.opEquiv.symm.bijective)

private theorem loopMap_higher_bijective {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (d : ℕ) (p : loops X) (hb : Function.Bijective (basedPiMap (loopMap f) (d + 1))) :
    Function.Bijective (higherInduced d
      (⟨(loopMap f).hom, rfl⟩ : PointedMap (loops X) (loops Y) p (loopMap f p))) := by
  let g := loopMap f
  let eX := (loops X).point
  let eY := (loops Y).point
  let p' : loops X := (asPath p).trans (asPath eX)
  let A : PointedMap (loops X) (loops X) eX p' := ⟨translateLoop (asPath p), rfl⟩
  have trans_naturality (q : loops X) :
      g ((asPath p).trans (asPath q)) = (asPath (g p)).trans (asPath (g q)) := by
    apply loop_ext
    intro t
    change f ((asPath p |>.trans (asPath q)) t) =
      (asPath (g p) |>.trans (asPath (g q))) t
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  let B : PointedMap (loops Y) (loops Y) eY (g p') :=
    ⟨translateLoop (asPath (g p)), by
      have h := trans_naturality eX
      rw [g.point_eq] at h
      exact h.symm⟩
  let G : PointedMap (loops X) (loops Y) eX eY := ⟨g.hom, g.point_eq⟩
  let D : PointedMap (loops X) (loops Y) p' (g p') := ⟨g.hom, rfl⟩
  have hA := higherInduced_bijective_at A.map
    ((KTheoryFoundations.Topology.whiteheadCompatibility _).mp (translateLoop_weak (asPath p)))
    A.point d
  have hB := higherInduced_bijective_at B.map
    ((KTheoryFoundations.Topology.whiteheadCompatibility _).mp (translateLoop_weak (asPath (g p))))
    B.point d
  have hD : Function.Bijective (higherInduced d D) := by
    apply (hA.of_comp_iff (higherInduced d D)).1
    have h : D.comp A = B.comp G := by
      change PointedMap.mk _ _ = PointedMap.mk _ _
      congr 1
      exact ContinuousMap.ext trans_naturality
    have he : higherInduced d D ∘ higherInduced d A =
        higherInduced d B ∘ higherInduced d G := by
      simp only [← MonoidHom.coe_comp, ← P202.Topology.higherInduced_comp, h]
    rw [he]
    exact hB.comp (higher_bijective_of_basedPiMap g d hb)
  let H := Path.Homotopy.transRefl (asPath p)
  let path : Path p' p := ⟨⟨H.eval, Path.continuous_uncurry_iff.mp H.continuous⟩,
    H.eval_zero, H.eval_one⟩
  have hh := bijective_along_path g.hom path d
    ((MulOpposite.opEquiv.symm.bijective.comp hD).comp MulOpposite.opEquiv.bijective)
  exact (MulOpposite.opEquiv.bijective.comp hh).comp MulOpposite.opEquiv.symm.bijective

private theorem loopMap_basedPiMap_bijective {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (d : ℕ) (h : Function.Bijective (basedPiMap f (d + 1))) :
    Function.Bijective (basedPiMap (loopMap f) d) := by
  let eX := JointGeometry.CWReplacement.loopPiEquiv X d
  let eY := JointGeometry.CWReplacement.loopPiEquiv Y d
  have he : eY ∘ basedPiMap (loopMap f) d = basedPiMap f (d + 1) ∘ eX := by
    funext x
    refine Quotient.inductionOn x fun p => ?_
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  exact (eY.bijective.of_comp_iff' _).1 (he.symm ▸ h.comp eX.bijective)

/-- Between Ω-spectra a stable equivalence is a weak equivalence at every
level, including at all non-basepoint components. -/
theorem omegaLevel_weakEquivalence {E F : Spectrum.{u}} (f : E ⟶ F)
    (hE : IsOmegaSpectrum E) (hF : IsOmegaSpectrum F) (hf : stableEquivalence f)
    (n : ℕ) : IsWeakHomotopyEquivalence (f.level n).hom := by
  refine ⟨omegaLevel_componentMap_bijective f hE hF hf n, fun d x => ?_⟩
  let a := adjoint (E.structureMap n)
  let b := adjoint (F.structureMap n)
  let g := loopMap (f.level (n + 1))
  let A : PointedMap _ _ x (a x) := ⟨a.hom, rfl⟩
  let G : PointedMap _ _ (a x) (g (a x)) := ⟨g.hom, rfl⟩
  let D : PointedMap _ _ x (f.level n x) := ⟨(f.level n).hom, rfl⟩
  have hc (z : E.stage n) : b (f.level n z) = g (a z) :=
    loop_ext (fun t => (f.commute n t z).symm)
  let B : PointedMap _ _ (f.level n x) (g (a x)) := ⟨b.hom, hc x⟩
  have hBA : B.comp D = G.comp A := by
    change PointedMap.mk _ _ = PointedMap.mk _ _
    congr 1
    exact ContinuousMap.ext hc
  have he : higherInduced d B ∘ higherInduced d D =
      higherInduced d G ∘ higherInduced d A := by
    simp only [← MonoidHom.coe_comp, ← P202.Topology.higherInduced_comp, hBA]
  have hB := higherInduced_bijective_at b.hom (hF n) (hc x) d
  apply (hB.of_comp_iff' (higherInduced d D)).1
  rw [he]
  refine (loopMap_higher_bijective (f.level (n + 1)) d (a x) ?_).comp ((hE n).2 d x)
  exact loopMap_basedPiMap_bijective _ _ (omegaLevel_basedPiMap_bijective f hE hF hf _ _)

theorem omegaStableEquivalence_iff_levelWeakEquivalence_conditional :
    Expected.omegaStableEquivalence_iff_levelWeakEquivalence.{u} :=
  fun f hE hF => ⟨omegaLevel_weakEquivalence f hE hF,
    JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence f⟩

end LoopTranslation

end Omega

end Shift


section CellularLifting

open Set Metric Topology
open scoped Topology
open P202Specs.Topology (UnitCube CubeBoundary)

private def HasCubeLifts {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    (p : C(M, Y)) : Prop :=
  ∀ (n : ℕ) (a : C(↥(CubeBoundary n), M)) (b : C(UnitCube n, Y)),
    (∀ x : CubeBoundary n, p (a x) = b x) →
    ∃ c : C(UnitCube n, M), (∀ x : CubeBoundary n, c x = a x) ∧
      ∀ x, p (c x) = b x

private abbrev CellDisk (n : ℕ) := ↥(closedBall (0 : Fin n → ℝ) 1)

private def cellDiskCube (n : ℕ) : CellDisk n ≃ₜ UnitCube n where
  toFun x i := ⟨(x.val i + 1) / 2, by
    have h := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
      (by simpa only [mem_closedBall, dist_zero_right] using x.property) i
    rw [Real.norm_eq_abs, abs_le] at h
    constructor <;> linarith [h.1, h.2]⟩
  invFun t := ⟨fun i => 2 * (t i : ℝ) - 1, by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(t i).property.1, (t i).property.2]⟩
  left_inv x := Subtype.ext (funext fun i => by change 2 * ((x.val i + 1) / 2) - 1 = _; ring)
  right_inv t := funext fun i => Subtype.ext (by change (2 * (t i : ℝ) - 1 + 1) / 2 = _; ring)
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i |>.comp continuous_subtype_val).add continuous_const |>.div_const _).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun i => (continuous_const.mul (continuous_subtype_val.comp
      (continuous_apply i))).sub continuous_const).subtype_mk _

private theorem cellDiskCube_boundary (n : ℕ) (x : CellDisk n) :
    cellDiskCube n x ∈ CubeBoundary n ↔ ‖x.val‖ = 1 := by
  have hx : ‖x.val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using x.property
  rw [show ‖x.val‖ = 1 ↔ ¬ ‖x.val‖ < 1 from ⟨fun h => by rw [h]; exact lt_irrefl _,
    fun h => le_antisymm hx (le_of_not_gt h)⟩, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)]
  push Not
  change (∃ i, cellDiskCube n x i = 0 ∨ cellDiskCube n x i = 1) ↔ ∃ i, 1 ≤ ‖x.val i‖
  constructor
  · rintro ⟨i, hi | hi⟩
    · refine ⟨i, ?_⟩
      have hr := congrArg Subtype.val hi
      change (x.val i + 1) / 2 = 0 at hr
      rw [Real.norm_eq_abs, le_abs]
      exact Or.inr (by linarith)
    · refine ⟨i, ?_⟩
      have hr := congrArg Subtype.val hi
      change (x.val i + 1) / 2 = 1 at hr
      rw [Real.norm_eq_abs, le_abs]
      exact Or.inl (by linarith)
  · rintro ⟨i, hi⟩
    have hb := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp hx i
    rw [Real.norm_eq_abs, le_abs] at hi
    rw [Real.norm_eq_abs, abs_le] at hb
    refine ⟨i, ?_⟩
    rcases hi with hi | hi
    · right
      apply Subtype.ext
      change (x.val i + 1) / 2 = 1
      linarith [hb.2]
    · left
      apply Subtype.ext
      change (x.val i + 1) / 2 = 0
      linarith [hb.1]


private theorem cubeAppend_boundary {n k : ℕ} (p : UnitCube n × UnitCube k) :
    Fin.appendHomeomorph n k p ∈ CubeBoundary (n + k) ↔
      p.1 ∈ CubeBoundary n ∨ p.2 ∈ CubeBoundary k := by
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i hi
    · intro h
      exact Or.inl ⟨a, by simpa [Fin.appendHomeomorph] using h⟩
    · intro h
      exact Or.inr ⟨b, by simpa [Fin.appendHomeomorph] using h⟩
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact ⟨Fin.castAdd k a, by simpa [Fin.appendHomeomorph] using ha⟩
    · exact ⟨Fin.natAdd n b, by simpa [Fin.appendHomeomorph] using hb⟩

private def cellPrismBoundary (n k : ℕ) : Set (CellDisk n × UnitCube k) :=
  {x | ‖x.1.val‖ = 1 ∨ x.2 ∈ CubeBoundary k}

private def cellPrismCube (n k : ℕ) : (CellDisk n × UnitCube k) ≃ₜ UnitCube (n + k) :=
  ((cellDiskCube n).prodCongr (Homeomorph.refl _)).trans (Fin.appendHomeomorph n k)

private theorem cellPrismCube_boundary (n k : ℕ) (x : CellDisk n × UnitCube k) :
    cellPrismCube n k x ∈ CubeBoundary (n + k) ↔ x ∈ cellPrismBoundary n k :=
  (cubeAppend_boundary _).trans (or_congr (cellDiskCube_boundary n x.1) Iff.rfl)

private theorem liftCellPrism {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    (p : C(M, Y)) (hp : HasCubeLifts p) (n k : ℕ)
    (a : C(↥(cellPrismBoundary n k), M)) (b : C(CellDisk n × UnitCube k, Y))
    (h : ∀ x : cellPrismBoundary n k, p (a x) = b x) :
    ∃ c : C(CellDisk n × UnitCube k, M), (∀ x : cellPrismBoundary n k, c x = a x) ∧
      ∀ x, p (c x) = b x := by
  let e := cellPrismCube n k
  let eB : C(↥(CubeBoundary (n + k)), ↥(cellPrismBoundary n k)) :=
    ⟨fun x => ⟨e.symm x, (cellPrismCube_boundary n k _).1 (by
      change e (e.symm _) ∈ _
      rw [e.apply_symm_apply]
      exact x.property)⟩, (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨c, hc, hp⟩ := hp (n + k) (a.comp eB) (b.comp (e.symm : C(_, _)))
    (fun x => h (eB x))
  refine ⟨c.comp (e : C(_, _)), fun x => ?_, fun x => ?_⟩
  · change c (e x) = a x
    exact (hc ⟨e x, (cellPrismCube_boundary n k _).2 x.property⟩).trans
      (congrArg a (Subtype.ext (e.symm_apply_apply _)))
  · change p (c (e x)) = b x
    exact (hp (e x)).trans (congrArg b (e.symm_apply_apply _))

section CWTopology

open CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)]

private abbrev Cells (X : Type u) [TopologicalSpace X] [CWComplex (Set.univ : Set X)] :=
  cell (Set.univ : Set X)

private abbrev CWSubcomplex (X : Type u) [TopologicalSpace X] [CWComplex (Set.univ : Set X)] :=
  CWComplex.Subcomplex (Set.univ : Set X)

private def cellChart (E : CWSubcomplex X) (n : ℕ) (i : E.I n) : C(CellDisk n, E) :=
  ⟨fun z => ⟨map n i.val z.val, E.closedCell_subset_of_mem i.property ⟨z, z.property, rfl⟩⟩,
    ((continuousOn_iff_continuous_domRestrict.mp (Topology.CWComplex.continuousOn n i.val))).subtype_mk _⟩

private def cellEvaluation (E : CWSubcomplex X) :
    (Σ j : (Σ n, E.I n), CellDisk j.1) → E :=
  fun p => cellChart E p.1.1 p.1.2 p.2

private theorem cellEvaluation_quotient (E : CWSubcomplex X) :
    IsQuotientMap (cellEvaluation E) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨?_, fun S => ⟨fun h => h.preimage (continuous_sigma (fun j => (cellChart E j.1 j.2).continuous)), ?_⟩⟩
  · intro x
    have h : x.val ∈ (E : Set X) := x.property
    rw [← Topology.CWComplex.Subcomplex.union_closedCell E] at h
    obtain ⟨n, h⟩ := mem_iUnion.mp h
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.mp h
    exact ⟨⟨⟨n, i⟩, z, hz⟩, Subtype.ext he⟩
  · intro h
    have hS : IsClosed ((Subtype.val : E → X) '' S) := by
      let := Topology.CWComplex.Subcomplex.instCWComplex E
      apply Topology.CWComplex.closed' _ (image_subset_iff.mpr (fun x _ => x.property))
      intro n i
      let k := Sigma.mk n i
      have hpre : IsClosed (cellChart E n i ⁻¹' S) :=
        h.preimage (continuous_sigmaMk (i := k))
      have hcomp : IsCompact (cellChart E n i ⁻¹' S) :=
        hpre.isCompact
      have hclosed := (hcomp.image (continuous_subtype_val.comp (cellChart E n i).continuous)).isClosed
      convert hclosed using 1
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, z, hz, he⟩
        exact ⟨⟨z, hz⟩, by
          have he' : cellChart E n i ⟨z, hz⟩ = y := Subtype.ext he
          change cellChart E n i ⟨z, hz⟩ ∈ S
          rwa [he'], he⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨cellChart E n i z, hz, rfl⟩, z.val, z.property, rfl⟩
    convert hS.preimage (continuous_subtype_val : Continuous (Subtype.val : E → X)) using 1
    exact preimage_image_eq _ Subtype.val_injective |>.symm

private theorem continuous_on_cells {K M : Type*} [TopologicalSpace K] [LocallyCompactSpace K]
    [TopologicalSpace M] (E : CWSubcomplex X) (c : E × K → M)
    (hc : ∀ n (i : E.I n), Continuous fun z : CellDisk n × K =>
      c (cellChart E n i z.1, z.2)) : Continuous c := by
  apply (cellEvaluation_quotient E).continuous_lift_prod_left
  apply ((continuous_sigma (f := fun p : Σ j : (Σ n, E.I n), CellDisk j.1 × K =>
    c (cellChart E p.1.1 p.1.2 p.2.1, p.2.2)) fun j => hc j.1 j.2).comp
    Homeomorph.sigmaProdDistrib.continuous).congr
  rintro ⟨⟨⟨n, i⟩, x⟩, t⟩
  rfl

private def partialCW (A : CWSubcomplex X) (n : ℕ) : CWSubcomplex X :=
  ⟨(A : Set X) ∪ (skeletonLT (Set.univ : Set X) n : Set X),
    fun m => A.I m ∪ (skeletonLT (Set.univ : Set X) n).I m,
    A.closed.union (skeletonLT (Set.univ : Set X) n).closed, by
      rw [empty_union, ← Topology.CWComplex.Subcomplex.union (E := A),
        ← Topology.CWComplex.Subcomplex.union (E := skeletonLT (Set.univ : Set X) n)]
      ext x
      simp only [mem_iUnion, mem_union]
      change (∃ m, ∃ i : {i // i ∈ A.I m ∪ (skeletonLT (Set.univ : Set X) n).I m},
        x ∈ openCell m i.val) ↔ _
      constructor
      · rintro ⟨m, ⟨i, ha | hs⟩, hi⟩
        · exact Or.inl ⟨m, ⟨i, ha⟩, hi⟩
        · exact Or.inr ⟨m, ⟨i, hs⟩, hi⟩
      · rintro (⟨m, i, hi⟩ | ⟨m, i, hi⟩)
        · exact ⟨m, ⟨i.val, Or.inl i.property⟩, hi⟩
        · exact ⟨m, ⟨i.val, Or.inr i.property⟩, hi⟩⟩

private theorem partialCW_mono (A : CWSubcomplex X) {m n : ℕ} (h : m ≤ n) :
    (partialCW A m : Set X) ⊆ partialCW A n :=
  union_subset_union_right _ (skeletonLT_mono (C := (Set.univ : Set X)) (m := (m : ℕ∞)) (n := (n : ℕ∞)) (by exact_mod_cast h))

private theorem partialCW_zero (A : CWSubcomplex X) :
    (partialCW A 0 : Set X) = A := by
  change (A : Set X) ∪ _ = A
  simp only [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, union_empty]

private theorem partialCW_cell (A : CWSubcomplex X) (n : ℕ) (i : Cells X n) :
    i ∈ (partialCW A (n + 1)).I n := by
  change i ∈ A.I n ∪ (skeletonLT (Set.univ : Set X) (↑(n + 1) : ℕ∞)).I n
  right
  rw [RelCWComplex.skeletonLT_I]
  exact_mod_cast Nat.lt_succ_self n

private theorem partialCW_cell_old (A : CWSubcomplex X) {n m : ℕ}
    (i : (partialCW A (n + 1)).I m) :
    i.val ∈ (partialCW A n).I m ∨ m = n := by
  rcases i.property with hi | hi
  · exact Or.inl (Or.inl hi)
  · rw [RelCWComplex.skeletonLT_I] at hi
    have hi' : m < n + 1 := by exact_mod_cast hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hm | hm
    · refine Or.inl (Or.inr ?_)
      rw [RelCWComplex.skeletonLT_I]
      exact_mod_cast hm
    · exact Or.inr hm

private theorem cellChart_frontier (A : CWSubcomplex X) (n : ℕ) (i : Cells X n)
    (x : CellDisk n) (hx : ‖x.val‖ = 1) :
    map n i x.val ∈ partialCW A n :=
  Or.inr (RelCWComplex.cellFrontier_subset_skeletonLT n i
    ⟨x.val, by simpa only [mem_sphere, dist_zero_right] using hx, rfl⟩)

private theorem partialCW_succ_open (A : CWSubcomplex X) (n : ℕ)
    {x : X} (hx : x ∈ partialCW A (n + 1)) (hx' : x ∉ partialCW A n) :
    ∃ (i : Cells X n) (v : CellDisk n), v.val ∈ ball (0 : Fin n → ℝ) 1 ∧ map n i v.val = x := by
  have h : x ∈ (skeletonLT (Set.univ : Set X) (n + 1) : Set X) :=
    hx.resolve_left (fun h => hx' (Or.inl h))
  rw [← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at h
  obtain ⟨i, hi⟩ := mem_iUnion.mp (h.resolve_left (fun h => hx' (Or.inr h)))
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hi
  obtain ⟨v, hv, hvx⟩ := hi.resolve_left (fun h => hx' (Or.inr
    (RelCWComplex.cellFrontier_subset_skeletonLT n i h)))
  exact ⟨i, ⟨v, ball_subset_closedBall hv⟩, hv, hvx⟩

omit [T2Space X] in
private theorem cellChart_open_injective {n : ℕ} {i j : Cells X n}
    {x y : CellDisk n} (hx : x.val ∈ ball (0 : Fin n → ℝ) 1)
    (hy : y.val ∈ ball (0 : Fin n → ℝ) 1)
    (h : map n i x.val = map n j y.val) : i = j ∧ x = y := by
  have hij : i = j := by
    by_contra hn
    exact (RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
      (show (⟨n, i⟩ : Σ n, Cells X n) ≠ ⟨n, j⟩ from fun e => hn (heq_iff_eq.mp (Sigma.mk.inj_iff.mp e).2))).notMem_of_mem_left
        (show map n i x.val ∈ openCell n i from ⟨x.val, hx, rfl⟩)
        (show map n i x.val ∈ openCell n j from ⟨y.val, hy, h.symm⟩)
  subst j
  refine ⟨rfl, Subtype.ext ?_⟩
  apply (map n i).injOn
  · simpa only [RelCWComplex.source_eq] using hx
  · simpa only [RelCWComplex.source_eq] using hy
  · exact h

private theorem cubeBoundary_closed (k : ℕ) : IsClosed (CubeBoundary k) := by
  have he : CubeBoundary k = ⋃ i : Fin k, {z | z i = 0} ∪ {z | z i = 1} := by
    ext z
    simp only [CubeBoundary, Cube.boundary, mem_ofPred_eq, mem_iUnion, mem_union]
  rw [he]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

private def glueClosed {Z M : Type*} [TopologicalSpace Z] [TopologicalSpace M]
    {S T : Set Z} (hS : IsClosed S) (hT : IsClosed T) (a : C(S, M)) (b : C(T, M))
    (h : ∀ (x : Z) (hx : x ∈ S) (hy : x ∈ T), a ⟨x, hx⟩ = b ⟨x, hy⟩) :
    C(↥(S ∪ T), M) := by
  classical
  let c (x : ↥(S ∪ T)) := if hx : x.val ∈ S then a ⟨x.val, hx⟩
    else b ⟨x.val, x.property.resolve_left hx⟩
  have hcS : ContinuousOn c (Subtype.val ⁻¹' S) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let v : C(↥((Subtype.val : ↥(S ∪ T) → Z) ⁻¹' S), S) :=
      ⟨fun x => ⟨x.val.val, x.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    apply (a.continuous.comp v.continuous).congr
    intro x
    change a ⟨x.val.val, x.property⟩ = c x.val
    unfold c
    split
    · rfl
    · exact False.elim (‹x.val.val ∉ S› x.property)
  have hcT : ContinuousOn c (Subtype.val ⁻¹' T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let v : C(↥((Subtype.val : ↥(S ∪ T) → Z) ⁻¹' T), T) :=
      ⟨fun x => ⟨x.val.val, x.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    apply (b.continuous.comp v.continuous).congr
    intro x
    change b ⟨x.val.val, x.property⟩ = c x.val
    unfold c
    split
    · exact (h _ ‹_› x.property).symm
    · rfl
  refine ⟨c, continuousOn_univ.mp ?_⟩
  have hU : (Subtype.val : ↥(S ∪ T) → Z) ⁻¹' S ∪ Subtype.val ⁻¹' T = univ := by
    ext x
    exact iff_true_intro x.property
  rw [← hU, continuousOn_union_iff_of_isClosed
    (hS.preimage continuous_subtype_val) (hT.preimage continuous_subtype_val)]
  exact ⟨hcS, hcT⟩

private theorem glueClosed_left {Z M : Type*} [TopologicalSpace Z] [TopologicalSpace M]
    {S T : Set Z} (hS : IsClosed S) (hT : IsClosed T) (a : C(S, M)) (b : C(T, M))
    (h : ∀ (x : Z) (hx : x ∈ S) (hy : x ∈ T), a ⟨x, hx⟩ = b ⟨x, hy⟩)
    (x : ↥(S ∪ T)) (hx : x.val ∈ S) : glueClosed hS hT a b h x = a ⟨x.val, hx⟩ := by
  classical
  unfold glueClosed
  exact dite_eq_left hx

private theorem glueClosed_right {Z M : Type*} [TopologicalSpace Z] [TopologicalSpace M]
    {S T : Set Z} (hS : IsClosed S) (hT : IsClosed T) (a : C(S, M)) (b : C(T, M))
    (h : ∀ (x : Z) (hx : x ∈ S) (hy : x ∈ T), a ⟨x, hx⟩ = b ⟨x, hy⟩)
    (x : ↥(S ∪ T)) (hx : x.val ∈ T) : glueClosed hS hT a b h x = b ⟨x.val, hx⟩ := by
  classical
  classical
  unfold glueClosed
  change (if hy : x.val ∈ S then a ⟨x.val, hy⟩ else b ⟨x.val, x.property.resolve_left hy⟩) = b ⟨x.val, hx⟩
  split
  · exact h _ ‹_› hx
  · rfl

section SkeletalLifting

open CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
variable (A : CWSubcomplex X) (p : C(M, Y)) (k : ℕ)
variable (b : C(X × UnitCube k, Y)) (cap : C(X × ↥(CubeBoundary k), M))

private structure StageLift (E : CWSubcomplex X) where
  map : C(E × UnitCube k, M)
  projects : ∀ x : E × UnitCube k, p (map x) = b (x.1.val, x.2)
  cap_eq : ∀ (x : E) (t : CubeBoundary k), map (x, t) = cap (x.val, t)

private def stageInclusion (A : CWSubcomplex X) {m n : ℕ} (h : m ≤ n) :
    C(partialCW A m, partialCW A n) :=
  ⟨fun x => ⟨x.val, partialCW_mono A h x.property⟩, continuous_subtype_val.subtype_mk _⟩

private theorem extendStage (hp : HasCubeLifts p)
    (hcap : ∀ (x : X) (t : CubeBoundary k), p (cap (x, t)) = b (x, t))
    (n : ℕ) (L : StageLift p k b cap (partialCW A n)) :
    ∃ U : StageLift p k b cap (partialCW A (n + 1)),
      ∀ (x : partialCW A n) (t : UnitCube k),
        U.map (stageInclusion A (Nat.le_succ n) x, t) = L.map (x, t) := by
  classical
  let old := partialCW A n
  let next := partialCW A (n + 1)
  let S : Set (CellDisk n × UnitCube k) := {z | ‖z.1.val‖ = 1}
  let T : Set (CellDisk n × UnitCube k) := {z | z.2 ∈ CubeBoundary k}
  have hS : IsClosed S := isClosed_eq (continuous_norm.comp
    (continuous_subtype_val.comp continuous_fst)) continuous_const
  have hT : IsClosed T := (cubeBoundary_closed k).preimage continuous_snd
  have lifts (i : Cells X n) : ∃ c : C(CellDisk n × UnitCube k, M),
      (∀ z : CellDisk n × UnitCube k, ∀ hz : map n i z.1.val ∈ old,
        c z = L.map (⟨map n i z.1.val, hz⟩, z.2)) ∧
      (∀ z : CellDisk n × UnitCube k, p (c z) = b (map n i z.1.val, z.2)) ∧
      ∀ (z : CellDisk n) (t : CubeBoundary k), c (z, t) = cap (map n i z.val, t) := by
    let e : C(CellDisk n, X) :=
      ⟨fun v => map n i v.val, continuousOn_iff_continuous_domRestrict.mp
        (Topology.CWComplex.continuousOn n i)⟩
    by_cases hi : i ∈ old.I n
    · let d := cellChart old n ⟨i, hi⟩
      refine ⟨L.map.comp (d.prodMap (ContinuousMap.id _)), fun _ _ => rfl,
        fun z => L.projects (d z.1, z.2), fun z t => L.cap_eq (d z) t⟩
    let s : C(S, M) :=
      L.map.comp ⟨fun z => (⟨e z.val.1, cellChart_frontier A n i z.val.1 z.property⟩, z.val.2),
        ((e.continuous.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)⟩
    let t : C(T, M) :=
      cap.comp ⟨fun z => (e z.val.1, ⟨z.val.2, z.property⟩),
        (e.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩
    have hst (x) (hx : x ∈ S) (hy : x ∈ T) : s ⟨x, hx⟩ = t ⟨x, hy⟩ :=
      L.cap_eq ⟨e x.1, cellChart_frontier A n i x.1 hx⟩ ⟨x.2, hy⟩
    let a : C(↥(cellPrismBoundary n k), M) := glueClosed hS hT s t hst
    obtain ⟨c, hc, hb⟩ := liftCellPrism p hp n k a (b.comp (e.prodMap (ContinuousMap.id _))) (by
      intro x
      rcases x.property with hx | hx
      · rw [show a x = s ⟨x.val, hx⟩ from glueClosed_left hS hT s t hst x hx]
        exact L.projects _
      · rw [show a x = t ⟨x.val, hx⟩ from glueClosed_right hS hT s t hst x hx]
        exact hcap _ _)
    refine ⟨c, fun z hz => ?_, hb, fun z t' => ?_⟩
    · have hf : ‖z.1.val‖ = 1 := by
        have hle : ‖z.1.val‖ ≤ 1 := by
          simpa only [mem_closedBall, dist_zero_right] using z.1.property
        refine le_antisymm hle (le_of_not_gt fun hlt => ?_)
        exact (old.disjoint_openCell_subcomplex_of_notMem hi).notMem_of_mem_left
          (show map n i z.1.val ∈ openCell n i from
            ⟨z.1, by simpa only [mem_ball, dist_zero_right] using hlt, rfl⟩) hz
      exact (hc ⟨z, Or.inl hf⟩).trans (glueClosed_left hS hT s t hst ⟨z, Or.inl hf⟩ hf)
    · exact (hc ⟨(z, t'.val), Or.inr t'.property⟩).trans
        (glueClosed_right hS hT s t hst ⟨(z, t'.val), Or.inr t'.property⟩ t'.property)
  choose c hcOld hcOver hcCap using lifts
  let cellWitness (x : next) (hx : x.val ∉ old) := partialCW_succ_open A n x.property hx
  let K (w : next × UnitCube k) :=
    if h : w.1.val ∈ old then L.map (⟨w.1.val, h⟩, w.2) else
      let j := (cellWitness w.1 h).choose
      let z := (cellWitness w.1 h).choose_spec.choose
      c j (z, w.2)
  have K_old (x : next) (h : x.val ∈ old) (t : UnitCube k) :
      K (x, t) = L.map (⟨x.val, h⟩, t) := dite_eq_left h
  have K_cell (i : Cells X n) (z : CellDisk n) (t : UnitCube k) :
      K (cellChart next n ⟨i, partialCW_cell A n i⟩ z, t) = c i (z, t) := by
    let x := cellChart next n ⟨i, partialCW_cell A n i⟩ z
    by_cases hx : x.val ∈ old
    · exact (K_old x hx t).trans (hcOld i (z, t) hx).symm
    · have hz : z.val ∈ ball (0 : Fin n → ℝ) 1 := by
        rw [mem_ball, dist_zero_right]
        have hle : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using z.property
        exact lt_of_le_of_ne hle (fun he => hx (cellChart_frontier A n i z he))
      change K (x, t) = _
      unfold K
      rw [dite_eq_right hx]
      obtain ⟨hj, hv⟩ := (cellWitness x hx).choose_spec.choose_spec
      obtain ⟨he, he'⟩ := cellChart_open_injective hj hz hv
      exact congrArg₂ (fun j v => c j (v, t)) he he'
  have K_cont : Continuous K := by
    apply continuous_on_cells next K
    intro m i
    rcases partialCW_cell_old A (n := n) i with hi | hm
    · let e := cellChart old m ⟨i.val, hi⟩
      exact (L.map.continuous.comp
        ((e.continuous.comp continuous_fst).prodMk continuous_snd)).congr
          (fun z => (K_old (cellChart next m i z.1) (e z.1).property z.2).symm)
    · subst m
      exact (c i.val).continuous.congr fun z => (K_cell i.val z.1 z.2).symm
  refine ⟨⟨⟨K, K_cont⟩, fun z => ?_, fun x t => ?_⟩, fun x t => K_old _ x.property _⟩
  · change p (K z) = _
    by_cases hz : z.1.val ∈ old
    · exact (congrArg p (K_old z.1 hz z.2)).trans (L.projects _)
    · unfold K
      rw [dite_eq_right hz, hcOver, (cellWitness z.1 hz).choose_spec.choose_spec.2]
  · change K (x, t.val) = _
    by_cases hx : x.val ∈ old
    · exact (K_old x hx t).trans (L.cap_eq _ t)
    · unfold K
      rw [dite_eq_right hx, hcCap, (cellWitness x hx).choose_spec.choose_spec.2]

private def fullCW (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] : CWSubcomplex X :=
  skeletonLT (Set.univ : Set X) ⊤

private theorem fullCW_eq (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] : (fullCW X : Set X) = univ :=
  RelCWComplex.skeletonLT_top

private theorem exists_partialCW (A : CWSubcomplex X) (x : X) :
    ∃ n, x ∈ partialCW A n := by
  have hx : x ∈ (⋃ (n : ℕ) (i : Cells X n), closedCell n i) := by
    rw [Topology.CWComplex.union (C := Set.univ)]; exact mem_univ _
  obtain ⟨n, hx⟩ := mem_iUnion.mp hx
  obtain ⟨i, hx⟩ := mem_iUnion.mp hx
  exact ⟨n + 1, Or.inr (RelCWComplex.closedCell_subset_skeletonLT n i hx)⟩

/-- A map with strict cube lifts lifts over a CW complex with a prescribed
subcomplex, retaining also the boundary values in a cubical parameter. -/
private theorem liftCWParameter (hp : HasCubeLifts p)
    (a : C(A × UnitCube k, M))
    (ha : ∀ (x : A) t, p (a (x, t)) = b (x.val, t))
    (hcap : ∀ (x : X) (t : CubeBoundary k), p (cap (x, t)) = b (x, t))
    (hac : ∀ (x : A) (t : CubeBoundary k), a (x, t) = cap (x.val, t)) :
    ∃ l : C(X × UnitCube k, M), (∀ (x : A) t, l (x.val, t) = a (x, t)) ∧
      (∀ (x : X) (t : CubeBoundary k), l (x, t.val) = cap (x, t)) ∧
      ∀ (x : X) t, p (l (x, t)) = b (x, t) := by
  classical
  let a₀ : C(partialCW A 0, A) :=
    ⟨fun x => ⟨x.val, (partialCW_zero A).subset x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let S (n : ℕ) : StageLift p k b cap (partialCW A n) :=
    Nat.rec ⟨a.comp (a₀.prodMap (ContinuousMap.id _)),
        fun z => ha (a₀ z.1) z.2, fun x t => hac (a₀ x) t⟩
      (fun n s => (extendStage A p k b cap hp hcap n s).choose) n
  have hS (n : ℕ) (x : partialCW A n) (t : UnitCube k) :
      (S (n + 1)).map (stageInclusion A (Nat.le_succ n) x, t) = (S n).map (x, t) :=
    (extendStage A p k b cap hp hcap n (S n)).choose_spec x t
  have hmono (m n : ℕ) (h : m ≤ n) (x : partialCW A m) (t : UnitCube k) :
      (S n).map (stageInclusion A h x, t) = (S m).map (x, t) := by
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp h
      rfl
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le h with hn | he
      · have hm := Nat.le_of_lt_succ hn
        exact (hS n (stageInclusion A hm x) t).trans (ih hm)
      · subst m
        rfl
  let index (x : X) := (exists_partialCW A x).choose
  let L (z : X × UnitCube k) :=
    (S (index z.1)).map (⟨z.1, (exists_partialCW A z.1).choose_spec⟩, z.2)
  have L_stage (n : ℕ) (x : partialCW A n) (t : UnitCube k) :
      L (x.val, t) = (S n).map (x, t) := by
    unfold L
    rcases le_total (index x.val) n with h | h
    · exact (hmono _ _ h ⟨x.val, (exists_partialCW A x.val).choose_spec⟩ t).symm
    · exact hmono _ _ h x t
  have L_cont : Continuous L := by
    have h : Continuous fun w : fullCW X × UnitCube k => L (w.1.val, w.2) := by
      apply continuous_on_cells
      intro n i
      let chart := cellChart (partialCW A (n + 1)) n ⟨i.val, partialCW_cell A n i.val⟩
      exact ((S (n + 1)).map.continuous.comp
        ((chart.continuous.comp continuous_fst).prodMk continuous_snd)).congr
        (fun z => (L_stage _ (chart z.1) z.2).symm)
    exact h.comp ((continuous_id.subtype_mk (fun x : X =>
      show x ∈ (fullCW X : Set X) by rw [fullCW_eq]; exact mem_univ _)).comp
        continuous_fst |>.prodMk continuous_snd)
  refine ⟨⟨L, L_cont⟩, fun x t => ?_, fun x t => ?_, fun x t => ?_⟩
  · exact L_stage 0 ⟨x.val, Or.inl x.property⟩ t
  · exact (L_stage (index x) ⟨x, (exists_partialCW A x).choose_spec⟩ t.val).trans
      ((S (index x)).cap_eq _ t)
  · exact (S (index x)).projects _

end SkeletalLifting

end CWTopology

section MappingPathSpectrum

open private MappingPaths mappingPathsTarget mappingPathsTarget_cubeLift
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber

private def topBasedMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) : X.space ⟶ Y.space :=
  TopCat.ofHom f.hom

private def mapPathSpace {X Y : BasedSpace.{u}} (f : BasedMap X Y) : BasedSpace.{u} :=
  ⟨MappingPaths (topBasedMap f),
    ⟨(X.point, ContinuousMap.const I Y.point), f.point_eq.symm⟩⟩

private def mapPathFirst {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    BasedMap (mapPathSpace f) X :=
  ⟨⟨fun v => v.val.1, continuous_fst.comp continuous_subtype_val⟩, rfl⟩

private def mapPathEval {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    C(mapPathSpace f × I, Y) :=
  ⟨fun v => v.1.val.2 v.2, continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩

private def mapPathEnd {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    BasedMap (mapPathSpace f) Y :=
  ⟨(mappingPathsTarget (topBasedMap f)).hom, rfl⟩

private theorem mapPathEnd_cubes {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (hf : P202Specs.Topology.IsWeakHomotopyEquivalence f.hom) :
    HasCubeLifts (mapPathEnd f).hom :=
  mappingPathsTarget_cubeLift (topBasedMap f)
    ((KTheoryFoundations.Topology.whiteheadCompatibility _).2 hf)

private def mapPathConstant {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    BasedMap X (mapPathSpace f) where
  hom :=
    ⟨fun x => ⟨(x, ContinuousMap.const I (f x)), rfl⟩,
      (continuous_id.prodMk (ContinuousMap.continuous_const'.comp f.hom.continuous)).subtype_mk _⟩
  point_eq := by apply Subtype.ext; exact Prod.ext rfl (ContinuousMap.ext fun _ => f.point_eq)

private def mapPathStructureOnProduct {E F : Spectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    C(I × mapPathSpace (f.level n), mapPathSpace (f.level (n + 1))) := by
  let a : C(I × mapPathSpace (f.level n), E.stage (n + 1)) :=
    ⟨fun z => E.structureMap n (suspMk _ z.1 (mapPathFirst (f.level n) z.2)),
      (E.structureMap n).hom.continuous.comp ((continuous_suspMk _).comp
        (continuous_fst.prodMk ((mapPathFirst (f.level n)).hom.continuous.comp continuous_snd)))⟩
  let g : C((I × mapPathSpace (f.level n)) × I, F.stage (n + 1)) :=
    ⟨fun z => F.structureMap n (suspMk _ z.1.1 (mapPathEval (f.level n) (z.1.2, z.2))),
      (F.structureMap n).hom.continuous.comp ((continuous_suspMk _).comp
        (continuous_fst.fst.prodMk ((mapPathEval (f.level n)).continuous.comp
          (continuous_fst.snd.prodMk continuous_snd))))⟩
  have h (z : I × mapPathSpace (f.level n)) :
      g.curry z 0 = f.level (n + 1) (a z) := by
    change F.structureMap n (suspMk _ z.1 (z.2.val.2 0)) =
      f.level (n + 1) (E.structureMap n (suspMk _ z.1 z.2.val.1))
    have hz : z.2.val.2 0 = f.level n z.2.val.1 := z.2.property
    rw [hz]
    exact (f.commute n z.1 z.2.val.1).symm
  exact ⟨fun z => ⟨(a z, g.curry z), h z⟩,
    (a.continuous.prodMk g.curry.continuous).subtype_mk h⟩

private def mappingPathSpectrum {E F : Spectrum.{u}} (f : E ⟶ F) : Spectrum.{u} where
  stage n := mapPathSpace (f.level n)
  structureMap n := suspDesc (mapPathStructureOnProduct f n) (by
    rintro ⟨t, x⟩ h
    apply Subtype.ext
    apply Prod.ext
    · change E.structureMap n (suspMk _ t x.val.1) = (E.stage (n + 1)).point
      have ht : t = 0 ∨ t = 1 ∨ x.val.1 = (E.stage n).point := by
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (congrArg Subtype.val h |> congrArg Prod.fst))
      rw [suspMk_eq_point ht, BasedMap.point_eq]
    · apply ContinuousMap.ext
      intro v
      change F.structureMap n (suspMk _ t (x.val.2 v)) = (F.stage (n + 1)).point
      have ht : t = 0 ∨ t = 1 ∨ x.val.2 v = (F.stage n).point := by
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (congrArg (fun p : mapPathSpace (f.level n) => p.val.2 v) h))
      rw [suspMk_eq_point ht, BasedMap.point_eq])

private def mappingPathFirst {E F : Spectrum.{u}} (f : E ⟶ F) : mappingPathSpectrum f ⟶ E where
  level n := mapPathFirst (f.level n)
  commute _ _ _ := rfl

private def mappingPathEndpoint {E F : Spectrum.{u}} (f : E ⟶ F) : mappingPathSpectrum f ⟶ F where
  level n := mapPathEnd (f.level n)
  commute _ _ _ := rfl

private def mappingPathConstant {E F : Spectrum.{u}} (f : E ⟶ F) : E ⟶ mappingPathSpectrum f where
  level n := mapPathConstant (f.level n)
  commute n t x := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => f.commute n t x))

private theorem mappingPathEndpoint_constant {E F : Spectrum.{u}} (f : E ⟶ F) :
    mappingPathConstant f ≫ mappingPathEndpoint f = f :=
  SpectrumMap.ext (fun _ _ => rfl)

private theorem mappingPathFirst_constant {E F : Spectrum.{u}} (f : E ⟶ F) :
    mappingPathConstant f ≫ mappingPathFirst f = 𝟙 E :=
  SpectrumMap.ext (fun _ _ => rfl)

private def mappingPathHomotopy {D E F : Spectrum.{u}} {f : E ⟶ F}
    (g : D ⟶ mappingPathSpectrum f) :
    SpectrumHomotopy ((g ≫ mappingPathFirst f) ≫ f) (g ≫ mappingPathEndpoint f) where
  level n :=
    { toFun := fun p => mapPathEval (f.level n) (g.level n p.2, p.1)
      continuous_toFun := (mapPathEval (f.level n)).continuous.comp
        (((g.level n).hom.continuous.comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun x => (g.level n x).property
      map_one_left := fun _ => rfl
      prop' := by
        intro s x hx
        change x = (D.stage n).point at hx
        subst x
        change mapPathEval (f.level n) (g.level n (D.stage n).point, s) =
          f.level n (mapPathFirst (f.level n) (g.level n (D.stage n).point))
        rw [(g.level n).point_eq]
        change (F.stage n).point = f.level n (E.stage n).point
        exact (f.level n).point_eq.symm }
  commute n s t x :=
    congrArg (fun v => mapPathEval (f.level (n + 1)) (v, s)) (g.commute n t x)

end MappingPathSpectrum

section SpectrumLifting

open JointGeometry.CWReplacement.Specs (HasCWStructure)
open JointGeometry.SpaceCofibers.Specs (BasedPair subspace)
open CWComplex

private def markedSubcomplex (X : BasedCW.{u}) :
    letI := X.cells
    CWSubcomplex X.toBasedSpace := by
  letI := X.cells
  letI := X.hausdorff
  refine ⟨{X.point}, fun n => {i | openCell n i ⊆ {X.point}}, isClosed_singleton, ?_⟩
  rw [empty_union]
  apply subset_antisymm
  · exact iUnion₂_subset fun n i => i.property
  · obtain ⟨i, hi⟩ := X.pointCell
    have h : openCell (C := (Set.univ : Set X.toBasedSpace)) 0 i ⊆ {X.point} := by
      rw [RelCWComplex.openCell_zero_eq_singleton] at hi ⊢
      exact singleton_subset_iff.mpr (mem_singleton_iff.mpr (mem_singleton_iff.mp hi).symm)
    intro y hy
    have he := mem_singleton_iff.mp hy
    subst y
    exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩⟩

private structure SpectrumFamily (D E : Spectrum.{u}) (K : Type) [TopologicalSpace K] where
  level (n : ℕ) : C(D.stage n × K, E.stage n)
  pointed (n : ℕ) (q : K) : level n ((D.stage n).point, q) = (E.stage n).point
  commute (n : ℕ) (t : I) (x : D.stage n) (q : K) :
    level (n + 1) (D.structureMap n (suspMk _ t x), q) =
      E.structureMap n (suspMk _ t (level n (x, q)))

private def extendStructure {D E Z : BasedSpace.{u}} {K : Type} [TopologicalSpace K]
    [LocallyCompactSpace K] (g : C(D × K, E))
    (hg : ∀ q, g (D.point, q) = E.point) (sm : BasedMap (suspension E) Z) :
    C(suspension D × K, Z) where
  toFun p := Quot.lift (fun z : I × D => sm (suspMk _ z.1 (g (z.2, p.2))))
    (by
      intro x y h
      have hpoint (z : I × D) (hz : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = D.point) :
          suspMk E z.1 (g (z.2, p.2)) = (suspension E).point := by
        rcases hz with hz | hz | hz
        · exact suspMk_eq_point (Or.inl hz)
        · exact suspMk_eq_point (Or.inr (Or.inl hz))
        · rw [hz, hg]
          exact suspMk_eq_point (Or.inr (Or.inr rfl))
      exact congrArg sm ((hpoint x h.1).trans (hpoint y h.2).symm)) p.1
  continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_left
    (sm.hom.continuous.comp ((continuous_suspMk _).comp
      (continuous_fst.fst.prodMk (g.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))))

private theorem extendStructure_mk {D E Z : BasedSpace.{u}} {K : Type} [TopologicalSpace K]
    [LocallyCompactSpace K] (g : C(D × K, E))
    (hg : ∀ q, g (D.point, q) = E.point) (sm : BasedMap (suspension E) Z)
    (t : I) (x : D) (q : K) :
    extendStructure g hg sm (suspMk _ t x, q) = sm (suspMk _ t (g (x, q))) := rfl

private theorem extendStructure_point {D E Z : BasedSpace.{u}} {K : Type} [TopologicalSpace K]
    [LocallyCompactSpace K] (g : C(D × K, E))
    (hg : ∀ q, g (D.point, q) = E.point) (sm : BasedMap (suspension E) Z) (q : K) :
    extendStructure g hg sm ((suspension D).point, q) = Z.point := by
  change sm (suspMk _ 0 (g (D.point, q))) = _
  rw [suspMk_eq_point (Or.inl rfl), BasedMap.point_eq]

private structure FamilyLiftLevel {D M Y : Spectrum.{u}} (w : M ⟶ Y) (k : ℕ)
    (b : SpectrumFamily D Y (UnitCube k)) (cap : SpectrumFamily D M (CubeBoundary k)) (n : ℕ) where
  map : C(D.stage n × UnitCube k, M.stage n)
  pointed (q : UnitCube k) : map ((D.stage n).point, q) = (M.stage n).point
  projects (x : D.stage n) (q : UnitCube k) : w.level n (map (x, q)) = b.level n (x, q)
  cap_eq (x : D.stage n) (q : CubeBoundary k) : map (x, q.val) = cap.level n (x, q)

/-- A strict cube lift at each target level gives strict lifts of parameterized
spectrum maps out of a CW spectrum, with prescribed lifts on the parameter boundary. -/
private theorem liftCWFamily {D M Y : Spectrum.{u}} (w : M ⟶ Y) (k : ℕ)
    (hp : ∀ n, HasCubeLifts (w.level n).hom) (hD : HasCWStructure D)
    (b : SpectrumFamily D Y (UnitCube k)) (cap : SpectrumFamily D M (CubeBoundary k))
    (hcap : ∀ n (x : D.stage n) (t : CubeBoundary k),
      w.level n (cap.level n (x, t)) = b.level n (x, t.val)) :
    ∃ l : SpectrumFamily D M (UnitCube k),
      (∀ n x q, w.level n (l.level n (x, q)) = b.level n (x, q)) ∧
      ∀ n x (q : CubeBoundary k), l.level n (x, q.val) = cap.level n (x, q) := by
  classical
  obtain ⟨X, e, he, hA, _⟩ := hD
  have liftAt (n : ℕ) (A : letI := (X n).cells; CWSubcomplex (X n).toBasedSpace)
      (z : (X n).point ∈ A) (a : C(A × UnitCube k, M.stage n))
      (ha : ∀ (y : A) q, w.level n (a (y, q)) = b.level n (e n y.val, q))
      (hac : ∀ (y : A) (q : CubeBoundary k), a (y, q.val) = cap.level n (e n y.val, q))
      (hap : ∀ q, a (⟨(X n).point, z⟩, q) = (M.stage n).point) :
      ∃ L : FamilyLiftLevel w k b cap n, ∀ (y : A) q, L.map (e n y.val, q) = a (y, q) := by
    let := (X n).cells
    let := (X n).hausdorff
    let eb : C((X n).toBasedSpace × UnitCube k, Y.stage n) :=
      (b.level n).comp ((e n : C(_, _)).prodMap (ContinuousMap.id _))
    let ec : C((X n).toBasedSpace × CubeBoundary k, M.stage n) :=
      (cap.level n).comp ((e n : C(_, _)).prodMap (ContinuousMap.id _))
    obtain ⟨l, hlA, hlcap, hlp⟩ := liftCWParameter A (w.level n).hom k eb ec
      (hp n) a ha (fun x t => hcap n (e n x) t) hac
    let einv : C(D.stage n, (X n).toBasedSpace) := ⟨(e n).symm, (e n).symm.continuous⟩
    let l' := l.comp (einv.prodMap (ContinuousMap.id (UnitCube k)))
    have heq (y : (X n).toBasedSpace) q : l' (e n y, q) = l (y, q) :=
      congrArg (fun x => l (x, q)) ((e n).symm_apply_apply y)
    refine ⟨⟨l', fun q => ?_, fun x q => ?_, fun x q => ?_⟩,
      fun y q => (heq y.val q).trans (hlA y q)⟩
    · rw [← he n, heq]
      exact (hlA ⟨(X n).point, z⟩ q).trans (hap q)
    · obtain ⟨y, rfl⟩ := (e n).surjective x
      exact (congrArg (w.level n) (heq y q)).trans (hlp y q)
    · obtain ⟨y, rfl⟩ := (e n).surjective x
      exact (heq y q).trans (hlcap y q)
  have initial : Nonempty (FamilyLiftLevel w k b cap 0) := by
    let := (X 0).cells
    let A := markedSubcomplex (X 0)
    have h (x : A) : e 0 x.val = (D.stage 0).point :=
      (congrArg (e 0) x.property).trans (he 0)
    obtain ⟨L, _⟩ := liftAt 0 A rfl (ContinuousMap.const _ (M.stage 0).point)
      (fun x q => by
        change w.level 0 (M.stage 0).point = b.level 0 (e 0 x.val, q)
        rw [h x, b.pointed, BasedMap.point_eq])
      (fun x q => by
        change (M.stage 0).point = cap.level 0 (e 0 x.val, q)
        rw [h x, cap.pointed]) (fun _ => rfl)
    exact ⟨L⟩
  have step (n : ℕ) (L : FamilyLiftLevel w k b cap n) :
      ∃ N : FamilyLiftLevel w k b cap (n + 1), ∀ t x q,
        N.map (D.structureMap n (suspMk _ t x), q) =
          M.structureMap n (suspMk _ t (L.map (x, q))) := by
    obtain ⟨A, h, hh⟩ := hA n
    let ext := extendStructure L.map L.pointed (M.structureMap n)
    let a : C(subspace A × UnitCube k, M.stage (n + 1)) :=
      ext.comp ((h.symm : C(_, _)).prodMap (ContinuousMap.id _))
    have ext_a (x : suspension (D.stage n)) q : a (h x, q) = ext (x, q) :=
      congrArg (fun z => ext (z, q)) (h.symm_apply_apply x)
    have hpA : h (suspension (D.stage n)).point = (subspace A).point := by
      apply Subtype.ext
      apply (e (n + 1)).injective
      exact (hh _).symm.trans ((D.structureMap n).point_eq.trans (he (n + 1)).symm)
    obtain ⟨N, hN⟩ := liftAt (n + 1) A.subcomplex A.point_mem a (by
      intro y q
      obtain ⟨u, rfl⟩ := h.surjective y
      change w.level (n + 1) (a (h u, q)) = b.level (n + 1) (e (n + 1) (h u).val, q)
      rw [ext_a, ← hh]
      refine Quot.inductionOn u fun z => ?_
      change w.level (n + 1) (M.structureMap n (suspMk _ z.1 (L.map (z.2, q)))) =
        b.level (n + 1) (D.structureMap n (suspMk _ z.1 z.2), q)
      rw [w.commute, L.projects, b.commute]) (by
      intro y q
      obtain ⟨u, rfl⟩ := h.surjective y
      change a (h u, q.val) = cap.level (n + 1) (e (n + 1) (h u).val, q)
      rw [ext_a, ← hh]
      refine Quot.inductionOn u fun z => ?_
      change M.structureMap n (suspMk _ z.1 (L.map (z.2, q.val))) =
        cap.level (n + 1) (D.structureMap n (suspMk _ z.1 z.2), q)
      rw [L.cap_eq, cap.commute]) (fun q => by
        change a ((subspace A).point, q) = _
        rw [← hpA, ext_a]
        exact extendStructure_point _ _ _ _)
    refine ⟨N, fun t x q => ?_⟩
    calc
      _ = N.map (e (n + 1) (h (suspMk _ t x)).val, q) :=
        congrArg (fun y => N.map (y, q)) (hh _)
      _ = a (h (suspMk _ t x), q) := hN _ _
      _ = _ := ext_a _ _
  let g (n : ℕ) : FamilyLiftLevel w k b cap n :=
    Nat.rec (Classical.choice initial) (fun n g => (step n g).choose) n
  exact ⟨⟨fun n => (g n).map, fun n => (g n).pointed,
    fun n => (step n (g n)).choose_spec⟩,
    fun n => (g n).projects, fun n => (g n).cap_eq⟩

private def SpectrumFamily.atParam {K : Type} [TopologicalSpace K] {D E : Spectrum.{u}}
    (H : SpectrumFamily D E K) (q : K) : D ⟶ E where
  level n := ⟨(H.level n).comp ⟨fun x => (x, q), continuous_id.prodMk continuous_const⟩, H.pointed n q⟩
  commute n t x := H.commute n t x q

private def constantFamily (K : Type) [TopologicalSpace K] {D E : Spectrum.{u}}
    (f : D ⟶ E) : SpectrumFamily D E K where
  level n := (f.level n).hom.comp ⟨Prod.fst, continuous_fst⟩
  pointed n _ := (f.level n).point_eq
  commute n t x _ := f.commute n t x

private def emptyFamily {D E : Spectrum.{u}} : SpectrumFamily D E (CubeBoundary 0) where
  level n := ContinuousMap.const _ (E.stage n).point
  pointed _ _ := rfl
  commute _ _ _ q := False.elim (by obtain ⟨i, _⟩ := q.property; exact Fin.elim0 i)

private def intervalCube (t : I) : UnitCube 1 := fun _ => t

private def endCube (t : I) (h : t = 0 ∨ t = 1) : CubeBoundary 1 :=
  ⟨intervalCube t, ⟨0, h⟩⟩

private theorem cubeBoundary_one_cases (q : CubeBoundary 1) : q.val 0 = 0 ∨ q.val 0 = 1 := by
  obtain ⟨i, h⟩ := q.property
  simpa only [Subsingleton.elim i 0] using h

private theorem cubeBoundary_one_finite : Finite ↥(CubeBoundary 1) :=
  Finite.of_injective (fun q : CubeBoundary 1 => (⟨q.val 0, cubeBoundary_one_cases q⟩ :
    ↥({0, 1} : Set I))) (by
      intro x y h
      apply Subtype.ext
      funext i
      rw [Subsingleton.elim i 0]
      exact congrArg Subtype.val h)

private def endpointFamily {D E : Spectrum.{u}} (f g : D ⟶ E) :
    SpectrumFamily D E (CubeBoundary 1) := by
  classical
  letI := cubeBoundary_one_finite
  refine ⟨fun n => ⟨fun z => if z.2.val 0 = 0 then f.level n z.1 else g.level n z.1, ?_⟩,
    ?_, ?_⟩
  · apply continuous_prod_of_discrete_right.mpr
    intro q
    by_cases hq : q.val 0 = 0
    · simpa only [hq, ite_true] using (f.level n).hom.continuous
    · simpa only [hq, ite_false] using (g.level n).hom.continuous
  · intro n q
    change (if q.val 0 = 0 then f.level n (D.stage n).point else g.level n (D.stage n).point) =
      (E.stage n).point
    split
    · exact (f.level n).point_eq
    · exact (g.level n).point_eq
  · intro n t x q
    change (if q.val 0 = 0 then f.level (n + 1) _ else g.level (n + 1) _) =
      E.structureMap n (suspMk _ t (if q.val 0 = 0 then f.level n x else g.level n x))
    split_ifs
    · exact f.commute n t x
    · exact g.commute n t x

private def homotopyFamily {D E : Spectrum.{u}} {f g : D ⟶ E}
    (H : SpectrumHomotopy f g) : SpectrumFamily D E (UnitCube 1) where
  level n := (H.level n).toContinuousMap.comp
    ⟨fun z => (z.2 0, z.1), ((continuous_apply 0).comp continuous_snd).prodMk continuous_fst⟩
  pointed n q := ((H.level n).eq_fst (q 0) (mem_singleton _)).trans (f.level n).point_eq
  commute n t x q := H.commute n (q 0) t x

private def homotopyOfFamily {D E : Spectrum.{u}} {f g : D ⟶ E}
    (H : SpectrumFamily D E (UnitCube 1))
    (h0 : ∀ n x, H.level n (x, intervalCube 0) = f.level n x)
    (h1 : ∀ n x, H.level n (x, intervalCube 1) = g.level n x) :
    SpectrumHomotopy f g where
  level n :=
    { toFun := fun z => H.level n (z.2, intervalCube z.1)
      continuous_toFun := (H.level n).continuous.comp
        (continuous_snd.prodMk (continuous_pi fun _ => continuous_fst))
      map_zero_left := h0 n
      map_one_left := h1 n
      prop' := fun t x hx => by
        change x = (D.stage n).point at hx
        subst x
        exact (H.pointed n (intervalCube t)).trans (f.level n).point_eq.symm }
  commute n s t x := H.commute n t x (intervalCube s)

private def AdmitsSpectrumLifts (D : Spectrum.{u}) : Prop :=
  ∀ {M Y : Spectrum.{u}} (w : M ⟶ Y) (k : ℕ), (∀ n, HasCubeLifts (w.level n).hom) →
    ∀ (b : SpectrumFamily D Y (UnitCube k)) (cap : SpectrumFamily D M (CubeBoundary k)),
      (∀ n (x : D.stage n) (t : CubeBoundary k),
        w.level n (cap.level n (x, t)) = b.level n (x, t.val)) →
      ∃ l : SpectrumFamily D M (UnitCube k),
        (∀ n x q, w.level n (l.level n (x, q)) = b.level n (x, q)) ∧
        ∀ n x (q : CubeBoundary k), l.level n (x, q.val) = cap.level n (x, q)

private theorem cwAdmitsSpectrumLifts {D : Spectrum.{u}} (hD : HasCWStructure D) :
    AdmitsSpectrumLifts D :=
  fun w k hp b cap hcap => liftCWFamily w k hp hD b cap hcap

private theorem freeAdmitsSpectrumLifts (X : BasedCW.{u}) :
    AdmitsSpectrumLifts (suspensionSpectrum X.toBasedSpace) := by
  intro M Y w k hw b cap hc
  let D := suspensionSpectrum X.toBasedSpace
  let := X.cells
  let := X.hausdorff
  let A := markedSubcomplex X
  let a : C(A × UnitCube k, M.stage 0) := ContinuousMap.const _ (M.stage 0).point
  have hx (x : A) : x.val = (D.stage 0).point := x.property
  obtain ⟨s, hs, hsc, hsp⟩ := liftCWParameter A (w.level 0).hom k (b.level 0) (cap.level 0)
    (hw 0) a (fun x q => by
      change w.level 0 (M.stage 0).point = b.level 0 (x.val, q)
      rw [hx x, b.pointed, BasedMap.point_eq]) (hc 0) (fun x q => by
      change (M.stage 0).point = cap.level 0 (x.val, q)
      rw [hx x, cap.pointed])
  let s₀ : FamilyLiftLevel w k b cap 0 := ⟨s, hs ⟨X.point, rfl⟩, hsp, hsc⟩
  let step (n : ℕ) (s : FamilyLiftLevel w k b cap n) : FamilyLiftLevel w k b cap (n + 1) :=
    ⟨extendStructure s.map s.pointed (M.structureMap n), extendStructure_point _ _ _,
      (fun x q => Quot.inductionOn x fun z => by
        change w.level (n + 1) (M.structureMap n (suspMk _ z.1 (s.map (z.2, q)))) =
          b.level (n + 1) (D.structureMap n (suspMk _ z.1 z.2), q)
        rw [w.commute]
        exact (congrArg (fun y => Y.structureMap n (suspMk _ z.1 y)) (s.projects z.2 q)).trans
          (b.commute n z.1 z.2 q).symm),
      (fun x q => Quot.inductionOn x fun z => by
        change M.structureMap n (suspMk _ z.1 (s.map (z.2, q.val))) =
          cap.level (n + 1) (D.structureMap n (suspMk _ z.1 z.2), q)
        exact (congrArg (fun y => M.structureMap n (suspMk _ z.1 y)) (s.cap_eq z.2 q)).trans
          (cap.commute n z.1 z.2 q).symm)⟩
  let g (n : ℕ) : FamilyLiftLevel w k b cap n := Nat.rec s₀ step n
  exact ⟨⟨fun n => (g n).map, fun n => (g n).pointed, fun _ _ _ _ => rfl⟩,
    fun n => (g n).projects, fun n => (g n).cap_eq⟩

private theorem mappingPathLiftMap {D E F : Spectrum.{u}} (f : E ⟶ F)
    (hD : AdmitsSpectrumLifts D) (hf : ∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence (f.level n).hom)
    (g : D ⟶ F) :
    ∃ h : D ⟶ E, Nonempty (SpectrumHomotopy (h ≫ f) g) := by
  obtain ⟨L, hL, _⟩ := hD (mappingPathEndpoint f) 0
    (fun n => mapPathEnd_cubes (f.level n) (hf n)) (constantFamily (UnitCube 0) g) emptyFamily
    (by intro n x q; obtain ⟨i, _⟩ := q.property; exact Fin.elim0 i)
  let l := L.atParam (fun i => Fin.elim0 i)
  have he : l ≫ mappingPathEndpoint f = g :=
    SpectrumMap.ext (fun n x => hL n x _)
  rw [← he]
  exact ⟨l ≫ mappingPathFirst f, ⟨mappingPathHomotopy l⟩⟩

private theorem mappingPathLiftHomotopy {D E F : Spectrum.{u}} (f : E ⟶ F)
    (hD : AdmitsSpectrumLifts D) (hf : ∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence (f.level n).hom)
    {g h : D ⟶ E} (H : SpectrumHomotopy (g ≫ f) (h ≫ f)) :
    Nonempty (SpectrumHomotopy g h) := by
  let ep := endpointFamily (g ≫ mappingPathConstant f) (h ≫ mappingPathConstant f)
  obtain ⟨L, _, hc⟩ := hD (mappingPathEndpoint f) 1
    (fun n => mapPathEnd_cubes (f.level n) (hf n)) (homotopyFamily H) ep (by
      intro n x q
      change (mappingPathEndpoint f).level n
        (if q.val 0 = 0 then (g ≫ mappingPathConstant f).level n x
         else (h ≫ mappingPathConstant f).level n x) = H.level n (q.val 0, x)
      rcases cubeBoundary_one_cases q with hq | hq
      · rw [hq, ite_eq_left rfl, (H.level n).apply_zero]
        rfl
      · rw [hq, ite_eq_right (by exact one_ne_zero), (H.level n).apply_one]
        rfl)
  let pr := mappingPathFirst f
  let L' : SpectrumFamily D E (UnitCube 1) :=
    ⟨fun n => (pr.level n).hom.comp (L.level n), fun n q =>
        (congrArg (pr.level n) (L.pointed n q)).trans (pr.level n).point_eq,
      fun n t x q => (congrArg (pr.level (n + 1)) (L.commute n t x q)).trans
        (pr.commute n t (L.level n (x, q)))⟩
  refine ⟨homotopyOfFamily L' ?_ ?_⟩
  · intro n x
    have hh := hc n x (endCube 0 (Or.inl rfl))
    change L.level n (x, intervalCube 0) =
      (if (0 : I) = 0 then (g ≫ mappingPathConstant f).level n x
       else (h ≫ mappingPathConstant f).level n x) at hh
    change pr.level n (L.level n (x, intervalCube 0)) = g.level n x
    rw [hh, ite_eq_left rfl]
    rfl
  · intro n x
    have hh := hc n x (endCube 1 (Or.inr rfl))
    change L.level n (x, intervalCube 1) =
      (if (1 : I) = 0 then (g ≫ mappingPathConstant f).level n x
       else (h ≫ mappingPathConstant f).level n x) at hh
    change pr.level n (L.level n (x, intervalCube 1)) = h.level n x
    rw [hh, ite_eq_right one_ne_zero]
    rfl

end SpectrumLifting

end CellularLifting

section LocalizedMaps

private def spectrumMapSetoid (C E : ConvenientSpectrum.{u}) : Setoid (C ⟶ E) where
  r f g := Nonempty (SpectrumHomotopy f.hom g.hom)
  iseqv := ⟨fun f => ⟨SpectrumHomotopy.refl f.hom⟩, fun ⟨h⟩ => ⟨SpectrumHomotopy.symm h⟩,
    fun ⟨h⟩ ⟨k⟩ => ⟨SpectrumHomotopy.trans h k⟩⟩

private def postcomposeHomotopy {C E F : ConvenientSpectrum.{u}} {f g : C ⟶ E}
    (h : SpectrumHomotopy f.hom g.hom) (a : E ⟶ F) :
    SpectrumHomotopy (f ≫ a).hom (g ≫ a).hom where
  level n := (h.level n).compContinuousMap (a.hom.level n).hom
  commute n s t x := by
    change a.hom.level (n + 1) (h.level (n + 1) (s, C.obj.structureMap n (suspMk _ t x))) =
      F.obj.structureMap n (suspMk _ t (a.hom.level n (h.level n (s, x))))
    rw [h.commute]
    exact a.hom.commute n t _

/-- Spectrum homotopy classes of strict maps from a fixed convenient spectrum. -/
def homotopyClassesFunctor (C : ConvenientSpectrum.{u}) :
    ConvenientSpectrum.{u} ⥤ Type (u + 1) where
  obj E := ULift.{u+1} (Quotient (spectrumMapSetoid C E))
  map a := ↾fun x => ULift.up (Quotient.map (sa := spectrumMapSetoid C _) (sb := spectrumMapSetoid C _)
    (fun f => f ≫ a) (fun _ _ ⟨h⟩ => ⟨postcomposeHomotopy h a⟩) (ULift.down x))
  map_id E := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x⟩
    induction x using Quotient.inductionOn with
    | _ f =>
      change ULift.up (Quotient.mk _ (f ≫ 𝟙 E)) = ULift.up (Quotient.mk _ f)
      rw [Category.comp_id]
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x⟩
    induction x using Quotient.inductionOn with
    | _ f =>
      change ULift.up (Quotient.mk _ (f ≫ a ≫ b)) = ULift.up (Quotient.mk _ ((f ≫ a) ≫ b))
      rw [Category.assoc]

private def mapClass {C E : ConvenientSpectrum.{u}} (f : C ⟶ E) :
    (homotopyClassesFunctor C).obj E := ULift.up (Quotient.mk (spectrumMapSetoid C E) f)

private theorem mapClass_surjective (C E : ConvenientSpectrum.{u}) :
    Function.Surjective (@mapClass C E) := by
  rintro ⟨x⟩
  obtain ⟨f, rfl⟩ := Quotient.mk_surjective x
  exact ⟨f, rfl⟩

private def stableHomFunctor (C : ConvenientSpectrum.{u}) :
    stableCategory.{u} ⥤ Type (u + 1) where
  obj D := stableLocalization.obj C ⟶ D
  map a := ↾fun f => f ≫ a
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro f
    exact Category.comp_id f
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro f
    exact (Category.assoc f a b).symm

variable (C : ConvenientSpectrum.{u})
variable (Q : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}) (η : 𝟭 _ ⟶ Q)
variable (hη : ∀ E, convenientStableEquivalence (η.app E))

private def stableUnitIso (E : ConvenientSpectrum.{u}) :
    stableLocalization.obj E ≅ stableLocalization.obj (Q.obj E) :=
  Localization.Construction.wIso (w := η.app E) (hη E)

include hη in
private theorem stableUnitIso_inv_naturality {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    stableLocalization.map (Q.map f) ≫ (stableUnitIso Q η hη F).inv =
      (stableUnitIso Q η hη E).inv ≫ stableLocalization.map f := by
  have h : (stableUnitIso Q η hη E).hom ≫ stableLocalization.map (Q.map f) =
      stableLocalization.map f ≫ (stableUnitIso Q η hη F).hom := by
    change stableLocalization.map (η.app E) ≫ stableLocalization.map (Q.map f) =
      stableLocalization.map f ≫ stableLocalization.map (η.app F)
    rw [← stableLocalization.map_comp, ← stableLocalization.map_comp]
    exact congrArg stableLocalization.map (η.naturality f).symm
  apply (cancel_epi (stableUnitIso Q η hη E).hom).mp
  calc
    _ = ((stableUnitIso Q η hη E).hom ≫ stableLocalization.map (Q.map f)) ≫
        (stableUnitIso Q η hη F).inv := (Category.assoc _ _ _).symm
    _ = stableLocalization.map f := by rw [h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private def compareStableMaps :
    Q ⋙ homotopyClassesFunctor C ⟶ stableLocalization ⋙ stableHomFunctor C where
  app E := ↾fun x => Quotient.liftOn (ULift.down x)
    (fun f => stableLocalization.map f ≫ (stableUnitIso Q η hη E).inv)
    (by
      rintro f g ⟨h⟩
      rw [localized_maps_eq_of_homotopy h])
  naturality E F f := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨g, rfl⟩ := mapClass_surjective C (Q.obj E) x
    change stableLocalization.map (g ≫ Q.map f) ≫ (stableUnitIso Q η hη F).inv =
      (stableLocalization.map g ≫ (stableUnitIso Q η hη E).inv) ≫ stableLocalization.map f
    rw [stableLocalization.map_comp, Category.assoc, Category.assoc,
      stableUnitIso_inv_naturality]

include hη in
/-- Once stable equivalences invert homotopy-class maps after replacement,
localization identifies exactly the homotopy classes into any target at which
the replacement unit acts bijectively on those classes. -/
theorem cwOmegaMaps_of_inversion
    (hinv : convenientStableEquivalence.IsInvertedBy (Q ⋙ homotopyClassesFunctor C))
    (F : ConvenientSpectrum.{u})
    (hF : Function.Bijective ((homotopyClassesFunctor C).map (η.app F))) :
    Function.Surjective (fun f : C ⟶ F => stableLocalization.map f) ∧
      ∀ f g : C ⟶ F, stableLocalization.map f = stableLocalization.map g ↔
        Nonempty (SpectrumHomotopy f.hom g.hom) := by
  let L := stableLocalization.{u}
  let H := homotopyClassesFunctor C
  let G := Localization.Construction.lift (Q ⋙ H) hinv
  let i : L ⋙ G ≅ Q ⋙ H := eqToIso (Localization.Construction.fac _ _)
  let c : G.obj (L.obj C) := i.inv.app C (mapClass (η.app C))
  let α : G ⟶ stableHomFunctor C := Localization.Construction.natTransExtension
    (i.hom ≫ compareStableMaps C Q η hη)
  have α_map (E : ConvenientSpectrum.{u}) (x : (Q ⋙ H).obj E) :
      α.app (L.obj E) (i.inv.app E x) = (compareStableMaps C Q η hη).app E x := by
    change ((Localization.Construction.natTransExtension
      (i.hom ≫ compareStableMaps C Q η hη)).app (L.obj E)) _ = _
    have he := Localization.Construction.NatTransExtension.app_eq
      (W := convenientStableEquivalence) (i.hom ≫ compareStableMaps C Q η hη) E
    change (α.app (L.obj E)) (i.inv.app E x) = _
    change α.app (L.obj E) = (i.hom ≫ compareStableMaps C Q η hη).app E at he
    rw [he]
    change (compareStableMaps C Q η hη).app E (i.hom.app E (i.inv.app E x)) = _
    congr 1
  have α_c : α.app (L.obj C) c = 𝟙 _ := by
    rw [α_map]
    exact (stableUnitIso Q η hη C).hom_inv_id
  constructor
  · intro f
    let x := i.hom.app F (G.map f c)
    have ex : i.inv.app F x = G.map f c :=
      ConcreteCategory.congr_hom (i.app F).hom_inv_id _
    obtain ⟨q, hq⟩ := hF.2 x
    obtain ⟨g, rfl⟩ := mapClass_surjective C F q
    refine ⟨g, ?_⟩
    have h := ConcreteCategory.congr_hom (α.naturality f) c
    change α.app (L.obj F) (G.map f c) = α.app (L.obj C) c ≫ f at h
    rw [α_c, Category.id_comp, ← ex, α_map, ← hq] at h
    change L.map (g ≫ η.app F) ≫ (stableUnitIso Q η hη F).inv = f at h
    have hunit : L.map (η.app F) ≫ (stableUnitIso Q η hη F).inv = 𝟙 (L.obj F) :=
      (stableUnitIso Q η hη F).hom_inv_id
    rw [L.map_comp, Category.assoc, hunit, Category.comp_id] at h
    exact h
  · intro f g
    refine ⟨fun h => ?_, fun ⟨h⟩ => localized_maps_eq_of_homotopy h⟩
    have hk : (Q ⋙ H).map f = (Q ⋙ H).map g := by
      apply (cancel_epi (i.hom.app C)).1
      rw [← i.hom.naturality f, ← i.hom.naturality g]
      exact congrArg (fun t => G.map t ≫ i.hom.app F) h
    have hfg := ConcreteCategory.congr_hom hk (mapClass (η.app C))
    change mapClass (η.app C ≫ Q.map f) = mapClass (η.app C ≫ Q.map g) at hfg
    have hf : η.app C ≫ Q.map f = f ≫ η.app F := (η.naturality f).symm
    have hg : η.app C ≫ Q.map g = g ≫ η.app F := (η.naturality g).symm
    rw [hf, hg] at hfg
    have hh : mapClass f = mapClass g := hF.1 hfg
    exact Quotient.exact (congrArg ULift.down hh)

private theorem replacementMap_stable
    (Q : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}) (η : 𝟭 _ ⟶ Q)
    (hη : ∀ E, convenientStableEquivalence (η.app E)) {E F : ConvenientSpectrum.{u}}
    (f : E ⟶ F) (hf : convenientStableEquivalence f) :
    convenientStableEquivalence (Q.map f) := by
  intro j
  let P := stablePiFunctor j
  have hE : IsIso (P.map (η.app E).hom) := hη E j
  have hF : IsIso (P.map (η.app F).hom) := hη F j
  have hf' : IsIso (P.map f.hom) := hf j
  have he : P.map (η.app E).hom ≫ P.map (Q.map f).hom =
      P.map f.hom ≫ P.map (η.app F).hom := by
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg (fun z : E ⟶ Q.obj F => P.map z.hom) (η.naturality f).symm
  have : IsIso (P.map (η.app E).hom ≫ P.map (Q.map f).hom) :=
    he.symm ▸ inferInstanceAs (IsIso (P.map f.hom ≫ P.map (η.app F).hom))
  exact IsIso.of_isIso_comp_left (P.map (η.app E).hom) (P.map (Q.map f).hom)

/-- The geometric lifting step for level weak equivalences suffices for
computing all the localized map sets in the CW-to-Ω comparison. -/
theorem cwOmegaMaps_of_levelwise_mapping_lift
    (hlift : ∀ (C : ConvenientSpectrum.{u}), JointGeometry.CWReplacement.Specs.HasCWStructure C.obj →
      ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F),
        (∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence (f.hom.level n).hom) →
        Function.Bijective ((homotopyClassesFunctor C).map f)) :
    Expected.cwOmegaMaps.{u} := by
  obtain ⟨Q, η, hQ⟩ := JointGeometry.CWReplacement.telescopeSpectrification.{u}
  have hΩ (E) : JointGeometry.CWReplacement.Specs.IsOmegaSpectrum (Q.obj E).obj :=
    (hQ E).choose_spec.2.2.2.1
  have hη (E) : convenientStableEquivalence (η.app E) := (hQ E).choose_spec.2.2.2.2
  intro C F hC hF
  refine cwOmegaMaps_of_inversion C Q η hη ?_ F ?_
  · intro A B f hf
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact hlift C hC (Q.map f) (omegaLevel_weakEquivalence (Q.map f).hom (hΩ A) (hΩ B)
      (replacementMap_stable Q η hη f hf))
  · exact hlift C hC (η.app F) (omegaLevel_weakEquivalence (η.app F).hom hF (hΩ F) (hη F))

private theorem mapClasses_levelWeak_of_lifts (C : ConvenientSpectrum.{u})
    (hC : AdmitsSpectrumLifts C.obj) {E F : ConvenientSpectrum.{u}} (w : E ⟶ F)
    (hw : ∀ n, P202Specs.Topology.IsWeakHomotopyEquivalence (w.hom.level n).hom) :
    Function.Bijective ((homotopyClassesFunctor C).map w) := by
  constructor
  · intro x y hxy
    obtain ⟨g, rfl⟩ := mapClass_surjective C E x
    obtain ⟨h, rfl⟩ := mapClass_surjective C E y
    change mapClass (g ≫ w) = mapClass (h ≫ w) at hxy
    obtain ⟨G⟩ : Nonempty (SpectrumHomotopy (g.hom ≫ w.hom) (h.hom ≫ w.hom)) :=
      Quotient.exact (congrArg ULift.down hxy)
    exact congrArg ULift.up (Quotient.sound
      (mappingPathLiftHomotopy w.hom hC hw (g := g.hom) (h := h.hom) G))
  · intro x
    obtain ⟨g, rfl⟩ := mapClass_surjective C F x
    obtain ⟨h, H⟩ := mappingPathLiftMap w.hom hC hw g.hom
    exact ⟨mapClass (⟨h⟩ : C ⟶ E), congrArg ULift.up (Quotient.sound H)⟩

private theorem mappingComparison_of_lifts (C F : ConvenientSpectrum.{u})
    (hC : AdmitsSpectrumLifts C.obj)
    (hF : JointGeometry.CWReplacement.Specs.IsOmegaSpectrum F.obj) :
    Function.Surjective (fun f : C ⟶ F => stableLocalization.map f) ∧
      ∀ f g : C ⟶ F, stableLocalization.map f = stableLocalization.map g ↔
        Nonempty (SpectrumHomotopy f.hom g.hom) := by
  obtain ⟨Q, η, hQ⟩ := JointGeometry.CWReplacement.telescopeSpectrification.{u}
  have hΩ (E) : JointGeometry.CWReplacement.Specs.IsOmegaSpectrum (Q.obj E).obj :=
    (hQ E).choose_spec.2.2.2.1
  have hη (E) : convenientStableEquivalence (η.app E) := (hQ E).choose_spec.2.2.2.2
  refine cwOmegaMaps_of_inversion C Q η hη ?_ F ?_
  · intro A B f hf
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact mapClasses_levelWeak_of_lifts C hC (Q.map f)
      (omegaLevel_weakEquivalence (Q.map f).hom (hΩ A) (hΩ B)
        (replacementMap_stable Q η hη f hf))
  · exact mapClasses_levelWeak_of_lifts C hC (η.app F)
      (omegaLevel_weakEquivalence (η.app F).hom hF (hΩ F) (hη F))

theorem cwOmegaMaps_conditional : Expected.cwOmegaMaps.{u} :=
  fun C F hC => mappingComparison_of_lifts C F (cwAdmitsSpectrumLifts hC)

end LocalizedMaps


section DerivedAdjunction

private def localizeExtension (X : BasedCW.{u}) (F : ConvenientSpectrum.{u}) :
    basedHomotopyClasses X.toBasedSpace (F.obj.stage 0) →
      stableMap (convenientSuspensionSpectrum X) F :=
  Quotient.lift (fun a => stableLocalization.map ⟨suspensionSpectrumExtension a⟩)
    (fun _ _ ⟨h⟩ => localized_maps_eq_of_homotopy (suspensionSpectrumExtensionHomotopy h))

/-- The strict suspension spectrum adjunction descends to the stable mapping
bijection whenever localization computes maps from that suspension spectrum
by strict representatives and their spectrum homotopies. -/
def suspensionSpectrumAdjunction_of_mappingComparison
    (X : BasedCW.{u}) (F : ConvenientSpectrum.{u})
    (hs : Function.Surjective (fun f : convenientSuspensionSpectrum X ⟶ F =>
      stableLocalization.map f))
    (hi : ∀ f g : convenientSuspensionSpectrum X ⟶ F,
      stableLocalization.map f = stableLocalization.map g →
        Nonempty (SpectrumHomotopy f.hom g.hom)) :
    basedHomotopyClasses X.toBasedSpace (F.obj.stage 0) ≃
      stableMap (convenientSuspensionSpectrum X) F :=
  Equiv.ofBijective (localizeExtension X F) (by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b fun f g h => ?_
      apply Quotient.sound
      obtain ⟨H⟩ := hi ⟨suspensionSpectrumExtension f⟩ ⟨suspensionSpectrumExtension g⟩ h
      exact ⟨H.level 0⟩
    · intro a
      obtain ⟨f, hf⟩ := hs a
      refine ⟨Quotient.mk _ (f.hom.level 0), ?_⟩
      have h : (⟨suspensionSpectrumExtension (X := X.toBasedSpace) (f.hom.level 0)⟩ :
          convenientSuspensionSpectrum X ⟶ F) = f :=
        ObjectProperty.hom_ext convenientStages (extension_of_level_zero f.hom)
      change stableLocalization.map ⟨suspensionSpectrumExtension (f.hom.level 0)⟩ = a
      exact (congrArg stableLocalization.map h).trans hf)

theorem suspensionSpectrumAdjunction_with_replacement
    (Q : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}) (η : 𝟭 _ ⟶ Q)
    (hη : ∀ E, convenientStableEquivalence (η.app E))
    (X : BasedCW.{u}) (E : ConvenientSpectrum.{u})
    (hs : Function.Surjective (fun f : convenientSuspensionSpectrum X ⟶ Q.obj E =>
      stableLocalization.map f))
    (hi : ∀ f g : convenientSuspensionSpectrum X ⟶ Q.obj E,
      stableLocalization.map f = stableLocalization.map g →
        Nonempty (SpectrumHomotopy f.hom g.hom)) :
    ∃ e : basedHomotopyClasses X.toBasedSpace ((Q.obj E).obj.stage 0) ≃
        stableMap (convenientSuspensionSpectrum X) E,
      ∀ a : BasedMap X.toBasedSpace ((Q.obj E).obj.stage 0),
        e (Quotient.mk _ a) ≫ stableLocalization.map (η.app E) =
          stableLocalization.map ⟨suspensionSpectrumExtension a⟩ := by
  let i := stableUnitIso Q η hη E
  let e : stableMap (convenientSuspensionSpectrum X) (Q.obj E) ≃
      stableMap (convenientSuspensionSpectrum X) E :=
    { toFun := fun f => f ≫ i.inv
      invFun := fun f => f ≫ i.hom
      left_inv := by
        intro f
        change (f ≫ i.inv) ≫ i.hom = f
        exact (Category.assoc f i.inv i.hom).trans
          ((congrArg (f ≫ ·) i.inv_hom_id).trans (Category.comp_id f))
      right_inv := by
        intro f
        exact (Category.assoc f i.hom i.inv).trans
          ((congrArg (f ≫ ·) i.hom_inv_id).trans (Category.comp_id f)) }
  refine ⟨(suspensionSpectrumAdjunction_of_mappingComparison X (Q.obj E) hs hi).trans e,
    fun a => ?_⟩
  let m : convenientSuspensionSpectrum X ⟶ Q.obj E := ⟨suspensionSpectrumExtension a⟩
  change (stableLocalization.map m ≫ i.inv) ≫ i.hom = stableLocalization.map m
  rw [Category.assoc, i.inv_hom_id, Category.comp_id]

theorem suspensionSpectrumAdjunctionOmega_conditional : Expected.suspensionSpectrumAdjunctionOmega.{u} := by
  intro X F hF
  obtain ⟨hs, hi⟩ := mappingComparison_of_lifts (convenientSuspensionSpectrum X) F
    (freeAdmitsSpectrumLifts X) hF
  exact ⟨suspensionSpectrumAdjunction_of_mappingComparison X F hs
    (fun f g => (hi f g).1), fun _ => rfl⟩

theorem suspensionSpectrumAdjunction_conditional : Expected.suspensionSpectrumAdjunction.{u} := by
  intro Q η hΩ hη X E
  obtain ⟨hs, hi⟩ := mappingComparison_of_lifts (convenientSuspensionSpectrum X) (Q.obj E)
    (freeAdmitsSpectrumLifts X) (hΩ E)
  exact suspensionSpectrumAdjunction_with_replacement Q η hη X E hs
    (fun f g => (hi f g).1)

end DerivedAdjunction

end JointGeometry.StableModels

universe v8_closure_dd645b61365893aa_u0
theorem _root_.«JointGeometry».«StableModels».«cwOmegaMaps» : _root_.«JointGeometry».«StableModels».«Specs».«Expected».«cwOmegaMaps».{v8_closure_dd645b61365893aa_u0} :=
  @_root_.«JointGeometry».«StableModels».«cwOmegaMaps_conditional».{v8_closure_dd645b61365893aa_u0}
theorem _root_.«JointGeometry».«StableModels».«omegaStableEquivalence_iff_levelWeakEquivalence» : _root_.«JointGeometry».«StableModels».«Specs».«Expected».«omegaStableEquivalence_iff_levelWeakEquivalence».{v8_closure_dd645b61365893aa_u0} :=
  @_root_.«JointGeometry».«StableModels».«omegaStableEquivalence_iff_levelWeakEquivalence_conditional».{v8_closure_dd645b61365893aa_u0}
theorem _root_.«JointGeometry».«StableModels».«suspensionShiftEquivalence» : _root_.«JointGeometry».«StableModels».«Specs».«Expected».«suspensionShiftEquivalence».{v8_closure_dd645b61365893aa_u0} :=
  @_root_.«JointGeometry».«StableModels».«suspensionShiftEquivalence_conditional».{v8_closure_dd645b61365893aa_u0} (@_root_.«JointGeometry».«StableModels».«SuspensionStableComparison».«suspensionLocalizationIso».{v8_closure_dd645b61365893aa_u0})
theorem _root_.«JointGeometry».«StableModels».«suspensionSpectrumAdjunction» : _root_.«JointGeometry».«StableModels».«Specs».«Expected».«suspensionSpectrumAdjunction».{v8_closure_dd645b61365893aa_u0} :=
  @_root_.«JointGeometry».«StableModels».«suspensionSpectrumAdjunction_conditional».{v8_closure_dd645b61365893aa_u0}
theorem _root_.«JointGeometry».«StableModels».«suspensionSpectrumAdjunctionOmega» : _root_.«JointGeometry».«StableModels».«Specs».«Expected».«suspensionSpectrumAdjunctionOmega».{v8_closure_dd645b61365893aa_u0} :=
  @_root_.«JointGeometry».«StableModels».«suspensionSpectrumAdjunctionOmega_conditional».{v8_closure_dd645b61365893aa_u0}
