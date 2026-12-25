import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses_SpectrumTransition
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_StableSuspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Telescope
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Additivity

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option allowUnsafeReducibility true in
attribute [local reducible] JointGeometry.Spectra.Specs.stableLocalization
  JointGeometry.Spectra.Specs.representedCohomology JointGeometry.Spectra.Specs.stableMap
  JointGeometry.StableExact.Specs.Cohomology JointGeometry.Spectra.Specs.convenientStages
  JointGeometry.MO.Specs.thomSpectrum

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs JointGeometry.MO.Specs
open JointGeometry.Telescope.Specs JointGeometry.MOClasses.Specs
open JointGeometry.StableExact.Specs (Cohomology)
open JointGeometry.EM.Specs
open JointGeometry.Homology.Specs (reducedHC)
open JointGeometry.CohomologyRing.Specs (F₂)
open JointGeometry.SpaceCofibers.Specs (pullback)
open JointGeometry.StableModels.SuspensionGeometry.Specs (forwardShiftFunctor)

namespace JointGeometry.MOClasses.SpectrumTransition

private abbrev Q := stableLocalization.{0}
private abbrev C := stableCategory.{0}
private abbrev A := ConvenientSpectrum.{0}
private abbrev F := forwardShiftFunctor.{0}

open private source_eq target_eq strictRepresentative shift_strictRepresentative
  level_zero_transport from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_StableSuspension
open private transportedShift transportedStepIso evaluationPositive evaluationNegative
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
open private freeExtension_start from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Telescope
open private suspensionBasedCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW

private theorem approximation_eq_shiftedSuspension
    (E : A) (X : BasedCW.{0}) (n : ℕ)
    (hX : X.toBasedSpace = E.obj.stage n) :
    approximation E n = convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum X) := by
  apply ObjectProperty.FullSubcategory.ext
  change (freeAt (E.obj.stage n) (E.property n) n).obj =
    shift (-(n : ℤ)) (suspensionSpectrum X.toBasedSpace)
  rw [JointGeometry.Telescope.freeAt_eq_shiftedSuspension, ← hX]
  cases n <;> rfl

private def up : ℕ → A ⥤ A
  | 0 => 𝟭 _
  | n + 1 => up n ⋙ F

set_option allowUnsafeReducibility true in
attribute [local reducible] up

/-- Raising a free spectrum in level `n` by `n` leaves the free spectrum in level zero. -/
private theorem up_freeAt (X : BasedSpace.{0}) (hX : IsCGWH X) (n : ℕ) :
    ((up n).obj (freeAt X hX n)).obj = suspensionSpectrum X := by
  have h (n : ℕ) (E : A) : (up (n + 1)).obj E = (up n).obj (F.obj E) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg F.obj ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [h]
    have he : F.obj (freeAt X hX (n + 1)) = freeAt X hX n :=
      ObjectProperty.FullSubcategory.ext rfl
    rw [he]
    exact ih

private theorem up_positive (n : ℕ) (E : A) :
    (up n).obj E = convenientShift (n : ℤ) E := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change F.obj ((up n).obj E) = convenientShift ((n : ℤ) + 1) E
    rw [ih]
    exact target_eq E n

private theorem up_negative (n : ℕ) (E : A) :
    (up n).obj (convenientShift (-(n : ℤ)) E) = E := by
  suffices h : ∀ n (E : A) (B : A), B.obj = backwardShift^[n] E.obj →
      (up n).obj B = E by
    apply h
    cases n <;> rfl
  have hc (n : ℕ) (E : A) : (up (n + 1)).obj E = (up n).obj (F.obj E) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg F.obj ih
  intro n
  induction n with
  | zero =>
    intro E B h
    exact ObjectProperty.FullSubcategory.ext h
  | succ n ih =>
    intro E B h
    rw [hc]
    apply ih
    change forwardShift B.obj = _
    rw [h, Function.iterate_succ_apply']
    rfl

private theorem up_level (n k : ℕ) {E B : A} (f : E ⟶ B) :
    HEq (((up n).map f).hom.level k) (f.hom.level (k + n)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change HEq (((up n).map f).hom.level (k + 1)) (f.hom.level (k + (n + 1)))
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact ih (k + 1)

private theorem up_extension (n : ℕ) {B B' : A} {Z : BasedSpace.{0}}
    (hZ : IsCGWH Z) (Y : BasedCW.{0}) (hy : Y.toBasedSpace = Z)
    (e : (up n).obj B = B') (f : BasedMap Z (B.obj.stage n))
    (g : BasedMap Y.toBasedSpace (B'.obj.stage 0)) (hg : HEq f g) :
    eqToHom (ObjectProperty.FullSubcategory.ext
        ((up_freeAt Z hZ n).trans (congrArg suspensionSpectrum hy.symm))).symm ≫
      (up n).map (freeExtension n B hZ f) ≫ eqToHom e =
        (show convenientSuspensionSpectrum Y ⟶ B' from
          ⟨StableModels.Specs.suspensionSpectrumExtension g⟩) := by
  let h : convenientSuspensionSpectrum Y = (up n).obj (freeAt Z hZ n) :=
    (ObjectProperty.FullSubcategory.ext
      ((up_freeAt Z hZ n).trans (congrArg suspensionSpectrum hy.symm))).symm
  let m := eqToHom h ≫ (up n).map (freeExtension n B hZ f) ≫ eqToHom e
  apply ObjectProperty.hom_ext convenientStages
  change m.hom = StableModels.Specs.suspensionSpectrumExtension g
  refine (JointGeometry.StableModels.extension_of_level_zero m.hom).symm.trans ?_
  apply congrArg (StableModels.Specs.suspensionSpectrumExtension (X := Y.toBasedSpace))
  apply eq_of_heq
  refine (level_zero_transport h e _).trans ?_
  have hs : HEq ((freeExtension n B hZ f).hom.level (0 + n)) f := by
    rw [Nat.zero_add, freeExtension_start]
    exact cast_heq _ _
  exact (up_level n 0 _).trans (hs.trans hg)

private def raiseIso [HasShift C ℤ]
    (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ)) :
    ∀ (n : ℕ) (E : A), Q.obj ((up n).obj E) ≅ (Q.obj E)⟦(n : ℤ)⟧
  | 0, E => ((shiftFunctorZero C ℤ).app (Q.obj E)).symm
  | n + 1, E =>
    t.app ((up n).obj E) ≪≫
      (shiftFunctor C (1 : ℤ)).mapIso (raiseIso t n E) ≪≫
      ((shiftFunctorAdd' C (n : ℤ) 1 (↑(n + 1)) (by omega)).app (Q.obj E)).symm

private theorem raiseIso_natural [HasShift C ℤ]
    (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    (n : ℕ) {E B : A} (f : E ⟶ B) :
    Q.map ((up n).map f) ≫ (raiseIso t n B).hom =
      (raiseIso t n E).hom ≫ (Q.map f)⟦(n : ℤ)⟧' := by
  induction n with
  | zero => exact (shiftFunctorZero C ℤ).inv.naturality (Q.map f)
  | succ n ih =>
    simp only [raiseIso, up, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Category.assoc]
    have ht := t.hom.naturality ((up n).map f)
    change Q.map (F.map ((up n).map f)) ≫ (t.app ((up n).obj B)).hom =
      (t.app ((up n).obj E)).hom ≫ (Q.map ((up n).map f))⟦(1 : ℤ)⟧' at ht
    rw [reassoc_of% ht, ← Functor.map_comp_assoc, ih, Functor.map_comp, Category.assoc]
    have hn := (shiftFunctorAdd' C (n : ℤ) 1 (↑(n + 1)) (by omega)).inv.naturality
      (Q.map f)
    rw [Functor.comp_map] at hn
    exact congrArg (fun m => (t.app ((up n).obj E)).hom ≫
      (shiftFunctor C (1 : ℤ)).map (raiseIso t n E).hom ≫ m) hn

/-- Apply the level shift to a map in the localization, with both endpoints
expressed as the actual reindexed spectra. -/
private def raised [HasShift C ℤ] (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    (n : ℕ) {E B : A} (f : Q.obj E ⟶ Q.obj B) :
    Q.obj ((up n).obj E) ⟶ Q.obj ((up n).obj B) :=
  (raiseIso t n E).hom ≫ f⟦(n : ℤ)⟧' ≫ (raiseIso t n B).inv

private theorem raised_map [HasShift C ℤ] (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    (n : ℕ) {E B : A} (f : E ⟶ B) :
    raised t n (Q.map f) = Q.map ((up n).map f) := by
  rw [raised, ← reassoc_of% (raiseIso_natural t n f)]
  simp

private theorem raised_comp [HasShift C ℤ] (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    (n : ℕ) {E B G : A} (f : Q.obj E ⟶ Q.obj B) (g : Q.obj B ⟶ Q.obj G) :
    raised t n (f ≫ g) = raised t n f ≫ raised t n g := by
  simp [raised, Functor.map_comp]

private theorem raised_succ [HasShift C ℤ] (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    (n : ℕ) {E B : A} (f : Q.obj E ⟶ Q.obj B) :
    raised t (n + 1) f = (t.app ((up n).obj E)).hom ≫
      (raised t n f)⟦(1 : ℤ)⟧' ≫ (t.app ((up n).obj B)).inv := by
  simp only [raised, raiseIso, up, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  have h := (shiftFunctorAdd' C (n : ℤ) 1 (↑(n + 1)) (by omega)).inv.naturality f
  simp only [Functor.comp_map] at h
  change _ ≫ ((shiftFunctorAdd' C (n : ℤ) 1 (↑(n + 1)) (by omega)).app (Q.obj B)).inv =
    ((shiftFunctorAdd' C (n : ℤ) 1 (↑(n + 1)) (by omega)).app (Q.obj E)).inv ≫ _ at h
  erw [← reassoc_of% h]
  simp

private def shiftOne [HasShift C ℤ] (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    {B G : A} (f : Q.obj B ⟶ Q.obj G) : Q.obj (F.obj B) ⟶ Q.obj (F.obj G) :=
  (t.app B).hom ≫ f⟦(1 : ℤ)⟧' ≫ (t.app G).inv

private theorem shiftOne_raised [HasShift C ℤ]
    (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    (n : ℕ) {E B : A} (f : Q.obj E ⟶ Q.obj B) :
    shiftOne t (raised t n f) = raised t (n + 1) f :=
  (raised_succ t n f).symm

private theorem shiftOne_map [HasShift C ℤ] (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    {B G : A} (f : B ⟶ G) : shiftOne t (Q.map f) = Q.map (F.map f) := by
  have h := t.hom.naturality f
  change Q.map (F.map f) ≫ (t.app G).hom = (t.app B).hom ≫ (Q.map f)⟦(1 : ℤ)⟧' at h
  rw [shiftOne, ← reassoc_of% h]
  simp

private theorem shiftOne_transport [HasShift C ℤ] (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    {B G B' G' : A} (hb : B' = B) (hg : G = G') (f : Q.obj B ⟶ Q.obj G) :
    shiftOne t (eqToHom (congrArg Q.obj hb) ≫ f ≫ eqToHom (congrArg Q.obj hg)) =
      eqToHom (congrArg Q.obj (congrArg F.obj hb)) ≫
        shiftOne t f ≫ eqToHom (congrArg Q.obj (congrArg F.obj hg)) := by
  subst B'
  subst G'
  simp

private theorem up_approximation {E : A} {n : ℕ} {X : BasedCW.{0}}
    (hx : X.toBasedSpace = E.obj.stage n) :
    (up n).obj (approximation E n) = convenientSuspensionSpectrum X :=
  ObjectProperty.FullSubcategory.ext
    ((up_freeAt _ _ n).trans (congrArg suspensionSpectrum hx.symm))

private theorem up_tail {E : A} {n : ℕ} {Y : BasedCW.{0}}
    (hy : Y.toBasedSpace = suspension (E.obj.stage n)) :
    (up (n + 1)).obj (tailApproximation E n) = convenientSuspensionSpectrum Y :=
  ObjectProperty.FullSubcategory.ext
    ((up_freeAt _ _ (n + 1)).trans (congrArg suspensionSpectrum hy.symm))

private theorem id_heq {X Y : BasedSpace.{0}} (h : X = Y) :
    HEq (BasedMap.id X) (BasedMap.id Y) := by
  cases h
  rfl

private theorem up_tailInclusion {E : A} {n : ℕ} {X Y : BasedCW.{0}}
    (hx : X.toBasedSpace = E.obj.stage n) (hy : Y.toBasedSpace = suspension X.toBasedSpace) :
    eqToHom (up_tail (E := E) (n := n) (hy.trans (congrArg suspension hx))).symm ≫
      (up (n + 1)).map (tailInclusion E n) ≫
      eqToHom (congrArg F.obj (up_approximation hx)) =
    eqToHom (source_eq hy) := by
  let h := hy.trans (congrArg suspension hx)
  have hEq : (up (n + 1)).obj (approximation E n) = convenientSuspensionSpectrum Y :=
    (congrArg F.obj (up_approximation hx)).trans (source_eq hy).symm
  have ht := up_extension (n + 1) (suspension_isCGWH _ (E.property n)) Y h hEq
    (cast (congrArg (BasedMap (suspension (E.obj.stage n)))
      (freeAt_stage_succ _ _ _).symm) (BasedMap.id _))
    (BasedMap.id Y.toBasedSpace)
    ((cast_heq _ _).trans (id_heq h.symm))
  have hid : StableModels.Specs.suspensionSpectrumExtension
      (BasedMap.id Y.toBasedSpace) = 𝟙 (suspensionSpectrum Y.toBasedSpace) := by
    rw [← JointGeometry.StableModels.extension_of_level_zero
      (𝟙 (suspensionSpectrum Y.toBasedSpace))]
    rfl
  change eqToHom (up_tail h).symm ≫ (up (n + 1)).map (tailInclusion E n) ≫
    eqToHom hEq = _ at ht
  have hid' : (show convenientSuspensionSpectrum Y ⟶ convenientSuspensionSpectrum Y from
      ⟨StableModels.Specs.suspensionSpectrumExtension (BasedMap.id Y.toBasedSpace)⟩) =
      𝟙 (convenientSuspensionSpectrum Y) := by
    apply ObjectProperty.hom_ext convenientStages
    exact hid
  rw [hid'] at ht
  have hh := congrArg (fun f => f ≫ eqToHom (source_eq hy)) ht
  simpa [hEq, Category.assoc, eqToHom_trans] using hh

private theorem up_tailTransition {E : A} {n : ℕ} {Y Z : BasedCW.{0}}
    (hy : Y.toBasedSpace = suspension (E.obj.stage n)) (hz : Z.toBasedSpace = E.obj.stage (n + 1))
    (f : BasedMap Y.toBasedSpace Z.toBasedSpace)
    (hf : HEq (E.obj.structureMap n) f) :
    eqToHom (up_tail hy).symm ≫ (up (n + 1)).map (tailTransition E n) ≫
      eqToHom (up_approximation hz) = suspensionSpectrumMap f :=
  up_extension (n + 1) _ Y hy (up_approximation hz) _ f ((cast_heq _ _).trans hf)

private theorem up_add (d n : ℕ) (E : A) :
    (up n).obj ((up d).obj E) = (up (d + n)).obj E := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg F.obj ih

private theorem raiseIso_comp [HasShift C ℤ]
    (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ)) (d n : ℕ) (E : A) :
    (raiseIso t n ((up d).obj E)).hom ≫
      ((raiseIso t d E).hom)⟦(n : ℤ)⟧' ≫
      (shiftFunctorAdd' C (d : ℤ) (n : ℤ) (↑(d + n)) (by omega)).inv.app (Q.obj E) =
    eqToHom (congrArg Q.obj (up_add d n E)) ≫ (raiseIso t (d + n) E).hom := by
  induction n with
  | zero =>
    change (shiftFunctorZero C ℤ).inv.app (Q.obj ((up d).obj E)) ≫
      (raiseIso t d E).hom⟦(0 : ℤ)⟧' ≫
      (shiftFunctorAdd' C (d : ℤ) 0 (d : ℤ) (add_zero _)).inv.app (Q.obj E) =
      eqToHom (rfl : Q.obj ((up d).obj E) = _) ≫ (raiseIso t d E).hom
    rw [shiftFunctorAdd'_add_zero_inv_app, ← (shiftFunctorZero C ℤ).inv.naturality_assoc]
    simp
  | succ n ih =>
    simp only [raiseIso, up, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    have ht := t.hom.naturality (eqToHom (up_add d n E))
    change Q.map (F.map (eqToHom (up_add d n E))) ≫ (t.app ((up (d + n)).obj E)).hom =
      (t.app ((up n).obj ((up d).obj E))).hom ≫
        (Q.map (eqToHom (up_add d n E)))⟦(1 : ℤ)⟧' at ht
    simp only [eqToHom_map] at ht
    have ht' : eqToHom (congrArg Q.obj (up_add d (n + 1) E)) ≫
        (t.app ((up (d + n)).obj E)).hom =
        (t.app ((up n).obj ((up d).obj E))).hom ≫
          (Q.map (eqToHom (up_add d n E)))⟦(1 : ℤ)⟧' := by
      simpa only [eqToHom_map] using ht
    erw [reassoc_of% ht']
    have hn := (shiftFunctorAdd' C (n : ℤ) 1 (↑(n + 1)) (by omega)).inv.naturality
      (raiseIso t d E).hom
    simp only [Functor.comp_map] at hn
    erw [← reassoc_of% hn]
    erw [← shiftFunctorAdd'_assoc_inv_app (d : ℤ) (n : ℤ) 1 (↑(d + n)) (↑(n + 1))
      (↑(d + (n + 1))) (by omega) (by omega) (by omega)]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp only [Category.assoc]
    erw [ih, Functor.map_comp]
    simp only [eqToHom_map, Category.assoc]
    rfl

private def positiveComparison [HasShift C ℤ]
    (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ)) (n : ℕ) (E : A) :
    Q.obj (convenientShift (n : ℤ) E) ≅ (Q.obj E)⟦(n : ℤ)⟧ :=
  eqToIso (congrArg Q.obj (up_positive n E).symm) ≪≫ raiseIso t n E

private def negativeComparison [HasShift C ℤ]
    (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ)) (n : ℕ) (E : A) :
    Q.obj (convenientShift (-(n : ℤ)) E) ≅ (Q.obj E)⟦-(n : ℤ)⟧ :=
  (shiftFunctor C (n : ℤ)).preimageIso
    ((raiseIso t n (convenientShift (-(n : ℤ)) E)).symm ≪≫
      eqToIso (congrArg Q.obj (up_negative n E)) ≪≫
      (shiftFunctorCompIsoId C (-(n : ℤ)) (n : ℤ) (by omega)).symm.app (Q.obj E))

private def coherentModel (S : ShiftModel.{0})
    (t : letI := S.shift
      F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ)) : ShiftModel.{0} := by
  letI := S.shift
  refine { S with comparison := ?_ }
  intro q E
  cases q with
  | ofNat n => exact positiveComparison t n E
  | negSucc n => exact negativeComparison t (n + 1) E

private theorem up_target (d n p : ℕ) (h : d + n = p) (E : A) :
    (up n).obj (convenientShift (d : ℤ) E) = convenientShift (p : ℤ) E := by
  subst p
  exact (congrArg (up n).obj (up_positive d E).symm).trans
    ((up_add d n E).trans (up_positive (d + n) E))

private theorem raiseIso_target [HasShift C ℤ]
    (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ)) (d n p : ℕ) (hp : d + n = p) (E : A) :
    (raiseIso t n (convenientShift (d : ℤ) E)).hom ≫
      (positiveComparison t d E).hom⟦(n : ℤ)⟧' ≫
      (shiftFunctorAdd' C (d : ℤ) (n : ℤ) (p : ℤ) (by omega)).inv.app (Q.obj E) ≫
      (positiveComparison t p E).inv = eqToHom (congrArg Q.obj (up_target d n p hp E)) := by
  subst p
  let f : convenientShift (d : ℤ) E ⟶ (up d).obj E := eqToHom (up_positive d E).symm
  have hn := raiseIso_natural t n f
  have hc := raiseIso_comp t d n E
  dsimp only [f] at hn
  simp only [positiveComparison, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
    Functor.map_comp, Category.assoc, eqToHom_map] at *
  erw [← reassoc_of% hn, reassoc_of% hc]
  simp [eqToHom_trans]

private theorem negativeComparison_cancel [HasShift C ℤ]
    (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ)) (n : ℕ) (E : A) :
    (shiftFunctorCompIsoId C (-(n : ℤ)) (n : ℤ) (by omega)).inv.app (Q.obj E) ≫
      (negativeComparison t n E).inv⟦(n : ℤ)⟧' =
    eqToHom (congrArg Q.obj (up_negative n E).symm) ≫
      (raiseIso t n (convenientShift (-(n : ℤ)) E)).hom := by
  simp [negativeComparison, Functor.preimageIso, Category.assoc]

private theorem comparison_cancel (S : ShiftModel.{0})
    (t : letI := S.shift
      F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ)) (n : ℕ) (E : A) :
    letI := S.shift
    (shiftFunctorCompIsoId C (-(n : ℤ)) (n : ℤ) (by omega)).inv.app (Q.obj E) ≫
      ((coherentModel S t).comparison (-(n : ℤ)) E).inv⟦(n : ℤ)⟧' =
    eqToHom (congrArg Q.obj (up_negative n E).symm) ≫
      (raiseIso t n (convenientShift (-(n : ℤ)) E)).hom := by
  letI := S.shift
  cases n with
  | zero =>
    change (shiftFunctorCompIsoId C (0 : ℤ) 0 (by omega)).inv.app (Q.obj E) ≫
      (positiveComparison t 0 E).inv⟦(0 : ℤ)⟧' = _
    simp [positiveComparison, raiseIso, shiftFunctorCompIsoId_zero_zero_inv_app]
    rfl
  | succ n =>
    exact negativeComparison_cancel t (n + 1) E

private def transfer (S : ShiftModel.{0}) {B Y H : A} (n : ℕ) (q k : ℤ)
    (hk : q + (n : ℤ) = k) (ha : B = convenientShift (-(n : ℤ)) Y)
    (a : representedCohomology B H q) :
    representedCohomology Y H k :=
  letI := S.shift
  (shiftFunctorCompIsoId C (-(n : ℤ)) (n : ℤ) (by omega)).inv.app (Q.obj Y) ≫
    ((S.comparison (-(n : ℤ)) Y).inv ≫ eqToHom (congrArg Q.obj ha.symm) ≫ a ≫
      (S.comparison q H).hom)⟦(n : ℤ)⟧' ≫
    (shiftFunctorAdd' C q (n : ℤ) k hk).inv.app (Q.obj H) ≫ (S.comparison k H).inv

private theorem transfer_nonnegative (S : ShiftModel.{0})
    (t : letI := S.shift
      F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    {B Y H : A} (n d p : ℕ) (hp : d + n = p)
    (ha : B = convenientShift (-(n : ℤ)) Y)
    (a : representedCohomology B H d) :
    letI := S.shift
    transfer (coherentModel S t) n d p (by omega) ha a =
      eqToHom (congrArg Q.obj
        ((congrArg (up n).obj ha).trans (up_negative n Y)).symm) ≫
      raised t n a ≫ eqToHom (congrArg Q.obj (up_target d n p hp H)) := by
  letI := S.shift
  subst B
  simp only [transfer, eqToHom_refl, Category.id_comp, Category.assoc, Functor.map_comp]
  rw [reassoc_of% (comparison_cancel S t n Y)]
  have hh := raiseIso_target t d n p hp H
  have hh' := congrArg (fun x => (raiseIso t n (convenientShift (d : ℤ) H)).inv ≫ x) hh
  simp only [Iso.inv_hom_id_assoc] at hh'
  have hd : (coherentModel S t).comparison (d : ℤ) H = positiveComparison t d H := rfl
  have hp' : (coherentModel S t).comparison (p : ℤ) H = positiveComparison t p H := rfl
  rw [hd, hp', hh']
  simp only [raised, Category.assoc]

private theorem transfer_cast (S : ShiftModel.{0}) {B Y H : A} (n : ℕ) (q k l : ℤ)
    (hk : q + (n : ℤ) = k) (hkl : k = l)
    (ha : B = convenientShift (-(n : ℤ)) Y)
    (a : representedCohomology B H q) :
    cast (congrArg (representedCohomology Y H) hkl) (transfer S n q k hk ha a) =
      transfer S n q l (hk.trans hkl) ha a := by
  cases hkl
  rfl

/-- Shift both sides of a map out of a free stage by the index of the stage. -/
private def compareStage
    (E : ConvenientSpectrum.{0}) (D : EM.Specs.Family.{0}) (S : EM.Specs.ShiftModel.{0})
    (c : EM.Specs.Comparison D) (X : ℕ → BasedCW.{0})
    (hx : ∀ n, (X n).toBasedSpace = MO.Specs.thomStage n)
    (ha : ∀ n, approximation E n =
      convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum (X n)))
    (n : ℕ) (q : ℤ) : Cohomology (approximation E n) (EM.Specs.spectrum D) q ≃
      stageCohomology n q := by
  let := S.shift
  let L := stableLocalization
  let Y := convenientSuspensionSpectrum (X n)
  let H₂ := EM.Specs.spectrum D
  let J := shiftFunctor (stableCategory.{0}) (n : ℤ)
  let aIso := eqToIso (congrArg L.obj (ha n)) ≪≫ S.comparison (-(n : ℤ)) Y
  let XIso : L.obj Y ≅ J.obj ((shiftFunctor (stableCategory.{0}) (-(n : ℤ))).obj (L.obj Y)) :=
    ((shiftFunctorZero' (stableCategory.{0}) (-(n : ℤ) + (n : ℤ)) (by omega)).symm ≪≫
      shiftFunctorAdd (stableCategory.{0}) (-(n : ℤ)) (n : ℤ)).app (L.obj Y)
  let HIso : J.obj ((shiftFunctor (stableCategory.{0}) q).obj (L.obj H₂)) ≅
      (shiftFunctor (stableCategory.{0}) ((n : ℤ) + q)).obj (L.obj H₂) :=
    (shiftFunctorAdd' (stableCategory.{0}) q (n : ℤ) ((n : ℤ) + q) (by omega)).symm.app (L.obj H₂)
  exact (Iso.homCongr aIso (S.comparison q H₂)).trans
    ((Functor.FullyFaithful.ofFullyFaithful J).homEquiv.trans
      ((Iso.homCongr XIso.symm HIso).trans
        ((EM.Specs.shiftedClassEquiv S D Y ((n : ℤ) + q)).symm.trans
          ((c (X n) ((n : ℤ) + q)).trans
            (Equiv.cast (congrArg (fun T : BasedSpace.{0} =>
              ↥(reducedHC F₂ T.space ((n : ℤ) + q))) (hx n)))))))

private theorem cast_reduced_add {X Y : BasedSpace.{0}} (h : X = Y) (q : ℤ)
    (a b : reducedHC F₂ X.space q) :
    cast (congrArg (fun Z : BasedSpace.{0} => ↥(reducedHC F₂ Z.space q)) h) (a + b) =
      cast (congrArg (fun Z : BasedSpace.{0} => ↥(reducedHC F₂ Z.space q)) h) a +
        cast (congrArg (fun Z : BasedSpace.{0} => ↥(reducedHC F₂ Z.space q)) h) b := by
  subst Y
  rfl

private theorem shiftedClass_symm_add [P : Preadditive (stableCategory.{0})]
    (S : EM.Specs.ShiftModel.{0}) (D : EM.Specs.Family.{0}) (Y : ConvenientSpectrum.{0})
    (q : ℤ) (f g : EM.Specs.ShiftedClass S D Y q) :
    letI : AddCommGroup (representedCohomology Y (EM.Specs.spectrum D) q) :=
      P.homGroup (stableLocalization.obj Y) (stableLocalization.obj (convenientShift q (EM.Specs.spectrum D)))
    (EM.Specs.shiftedClassEquiv S D Y q).symm (f + g) =
      (EM.Specs.shiftedClassEquiv S D Y q).symm f + (EM.Specs.shiftedClassEquiv S D Y q).symm g := by
  exact Preadditive.add_comp _ _ _ f g _


open CategoryTheory.Limits in
private theorem compareStage_add
    [P : Preadditive (stableCategory.{0})] [HasBinaryProducts (stableCategory.{0})]
    (E : ConvenientSpectrum.{0}) (D : EM.Specs.Family.{0}) (S : EM.Specs.ShiftModel.{0})
    (c : EM.Specs.Comparison D) (hc : EM.Specs.IsAdditiveComparison D c)
    (X : ℕ → BasedCW.{0}) (hx : ∀ n, (X n).toBasedSpace = MO.Specs.thomStage n)
    (ha : ∀ n, approximation E n =
      convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum (X n)))
    (n : ℕ) (q : ℤ) (a b : Cohomology (approximation E n) (EM.Specs.spectrum D) q) :
    compareStage E D S c X hx ha n q (a + b) =
      compareStage E D S c X hx ha n q a + compareStage E D S c X hx ha n q b := by
  let := S.shift
  let J := shiftFunctor (stableCategory.{0}) (n : ℤ)
  have : J.Additive := Functor.additive_of_preserves_binary_products _
  simp only [compareStage, Equiv.trans_apply, Iso.homCongr_apply, Functor.FullyFaithful.homEquiv_apply,
    Preadditive.comp_add, Preadditive.add_comp, Functor.map_add, shiftedClass_symm_add,
    Equiv.cast_apply]
  erw [hc P (X n), cast_reduced_add]
  exact hx n


set_option backward.isDefEq.respectTransparency false in
private theorem compareStage_normalized
    (E : ConvenientSpectrum.{0}) (D : EM.Specs.Family.{0}) (S : EM.Specs.ShiftModel.{0})
    (c : EM.Specs.Comparison D) (X : ℕ → BasedCW.{0})
    (hx : ∀ n, (X n).toBasedSpace = MO.Specs.thomStage n)
    (ha : ∀ n, approximation E n =
      convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum (X n))) :
    IsStageComparison E D S c (compareStage E D S c X hx ha) := by
  let := S.shift
  refine ⟨X, hx, ha, ?_⟩
  intro n q a
  simp only [compareStage, Equiv.trans_apply, Iso.homCongr, Equiv.coe_fn_mk,
    Functor.FullyFaithful.homEquiv, Iso.trans_inv, Iso.symm_inv, Iso.app,
    NatTrans.comp_app, eqToIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Equiv.cast_apply]
  with_unfolding_all rfl

private def aligned [HasShift C ℤ] (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    {E H : A} (X : BasedCW.{0}) (n d : ℕ) (hx : X.toBasedSpace = E.obj.stage n)
    (a : Cohomology (approximation E n) H d) :
    representedCohomology (convenientSuspensionSpectrum X) H (↑(d + n) : ℤ) :=
  eqToHom (congrArg Q.obj (up_approximation hx).symm) ≫ raised t n a ≫
    eqToHom (congrArg Q.obj (up_target d n (d + n) rfl H))

private def suspendedClass [HasShift C ℤ] (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    {X Y : BasedCW.{0}} (hy : Y.toBasedSpace = suspension X.toBasedSpace)
    (H : A) (p : ℕ) (a : representedCohomology (convenientSuspensionSpectrum X) H p) :
    representedCohomology (convenientSuspensionSpectrum Y) H (↑(p + 1) : ℤ) :=
  eqToHom (congrArg Q.obj (source_eq hy)) ≫ shiftOne t a ≫
    eqToHom (congrArg Q.obj (target_eq H p))

private theorem aligned_transition [HasShift C ℤ]
    (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ)) {E H : A} (n d : ℕ)
    (X Y Z : BasedCW.{0}) (hx : X.toBasedSpace = E.obj.stage n)
    (hy : Y.toBasedSpace = suspension X.toBasedSpace) (hz : Z.toBasedSpace = E.obj.stage (n + 1))
    (f : BasedMap Y.toBasedSpace Z.toBasedSpace) (hf : HEq (E.obj.structureMap n) f)
    (h : ∀ n, convenientStableEquivalence (tailInclusion E n))
    (a : Cohomology (approximation E (n + 1)) H d) :
    suspendedClass t hy H (d + n) (aligned t X n d hx (step E n h ≫ a)) =
      Q.map (suspensionSpectrumMap f) ≫ aligned t Z (n + 1) d hz a := by
  let hy' := hy.trans (congrArg suspension hx)
  let e : (up (n + 1)).obj (tailApproximation E n) = convenientSuspensionSpectrum Y := up_tail hy'
  let a₀ : Cohomology (approximation E n) H d := step E n h ≫ a
  have ht : Q.map (tailInclusion E n) ≫ a₀ = Q.map (tailTransition E n) ≫ a := by
    letI : IsIso (Q.map (tailInclusion E n)) := convenientStableEquivalence.Q_inverts _ (h n)
    change Q.map (tailInclusion E n) ≫
      (inv (Q.map (tailInclusion E n)) ≫ Q.map (tailTransition E n)) ≫ a = _
    simp [Category.assoc]
  have hh := congrArg (fun g => eqToHom (congrArg Q.obj e.symm) ≫
    raised t (n + 1) g ≫ eqToHom (congrArg Q.obj (up_target d (n + 1) (d + n + 1) rfl H))) ht
  simp only [raised_comp, raised_map, Category.assoc] at hh
  have i := congrArg Q.map (up_tailInclusion hx hy)
  have j := congrArg Q.map (up_tailTransition hy' hz f hf)
  simp only [Functor.map_comp, eqToHom_map] at i j
  unfold suspendedClass aligned
  rw [shiftOne_transport t (up_approximation hx).symm (up_target d n (d + n) rfl H)
    (raised t n a₀)]
  simp only [Category.assoc]
  rw [eqToHom_trans, shiftOne_raised]
  change eqToHom (congrArg Q.obj (source_eq hy)) ≫
      eqToHom (congrArg Q.obj (congrArg F.obj (up_approximation hx).symm)) ≫
      raised t (n + 1) a₀ ≫
      eqToHom (congrArg Q.obj (up_target d (n + 1) (d + n + 1) rfl H)) = _
  have hi := congrArg (fun g => g ≫
    eqToHom (congrArg Q.obj (congrArg F.obj (up_approximation hx).symm))) i
  have hj := congrArg (fun g => g ≫ eqToHom (congrArg Q.obj (up_approximation hz).symm)) j
  simp [Category.assoc] at hi hj
  simp only [eqToHom_trans_assoc]
  erw [← reassoc_of% hi, ← reassoc_of% hj]
  exact hh

open private comparisonNat from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM

private theorem cohomology_cast {U V : BasedSpace.{0}} (h : U = V) (k : ℤ)
    (x : reducedHC F₂ U.space k) :
    (show reducedHC F₂ V.space k from
      congrArg (fun T : BasedSpace.{0} => reducedHC F₂ T.space k) h ▸ x) =
      cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space k)) h) x := by
  cases h
  rfl

private theorem suspendedClass_on_ordinary [HasShift C ℤ]
    (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ)) (D : Family.{0}) (c : Comparison D)
    (hc : IsOrdinaryComparison D c) {X Y : BasedCW.{0}}
    (hy : Y.toBasedSpace = suspension X.toBasedSpace) (p : ℕ)
    (a : representedCohomology (convenientSuspensionSpectrum X) (spectrum D) p) :
    c Y ((p : ℤ) + 1) (suspendedClass t hy (spectrum D) p a) =
      cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space ((p : ℤ) + 1))) hy.symm)
        ((D.suspensionIso X p).hom (c X p a)) := by
  obtain ⟨g, rfl⟩ := (comparisonNat JointGeometry.StableModels.suspensionSpectrumAdjunctionOmega
    D X p).choose_spec.2 a
  have hrep : suspendedClass t hy (spectrum D) p (classOfMap D X p g) =
      classOfMap D Y (p + 1) ((D.sigma p).comp (hy ▸ suspMap g)) := by
    change suspendedClass t hy (spectrum D) p (Q.map (strictRepresentative D X p g)) = _
    unfold suspendedClass
    rw [shiftOne_map]
    have hs := congrArg Q.map (shift_strictRepresentative D hy p g)
    simp only [Functor.map_comp, eqToHom_map] at hs
    exact hs
  obtain ⟨s, hs, hsc, _⟩ := hc.2.2
  have hh := hs X Y hy p p rfl g
  change s X Y hy p (classOfMap D X p g) =
    classOfMap D Y (p + 1) ((D.sigma p).comp (hy ▸ suspMap g)) at hh
  rw [hrep, ← hh]
  exact (hsc X Y hy p (classOfMap D X p g)).trans (cohomology_cast hy.symm _ _)

private theorem compareStage_at_nat (S : ShiftModel.{0})
    (t : letI := S.shift
      F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    (maps : StructureMaps) (hc : convenientStages (thomSpectrum maps))
    (D : Family.{0}) (c : Comparison D) (X : ℕ → BasedCW.{0})
    (hx : ∀ n, (X n).toBasedSpace = thomStage n)
    (ha : ∀ n, approximation (stableThomSpectrum maps hc) n =
      convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum (X n)))
    (n d : ℕ) (a : Cohomology (approximation (stableThomSpectrum maps hc) n) (spectrum D) d) :
    letI := S.shift
    cast (congrArg (fun k : ℤ => ↥(reducedHC F₂ (thomStage n).space k))
      (show (n : ℤ) + (d : ℤ) = (↑(d + n) : ℤ) by omega))
      (compareStage (stableThomSpectrum maps hc) D (coherentModel S t) c X hx ha n d a) =
      cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space (↑(d + n) : ℤ))) (hx n))
        (c (X n) (↑(d + n) : ℤ) (aligned t (X n) n d (hx n) a)) := by
  letI := S.shift
  have h₁ (k l : ℤ) (hkl : k = l) (x : representedCohomology
      (convenientSuspensionSpectrum (X n)) (spectrum D) k) :
      cast (congrArg (fun j : ℤ => ↥(reducedHC F₂ (thomStage n).space j)) hkl)
        (cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space k)) (hx n))
          (c (X n) k x)) =
      cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space l)) (hx n))
        (c (X n) l (cast (congrArg (representedCohomology
          (convenientSuspensionSpectrum (X n)) (spectrum D)) hkl) x)) := by
    cases hkl
    rfl
  have he : compareStage (stableThomSpectrum maps hc) D (coherentModel S t) c X hx ha n d a =
      cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space ((n : ℤ) + (d : ℤ)))) (hx n))
        (c (X n) ((n : ℤ) + (d : ℤ))
          (transfer (coherentModel S t) n d _ (by omega) (ha n) a)) := by
    simp only [compareStage, transfer, Equiv.trans_apply, Iso.homCongr, Equiv.coe_fn_mk,
      Functor.FullyFaithful.homEquiv, Iso.trans_inv, Iso.symm_inv, Iso.app,
      NatTrans.comp_app, eqToIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Equiv.cast_apply, shiftFunctorCompIsoId, shiftedClassEquiv, shiftFunctorAdd',
      shiftFunctorZero', Iso.homToEquiv, Iso.homCongr, Equiv.coe_fn_symm_mk]
  let hdeg : (n : ℤ) + d = (↑(d + n) : ℤ) := by omega
  rw [he, h₁ _ _ hdeg, transfer_cast _ _ _ _ _ _ hdeg,
    transfer_nonnegative S t n d (d + n) rfl]
  rfl

private theorem pullback_cast {Y Z Y' Z' : BasedSpace.{0}}
    (hy : Y = Y') (hz : Z = Z') (f : BasedMap Y' Z') (k : ℤ) (x : reducedHC F₂ Z.space k) :
    pullback F₂ k (cast (congrArg₂ BasedMap hy.symm hz.symm) f) x =
      cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space k)) hy.symm)
        (pullback F₂ k f
          (cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space k)) hz) x)) := by
  cases hy
  cases hz
  rfl

private theorem desuspension_degree (D : Family.{0}) (X : BasedCW.{0})
    {U V : BasedSpace.{0}} (hx : X.toBasedSpace = U)
    (g : BasedMap (suspension X.toBasedSpace) V)
    {j k l : ℤ} (v : reducedHC F₂ V.space j) (h : k = l)
    (hk : j = k + 1) (hl : j = l + 1) :
    cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space l)) hx)
      ((D.suspensionIso X l).inv (pullback F₂ (l + 1) g
        (cast (congrArg (fun m : ℤ => ↥(reducedHC F₂ V.space m)) hl) v))) =
    cast (congrArg (fun m : ℤ => ↥(reducedHC F₂ U.space m)) h)
      (cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space k)) hx)
        ((D.suspensionIso X k).inv (pullback F₂ (k + 1) g
          (cast (congrArg (fun m : ℤ => ↥(reducedHC F₂ V.space m)) hk) v)))) := by
  cases h
  rfl

private def chosenBaseModel : ShiftModel.{0} := by
  let e := JointGeometry.StableModels.stableShiftEquivalence.{0}
  letI := transportedShift e
  let t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ) :=
    Classical.choice JointGeometry.StableModels.stableShiftEquivalence_forward.{0} ≪≫
      Functor.isoWhiskerLeft Q (transportedStepIso e 1 _ (evaluationPositive e)).symm
  let b : JointGeometry.StableModels.backwardShiftFunctor.{0} ⋙ Q ≅ Q ⋙ shiftFunctor C (-1 : ℤ) :=
    Classical.choice JointGeometry.StableModels.stableShiftEquivalence_backward.{0} ≪≫
      Functor.isoWhiskerLeft Q (transportedStepIso e (-1) _ (evaluationNegative e)).symm
  refine ⟨inferInstance, F, JointGeometry.StableModels.backwardShiftFunctor, fun _ => rfl,
    fun _ => rfl, fun _ _ => HEq.rfl, fun _ _ => HEq.rfl, t, b, ?_⟩
  intro q E
  cases q with
  | ofNat n => exact positiveComparison t n E
  | negSucc n => exact negativeComparison t (n + 1) E

set_option maxHeartbeats 2400000 in
private theorem transition_formula [HasShift C ℤ]
    (t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ))
    (maps : StructureMaps) (hcg : convenientStages (thomSpectrum maps))
    (D : Family.{0}) (c : Comparison D) (hOrd : IsOrdinaryComparison D c)
    (X : ℕ → BasedCW.{0}) (hx : ∀ n, (X n).toBasedSpace = thomStage n)
    (b : ∀ n q, Cohomology (approximation (stableThomSpectrum maps hcg) n) (spectrum D) q ≃
      stageCohomology n q)
    (hcoords : ∀ (n d : ℕ) (a : Cohomology
      (approximation (stableThomSpectrum maps hcg) n) (spectrum D) d),
      cast (congrArg (fun k : ℤ => ↥(reducedHC F₂ (thomStage n).space k))
        (show (n : ℤ) + (d : ℤ) = (↑(d + n) : ℤ) by omega)) (b n d a) =
        cast (congrArg (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space (↑(d + n) : ℤ))) (hx n))
          (c (X n) (↑(d + n) : ℤ) (aligned t (X n) n d (hx n) a))) :
    ∀ (h : ∀ n, convenientStableEquivalence (tailInclusion (stableThomSpectrum maps hcg) n))
      n (d : ℕ) (v : stageCohomology (n + 1) d),
      b n d (step (stableThomSpectrum maps hcg) n h ≫ (b (n + 1) d).symm v) =
        Specs.ordinaryTransition maps D X hx n d v := by
  let E := stableThomSpectrum maps hcg
  intro h n d v
  let a := (b (n + 1) d).symm v
  have hv : b (n + 1) d a = v := (b (n + 1) d).apply_symm_apply v
  let Y := suspensionBasedCW (X n)
  have hy : Y.toBasedSpace = suspension (X n).toBasedSpace := rfl
  let hy' := hy.trans (congrArg suspension (hx n))
  let f := cast (congrArg₂ BasedMap hy'.symm (hx (n + 1)).symm) (maps n)
  have htrans := aligned_transition t n d (X n) Y (X (n + 1)) (hx n) hy (hx (n + 1))
    f (cast_heq _ _).symm h a
  have hc₁ := suspendedClass_on_ordinary t D c hOrd hy (d + n)
    (aligned t (X n) n d (hx n) (step E n h ≫ a))
  rw [htrans, hOrd.2.1 f] at hc₁
  have hn := hcoords n d (step E n h ≫ a)
  have hns := hcoords (n + 1) d a
  change _ = _ at hn hns
  rw [hv] at hns
  let k : ℤ := ↑(d + n)
  let g : BasedMap (suspension (X n).toBasedSpace) (thomStage (n + 1)) := hx n ▸ maps n
  have hfg : f = cast (congrArg₂ BasedMap hy.symm (hx (n + 1)).symm) g := by
    apply eq_of_heq
    have hg : HEq g (maps n) := eqRec_heq (φ := fun U =>
      BasedMap (suspension U) (thomStage (n + 1))) (hx n).symm (maps n)
    exact (cast_heq _ _).trans (hg.symm.trans (cast_heq _ _).symm)
  rw [hfg, pullback_cast hy (hx (n + 1))] at hc₁
  have hns' : cast (congrArg (fun j : ℤ => ↥(reducedHC F₂ (thomStage (n + 1)).space j))
      (show (((n + 1 : ℕ) : ℤ) + d) = k + 1 by dsimp [k]; omega)) v =
      cast (congrArg (fun U : BasedSpace.{0} => ↥(reducedHC F₂ U.space (k + 1))) (hx (n + 1)))
        (c (X (n + 1)) (k + 1) (aligned t (X (n + 1)) (n + 1) d (hx (n + 1)) a)) := hns
  rw [← hns'] at hc₁
  have heq := (Equiv.cast (congrArg
    (fun T : BasedSpace.{0} => ↥(reducedHC F₂ T.space (k + 1))) hy.symm)).injective hc₁
  have hu := congrArg (fun z : reducedHC F₂ (suspension (X n).toBasedSpace).space (k + 1) =>
    (D.suspensionIso (X n) k).inv z) heq
  have hir (x : reducedHC F₂ (X n).space k) :
      (D.suspensionIso (X n) k).inv ((D.suspensionIso (X n) k).hom x) = x := by
    exact congrArg (fun f : reducedHC F₂ (X n).space k ⟶ _ => f x)
      (D.suspensionIso (X n) k).hom_inv_id
  have hu' := hu.trans (hir (c (X n) k (aligned t (X n) n d (hx n) (step E n h ≫ a))))
  rw [← hu'] at hn
  apply (Equiv.cast (congrArg (fun j : ℤ => ↥(reducedHC F₂ (thomStage n).space j))
    (show (n : ℤ) + d = k by dsimp [k]; omega))).injective
  refine hn.trans ?_
  unfold Specs.ordinaryTransition
  exact desuspension_degree D (X n) (hx n) g (k := (n : ℤ) + d) (l := k) v
    (by dsimp [k]; omega) (by omega) (by dsimp [k]; omega)

theorem transitionComparison : Specs.Expected.transitionComparison := by
  intro maps hcg X hx
  let E := stableThomSpectrum maps hcg
  let S₀ := chosenBaseModel
  letI := S₀.shift
  let t : F ⋙ Q ≅ Q ⋙ shiftFunctor C (1 : ℤ) :=
    S₀.positiveIso
  let S := coherentModel S₀ t
  obtain ⟨D⟩ := JointGeometry.EM.existsFamily.{0}
  obtain ⟨c, hOrd, hAdd⟩ := JointGeometry.EM.ordinaryComparisonAdditive.{0} D
  obtain ⟨P, _⟩ := JointGeometry.StableExact.Additivity.stablePreadditive.{0}
  let : Preadditive C := P
  let : HasBinaryProducts C := JointGeometry.EM.SpectrumProducts.stableHasBinaryProducts.{0}
  let ha (n : ℕ) := approximation_eq_shiftedSuspension E (X n) n (hx n)
  let b := compareStage E D S c X hx ha
  refine ⟨D, S, c, P, b, hOrd, hAdd, compareStage_normalized E D S c X hx ha,
    compareStage_add E D S c hAdd X hx ha, ?_⟩
  exact transition_formula t maps hcg D c hOrd X hx b
    (compareStage_at_nat S₀ t maps hcg D c X hx ha)

end JointGeometry.MOClasses.SpectrumTransition
