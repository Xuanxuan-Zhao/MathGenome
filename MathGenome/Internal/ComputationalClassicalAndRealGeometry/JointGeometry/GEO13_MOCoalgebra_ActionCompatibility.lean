import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FieldProducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.EulerPoincare
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.CohomologyCrossProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_FiniteComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_ActionCompatibility
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_CharacteristicTwo
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_FiniteComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_OperationCoproduct
noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace JointGeometry.MOCoalgebra

open JointGeometry.MOCoalgebra.Specs Spectra.Specs EM.Specs
open EMSpaces.Specs (F₂)
open StableBasis.Specs (ShiftedComparison Normalized)
open SpaceCofibers.Specs (pullback)

open private evaluateOne evaluateOne_injective coefficient_eq_zero_or_one isOmega
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_CharacteristicTwo

/-- The representing mod-two spectrum has only the identity automorphism.
This removes dependence on the isomorphism used to identify a shifted target. -/
private theorem em_automorphism_eq_id [Preadditive stableCategory.{0}] (D : Family.{0})
    (f : stableLocalization.obj (spectrum D) ≅ stableLocalization.obj (spectrum D)) :
    f.hom = 𝟙 _ := by
  let X := JointGeometry.EMSpaces.zeroModel.{0}
  obtain ⟨a, ha⟩ := EM.CharacteristicTwo.sphere_detects_endomorphisms D
  obtain ⟨b, _⟩ := D.represents 0 X
  obtain ⟨e, _⟩ := JointGeometry.EMSpaces.zeroModel_represents.{0} X
  let χ := evaluateOne ∘ e.symm ∘ b
  obtain ⟨h, _⟩ := JointGeometry.StableModels.suspensionSpectrumAdjunctionOmega
    X (spectrum D) (isOmega D)
  let ev (g : stableLocalization.obj (spectrum D) ⟶ stableLocalization.obj (spectrum D)) :=
    χ ((h.symm) (a ≫ g))
  have hev : Function.Injective ev :=
    evaluateOne_injective.comp (e.symm.injective.comp (b.injective.comp (h.symm.injective.comp ha)))
  have options (g : stableLocalization.obj (spectrum D) ⟶ stableLocalization.obj (spectrum D)) :
      g = 0 ∨ g = 𝟙 _ := by
    by_cases h0 : g = 0
    · exact Or.inl h0
    by_cases h1 : g = 𝟙 _
    · exact Or.inr h1
    by_cases hid : (0 : stableLocalization.obj (spectrum D) ⟶ _) = 𝟙 _
    · exact Or.inl (calc g = g ≫ 𝟙 _ := (Category.comp_id g).symm
                        _ = 0 := by rw [← hid, Limits.comp_zero])
    exfalso
    rcases coefficient_eq_zero_or_one (ev g) with hgz | hgo <;>
      rcases coefficient_eq_zero_or_one (ev 0) with h0z | h0o <;>
      rcases coefficient_eq_zero_or_one (ev (𝟙 _)) with h1z | h1o
    all_goals first
      | exact h0 (hev (hgz.trans h0z.symm))
      | exact h0 (hev (hgo.trans h0o.symm))
      | exact h1 (hev (hgz.trans h1z.symm))
      | exact h1 (hev (hgo.trans h1o.symm))
      | exact hid (hev (h0z.trans h1z.symm))
      | exact hid (hev (h0o.trans h1o.symm))
  rcases options f.hom with hz | hu
  · have hi : (𝟙 (stableLocalization.obj (spectrum D))) = 0 := by
      rw [← f.hom_inv_id, hz, Limits.zero_comp]
    exact hz.trans hi.symm
  · exact hu

private theorem spectrumMap_eqToHom_natural {E F E' F' : Spectrum.{0}}
    (f : E ⟶ F) (g : E' ⟶ F') (hE : E = E') (hF : F = F')
    (h : ∀ n, HEq (f.level n) (g.level n)) :
    f ≫ eqToHom hF = eqToHom hE ≫ g := by
  cases hE
  cases hF
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact SpectrumMap.ext (fun n x => congrArg (fun (v : BasedMap _ _) => v x) (eq_of_heq (h n)))

private def positiveModelIso (S T : ShiftModel.{0}) : S.positive ≅ T.positive := by
  let h (E : ConvenientSpectrum.{0}) : (S.positive.obj E).obj = (T.positive.obj E).obj :=
    (S.positiveObj E).trans (T.positiveObj E).symm
  refine NatIso.ofComponents (fun E => eqToIso (ObjectProperty.FullSubcategory.ext (h E))) ?_
  intro E F f
  apply ObjectProperty.hom_ext convenientStages
  let U := convenientStages.ι
  change U.map ((S.positive.map f) ≫ eqToHom (ObjectProperty.FullSubcategory.ext (h F))) =
    U.map (eqToHom (ObjectProperty.FullSubcategory.ext (h E)) ≫ (T.positive.map f))
  let hE : S.positive.obj E = T.positive.obj E := ObjectProperty.FullSubcategory.ext (h E)
  let hF : S.positive.obj F = T.positive.obj F := ObjectProperty.FullSubcategory.ext (h F)
  have hmE : U.map (eqToHom hE) = eqToHom (h E) := eqToHom_map U hE
  have hmF : U.map (eqToHom hF) = eqToHom (h F) := eqToHom_map U hF
  have hnat := spectrumMap_eqToHom_natural (S.positive.map f).hom (T.positive.map f).hom
    (h E) (h F) (fun n => (S.positiveMap f n).trans (T.positiveMap f n).symm)
  exact (U.map_comp (S.positive.map f) (eqToHom hF)).trans
    ((congrArg (U.map (S.positive.map f) ≫ ·) hmF).trans (hnat.trans
      ((congrArg (· ≫ U.map (T.positive.map f)) hmE.symm).trans
        (U.map_comp (eqToHom hE) (T.positive.map f)).symm)))

private def positiveShiftFunctor (S : ShiftModel.{0}) : stableCategory.{0} ⥤ stableCategory.{0} :=
  letI := S.shift
  shiftFunctor stableCategory (1 : ℤ)

/-- The shift generators of any two models descend from the same forward
shift on strict spectra. -/
private def positiveShiftIso (S T : ShiftModel.{0}) :
    positiveShiftFunctor S ≅ positiveShiftFunctor T := by
  let L := stableLocalization.{0}
  let V := convenientStableEquivalence.{0}
  letI : L.IsLocalization V := inferInstanceAs (convenientStableEquivalence.Q.IsLocalization
    convenientStableEquivalence)
  letI : Localization.Lifting L V (S.positive ⋙ L) (positiveShiftFunctor S) :=
    ⟨S.positiveIso.symm⟩
  letI : Localization.Lifting L V (T.positive ⋙ L) (positiveShiftFunctor T) :=
    ⟨T.positiveIso.symm⟩
  exact Localization.liftNatIso L V _ _ _ _ (Functor.isoWhiskerRight (positiveModelIso S T) L)

private def modelShift (S : ShiftModel.{0}) (q : ℤ) : stableCategory.{0} ⥤ stableCategory.{0} :=
  letI := S.shift
  shiftFunctor stableCategory q

private def modelShiftAdd (S : ShiftModel.{0}) (p q : ℤ) :
    modelShift S (p + q) ≅ modelShift S p ⋙ modelShift S q :=
  letI := S.shift
  shiftFunctorAdd stableCategory p q

private def modelShiftZero (S : ShiftModel.{0}) : modelShift S 0 ≅ 𝟭 _ :=
  letI := S.shift
  shiftFunctorZero stableCategory ℤ

private def compareNonnegativeShifts (S T : ShiftModel.{0}) :
    ∀ n : ℕ, modelShift S n ≅ modelShift T n
  | 0 => modelShiftZero S ≪≫ (modelShiftZero T).symm
  | n + 1 =>
    eqToIso (congrArg (modelShift S) (Nat.cast_add n 1)) ≪≫
      modelShiftAdd S n 1 ≪≫
        Functor.isoWhiskerRight (compareNonnegativeShifts S T n) (modelShift S 1) ≪≫
          Functor.isoWhiskerLeft (modelShift T n) (positiveShiftIso S T) ≪≫
            (modelShiftAdd T n 1).symm ≪≫
              eqToIso (congrArg (modelShift T) (Nat.cast_add n 1).symm)

private theorem shifted_em_automorphism_eq_id [Preadditive stableCategory.{0}]
    (D : Family.{0}) (S : ShiftModel.{0}) (q : ℤ)
    (f : (modelShift S q).obj (stableLocalization.obj (spectrum D)) ≅
      (modelShift S q).obj (stableLocalization.obj (spectrum D))) :
    f.hom = 𝟙 _ := by
  let := S.shift
  let F := shiftFunctor stableCategory.{0} q
  change F.obj _ ≅ F.obj _ at f
  change f.hom = 𝟙 (F.obj _)
  let g := Functor.preimageIso F f
  have hg := em_automorphism_eq_id D g
  change F.preimage f.hom = _ at hg
  simpa using congrArg F.map hg

private theorem shifted_em_target_rigid [Preadditive stableCategory.{0}]
    (D : Family.{0}) (T : ShiftModel.{0}) (q : ℤ) {X : stableCategory.{0}}
    (a b : X ≅ (modelShift T q).obj (stableLocalization.obj (spectrum D))) : a = b := by
  have h := shifted_em_automorphism_eq_id D T q (a.symm ≪≫ b)
  apply Iso.ext
  have h' : a.inv ≫ b.hom = 𝟙 _ := h
  have hh := congrArg (fun g => a.hom ≫ g) h'.symm
  exact ((Category.comp_id a.hom).symm.trans hh).trans (a.hom_inv_id_assoc _)

private theorem shifted_target_comparison [Preadditive stableCategory.{0}]
    (D : Family.{0}) (S T : ShiftModel.{0}) (q : ℤ)
    (i : modelShift S q ≅ modelShift T q) :
    S.comparison q (spectrum D) ≪≫ i.app (stableLocalization.obj (spectrum D)) =
      T.comparison q (spectrum D) :=
  shifted_em_target_rigid D T q _ _

private def modelShiftAdd' (S : ShiftModel.{0}) (p q k : ℤ) (h : p + q = k) :
    modelShift S k ≅ modelShift S p ⋙ modelShift S q :=
  letI := S.shift
  shiftFunctorAdd' stableCategory p q k h

/-- The two routes through the shift comparison agree at the representing
target by rigidity of the shifted Eilenberg–Mac Lane spectrum. -/
private theorem shifted_composition_compare [Preadditive stableCategory.{0}]
    (D : Family.{0}) (S T : ShiftModel.{0}) {p q k : ℤ}
    {E F : stableCategory.{0}}
    (x : E ⟶ (modelShift S q).obj F)
    (a : F ⟶ (modelShift S p).obj (stableLocalization.obj (spectrum D)))
    (hq : modelShift S q ≅ modelShift T q) (hp : modelShift S p ≅ modelShift T p)
    (hk : modelShift S k ≅ modelShift T k) (h : p + q = k) :
    let H := stableLocalization.obj (spectrum D)
    (x ≫ (modelShift S q).map a ≫ (modelShiftAdd' S p q k h).inv.app H) ≫ hk.hom.app H =
      (x ≫ hq.hom.app F) ≫
        (modelShift T q).map (a ≫ hp.hom.app H) ≫ (modelShiftAdd' T p q k h).inv.app H := by
  dsimp only
  let H := stableLocalization.obj (spectrum D)
  let i := (modelShiftAdd' S p q k h).app H ≪≫
    hq.app ((modelShift S p).obj H) ≪≫
      (modelShift T q).mapIso (hp.app H) ≪≫ ((modelShiftAdd' T p q k h).app H).symm
  have hi := shifted_em_target_rigid D T k (hk.app H) i
  have hh := congrArg Iso.hom hi
  change hk.hom.app H = i.hom at hh
  rw [hh]
  let jS := (modelShiftAdd' S p q k h).app H
  let jT := (modelShiftAdd' T p q k h).app H
  let v := hp.hom.app H
  let w := hq.hom.app ((modelShift S p).obj H)
  change (x ≫ (modelShift S q).map a ≫ jS.inv) ≫
      (jS.hom ≫ w ≫ (modelShift T q).map v ≫ jT.inv) =
      (x ≫ hq.hom.app F) ≫ (modelShift T q).map (a ≫ v) ≫ jT.inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  exact congrArg (x ≫ ·) (hq.hom.naturality_assoc a ((modelShift T q).map v ≫ jT.inv))

private theorem shiftedClassEquiv_compare [Preadditive stableCategory.{0}]
    (D : Family.{0}) (S T : ShiftModel.{0}) (E : ConvenientSpectrum.{0}) (q : ℤ)
    (i : modelShift S q ≅ modelShift T q) (x : representedCohomology E (spectrum D) q) :
    shiftedClassEquiv S D E q x ≫ i.hom.app (stableLocalization.obj (spectrum D)) =
      shiftedClassEquiv T D E q x := by
  have hi := congrArg Iso.hom (shifted_target_comparison D S T q i)
  change (x ≫ (S.comparison q (spectrum D)).hom) ≫
    i.hom.app (stableLocalization.obj (spectrum D)) = x ≫ (T.comparison q (spectrum D)).hom
  exact (Category.assoc _ _ _).trans (congrArg (x ≫ ·) hi)

private theorem representing_pullback_surjective (D : Family.{0}) (X : BasedCW.{0}) (n : ℕ) :
    Function.Surjective (fun f : BasedMap X.toBasedSpace (D.K n).toBasedSpace =>
      pullback F₂ (n : ℤ) f (D.universal n)) := by
  obtain ⟨e, he⟩ := D.represents n X
  intro z
  obtain ⟨a, rfl⟩ := e.surjective z
  refine Quot.inductionOn a ?_
  intro f
  exact ⟨f, (he f).symm⟩

private theorem normalized_shiftedComparison_eq (W : StableModel) (S : ShiftModel.{0})
    (c : ShiftedComparison S W.D) (hc : Normalized c) (X : BasedCW.{0}) (n : ℕ)
    (a : ShiftedClass S W.D (convenientSuspensionSpectrum X) n) :
    c X n a = W.c X n ((shiftedClassEquiv S W.D _ n).symm a) := by
  obtain ⟨f, hf⟩ := representing_pullback_surjective W.D X n (c X n a)
  have ha := (c X n).injective ((hc X n f).trans hf)
  rw [← ha, Equiv.symm_apply_apply, hc, W.ordinary.1]

private theorem shiftedComparison_pullback (W : StableModel) (S : ShiftModel.{0})
    (c : ShiftedComparison S W.D) (hc : Normalized c) {X Y : BasedCW.{0}}
    (f : BasedMap X.toBasedSpace Y.toBasedSpace) (n : ℕ)
    (a : ShiftedClass S W.D (convenientSuspensionSpectrum Y) n) :
    c X n (stableLocalization.map (suspensionSpectrumMap f) ≫ a) =
      pullback F₂ (n : ℤ) f (c Y n a) := by
  rw [normalized_shiftedComparison_eq W S c hc X, normalized_shiftedComparison_eq W S c hc Y]
  have ha : (shiftedClassEquiv S W.D _ n).symm
      (stableLocalization.map (suspensionSpectrumMap f) ≫ a) =
        stableLocalization.map (suspensionSpectrumMap f) ≫
          (shiftedClassEquiv S W.D _ n).symm a := by
    change ((stableLocalization.map (suspensionSpectrumMap f) ≫ a) ≫
      (S.comparison (n : ℤ) (spectrum W.D)).inv) =
        stableLocalization.map (suspensionSpectrumMap f) ≫
          a ≫ (S.comparison (n : ℤ) (spectrum W.D)).inv
    exact Category.assoc _ _ _
  rw [ha]
  exact W.ordinary.2.1 f n _

private theorem operationAction_precomp (S : ShiftModel.{0}) (D : Family.{0})
    {E F : ConvenientSpectrum.{0}} (f : stableLocalization.obj E ⟶ stableLocalization.obj F)
    {p q : ℤ} (a : ShiftedClass S D (spectrum D) p) (x : ShiftedClass S D F q) :
    operationAction S D a (f ≫ x) = f ≫ operationAction S D a x := by
  let := S.shift
  simp only [operationAction, ShiftedHom.comp, Category.assoc]

private theorem shifted_precomp_cast (S : ShiftModel.{0}) (D : Family.{0})
    {E F : ConvenientSpectrum.{0}} (f : stableLocalization.obj E ⟶ stableLocalization.obj F)
    {p q : ℤ} (h : p = q) (x : ShiftedClass S D F p) :
    cast (congrArg (ShiftedClass S D E) h) (f ≫ x) =
      f ≫ cast (congrArg (ShiftedClass S D F) h) x := by
  cases h
  rfl

/-- A stable operation on the total reduced cohomology of a based CW space,
on one homogeneous class. -/
private def reducedOperation (W : StableModel) (S : ShiftModel.{0})
    (c : ShiftedComparison S W.D) (X : BasedCW.{0}) (p q : ℕ)
    (a : OperationCoproduct.Specs.Grade S W.D p) (x : Reduced X.toBasedSpace q) :
    Reduced X.toBasedSpace (q + p : ℕ) :=
  c X (q + p : ℕ)
    (cast (congrArg (ShiftedClass S W.D (convenientSuspensionSpectrum X)) (by omega))
      (operationAction S W.D a ((c X q).symm x)))

private theorem reducedOperation_natural (W : StableModel) (S : ShiftModel.{0})
    (c : ShiftedComparison S W.D) (hc : Normalized c) {X Y : BasedCW.{0}}
    (f : BasedMap X.toBasedSpace Y.toBasedSpace) (p q : ℕ)
    (a : OperationCoproduct.Specs.Grade S W.D p) (x : Reduced Y.toBasedSpace q) :
    reducedOperation W S c X p q a (pullback F₂ (q : ℤ) f x) =
      pullback F₂ (q + p : ℕ) f (reducedOperation W S c Y p q a x) := by
  have h := shiftedComparison_pullback W S c hc f q ((c Y q).symm x)
  rw [Equiv.apply_symm_apply] at h
  unfold reducedOperation
  rw [← h, Equiv.symm_apply_apply, operationAction_precomp,
    ← shiftedComparison_pullback W S c hc f (q + p)]
  congr 1
  exact shifted_precomp_cast S W.D _ (by omega) _

open OperationCoproduct.Specs (Coh CohGrade cohOf)
open Transgression.Specs (ordinaryToReduced)

private theorem reducedOperation_add_of_ordinary (W : StableModel) (S : ShiftModel.{0})
    (c : ShiftedComparison S W.D)
    [∀ j, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j)]
    [DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)]
    [Algebra F₂ (OperationCoproduct.Specs.Total S W.D)]
    (onSpaces : ∀ X : TopCat.{0}, OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Coh X))
    (hcompare : ∀ (X : BasedCW.{0}) (q p : ℕ)
      (a : OperationCoproduct.Specs.Grade S W.D p) (x : CohGrade X.space q),
      ∃ y : CohGrade X.space (q + p),
        onSpaces X.space (DirectSum.of _ p a) (cohOf X.space q x) =
          cohOf X.space (q + p) y ∧
        ordinaryToReduced X.space (q + p : ℕ) y =
          reducedOperation W S c X p q a (ordinaryToReduced X.space q x))
    (X : BasedCW.{0}) (p q : ℕ) (hq : 0 < q)
    (a b : OperationCoproduct.Specs.Grade S W.D p) (x : Reduced X.toBasedSpace q) :
    reducedOperation W S c X p q (a + b) x =
      reducedOperation W S c X p q a x + reducedOperation W S c X p q b x := by
  let iso := P202.AlexanderDuality.positiveReducedCohomologyIso F₂ X.space q hq
  obtain ⟨v, hv⟩ := iso.toLinearEquiv.surjective x
  change ordinaryToReduced X.space (q : ℤ) v = x at hv
  rw [← hv]
  obtain ⟨y, hy, ha⟩ := hcompare X q p a v
  obtain ⟨z, hz, hb⟩ := hcompare X q p b v
  obtain ⟨w, hw, hab⟩ := hcompare X q p (a + b) v
  have hyz : w = y + z := by
    apply DirectSum.of_injective (β := CohGrade X.space) (q + p)
    change cohOf X.space (q + p) w = cohOf X.space (q + p) (y + z)
    rw [← hw, map_add, map_add, LinearMap.add_apply, hy, hz, map_add]
  rw [← ha, ← hb, ← hab, hyz]
  exact map_add (ordinaryToReduced X.space (q + p : ℕ)).hom y z

private def stableOperation (W : StableModel) (S : ShiftModel.{0})
    (p q : ℕ) (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q) :
    Grade W (p + q) :=
  (shiftedClassEquiv S W.D W.E (p + q : ℕ)).symm
    (cast (congrArg (ShiftedClass S W.D W.E) (Nat.cast_add p q).symm)
      (operationAction S W.D a (shiftedClassEquiv S W.D W.E q x)))

private theorem cast_eq_shifted_comp (S : ShiftModel.{0}) (D : Family.{0})
    {E : ConvenientSpectrum.{0}} {p q k : ℤ}
    (a : ShiftedClass S D (spectrum D) p) (x : ShiftedClass S D E q) (h : p + q = k) :
    cast (congrArg (ShiftedClass S D E) h) (operationAction S D a x) =
      x ≫ (modelShift S q).map a ≫
        (modelShiftAdd' S p q k h).inv.app (stableLocalization.obj (spectrum D)) := by
  cases h
  rfl

private theorem stableOperation_compare (W : StableModel) (S T : ShiftModel.{0})
    (p q : ℕ) (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q) :
    stableOperation W S p q a x =
      stableOperation W T p q
        (a ≫ (compareNonnegativeShifts S T p).hom.app (stableLocalization.obj (spectrum W.D))) x := by
  let := W.preadditive
  let H := stableLocalization.obj (spectrum W.D)
  let k : ℤ := (p + q : ℕ)
  let h : (p : ℤ) + q = k := (Nat.cast_add p q).symm
  let xS := shiftedClassEquiv S W.D W.E q x
  let v := (compareNonnegativeShifts S T p).hom.app H
  let y := stableOperation W S p q a x
  apply (shiftedClassEquiv T W.D W.E k).injective
  refine (shiftedClassEquiv_compare W.D S T W.E k
    (compareNonnegativeShifts S T (p + q)) y).symm.trans ?_
  change shiftedClassEquiv S W.D W.E k y ≫ (compareNonnegativeShifts S T (p + q)).hom.app H =
    shiftedClassEquiv T W.D W.E k (stableOperation W T p q (a ≫ v) x)
  have hs : cast (congrArg (ShiftedClass S W.D W.E) h) (operationAction S W.D a xS) =
      xS ≫ (modelShift S q).map a ≫ (modelShiftAdd' S p q k h).inv.app H := by
    exact cast_eq_shifted_comp S W.D a xS h
  have ht (z : ShiftedClass T W.D W.E q) :
      cast (congrArg (ShiftedClass T W.D W.E) h) (operationAction T W.D (a ≫ v) z) =
      z ≫ (modelShift T q).map (a ≫ v) ≫ (modelShiftAdd' T p q k h).inv.app H := by
    exact cast_eq_shifted_comp T W.D (a ≫ v) z h
  have hs' : shiftedClassEquiv S W.D W.E k y =
      cast (congrArg (ShiftedClass S W.D W.E) h) (operationAction S W.D a xS) :=
    Equiv.apply_symm_apply _ _
  have ht' : shiftedClassEquiv T W.D W.E k (stableOperation W T p q (a ≫ v) x) =
      cast (congrArg (ShiftedClass T W.D W.E) h)
        (operationAction T W.D (a ≫ v) (shiftedClassEquiv T W.D W.E q x)) :=
    Equiv.apply_symm_apply _ _
  have hm := shifted_composition_compare W.D S T xS a (compareNonnegativeShifts S T q)
    (compareNonnegativeShifts S T p) (compareNonnegativeShifts S T (p + q)) h
  have hx := shiftedClassEquiv_compare W.D S T W.E q (compareNonnegativeShifts S T q) x
  exact (congrArg (· ≫ (compareNonnegativeShifts S T (p + q)).hom.app H) (hs'.trans hs)).trans
    (hm.trans ((congrArg (fun z => z ≫ (modelShift T q).map (a ≫ v) ≫
      (modelShiftAdd' T p q k h).inv.app H) hx).trans ((ht _).symm.trans ht'.symm)))

/-- For a fixed stable operation the homogeneous action is linear with the
given stable Hom module structure. -/
private def stableOperationLinear (W : StableModel) (S : ShiftModel.{0})
    (p q : ℕ) (a : OperationCoproduct.Specs.Grade S W.D p) :
    Grade W q →ₗ[F₂] Grade W (p + q) := by
  let := W.preadditive
  let := S.shift
  apply AddMonoidHom.toZModLinearMap (n := 2)
  refine AddMonoidHom.mk' (stableOperation W S p q a) ?_
  intro x y
  let unshift (j : ℤ) : ShiftedClass S W.D W.E j → W.M j :=
    (shiftedClassEquiv S W.D W.E j).symm
  have h (j : ℤ) (v w : ShiftedClass S W.D W.E j) :
      unshift j (v + w) = unshift j v + unshift j w :=
    Preadditive.add_comp _ _ _ v w (S.comparison j (spectrum W.D)).inv
  have he : shiftedClassEquiv S W.D W.E q (x + y) =
        shiftedClassEquiv S W.D W.E q x + shiftedClassEquiv S W.D W.E q y :=
    Preadditive.add_comp _ _ _ x y (S.comparison q (spectrum W.D)).hom
  have cast_add {i j : ℤ} (hij : i = j) (v w : ShiftedClass S W.D W.E i) :
      cast (congrArg (ShiftedClass S W.D W.E) hij) (v + w) =
        cast (congrArg (ShiftedClass S W.D W.E) hij) v +
          cast (congrArg (ShiftedClass S W.D W.E) hij) w := by
    cases hij
    rfl
  unfold stableOperation
  rw [he]
  unfold operationAction
  rw [ShiftedHom.add_comp, cast_add (Nat.cast_add p q).symm]
  exact h _ _ _

private def homogeneousAction (W : StableModel) (S : ShiftModel.{0})
    (p : ℕ) (a : OperationCoproduct.Specs.Grade S W.D p) :
    Module.End F₂ (Total W) :=
  DirectSum.toModule F₂ _ _ fun q => (incl W (p + q)).comp (stableOperationLinear W S p q a)

private theorem homogeneousAction_apply (W : StableModel) (S : ShiftModel.{0})
    (p q : ℕ) (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q) :
    homogeneousAction W S p a (incl W q x) =
      incl W (p + q) (stableOperation W S p q a x) := by
  unfold homogeneousAction incl
  rw [DirectSum.toModule_lof]
  rfl

private theorem shiftedHom_unit_cast {C : Type*} [Category* C] [HasShift C ℤ]
    {X Y : C} {q r : ℤ} (h : 0 + q = r) (x : ShiftedHom X Y q) :
    cast (congrArg (ShiftedHom X Y) h) (x.comp (ShiftedHom.mk₀ 0 rfl (𝟙 Y)) rfl) =
      cast (congrArg (ShiftedHom X Y) ((zero_add q).symm.trans h)) x := by
  subst r
  rw [show x.comp (ShiftedHom.mk₀ 0 rfl (𝟙 Y)) rfl =
    cast (congrArg (ShiftedHom X Y) (zero_add q).symm) x from ?_]
  · rfl
  · have he (r : ℤ) (hr : 0 + q = r) :
        cast (congrArg (ShiftedHom X Y) hr)
          (x.comp (ShiftedHom.mk₀ 0 rfl (𝟙 Y)) rfl) =
            x.comp (ShiftedHom.mk₀ 0 rfl (𝟙 Y)) hr := by
      cases hr
      rfl
    apply (Equiv.cast (congrArg (ShiftedHom X Y) (zero_add q))).injective
    rw [Equiv.cast_apply, he q (zero_add q), ShiftedHom.comp_mk₀_id]
    simp

private theorem incl_cast_degree (W : StableModel) {p q : ℕ} (h : p = q) (x : Grade W p) :
    incl W q (cast (congrArg (Grade W) h) x) = incl W p x := by
  cases h
  rfl

private theorem unshift_cast (W : StableModel) (S : ShiftModel.{0}) {q q' : ℕ}
    (h : q = q') (x : ShiftedClass S W.D W.E q) :
    (shiftedClassEquiv S W.D W.E q').symm
      (cast (congrArg (fun j : ℕ => ShiftedClass S W.D W.E j) h) x) =
        cast (congrArg (Grade W) h) ((shiftedClassEquiv S W.D W.E q).symm x) := by
  cases h
  rfl

private theorem stableOperation_unit (W : StableModel) (S : ShiftModel.{0}) (q : ℕ) (x : Grade W q) :
    incl W (0 + q) (stableOperation W S 0 q (operationUnit S W.D) x) = incl W q x := by
  let := S.shift
  have he : stableOperation W S 0 q (operationUnit S W.D) x =
      cast (congrArg (Grade W) (zero_add q).symm) x := by
    unfold stableOperation operationAction operationUnit
    rw [shiftedHom_unit_cast (Nat.cast_add 0 q).symm]
    exact (unshift_cast W S (zero_add q).symm
      (shiftedClassEquiv S W.D W.E q x)).trans
      (congrArg (cast (congrArg (Grade W) (zero_add q).symm)) (Equiv.symm_apply_apply _ _))
  exact congrArg (incl W (0 + q)) he |>.trans (incl_cast_degree W (zero_add q).symm x)

private theorem homogeneousAction_unit (W : StableModel) (S : ShiftModel.{0}) :
    homogeneousAction W S 0 (operationUnit S W.D) = 1 := by
  apply DirectSum.linearMap_ext
  intro q
  apply LinearMap.ext
  intro x
  change homogeneousAction W S 0 (operationUnit S W.D) (incl W q x) = incl W q x
  rw [homogeneousAction_apply, stableOperation_unit]

private theorem cast_shiftedHom_comp {C : Type*} [Category* C] [HasShift C ℤ]
    {X Y Z : C} {a b r r' : ℤ} (f : ShiftedHom X Y a) (g : ShiftedHom Y Z b)
    (h : b + a = r) (hr : r = r') :
    cast (congrArg (ShiftedHom X Z) hr) (f.comp g h) = f.comp g (h.trans hr) := by
  cases hr
  rfl

private theorem shiftedHom_comp_assoc_cast {C : Type*} [Category* C] [HasShift C ℤ]
    {X Y Z T : C} {d e f de ef l r : ℤ}
    (x : ShiftedHom X Y d) (b : ShiftedHom Y Z e) (a : ShiftedHom Z T f)
    (hde : e + d = de) (hef : f + e = ef) (hl : ef + d = l)
    (hr : f + de = r) (h : l = r) :
    cast (congrArg (ShiftedHom X T) h)
      (cast (congrArg (ShiftedHom X T) hl)
        (x.comp (cast (congrArg (ShiftedHom Y T) hef) (b.comp a rfl)) rfl)) =
      cast (congrArg (ShiftedHom X T) hr)
        ((cast (congrArg (ShiftedHom X Z) hde) (x.comp b rfl)).comp a rfl) := by
  cases hde
  cases hef
  cases hl
  cases hr
  exact (cast_shiftedHom_comp x (b.comp a rfl) rfl h).trans
    (ShiftedHom.comp_assoc x b a rfl rfl h).symm

private theorem stableOperation_mul (W : StableModel) (S : ShiftModel.{0}) (p q r : ℕ)
    (a : OperationCoproduct.Specs.Grade S W.D p) (b : OperationCoproduct.Specs.Grade S W.D q)
    (x : Grade W r) :
    incl W ((p + q) + r) (stableOperation W S (p + q) r
      (cast (congrArg (StableBasis.Specs.HClass S W.D) (Nat.cast_add p q).symm)
        (operationAction S W.D a b)) x) =
      incl W (p + (q + r)) (stableOperation W S p (q + r) a (stableOperation W S q r b x)) := by
  let := S.shift
  rw [← incl_cast_degree W (Nat.add_assoc p q r) (stableOperation W S (p + q) r _ x)]
  congr 1
  unfold stableOperation
  rw [← unshift_cast W S (Nat.add_assoc p q r)]
  simp only [Equiv.apply_symm_apply, operationAction]
  congr 1
  let z := shiftedClassEquiv S W.D W.E r x
  have h {u v : ℕ} (h' : u = v) (y : ShiftedClass S W.D W.E u) :
      cast (congrArg (fun j : ℕ => ShiftedClass S W.D W.E j) h') y =
        cast (congrArg (ShiftedClass S W.D W.E) (congrArg Nat.cast h')) y := by
    cases h'
    rfl
  rw [h (Nat.add_assoc p q r)]
  exact shiftedHom_comp_assoc_cast z b a (Nat.cast_add q r).symm (Nat.cast_add p q).symm
    (Nat.cast_add (p + q) r).symm (Nat.cast_add p (q + r)).symm
    (congrArg Nat.cast (Nat.add_assoc p q r))

private theorem homogeneousAction_mul (W : StableModel) (S : ShiftModel.{0}) (p q : ℕ)
    (a : OperationCoproduct.Specs.Grade S W.D p) (b : OperationCoproduct.Specs.Grade S W.D q) :
    homogeneousAction W S (p + q)
      (cast (congrArg (StableBasis.Specs.HClass S W.D) (Nat.cast_add p q).symm)
        (operationAction S W.D a b)) =
      homogeneousAction W S p a * homogeneousAction W S q b := by
  apply DirectSum.linearMap_ext
  intro r
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change homogeneousAction W S (p + q) _ (incl W r x) =
    homogeneousAction W S p a (homogeneousAction W S q b (incl W r x))
  rw [homogeneousAction_apply, homogeneousAction_apply, homogeneousAction_apply]
  exact stableOperation_mul W S p q r a b x

/-- Once addition in the chosen operation grades is identified with addition
on the stable action, shifted composition extends to an algebra action. -/
private theorem exists_stableAction (W : StableModel) (S : ShiftModel.{0})
    [∀ j, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j)]
    [DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)]
    [Algebra F₂ (OperationCoproduct.Specs.Total S W.D)]
    (hunit : DirectSum.of (OperationCoproduct.Specs.Grade S W.D) 0 (operationUnit S W.D) = (1 : OperationCoproduct.Specs.Total S W.D))
    (hmul : ∀ p q (a : OperationCoproduct.Specs.Grade S W.D p)
      (b : OperationCoproduct.Specs.Grade S W.D q),
      DirectSum.of _ (p + q)
        (cast (congrArg (StableBasis.Specs.HClass S W.D) (Nat.cast_add p q).symm)
          (operationAction S W.D a b)) =
        (DirectSum.of _ p a * DirectSum.of _ q b : OperationCoproduct.Specs.Total S W.D))
    (hadd : ∀ p q (a b : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q),
      stableOperation W S p q (a + b) x =
        stableOperation W S p q a x + stableOperation W S p q b x) :
    ∃ act : OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Total W),
      ∀ p q (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q),
        act (DirectSum.of _ p a) (incl W q x) = incl W (p + q) (stableOperation W S p q a x) := by
  let grade := OperationCoproduct.Specs.Grade S W.D
  let f (p : ℕ) : grade p →+ Module.End F₂ (Total W) :=
    AddMonoidHom.mk' (homogeneousAction W S p) fun a b => by
      apply DirectSum.linearMap_ext
      intro q
      apply LinearMap.ext
      intro x
      change homogeneousAction W S p (a + b) (incl W q x) =
        homogeneousAction W S p a (incl W q x) + homogeneousAction W S p b (incl W q x)
      rw [homogeneousAction_apply, homogeneousAction_apply, homogeneousAction_apply, hadd, map_add]
  have ho : f 0 GradedMonoid.GOne.one = 1 := by
    have he : GradedMonoid.GOne.one (A := grade) = operationUnit S W.D := by
      apply DirectSum.of_injective 0
      change DirectSum.of grade 0 (1 : grade 0) = DirectSum.of grade 0 (operationUnit S W.D)
      exact (DirectSum.of_zero_one (A := grade)).trans hunit.symm
    rw [he]
    exact homogeneousAction_unit W S
  have hp {p q : ℕ} (a : grade p) (b : grade q) :
      f (p + q) (GradedMonoid.GMul.mul a b) = f p a * f q b := by
    have he : GradedMonoid.GMul.mul a b =
      cast (congrArg (StableBasis.Specs.HClass S W.D) (Nat.cast_add p q).symm)
        (operationAction S W.D a b) := by
      apply DirectSum.of_injective (p + q)
      rw [hmul, DirectSum.of_mul_of]
    rw [he]
    exact homogeneousAction_mul W S p q a b
  let φ := DirectSum.toSemiring f ho hp
  let act : OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Total W) :=
    { toRingHom := φ
      commutes' := fun t => DFunLike.congr_fun
        (RingHom.ext_zmod (φ.comp (algebraMap F₂ _)) (algebraMap F₂ _)) t }
  refine ⟨act, fun p q a x => ?_⟩
  change φ (DirectSum.of _ p a) (incl W q x) = _
  rw [DirectSum.toSemiring_of]
  exact homogeneousAction_apply W S p q a x

private theorem stableOperation_evaluate (W : StableModel) (S : ShiftModel.{0})
    (p q n : ℕ) (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q) :
    let D := W.D
    let F := Telescope.Specs.approximation W.E n
    shiftedClassEquiv S D F (p + q : ℕ)
      (MOClasses.Specs.evaluate W.E (spectrum D) n (p + q : ℕ)
        (stableOperation W S p q a x)) =
      cast (congrArg (ShiftedClass S D F) (Nat.cast_add p q).symm)
        (operationAction S D a (shiftedClassEquiv S D F q
          (MOClasses.Specs.evaluate W.E (spectrum D) n q x))) := by
  dsimp only
  let f := stableLocalization.map (Telescope.Specs.approximationMap W.E n)
  have h (j : ℤ) (y : W.M j) :
      shiftedClassEquiv S W.D (Telescope.Specs.approximation W.E n) j (f ≫ y) =
        f ≫ shiftedClassEquiv S W.D W.E j y :=
    Category.assoc f y (S.comparison j (spectrum W.D)).hom
  unfold MOClasses.Specs.evaluate
  change shiftedClassEquiv S W.D _ _ (f ≫ _) = cast _ (operationAction S W.D a
    (shiftedClassEquiv S W.D _ _ (f ≫ x)))
  rw [h, h, operationAction_precomp]
  unfold stableOperation
  rw [Equiv.apply_symm_apply]
  exact (shifted_precomp_cast S W.D f (Nat.cast_add p q).symm _).symm

/-- The source change in the normalized stage comparison is a shifted
precomposition. Its association with operations uses the shift associator. -/
private theorem operationAction_relocate (S : ShiftModel.{0}) (D : Family.{0})
    {E F : ConvenientSpectrum.{0}} {n p q k l : ℤ}
    (hk : q + n = k) (hl : p + q + n = l)
    (f : letI := S.shift
      ShiftedHom (stableLocalization.obj E) (stableLocalization.obj F) n)
    (a : ShiftedClass S D (spectrum D) p) (x : ShiftedClass S D F q) :
    letI := S.shift
    (f.comp x hk).comp a (by omega : p + k = l) =
      f.comp (operationAction S D a x) hl := by
  let := S.shift
  exact ShiftedHom.comp_assoc f x a hk rfl hl

private abbrev stageSourceClass (W : StableModel) (n : ℕ) (X : BasedCW.{0})
    (ha : Telescope.Specs.approximation W.E n =
      convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum X)) :
    letI := W.S.shift
    ShiftedHom (stableLocalization.obj (convenientSuspensionSpectrum X))
      (stableLocalization.obj (Telescope.Specs.approximation W.E n)) (n : ℤ) :=
  letI := W.S.shift
  (shiftFunctorZero' stableCategory (-(n : ℤ) + (n : ℤ)) (by omega)).inv.app _ ≫
    (shiftFunctorAdd stableCategory (-(n : ℤ)) (n : ℤ)).hom.app _ ≫
    (shiftFunctor stableCategory (n : ℤ)).map
      ((W.S.comparison (-(n : ℤ)) (convenientSuspensionSpectrum X)).inv ≫
        eqToHom (congrArg stableLocalization.obj ha.symm))

private theorem map_comp_under_composition {C : Type*} [Category* C]
    (F : C ⥤ C) {A B C' D E U V : C}
    (s : U ⟶ V) (t : V ⟶ F.obj A) (f : A ⟶ B) (g : B ⟶ C')
    (x : C' ⟶ D) (y : D ⟶ E) {Z : C} (z : F.obj E ⟶ Z) :
    s ≫ t ≫ F.map (f ≫ g ≫ x ≫ y) ≫ z =
      (s ≫ t ≫ F.map (f ≫ g)) ≫ F.map (x ≫ y) ≫ z := by
  simp only [Functor.map_comp, Category.assoc]

private theorem stageComparison_as_shifted_precomp (W : StableModel) :
    ∃ (X : ℕ → BasedCW.{0}) (hx : ∀ n, (X n).toBasedSpace = MO.Specs.thomStage n)
      (ha : ∀ n, Telescope.Specs.approximation W.E n =
        convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum (X n))),
      ∀ n q a, W.b n q a =
        cast (congrArg (fun T : BasedSpace.{0} => ↥(Reduced T ((n : ℤ) + q))) (hx n))
          (W.c (X n) ((n : ℤ) + q)
            ((shiftedClassEquiv W.S W.D _ _).symm
              (letI := W.S.shift
               (stageSourceClass W n (X n) (ha n)).comp
                 (shiftedClassEquiv W.S W.D _ _ a) (by omega : q + n = n + q)))) := by
  obtain ⟨X, hx, ha, h⟩ := W.normalized
  refine ⟨X, hx, ha, fun n q a => ?_⟩
  let := W.S.shift
  rw [h n q a]
  congr 2
  apply congrArg (shiftedClassEquiv W.S W.D _ _).symm
  unfold ShiftedHom.comp stageSourceClass
  have happly :
      shiftedClassEquiv W.S W.D (Telescope.Specs.approximation W.E n) q a =
        a ≫ (W.S.comparison q (spectrum W.D)).hom := rfl
  rw [happly]
  exact map_comp_under_composition (shiftFunctor stableCategory (n : ℤ)) _ _ _ _ _ _ _

private def compareShiftsNonnegative (S T : ShiftModel.{0}) (q : ℤ) (hq : 0 ≤ q) :
    modelShift S q ≅ modelShift T q :=
  eqToIso (congrArg (modelShift S) (Int.toNat_of_nonneg hq).symm) ≪≫
    compareNonnegativeShifts S T q.toNat ≪≫
      eqToIso (congrArg (modelShift T) (Int.toNat_of_nonneg hq))

/-- The actual stage comparison can be written using any shift model in
nonnegative degrees. The source arrow changes by the comparison in the rank. -/
private theorem stageComparison_in_shift_model (W : StableModel) (S : ShiftModel.{0}) :
    ∃ (X : ℕ → BasedCW.{0}) (hx : ∀ n, (X n).toBasedSpace = MO.Specs.thomStage n)
      (u : ∀ n, letI := S.shift
        ShiftedHom (stableLocalization.obj (convenientSuspensionSpectrum (X n)))
          (stableLocalization.obj (Telescope.Specs.approximation W.E n)) (n : ℤ)),
      ∀ n (q : ℤ) (_ : 0 ≤ q) a, W.b n q a =
        cast (congrArg (fun T : BasedSpace.{0} => ↥(Reduced T ((n : ℤ) + q))) (hx n))
          (W.c (X n) ((n : ℤ) + q)
            ((shiftedClassEquiv S W.D _ _).symm
              (letI := S.shift
               (u n).comp (shiftedClassEquiv S W.D _ _ a) (by omega : q + n = n + q)))) := by
  obtain ⟨X, hx, ha, hb⟩ := stageComparison_as_shifted_precomp W
  let H := stableLocalization.obj (spectrum W.D)
  let F n := Telescope.Specs.approximation W.E n
  let := W.preadditive
  let u (n : ℕ) : stableLocalization.obj (convenientSuspensionSpectrum (X n)) ⟶
      (modelShift S n).obj (stableLocalization.obj (F n)) :=
    stageSourceClass W n (X n) (ha n) ≫
      (compareNonnegativeShifts W.S S n).hom.app (stableLocalization.obj (F n))
  refine ⟨X, hx, u, fun n q hq a => ?_⟩
  rw [hb n q a]
  congr 2
  let k : ℤ := (n : ℤ) + q
  let ik := compareShiftsNonnegative W.S S k (by dsimp [k]; omega)
  let iq := compareShiftsNonnegative W.S S q hq
  let iₙ := compareNonnegativeShifts W.S S n
  let s := stageSourceClass W n (X n) (ha n)
  let h : q + (n : ℤ) = k := by dsimp [k]; omega
  let z := shiftedClassEquiv W.S W.D (F n) q a
  let α := s ≫ (modelShift W.S n).map z ≫ (modelShiftAdd' W.S q n k h).inv.app H
  let β := u n ≫ (modelShift S n).map (shiftedClassEquiv S W.D (F n) q a) ≫
      (modelShiftAdd' S q n k h).inv.app H
  change (shiftedClassEquiv W.S W.D _ k).symm α = (shiftedClassEquiv S W.D _ k).symm β
  apply (shiftedClassEquiv S W.D _ k).injective
  have hα := shiftedClassEquiv_compare W.D W.S S (convenientSuspensionSpectrum (X n)) k ik
    ((shiftedClassEquiv W.S W.D _ k).symm α)
  have hα' : shiftedClassEquiv W.S W.D (convenientSuspensionSpectrum (X n)) k
      ((shiftedClassEquiv W.S W.D (convenientSuspensionSpectrum (X n)) k).symm α) = α :=
    Equiv.apply_symm_apply _ _
  have hβ : shiftedClassEquiv S W.D (convenientSuspensionSpectrum (X n)) k
      ((shiftedClassEquiv S W.D (convenientSuspensionSpectrum (X n)) k).symm β) = β :=
    Equiv.apply_symm_apply _ _
  refine hα.symm.trans ((congrArg (· ≫ ik.hom.app H) hα').trans (?_ : _ = β) |>.trans hβ.symm)
  have hs := shifted_composition_compare W.D W.S S s z iₙ iq ik h
  have hz := shiftedClassEquiv_compare W.D W.S S (F n) q iq a
  exact hs.trans (congrArg (fun z' => u n ≫ (modelShift S n).map z' ≫
    (modelShiftAdd' S q n k h).inv.app H) hz)

private def stageEvaluation (W : StableModel) (S : ShiftModel.{0})
    (n : ℕ) (X : BasedCW.{0})
    (u : letI := S.shift
      ShiftedHom (stableLocalization.obj (convenientSuspensionSpectrum X))
        (stableLocalization.obj (Telescope.Specs.approximation W.E n)) (n : ℤ))
    (q : ℤ) (x : ShiftedClass S W.D W.E q) :
    ShiftedClass S W.D (convenientSuspensionSpectrum X) ((n : ℤ) + q) :=
  letI := S.shift
  u.comp (stableLocalization.map (Telescope.Specs.approximationMap W.E n) ≫ x) (by omega)

private theorem stageEvaluation_action (W : StableModel) (S : ShiftModel.{0})
    (n : ℕ) (X : BasedCW.{0})
    (u : letI := S.shift
      ShiftedHom (stableLocalization.obj (convenientSuspensionSpectrum X))
        (stableLocalization.obj (Telescope.Specs.approximation W.E n)) (n : ℤ))
    (p q : ℤ) (a : ShiftedClass S W.D (spectrum W.D) p) (x : ShiftedClass S W.D W.E q) :
    letI := S.shift
    stageEvaluation W S n X u (p + q) (operationAction S W.D a x) =
      (stageEvaluation W S n X u q x).comp a (by omega : p + (n + q) = n + (p + q)) := by
  let := S.shift
  unfold stageEvaluation
  rw [← operationAction_precomp]
  exact (operationAction_relocate S W.D (by omega) (by omega) u a _).symm

/-- Evaluate a stable class before or after passing to the ordinary
cohomology model of the universal Thom stage. -/
private theorem stageEvaluation_ordinary (W : StableModel) (S : ShiftModel.{0}) :
    ∃ (X : ℕ → BasedCW.{0}) (hx : ∀ n, (X n).toBasedSpace = MO.Specs.thomStage n)
      (u : ∀ n, letI := S.shift
        ShiftedHom (stableLocalization.obj (convenientSuspensionSpectrum (X n)))
          (stableLocalization.obj (Telescope.Specs.approximation W.E n)) (n : ℤ)),
      ∀ n (q : ℤ) (_ : 0 ≤ q) (x : W.M q),
        W.b n q (MOClasses.Specs.evaluate W.E (spectrum W.D) n q x) =
          cast (congrArg (fun T : BasedSpace.{0} => ↥(Reduced T ((n : ℤ) + q))) (hx n))
            (W.c (X n) ((n : ℤ) + q)
              ((shiftedClassEquiv S W.D _ _).symm
                (stageEvaluation W S n (X n) (u n) q (shiftedClassEquiv S W.D W.E q x)))) := by
  obtain ⟨X, hx, u, hu⟩ := stageComparison_in_shift_model W S
  refine ⟨X, hx, u, fun n q hq x => ?_⟩
  rw [hu n q hq]
  let f := stableLocalization.map (Telescope.Specs.approximationMap W.E n)
  have he : shiftedClassEquiv S W.D (Telescope.Specs.approximation W.E n) q
      (MOClasses.Specs.evaluate W.E (spectrum W.D) n q x) =
      f ≫ shiftedClassEquiv S W.D W.E q x :=
    Category.assoc f x (S.comparison q (spectrum W.D)).hom
  let := S.shift
  exact congrArg (fun z => cast (congrArg (fun T : BasedSpace.{0} => ↥(Reduced T ((n : ℤ) + q))) (hx n))
    (W.c (X n) ((n : ℤ) + q) ((shiftedClassEquiv S W.D _ _).symm
      ((u n).comp z (by omega : q + n = n + q))))) he

private theorem shifted_stage_cast_comp (W : StableModel) (S : ShiftModel.{0})
    (n : ℕ) (X : BasedCW.{0})
    (u : letI := S.shift
      ShiftedHom (stableLocalization.obj (convenientSuspensionSpectrum X))
        (stableLocalization.obj (Telescope.Specs.approximation W.E n)) (n : ℤ))
    (p q v k l : ℤ) (hk : (n : ℤ) + q = k) (hl : (n : ℤ) + v = l)
    (hv : p + q = v) (a : ShiftedClass S W.D (spectrum W.D) p)
    (x : ShiftedClass S W.D W.E q) :
    letI := S.shift
    cast (congrArg (ShiftedClass S W.D (convenientSuspensionSpectrum X)) hl)
      (stageEvaluation W S n X u v (cast (congrArg (ShiftedClass S W.D W.E) hv)
        (operationAction S W.D a x))) =
      (cast (congrArg (ShiftedClass S W.D (convenientSuspensionSpectrum X)) hk)
        (stageEvaluation W S n X u q x)).comp a (by omega : p + k = l) := by
  cases hv
  cases hk
  cases hl
  exact stageEvaluation_action W S n X u p q a x

private def evalUniversal (W : StableModel) (n q : ℕ) (x : Grade W q) :
    Reduced (MO.Specs.thomStage n) (n + q : ℕ) :=
  cast (congrArg (fun z => ↥(Reduced (MO.Specs.thomStage n) z)) (Nat.cast_add n q).symm)
    (W.b n q (MOClasses.Specs.evaluate W.E (spectrum W.D) n q x))

private def transportReduced {X Y : BasedSpace.{0}} (hx : X = Y) (k : ℤ)
    (y : Reduced Y k) : Reduced X k :=
  cast (congrArg (fun Z => ↥(Reduced Z k)) hx.symm) y

private theorem transport_stage_degree (W : StableModel) (S : ShiftModel.{0})
    (X : BasedCW.{0}) {Y : BasedSpace.{0}} (hx : X.toBasedSpace = Y)
    {d k : ℤ} (hd : d = k) (v : ShiftedClass S W.D (convenientSuspensionSpectrum X) d) :
    transportReduced hx k
      (cast (congrArg (fun z => ↥(Reduced Y z)) hd) (cast (congrArg (fun Z => ↥(Reduced Z d)) hx)
        (W.c X d ((shiftedClassEquiv S W.D _ d).symm v)))) =
      W.c X k ((shiftedClassEquiv S W.D _ k).symm
        (cast (congrArg (ShiftedClass S W.D (convenientSuspensionSpectrum X)) hd) v)) := by
  cases hx
  cases hd
  rfl

private theorem evalUniversal_action (W : StableModel) (S : ShiftModel.{0})
    (c : ShiftedComparison S W.D) (hc : Normalized c) :
    ∃ (X : ℕ → BasedCW.{0}) (hx : ∀ n, (X n).toBasedSpace = MO.Specs.thomStage n),
    ∀ n p q (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q),
      cast (congrArg (fun d : ℕ => ↥(Reduced (X n).toBasedSpace d))
        (show n + (p + q) = (n + q) + p by omega))
        (transportReduced (hx n) (n + (p + q) : ℕ) (evalUniversal W n (p+q)
          (stableOperation W S p q a x))) =
        reducedOperation W S c (X n) p (n + q) a
          (transportReduced (hx n) (n + q : ℕ) (evalUniversal W n q x)) := by
  obtain ⟨X, hx, u, hu⟩ := stageEvaluation_ordinary W S
  refine ⟨X, hx, fun n p q a x => ?_⟩
  let X' := X n
  let E' := convenientSuspensionSpectrum X'
  let ev (j : ℤ) := stageEvaluation W S n X' (u n) j
  have hcompare (j : ℕ) (y : Grade W j) :
      transportReduced (hx n) (n + j : ℕ) (evalUniversal W n j y) =
        c X' (n + j : ℕ) (cast (congrArg (ShiftedClass S W.D E') (Nat.cast_add n j).symm)
          (ev j (shiftedClassEquiv S W.D W.E j y))) := by
    unfold evalUniversal
    rw [hu n j (by omega)]
    rw [normalized_shiftedComparison_eq W S c hc]
    exact transport_stage_degree W S (X n) (hx n) (Nat.cast_add n j).symm _
  rw [hcompare, hcompare]
  unfold reducedOperation
  rw [Equiv.symm_apply_apply]
  have htransport {j j' : ℕ} (h : j = j')
      (v : ShiftedClass S W.D E' j) :
      cast (congrArg (fun d : ℕ => ↥(Reduced X'.toBasedSpace d)) h) (c X' j v) =
        c X' j' (cast (congrArg (fun d : ℕ => ShiftedClass S W.D E' d) h) v) := by
    cases h
    rfl
  rw [htransport (by omega : n + (p + q) = (n + q) + p)]
  congr 1
  unfold stableOperation
  rw [Equiv.apply_symm_apply]
  let := S.shift
  have he := shifted_stage_cast_comp W S n X' (u n) (p : ℤ) (q : ℤ) (p + q : ℕ)
    (n+q : ℕ) ((n+q)+p : ℕ) (Nat.cast_add n q).symm
    (by omega) (Nat.cast_add p q).symm a (shiftedClassEquiv S W.D W.E q x)
  have hcomp {d k : ℤ} (z : ShiftedClass S W.D E' d) (hz : (p : ℤ) + d = k) :
      cast (congrArg (ShiftedClass S W.D E') hz) (operationAction S W.D a z) =
        z.comp a hz := by
    cases hz
    rfl
  rw [hcomp]
  simpa only [cast_cast] using he

private theorem transportReduced_pullback {X X' Y Y' : BasedSpace.{0}}
    (hX : X = X') (hY : Y = Y') (f : BasedMap X' Y') (k : ℤ) (x : Reduced Y' k) :
    transportReduced hX k (pullback F₂ k f x) =
      pullback F₂ k (cast (congrArg₂ BasedMap hX.symm hY.symm) f) (transportReduced hY k x) := by
  cases hX
  cases hY
  rfl

private theorem pullback_cast_degree {X Y : BasedSpace.{0}} (f : BasedMap X Y)
    {d k : ℤ} (h : d = k) (x : Reduced Y d) :
    cast (congrArg (fun z => ↥(Reduced X z)) h) (pullback F₂ d f x) =
      pullback F₂ k f (cast (congrArg (fun z => ↥(Reduced Y z)) h) x) := by
  cases h
  rfl

private def evalFinite (W : StableModel) (r : Restrictions W) (n N q : ℕ) (x : Grade W q) :
    Reduced (T n N) (n + q : ℕ) :=
  cast (congrArg (fun z => ↥(Reduced (T n N) z)) (Nat.cast_add n q).symm) (r.r n N q x)

private theorem evalFinite_pullback (W : StableModel) (r : Restrictions W) (n N q : ℕ)
    (x : Grade W q) :
    evalFinite W r n N q x = pullback F₂ (n + q : ℕ) (r.finite n N) (evalUniversal W n q x) := by
  unfold evalFinite evalUniversal
  rw [r.evaluation]
  exact pullback_cast_degree _ (Nat.cast_add n q).symm _

private theorem evalFinite_action (W : StableModel) (r : Restrictions W) (S : ShiftModel.{0})
    (c : ShiftedComparison S W.D) (hc : Normalized c) (n N : ℕ)
    (Y : BasedCW.{0}) (hy : Y.toBasedSpace = T n N)
    (p q : ℕ) (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q) :
    cast (congrArg (fun d : ℕ => ↥(Reduced Y.toBasedSpace d))
      (show n + (p + q) = (n + q) + p by omega))
      (transportReduced hy (n + (p + q) : ℕ) (evalFinite W r n N (p + q)
        (stableOperation W S p q a x))) =
      reducedOperation W S c Y p (n + q) a
        (transportReduced hy (n + q : ℕ) (evalFinite W r n N q x)) := by
  obtain ⟨X, hx, h⟩ := evalUniversal_action W S c hc
  rw [evalFinite_pullback, evalFinite_pullback, transportReduced_pullback hy (hx n),
    transportReduced_pullback hy (hx n), reducedOperation_natural W S c hc]
  exact (pullback_cast_degree _ (congrArg Nat.cast (show n + (p + q) = (n + q) + p by omega)) _).trans
    (congrArg (fun z => pullback F₂ ((n+q)+p : ℕ)
      (cast (congrArg₂ BasedMap hy.symm (hx n).symm) (r.finite n N)) z) (h n p q a x))

section ProductCW

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric
open scoped Function
open JointGeometry.Grassmann (BallModel CharacteristicDisk finiteRelativeCWOfDisks)
open private sumBallModel ballInClosedBall from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private finiteThom_compact from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
open private compact_meets_finitely_many_cells from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
open private openCell_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private abbrev CellIndex (X : BasedCW.{0}) :=
  letI := X.cells
  Σ n, Topology.CWComplex.cell (Set.univ : Set X.toBasedSpace) n

private def cellInterior (X : BasedCW.{0}) (i : CellIndex X) : Set X.toBasedSpace :=
  letI := X.cells
  Topology.CWComplex.openCell (C := (univ : Set X.toBasedSpace)) i.1 i.2

private theorem cellInterior_cover (X : BasedCW.{0}) (x : X.toBasedSpace) :
    ∃ i, x ∈ cellInterior X i := by
  letI := X.cells
  have h : x ∈ ⋃ (n : ℕ) (j : Topology.CWComplex.cell (univ : Set X.toBasedSpace) n),
      Topology.CWComplex.openCell (C := (univ : Set X.toBasedSpace)) n j := (Topology.CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X.toBasedSpace))).symm ▸ (mem_univ x)
  simp only [mem_iUnion] at h
  rcases h with ⟨n,j,h⟩
  exact ⟨⟨n,j⟩,h⟩

private theorem CellIndex_finite_of_compact (X : BasedCW.{0}) [CompactSpace X.toBasedSpace] :
    Finite (CellIndex X) := by
  letI := X.cells
  letI := JointGeometry.SpaceCofibers.cwStructure X
  have h := compact_meets_finitely_many_cells (Set.univ : Set X.toBasedSpace) isCompact_univ
  apply Set.finite_univ_iff.mp
  have he : ({d : CellIndex X | ((Set.univ : Set X.toBasedSpace) ∩
      P202.Cellular.openCell X.toBasedSpace d.1 d.2).Nonempty}) = Set.univ := by
    ext ⟨n,c⟩
    simp only [mem_univ, mem_setOf_eq, univ_inter, iff_true]
    rw [openCell_eq X]
    exact ⟨_, 0, mem_ball_self zero_lt_one, rfl⟩
  exact he ▸ h

private def cellDisk (X : BasedCW.{0}) (i : CellIndex X) :
    CharacteristicDisk i.1 (cellInterior X i) := by
  letI := X.cells
  let m := Topology.RelCWComplex.map (C := (univ : Set X.toBasedSpace)) i.1 i.2
  let e : PartialHomeomorph (Fin i.1 → ℝ) X.toBasedSpace :=
    { toPartialEquiv := m
      continuousOn_toFun := (Topology.RelCWComplex.continuousOn (C := (univ : Set X.toBasedSpace)) i.1 i.2).mono
        ((Topology.RelCWComplex.source_eq (C := (univ : Set X.toBasedSpace)) i.1 i.2).symm ▸ ball_subset_closedBall)
      continuousOn_invFun := Topology.RelCWComplex.continuousOn_symm (C := (univ : Set X.toBasedSpace)) i.1 i.2 }
  have hsrc : e.source = ball 0 1 := Topology.RelCWComplex.source_eq (C := (univ : Set X.toBasedSpace)) i.1 i.2
  have htgt : e.target = cellInterior X i :=
    m.image_source_eq_target.symm.trans (congrArg (m '' ·) hsrc)
  refine ⟨⟨fun v => m v.val, (Topology.RelCWComplex.continuousOn (C := (univ : Set X.toBasedSpace)) i.1 i.2).restrict⟩,
    (Homeomorph.setCongr hsrc.symm).trans
      (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr htgt)), fun _ => rfl⟩

private theorem cellDisk_boundary (X : BasedCW.{0}) (i : CellIndex X)
    (x : closedBall (0 : Fin i.1 → ℝ) 1) (hx : x.val ∈ sphere 0 1) :
    ∃ j : CellIndex X, j.1 < i.1 ∧ (cellDisk X i).map x ∈ cellInterior X j := by
  letI := X.cells
  obtain ⟨I, hI⟩ := Topology.CWComplex.cellFrontier_subset_finite_openCell i.1 i.2
  have h := hI ⟨x.val, hx, rfl⟩
  simp only [mem_iUnion] at h
  obtain ⟨k, hk, j, _, hj⟩ := h
  exact ⟨⟨k,j⟩,hk,hj⟩

private theorem cellDisk_closed (X : BasedCW.{0}) (i : CellIndex X)
    (x : closedBall (0 : Fin i.1 → ℝ) 1) :
    ∃ j : CellIndex X, j.1 ≤ i.1 ∧ (cellDisk X i).map x ∈ cellInterior X j := by
  by_cases h : x.val ∈ ball 0 1
  · exact ⟨i, le_rfl, ⟨x.val,h,rfl⟩⟩
  · have hs : x.val ∈ sphere 0 1 :=
      mem_sphere.mpr (le_antisymm (mem_closedBall.mp x.property) (le_of_not_gt h))
    obtain ⟨j,hj,hmem⟩ := cellDisk_boundary X i x hs
    exact ⟨j,hj.le,hmem⟩

private def productDiskModel (X Y : BasedCW.{0}) (ij : CellIndex X × CellIndex Y) :
    CharacteristicDisk (ij.1.1 + ij.2.1) (cellInterior X ij.1 ×ˢ cellInterior Y ij.2) := by
  let d := cellDisk X ij.1
  let e := cellDisk Y ij.2
  let B := sumBallModel ij.1.1 ij.2.1
  let E := (Homeomorph.Set.prod _ _).trans
    ((ballInClosedBall ij.1.1).symm.prodCongr (ballInClosedBall ij.2.1).symm)
  refine ⟨(d.map.prodMap e.map).comp ⟨B.equiv,B.equiv.continuous⟩,
    B.interior.trans (E.trans ((d.interior.prodCongr e.interior).trans
      (Homeomorph.Set.prod _ _).symm)), ?_⟩
  intro x
  let z := B.equiv ⟨x.val, ball_subset_closedBall x.property⟩
  have hz := (B.interior_iff ⟨x.val, ball_subset_closedBall x.property⟩).mp x.property
  exact Prod.ext (d.interior_agrees ⟨z.1.val,hz.1⟩) (e.interior_agrees ⟨z.2.val,hz.2⟩)

private theorem productDisk_boundary (X Y : BasedCW.{0}) (ij : CellIndex X × CellIndex Y)
    (x : closedBall (0 : Fin (ij.1.1 + ij.2.1) → ℝ) 1) (hx : x.val ∈ sphere 0 1) :
    ∃ kl : CellIndex X × CellIndex Y, kl.1.1 + kl.2.1 < ij.1.1 + ij.2.1 ∧
      (productDiskModel X Y ij).map x ∈ cellInterior X kl.1 ×ˢ cellInterior Y kl.2 := by
  let B := sumBallModel ij.1.1 ij.2.1
  let z := B.equiv x
  have hn : ¬ (z.1.val ∈ ball 0 1 ∧ z.2.val ∈ ball 0 1) :=
    fun h => (mem_sphere.mp hx).not_lt (mem_ball.mp ((B.interior_iff x).mpr h))
  by_cases h₁ : z.1.val ∈ ball 0 1
  · have hs : z.2.val ∈ sphere 0 1 :=
      mem_sphere.mpr (le_antisymm (mem_closedBall.mp z.2.property)
        (le_of_not_gt (fun h₂ => hn ⟨h₁,h₂⟩)))
    obtain ⟨j,hj,hm⟩ := cellDisk_boundary Y ij.2 z.2 hs
    exact ⟨(ij.1,j), Nat.add_lt_add_left hj _, ⟨⟨z.1.val,h₁,rfl⟩,hm⟩⟩
  · have hs : z.1.val ∈ sphere 0 1 :=
      mem_sphere.mpr (le_antisymm (mem_closedBall.mp z.1.property) (le_of_not_gt h₁))
    obtain ⟨i,hi,hm⟩ := cellDisk_boundary X ij.1 z.1 hs
    obtain ⟨j,hj,hm'⟩ := cellDisk_closed Y ij.2 z.2
    exact ⟨(i,j), Nat.add_lt_add_of_lt_of_le hi hj, ⟨hm,hm'⟩⟩

private def productBasedCW (X Y : BasedCW.{0}) [CompactSpace X.toBasedSpace] [CompactSpace Y.toBasedSpace] :
    BasedCW.{0} := by
  letI := X.cells
  letI := Y.cells
  letI := X.hausdorff
  letI := Y.hausdorff
  letI := CellIndex_finite_of_compact X
  letI := CellIndex_finite_of_compact Y
  let U (i : CellIndex X × CellIndex Y) := cellInterior X i.1 ×ˢ cellInterior Y i.2
  let dz (i : CellIndex X × CellIndex Y) := i.1.1 + i.2.1
  have hdisj : Pairwise (Disjoint on U) := by
    intro a b hab
    by_cases h : a.1 = b.1
    · have h' : a.2 ≠ b.2 := fun h' => hab (Prod.ext h h')
      exact Set.disjoint_left.2 fun x hx hy =>
        (Set.disjoint_left.mp (Topology.CWComplex.disjoint_openCell_of_ne (C := (univ : Set Y.toBasedSpace)) h')) hx.2 hy.2
    · exact Set.disjoint_left.2 fun x hx hy =>
        (Set.disjoint_left.mp (Topology.CWComplex.disjoint_openCell_of_ne (C := (univ : Set X.toBasedSpace)) h)) hx.1 hy.1
  have hcover : (∅ : Set (X.toBasedSpace × Y.toBasedSpace)) ∪ ⋃ i, U i = univ := by
    ext x
    obtain ⟨i,hi⟩ := cellInterior_cover X x.1
    obtain ⟨j,hj⟩ := cellInterior_cover Y x.2
    exact iff_of_true (Or.inr (mem_iUnion.2 ⟨(i,j),hi,hj⟩)) trivial
  letI := finiteRelativeCWOfDisks dz U (productDiskModel X Y) isClosed_empty hdisj
      (fun i => disjoint_bot_right) hcover (by
        intro i x hx
        obtain ⟨j,hj,hm⟩ := productDisk_boundary X Y i x hx
        exact Or.inr (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨hj,hm⟩⟩))
  let C := Topology.RelCWComplex.toCWComplex (univ : Set (X.toBasedSpace × Y.toBasedSpace))
  have hT : T2Space (X.toBasedSpace × Y.toBasedSpace) := inferInstance
  refine ⟨based (X.toBasedSpace × Y.toBasedSpace) (X.point,Y.point), hT, C, ?_⟩
  obtain ⟨i, hi⟩ := X.pointCell
  obtain ⟨j, hj⟩ := Y.pointCell
  let k : CellIndex X × CellIndex Y := (⟨0,i⟩,⟨0,j⟩)
  refine ⟨⟨k,rfl⟩, ?_⟩
  change (X.point,Y.point) ∈ (productDiskModel X Y k).partialEquiv '' ball 0 1
  rw [CharacteristicDisk.image_ball]
  exact ⟨hi,hj⟩

end ProductCW

section ExteriorComparison

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Opposite
open Homology.Specs (Pair HCR reducedHC reducedCohomologyFunctor cohomologyFunctor
  relativeCohomologyFunctor cohomologyCross)
open P202Specs.GoodPairQuotient (quotientPair quotientPairMap quotientProjection)
open P202Specs.RelativeSingularChains (projection)
open P202.RelativeSingularChains (ordinary_negative)
open P202Specs.SingularChains (reducedFunctor ordinaryFunctor)
open P202Specs.CohomologyPairs (dualComplexFunctor)
open P202.AlexanderDuality (forgetAugmentation forgetAugmentation_projection
  forgetAugmentation_naturality)
open FieldProducts.Specs (forget)
open private forget_pullback from
  MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.CohomologyCrossProduct

private theorem relativeComparison_hom_eq (P : Pair.{0}) :
    (P202.GoodPairQuotient.relativeComparison F₂ P).hom =
      (P202.MayerVietoris.reducedOrdinaryRelativeIso F₂ P).hom := by
  apply HomologicalComplex.Hom.ext
  funext k
  cases k with
  | negSucc n =>
    exact (ordinary_negative F₂ F₂ P _ (by omega)).1.eq_of_tgt _ _
  | ofNat n =>
    apply (cancel_mono (P202Specs.RelativeSingularChains.ordinaryDegreeIso F₂ F₂ P n).hom).mp
    refine (P202.GoodPairQuotient.relativeComparison_coordinates F₂ P n).trans ?_
    change _ = ((_ ≫ (P202Specs.RelativeSingularChains.ordinaryDegreeIso F₂ F₂ P n).inv) ≫
      (P202Specs.RelativeSingularChains.ordinaryDegreeIso F₂ F₂ P n).hom)
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))).symm

private def pointRelativeMap (P : Pair.{0}) (k : ℤ) : HCR F₂ P k ⟶ reducedHC F₂ P.space k :=
  HomologicalComplex.homologyMap
    ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
      (projection (reducedFunctor F₂ F₂) P ≫
        (P202.GoodPairQuotient.relativeComparison F₂ P).hom).op) k

private theorem pointRelativeMap_eq (P : Pair.{0}) (k : ℕ) (v : HCR F₂ P k) :
    pointRelativeMap P k v = ordinaryToReduced P.space k (forget F₂ P k v) := by
  have h : projection (reducedFunctor F₂ F₂) P ≫
      (P202.GoodPairQuotient.relativeComparison F₂ P).hom =
      forgetAugmentation F₂ P.space ≫ projection (ordinaryFunctor F₂ F₂) P := by
    rw [relativeComparison_hom_eq]
    exact forgetAugmentation_projection F₂ P
  unfold pointRelativeMap
  rw [h, op_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryToReduced_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℤ)
    (v : Homology.Specs.HC F₂ Y k) :
    ((reducedCohomologyFunctor F₂ k).map f.op) (ordinaryToReduced Y k v) =
      ordinaryToReduced X k (((cohomologyFunctor F₂ k).map f.op) v) := by
  have h := congrArg (fun z => HomologicalComplex.homologyMap
    ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map z.op) k)
    (forgetAugmentation_naturality F₂ f)
  simp only [op_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp] at h
  exact congrArg (fun (f : Homology.Specs.HC F₂ Y k ⟶ reducedHC F₂ X k) => f v) h

private theorem pointRelativeMap_isIso (P : Pair.{0}) (k : ℤ)
    [Nonempty P.sub] [Subsingleton P.sub] : IsIso (pointRelativeMap P k) := by
  let f := projection (reducedFunctor F₂ F₂) P ≫
    (P202.GoodPairQuotient.relativeComparison F₂ P).hom
  haveI : IsIso (HomologicalComplex.homologyMap (projection (reducedFunctor F₂ F₂) P) k) :=
    P202.GoodPairQuotient.reduced_projection_isIso F₂ P
      (P202.PrismHomotopy.contractible F₂ F₂ P.sub) k
  haveI : IsIso (HomologicalComplex.homologyMap f k) := by
    unfold f
    rw [HomologicalComplex.homologyMap_comp]
    infer_instance
  let E := (asIso (HomologicalComplex.homologyMap f k)).toLinearEquiv
  let evS := LinearEquiv.ofBijective _
    (P202.UniversalCoefficients.evaluation_bijective F₂ ((reducedFunctor F₂ F₂).obj P.space) k)
  let evT := LinearEquiv.ofBijective _
    (P202.UniversalCoefficients.evaluation_bijective F₂ (P202Specs.RelativeSingularChains.ordinary F₂ F₂ P) k)
  let e := evT.trans (E.dualMap.trans evS.symm)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (pointRelativeMap P k).hom
  have he : (pointRelativeMap P k).hom = e.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply evS.injective
    apply LinearMap.ext
    intro z
    have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂ f LinearMap.id k x z
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
    change evS ((pointRelativeMap P k) x) z = evS (evS.symm (E.dualMap (evT x))) z
    rw [evS.apply_symm_apply]
    exact h
  rw [he]
  exact e.bijective

private theorem pointPairToReduced_surjective (X : BasedSpace.{0}) (k : ℕ) :
    Function.Surjective (MOClasses.Specs.pointPairToReduced X (k : ℤ)) := by
  let P := MOClasses.Specs.pointPair X
  letI : Nonempty P.sub := ⟨⟨X.point,rfl⟩⟩
  letI : Subsingleton P.sub := ⟨fun x y =>
    Subtype.ext (x.property.trans y.property.symm)⟩
  letI := pointRelativeMap_isIso P k
  exact (asIso (pointRelativeMap P k)).toLinearEquiv.surjective

private def exteriorQuotient (e : ExteriorProducts) (n m N L : ℕ) :
    (wedgePair (T n N) (T m L)).space ⟶ (StagePair n m N L).space :=
  let P := wedgePair (T n N) (T m L)
  quotientProjection P ≫ (@TopCat.isoOfHomeo (quotientPair P).space (StagePair n m N L).space
    (e.smashComparison n m N L)).hom

private theorem exteriorQuotient_cross (e : ExteriorProducts) (n m N L p q : ℕ)
    (a : HCR F₂ (MOClasses.Specs.pointPair (T n N)) p)
    (b : HCR F₂ (MOClasses.Specs.pointPair (T m L)) q) :
    ((reducedCohomologyFunctor F₂ (p + q : ℕ)).map (exteriorQuotient e n m N L).op)
      (e.cross n m N L p q (MOClasses.Specs.pointPairToReduced _ _ a)
        (MOClasses.Specs.pointPairToReduced _ _ b)) =
      ordinaryToReduced (wedgePair (T n N) (T m L)).space (p + q : ℕ)
        (cohomologyCross F₂ (T n N).space (T m L).space p q
          (forget F₂ (MOClasses.Specs.pointPair (T n N)) p a)
          (forget F₂ (MOClasses.Specs.pointPair (T m L)) q b)) := by
  obtain ⟨y,hy,hcross⟩ := e.normalized n m N L p q a b
  let P := wedgePair (T n N) (T m L)
  change _ = pointRelativeMap (quotientPair P) (p + q : ℕ) y at hy
  unfold exteriorQuotient
  dsimp only
  rw [op_comp, Functor.map_comp]
  let F := (reducedCohomologyFunctor F₂ (p + q : ℕ)).map (quotientProjection P).op
  refine (congrArg (fun x => F x) hy).trans ?_
  rw [pointRelativeMap_eq]
  refine (ordinaryToReduced_natural (quotientProjection P) (p+q : ℕ) _).trans ?_
  rw [← hcross]
  exact congrArg (fun z => ordinaryToReduced P.space (p+q : ℕ) z)
    (forget_pullback F₂ (quotientPairMap P) (p + q) y).symm

private abbrev OrdinaryAgreement (W : StableModel) (S : ShiftModel.{0})
    (c : ShiftedComparison S W.D)
    [∀ j, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j)]
    [DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)]
    [Algebra F₂ (OperationCoproduct.Specs.Total S W.D)]
    (onSpaces : ∀ X : TopCat.{0}, OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Coh X)) :=
  ∀ (X : BasedCW.{0}) (q p : ℕ) (a : OperationCoproduct.Specs.Grade S W.D p)
    (x : CohGrade X.space q),
    ∃ y : CohGrade X.space (q + p),
      onSpaces X.space (DirectSum.of _ p a) (cohOf X.space q x) = cohOf X.space (q + p) y ∧
        ordinaryToReduced X.space (q + p : ℕ) y =
          reducedOperation W S c X p q a (ordinaryToReduced X.space q x)

private def absolutePullback {X Y : TopCat.{0}} (f : X ⟶ Y) :
    Coh Y →ₗ[F₂] Coh X :=
  DirectSum.toModule F₂ _ _ fun q =>
    (cohOf X q).comp (((cohomologyFunctor F₂ (q : ℤ)).map f.op).hom)

private theorem absolutePullback_cohOf {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ)
    (x : CohGrade Y q) :
    absolutePullback f (cohOf Y q x) =
      cohOf X q (((cohomologyFunctor F₂ (q : ℤ)).map f.op) x) := by
  unfold absolutePullback cohOf
  rw [DirectSum.toModule_lof]
  rfl

private theorem ordinaryAction_pullback (W : StableModel) (S : ShiftModel.{0})
    (c : ShiftedComparison S W.D) (hc : Normalized c)
    [∀ j, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j)]
    [DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)]
    [Algebra F₂ (OperationCoproduct.Specs.Total S W.D)]
    (onSpaces : ∀ X : TopCat.{0}, OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Coh X))
    (hcompare : OrdinaryAgreement W S c onSpaces)
    {X Y : BasedCW.{0}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (p q : ℕ)
    (hq : 0 < q) (a : OperationCoproduct.Specs.Grade S W.D p) (x : CohGrade Y.space q) :
    onSpaces X.space (DirectSum.of _ p a)
      (absolutePullback (TopCat.ofHom f.hom) (cohOf Y.space q x)) =
      absolutePullback (TopCat.ofHom f.hom) (onSpaces Y.space (DirectSum.of _ p a) (cohOf Y.space q x)) := by
  let F : X.space ⟶ Y.space := TopCat.ofHom f.hom
  obtain ⟨aX, haX, hredX⟩ := hcompare X q p a (((cohomologyFunctor F₂ (q : ℤ)).map F.op) x)
  obtain ⟨aY, haY, hredY⟩ := hcompare Y q p a x
  change onSpaces X.space (DirectSum.of _ p a) (absolutePullback F (cohOf Y.space q x)) =
    absolutePullback F (onSpaces Y.space (DirectSum.of _ p a) (cohOf Y.space q x))
  rw [absolutePullback_cohOf F q x, haY, absolutePullback_cohOf F (q+p) aY]
  change onSpaces X.space (DirectSum.of _ p a) (cohOf X.space q _) = _
  rw [haX]
  congr 1
  let I := P202.AlexanderDuality.positiveReducedCohomologyIso F₂ X.space (q + p) (by omega)
  apply I.toLinearEquiv.injective
  change ordinaryToReduced X.space (q + p : ℕ) aX =
    ordinaryToReduced X.space (q + p : ℕ) (((cohomologyFunctor F₂ (q + p : ℕ)).map F.op) aY)
  refine hredX.trans ((congrArg (reducedOperation W S c X p q a)
    (ordinaryToReduced_natural F (q : ℤ) x).symm).trans ?_)
  exact (reducedOperation_natural W S c hc f p q a (ordinaryToReduced Y.space q x)).trans
    ((congrArg (fun z => pullback F₂ (q+p : ℕ) f z) hredY.symm).trans
      (ordinaryToReduced_natural F (q+p : ℕ) aY))

end ExteriorComparison
section CartanTransfer

variable {B M U V P Q : Type*} [Semiring B] [Bialgebra F₂ B]
  [AddCommGroup M] [Module F₂ M] [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup P] [Module F₂ P]
  [AddCommGroup Q] [Module F₂ Q]

private def coproductEnd (act₁ : B →ₐ[F₂] Module.End F₂ U)
    (act₂ : B →ₐ[F₂] Module.End F₂ V) (a : B ⊗[F₂] B) : Module.End F₂ (U ⊗[F₂] V) :=
  Module.endTensorEndAlgHom (R := F₂) (S := F₂) (A := F₂) (Algebra.TensorProduct.map act₁ act₂ a)

private theorem coproductEnd_tmul (act₁ : B →ₐ[F₂] Module.End F₂ U)
    (act₂ : B →ₐ[F₂] Module.End F₂ V) (a b : B) (u : U) (v : V) :
    coproductEnd act₁ act₂ (a ⊗ₜ[F₂] b) (u ⊗ₜ[F₂] v) =
      act₁ a u ⊗ₜ[F₂] act₂ b v := rfl

private theorem coproductEnd_natural (act : B →ₐ[F₂] Module.End F₂ M)
    (act₁ : B →ₐ[F₂] Module.End F₂ U) (act₂ : B →ₐ[F₂] Module.End F₂ V)
    (r₁ : M →ₗ[F₂] U) (r₂ : M →ₗ[F₂] V)
    (h₁ : ∀ a x, r₁ (act a x) = act₁ a (r₁ x))
    (h₂ : ∀ a x, r₂ (act a x) = act₂ a (r₂ x))
    (a : B ⊗[F₂] B) (x : M ⊗[F₂] M) :
    TensorProduct.map r₁ r₂ (coproductEnd act act a x) =
      coproductEnd act₁ act₂ a (TensorProduct.map r₁ r₂ x) := by
  induction a using TensorProduct.induction_on with
  | zero => simp [coproductEnd]
  | add a b ha hb =>
    unfold coproductEnd at *
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rw [coproductEnd_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        coproductEnd_tmul, h₁, h₂]

/-- The normalized product comparison transports the Cartan identity on
ordinary cohomology to the images of the two spectrum tensors. -/
private theorem cartan_transfer (act : B →ₐ[F₂] Module.End F₂ M)
    (act₁ : B →ₐ[F₂] Module.End F₂ U) (act₂ : B →ₐ[F₂] Module.End F₂ V)
    (actP : B →ₐ[F₂] Module.End F₂ P) (actQ : B →ₐ[F₂] Module.End F₂ Q)
    (δ : M →ₗ[F₂] M ⊗[F₂] M) (r₁ : M →ₗ[F₂] U) (r₂ : M →ₗ[F₂] V)
    (rP : M →ₗ[F₂] P) (f : P →ₗ[F₂] Q) (cross : U ⊗[F₂] V →ₗ[F₂] Q)
    (h₁ : ∀ a x, r₁ (act a x) = act₁ a (r₁ x))
    (h₂ : ∀ a x, r₂ (act a x) = act₂ a (r₂ x))
    (hP : ∀ a x, rP (act a x) = actP a (rP x))
    (hf : ∀ a x, f (actP a (rP x)) = actQ a (f (rP x)))
    (hδ : ∀ x, cross (TensorProduct.map r₁ r₂ (δ x)) = f (rP x))
    (hcartan : ∀ a z, actQ a (cross z) =
      cross (coproductEnd act₁ act₂ (Bialgebra.comulAlgHom F₂ B a) z))
    (a : B) (x : M) :
    cross (TensorProduct.map r₁ r₂ (δ (act a x))) =
      cross (TensorProduct.map r₁ r₂
        (coproductEnd act act (Bialgebra.comulAlgHom F₂ B a) (δ x))) := by
  rw [hδ, hP, hf, ← hδ, hcartan, coproductEnd_natural act act₁ act₂ r₁ r₂ h₁ h₂]

end CartanTransfer
section DetectCross

open scoped DirectSum TensorProduct
open P202Specs.AlexanderWhitney (productSpace)
open Homology.Specs (cohomologyCross)

set_option maxHeartbeats 1200000 in
private theorem cross_total_injective (X Y : TopCat.{0})
    (hfin : FieldProducts.Specs.FiniteFactor F₂ X Y)
    (cross : Coh X ⊗[F₂] Coh Y →ₗ[F₂] Coh (productSpace X Y))
    (hcross : ∀ p q x y, cross (cohOf X p x ⊗ₜ[F₂] cohOf Y q y) =
      cohOf (productSpace X Y) (p + q) (cohomologyCross F₂ X Y p q x y)) :
    Function.Injective cross := by
  classical
  let e (k : ℕ) := Classical.choose (FieldProducts.productKunneth F₂ X Y hfin k)
  let lift (k : ℕ) : FieldProducts.Specs.CohomologySum F₂ X Y k →ₗ[F₂] Coh X ⊗[F₂] Coh Y :=
    DirectSum.toModule F₂ _ _ fun i => TensorProduct.map (cohOf X i.val.1) (cohOf Y i.val.2)
  let inverse : Coh (productSpace X Y) →ₗ[F₂] Coh X ⊗[F₂] Coh Y :=
    DirectSum.toModule F₂ _ _ fun k => (lift k).comp (e k).symm.toLinearMap
  let D := TensorProduct.directSum F₂ F₂ (CohGrade X) (CohGrade Y)
  have h : (inverse.comp cross).comp D.symm.toLinearMap = D.symm.toLinearMap := by
    apply DirectSum.linearMap_ext
    rintro ⟨p,q⟩
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, D, TensorProduct.directSum_symm_lof_tmul]
    change inverse (cross (cohOf X p x ⊗ₜ[F₂] cohOf Y q y)) = _
    rw [hcross]
    let i : P202Specs.AlexanderWhitney.Diagonal (p+q) := ⟨(p,q),rfl⟩
    let z : FieldProducts.Specs.CohomologySum F₂ X Y (p+q) :=
      DirectSum.lof F₂ _ _ i (x ⊗ₜ[F₂] y)
    have he : e (p+q) z = cohomologyCross F₂ X Y p q x y :=
      Classical.choose_spec (FieldProducts.productKunneth F₂ X Y hfin (p+q)) i x y
    rw [← he]
    unfold inverse cohOf
    rw [DirectSum.toModule_lof]
    change lift (p+q) ((e (p+q)).symm (e (p+q) _)) = _
    rw [LinearEquiv.symm_apply_apply]
    unfold lift z
    rw [DirectSum.toModule_lof, TensorProduct.map_tmul]
    rfl
  have hi : Function.LeftInverse inverse cross := by
    intro x
    obtain ⟨z, rfl⟩ := D.symm.surjective x
    exact LinearMap.congr_fun h z
  intro x y hxy
  exact (hi x).symm.trans ((congrArg inverse hxy).trans (hi y))

private theorem tensor_components_detect {W : StableModel}
    (x y : Total W ⊗[F₂] Total W)
    (h : ∀ p q, TensorProduct.map (DirectSum.component F₂ ℕ (Grade W) p)
        (DirectSum.component F₂ ℕ (Grade W) q) x =
      TensorProduct.map (DirectSum.component F₂ ℕ (Grade W) p)
        (DirectSum.component F₂ ℕ (Grade W) q) y) : x = y := by
  classical
  let D := TensorProduct.directSum F₂ F₂ (Grade W) (Grade W)
  apply D.injective
  ext ⟨p,q⟩
  have hmap : (DirectSum.component F₂ _ _ (p,q)).comp D.toLinearMap =
      TensorProduct.map (DirectSum.component F₂ ℕ (Grade W) p)
        (DirectSum.component F₂ ℕ (Grade W) q) := by
    apply TensorProduct.ext'
    intro a b
    change D (a ⊗ₜ[F₂] b) (p,q) = a p ⊗ₜ[F₂] b q
    induction a using DirectSum.induction_on with
    | zero => simp
    | of i a =>
      induction b using DirectSum.induction_on with
      | zero => simp
      | of j b =>
        unfold D
        simp only [← DirectSum.lof_eq_of F₂, TensorProduct.directSum_lof_tmul_lof]
        by_cases hi : i = p
        · subst i
          by_cases hj : j = q
          · subst j
            simp only [DirectSum.lof_apply]
          · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hj, Prod.ext_iff]
        · simp [DirectSum.lof_eq_of, DirectSum.of_apply, hi, Prod.ext_iff]
      | add b c hb hc => simp [TensorProduct.tmul_add, hb, hc]
    | add a c ha hc => simp [TensorProduct.add_tmul, ha, hc]
  exact (LinearMap.congr_fun hmap x).trans ((h p q).trans (LinearMap.congr_fun hmap y).symm)

end DetectCross
section OrdinaryEvaluation

open Opposite
open Homology.Specs (cohomologyFunctor HC)
open Transgression.Specs (ordinaryToReduced)

private abbrev positiveCohomology (X : TopCat.{0}) (k : ℕ) (hk : 0 < k) :=
  (P202.AlexanderDuality.positiveReducedCohomologyIso F₂ X k hk).toLinearEquiv

private def ordinaryFiniteGrade (W : StableModel) (r : Restrictions W) (n N q : ℕ)
    (Y : BasedCW.{0}) (hY : Y.toBasedSpace = T n N) (hn : 0 < n) :
    Grade W q →ₗ[F₂] CohGrade Y.space (n + q) :=
  (positiveCohomology Y.space (n+q) (by omega)).symm.toLinearMap ∘ₗ
    (degreeCast Y.toBasedSpace (Nat.cast_add n q).symm ∘ₗ
      (eqToHom (congrArg (fun Z => Reduced Z ((n : ℤ)+q)) hY.symm)).hom ∘ₗ r.r n N q)

private theorem degreeCast_apply_eq (X : BasedSpace.{0}) {d k : ℤ} (h : d = k) (v : Reduced X d) :
    degreeCast X h v = cast (congrArg (fun j => ↥(Reduced X j)) h) v := by
  cases h
  rfl

private theorem ordinaryFiniteGrade_apply (W : StableModel) (r : Restrictions W) (n N q : ℕ)
    (Y : BasedCW.{0}) (hY : Y.toBasedSpace = T n N) (hn : 0 < n) (x : Grade W q) :
    ordinaryToReduced Y.space (n + q : ℕ) (ordinaryFiniteGrade W r n N q Y hY hn x) =
      transportReduced hY (n + q : ℕ) (evalFinite W r n N q x) := by
  let d : ℤ := (n : ℤ)+q
  let k : ℤ := (n+q : ℕ)
  let h : d = k := (Nat.cast_add n q).symm
  have aux {A B : BasedSpace.{0}} (hAB : A = B) {d k : ℤ} (h : d = k) (z : Reduced B d) :
      cast (congrArg (fun j => ↥(Reduced A j)) h)
        ((eqToHom (congrArg (fun Z => Reduced Z d) hAB.symm)).hom z) =
      transportReduced hAB k (cast (congrArg (fun j => ↥(Reduced B j)) h) z) := by
    cases hAB
    cases h
    rfl
  let v := (eqToHom (congrArg (fun Z => Reduced Z d) hY.symm)).hom (r.r n N q x)
  exact ((positiveCohomology Y.space (n+q) (by omega)).apply_symm_apply
    (degreeCast Y.toBasedSpace h v)).trans
      ((degreeCast_apply_eq Y.toBasedSpace h v).trans (aux hY h (r.r n N q x)))

set_option maxHeartbeats 700000 in
private theorem ordinaryFiniteGrade_injective (W : StableModel) (r : Restrictions W) (n N q : ℕ)
    (Y : BasedCW.{0}) (hY : Y.toBasedSpace = T n N) (hn : 0 < n)
    (h : Function.Injective (r.r n N q)) :
    Function.Injective (ordinaryFiniteGrade W r n N q Y hY hn) := by
  have hcast {A B : BasedSpace.{0}} (hh : A = B) (d : ℤ) :
      Function.Injective ((eqToHom (congrArg (fun Z => Reduced Z d) hh)).hom) := by
    cases hh
    exact Function.injective_id
  intro x y hxy
  apply h
  apply hcast hY.symm ((n : ℤ) + q)
  let hd : (n : ℤ) + q = (n+q : ℕ) := (Nat.cast_add n q).symm
  have hdeg {v w : Reduced Y.toBasedSpace ((n : ℤ)+q)}
      (hw : degreeCast Y.toBasedSpace hd v = degreeCast Y.toBasedSpace hd w) : v = w :=
    (Equiv.cast (congrArg (fun j => ↥(Reduced Y.toBasedSpace j)) hd)).injective
      ((degreeCast_apply_eq Y.toBasedSpace hd v).symm.trans
        (hw.trans (degreeCast_apply_eq Y.toBasedSpace hd w)))
  apply hdeg
  exact (positiveCohomology Y.space (n+q) (by omega)).symm.injective hxy

private def ordinaryFinite (W : StableModel) (r : Restrictions W) (n N : ℕ)
    (Y : BasedCW.{0}) (hY : Y.toBasedSpace = T n N) (hn : 0 < n) :
    Total W →ₗ[F₂] Coh Y.space :=
  DirectSum.toModule F₂ _ _ fun q =>
    (cohOf Y.space (n+q)).comp (ordinaryFiniteGrade W r n N q Y hY hn)

private theorem ordinaryFinite_incl (W : StableModel) (r : Restrictions W) (n N : ℕ)
    (Y : BasedCW.{0}) (hY : Y.toBasedSpace = T n N) (hn : 0 < n) (q : ℕ) (x : Grade W q) :
    ordinaryFinite W r n N Y hY hn (incl W q x) =
      cohOf Y.space (n+q) (ordinaryFiniteGrade W r n N q Y hY hn x) := by
  unfold ordinaryFinite incl
  rw [DirectSum.toModule_lof]
  rfl

private theorem ordinaryToReduced_cast (X : TopCat.{0}) {d k : ℕ}
    (h : d = k) (x : CohGrade X d) :
    ordinaryToReduced X k (cast (congrArg (CohGrade X) h) x) =
      cast (congrArg (fun j : ℕ => ↥(Homology.Specs.reducedHC F₂ X j)) h)
        (ordinaryToReduced X d x) := by
  cases h
  rfl

private theorem cohOf_cast (X : TopCat.{0}) {d k : ℕ}
    (h : d = k) (x : CohGrade X d) :
    cohOf X k (cast (congrArg (CohGrade X) h) x) = cohOf X d x := by
  cases h
  rfl

private theorem ordinaryFinite_action_of (W : StableModel) (r : Restrictions W) (S : ShiftModel.{0})
    (c : ShiftedComparison S W.D) (hc : Normalized c)
    [∀ j, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j)]
    [DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)]
    [Algebra F₂ (OperationCoproduct.Specs.Total S W.D)]
    (onSpaces : ∀ X : TopCat.{0}, OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Coh X))
    (hcompare : OrdinaryAgreement W S c onSpaces)
    (n N : ℕ) (Y : BasedCW.{0}) (hY : Y.toBasedSpace = T n N) (hn : 0 < n)
    (p q : ℕ) (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q) :
    ordinaryFinite W r n N Y hY hn (incl W (p+q) (stableOperation W S p q a x)) =
      onSpaces Y.space (DirectSum.of _ p a)
        (ordinaryFinite W r n N Y hY hn (incl W q x)) := by
  rw [ordinaryFinite_incl, ordinaryFinite_incl]
  obtain ⟨y, hy, hred⟩ := hcompare Y (n+q) p a (ordinaryFiniteGrade W r n N q Y hY hn x)
  rw [hy]
  let z := ordinaryFiniteGrade W r n N (p+q) Y hY hn (stableOperation W S p q a x)
  have hh : n + (p+q) = (n+q)+p := by omega
  have he : cast (congrArg (CohGrade Y.space) hh) z = y := by
    apply (positiveCohomology Y.space ((n+q)+p) (by omega)).injective
    change ordinaryToReduced Y.space ((n+q)+p : ℕ) (cast (congrArg (CohGrade Y.space) hh) z) =
      ordinaryToReduced Y.space ((n+q)+p : ℕ) y
    refine (ordinaryToReduced_cast Y.space hh z).trans ?_
    have hz := ordinaryFiniteGrade_apply W r n N (p+q) Y hY hn (stableOperation W S p q a x)
    have hx := ordinaryFiniteGrade_apply W r n N q Y hY hn x
    exact (congrArg (cast (congrArg (fun j : ℕ => ↥(Reduced Y.toBasedSpace j)) hh)) hz).trans
      ((evalFinite_action W r S c hc n N Y hY p q a x).trans
        ((congrArg (reducedOperation W S c Y p (n+q) a) hx.symm).trans hred.symm))
  exact (cohOf_cast Y.space hh z).symm.trans (congrArg (cohOf Y.space ((n+q)+p)) he)

end OrdinaryEvaluation
/-- The stable range for the tensor comparison also detects single classes:
a class killed by the left restriction has its tensor square killed. -/
private theorem restriction_injective_of_tensor_comparison {W : StableModel}
    (r : Restrictions W) (e : ExteriorProducts) (q n m N L : ℕ)
    (hi : Function.Injective (comparison r e (q + q) n m N L)) :
    Function.Injective (r.r n N q) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hne
  let i : P202Specs.AlexanderWhitney.Diagonal (q + q) := ⟨(q, q), rfl⟩
  let j : (Grade W q ⊗[F₂] Grade W q) →ₗ[F₂] TensorDegree W (q + q) :=
    DirectSum.lof F₂ _ (fun i => Grade W i.val.1 ⊗[F₂] Grade W i.val.2) i
  have hz : comparison r e (q + q) n m N L (j (x ⊗ₜ[F₂] x)) = 0 := by
    unfold comparison
    dsimp only [j]
    rw [DirectSum.toModule_lof]
    simp [i, hx]
  have ht : x ⊗ₜ[F₂] x = 0 := by
    apply (DirectSum.of_injective (β := fun (i : P202Specs.AlexanderWhitney.Diagonal (q + q)) =>
      Grade W i.val.1 ⊗[F₂] Grade W i.val.2) i)
    change j (x ⊗ₜ[F₂] x) = j 0
    rw [map_zero]
    exact hi (hz.trans (map_zero _).symm)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (V := Grade W q) F₂ hne
  have hzero := congrArg (TensorProduct.map f (LinearMap.id : Grade W q →ₗ[F₂] Grade W q)) ht
  simp only [TensorProduct.map_tmul, hf, LinearMap.id_apply, map_zero] at hzero
  exact hne (by simpa using congrArg (TensorProduct.lid F₂ (Grade W q)) hzero)

section StageCartan

open private finiteThom_compact from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

set_option backward.isDefEq.respectTransparency false

open Opposite
open Homology.Specs (cohomologyCross cohomologyFunctor reducedCohomologyFunctor)
open P202Specs.AlexanderWhitney (Diagonal productSpace)

private abbrev onBasedSpace (Y : BasedCW.{0}) (X : BasedSpace.{0}) (h : Y.toBasedSpace = X) : BasedCW.{0} :=
  { toBasedSpace := X
    hausdorff := h ▸ Y.hausdorff
    cells := by cases h; exact Y.cells
    pointCell := by cases h; exact Y.pointCell }

private abbrev stageCW (hCW : FiniteStages.Expected.finiteBasedCW) (n N : ℕ) : BasedCW.{0} :=
  onBasedSpace (hCW n N).choose (T n N) (hCW n N).choose_spec.1

private theorem finiteFactor_stage (hCW : FiniteStages.Expected.finiteBasedCW) (n m N L : ℕ) :
    FieldProducts.Specs.FiniteFactor F₂ (T n N).space (T m L).space := by
  obtain ⟨X, hx, hf⟩ := hCW n N
  rw [← hx]
  refine Or.inl fun i => ?_
  letI := JointGeometry.SpaceCofibers.cwStructure X
  letI : Finite (P202.Cellular.Cell X.toBasedSpace i) := hf i
  exact P202.Homology.EulerPoincare.singularFinite X.toBasedSpace F₂

private def stageProductCW (hCW : FiniteStages.Expected.finiteBasedCW) (n m N L : ℕ) :
    BasedCW.{0} := by
  haveI : CompactSpace (stageCW hCW n N).toBasedSpace := finiteThom_compact n N
  haveI : CompactSpace (stageCW hCW m L).toBasedSpace := finiteThom_compact m L
  exact productBasedCW (stageCW hCW n N) (stageCW hCW m L)

private def basedExteriorQuotient (hCW : FiniteStages.Expected.finiteBasedCW)
    (e : ExteriorProducts) (n m N L : ℕ) :
    BasedMap (stageProductCW hCW n m N L).toBasedSpace (StagePair n m N L) :=
  ⟨(exteriorQuotient e n m N L).hom, e.onPairs n m N L ((T n N).point,(T m L).point)⟩

private theorem comparison_on_tmul {W : StableModel} (r : Restrictions W)
    (e : ExteriorProducts) (n m N L q : ℕ) (i : Diagonal q)
    (x : Grade W i.val.1) (y : Grade W i.val.2) :
    comparison r e q n m N L (DirectSum.lof F₂ _ _ i (x ⊗ₜ[F₂] y)) =
      cast (congrArg (fun k : ℕ => ↥(Reduced (StagePair n m N L) k))
          (by have := i.property; omega : (n+i.val.1)+(m+i.val.2) = n+m+q))
        (e.cross n m N L (n+i.val.1) (m+i.val.2)
          (evalFinite W r n N i.val.1 x) (evalFinite W r m L i.val.2 y)) := by
  unfold comparison
  rw [DirectSum.toModule_lof]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul, degreeCast_apply_eq]
  rfl

private theorem exteriorQuotient_cross_positive (e : ExteriorProducts) (n m N L p q : ℕ)
    (hp : 0 < p) (hq : 0 < q) (x : CohGrade (T n N).space p) (y : CohGrade (T m L).space q) :
    ((reducedCohomologyFunctor F₂ (p + q : ℕ)).map (exteriorQuotient e n m N L).op)
      (e.cross n m N L p q (ordinaryToReduced (T n N).space p x)
        (ordinaryToReduced (T m L).space q y)) =
      ordinaryToReduced (wedgePair (T n N) (T m L)).space (p + q : ℕ)
        (cohomologyCross F₂ (T n N).space (T m L).space p q x y) := by
  obtain ⟨a, ha⟩ := pointPairToReduced_surjective (T n N) p
    (ordinaryToReduced (T n N).space p x)
  obtain ⟨b, hb⟩ := pointPairToReduced_surjective (T m L) q
    (ordinaryToReduced (T m L).space q y)
  have ha' : FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T n N)) p a = x := by
    apply (positiveCohomology (T n N).space p hp).injective
    exact (pointRelativeMap_eq (MOClasses.Specs.pointPair (T n N)) p a).symm.trans ha
  have hb' : FieldProducts.Specs.forget F₂ (MOClasses.Specs.pointPair (T m L)) q b = y := by
    apply (positiveCohomology (T m L).space q hq).injective
    exact (pointRelativeMap_eq (MOClasses.Specs.pointPair (T m L)) q b).symm.trans hb
  rw [← ha, ← hb, exteriorQuotient_cross, ha', hb']

private theorem reducedPullback_nat_cast {X Y : TopCat.{0}} (f : X ⟶ Y) {d k : ℕ}
    (h : d = k) (z : Homology.Specs.reducedHC F₂ Y d) :
    ((reducedCohomologyFunctor F₂ (k : ℤ)).map f.op)
      (cast (congrArg (fun j : ℕ => ↥(Homology.Specs.reducedHC F₂ Y j)) h) z) =
      cast (congrArg (fun j : ℕ => ↥(Homology.Specs.reducedHC F₂ X j)) h)
        (((reducedCohomologyFunctor F₂ (d : ℤ)).map f.op) z) := by
  cases h
  rfl

private theorem ordinaryFiniteGrade_stage_reduced (W : StableModel) (r : Restrictions W)
    (hCW : FiniteStages.Expected.finiteBasedCW) (n N q : ℕ) (hn : 0 < n) (x : Grade W q) :
    ordinaryToReduced (T n N).space (n+q : ℕ) (ordinaryFiniteGrade W r n N q
      (stageCW hCW n N) rfl hn x) = evalFinite W r n N q x :=
  ordinaryFiniteGrade_apply W r n N q (stageCW hCW n N) rfl hn x

private theorem comparison_in_product {W : StableModel} (r : Restrictions W)
    (e : ExteriorProducts) (hCW : FiniteStages.Expected.finiteBasedCW)
    (n m N L q : ℕ) (hn : 0 < n) (hm : 0 < m)
    (cross : Coh (T n N).space ⊗[F₂] Coh (T m L).space →ₗ[F₂]
      Coh (productSpace (T n N).space (T m L).space))
    (hcross : ∀ p q x y, cross (cohOf _ p x ⊗ₜ[F₂] cohOf _ q y) =
      cohOf _ (p + q) (cohomologyCross F₂ (T n N).space (T m L).space p q x y))
    (z : TensorDegree W q) :
    cross (TensorProduct.map (ordinaryFinite W r n N (stageCW hCW n N) rfl hn)
      (ordinaryFinite W r m L (stageCW hCW m L) rfl hm) (inclTensor W q z)) =
      cohOf _ (n+m+q)
        ((positiveCohomology (wedgePair (T n N) (T m L)).space (n+m+q) (by omega)).symm
          (((reducedCohomologyFunctor F₂ (n+m+q : ℕ)).map (exteriorQuotient e n m N L).op)
            (comparison r e q n m N L z))) := by
  let X := stageCW hCW n N
  let Y := stageCW hCW m L
  let P := (wedgePair (T n N) (T m L)).space
  let k := n + m + q
  let f := exteriorQuotient e n m N L
  let E := positiveCohomology P k (by dsimp [k]; omega)
  let F := cross.comp ((TensorProduct.map (ordinaryFinite W r n N X rfl hn)
    (ordinaryFinite W r m L Y rfl hm)).comp (inclTensor W q))
  let G := (cohOf P k).comp (E.symm.toLinearMap.comp
    ((((reducedCohomologyFunctor F₂ (k : ℤ)).map f.op).hom).comp (comparison r e q n m N L)))
  suffices he : F = G from LinearMap.congr_fun he z
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  intro x y
  have hd : (n+i.val.1)+(m+i.val.2) = k := by dsimp [k]; have := i.property; omega
  let a := ordinaryFiniteGrade W r n N i.val.1 X rfl hn x
  let b := ordinaryFiniteGrade W r m L i.val.2 Y rfl hm y
  change cross (TensorProduct.map _ _ (inclTensor W q (DirectSum.lof F₂ _ _ i (x ⊗ₜ[F₂] y)))) = _
  rw [show inclTensor W q (DirectSum.lof F₂ _ _ i (x ⊗ₜ[F₂] y)) =
      (incl W i.val.1 x ⊗ₜ[F₂] incl W i.val.2 y) by
        unfold inclTensor
        rw [DirectSum.toModule_lof]; rfl,
    TensorProduct.map_tmul]
  erw [ordinaryFinite_incl W r n N X rfl hn i.val.1 x,
    ordinaryFinite_incl W r m L Y rfl hm i.val.2 y, hcross]
  change cohOf P _ (cohomologyCross F₂ _ _ _ _ a b) =
    cohOf P k (E.symm (((reducedCohomologyFunctor F₂ (k : ℤ)).map f.op)
      (comparison r e q n m N L (DirectSum.lof F₂ _ _ i (x ⊗ₜ[F₂] y)))))
  rw [← cohOf_cast P hd]
  congr 1
  apply E.injective
  rw [LinearEquiv.apply_symm_apply, comparison_on_tmul, reducedPullback_nat_cast]
  change ordinaryToReduced P (k : ℤ) _ = _
  rw [ordinaryToReduced_cast P hd, ← ordinaryFiniteGrade_stage_reduced W r hCW n N _ hn x,
    ← ordinaryFiniteGrade_stage_reduced W r hCW m L _ hm y]
  exact congrArg (cast (congrArg (fun j : ℕ => ↥(Homology.Specs.reducedHC F₂ P j)) hd))
    (exteriorQuotient_cross_positive e n m N L _ _ (by omega) (by omega) a b).symm
  all_goals exact hd

private theorem ordinaryFinite_action (W : StableModel) (r : Restrictions W) (S : ShiftModel.{0})
    (c : ShiftedComparison S W.D) (hc : Normalized c)
    [∀ j, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j)]
    [DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)]
    [Algebra F₂ (OperationCoproduct.Specs.Total S W.D)]
    (onSpaces : ∀ X : TopCat.{0}, OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Coh X))
    (hcompare : OrdinaryAgreement W S c onSpaces)
    (act : OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Total W))
    (ha : ∀ p q (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q),
      act (DirectSum.of _ p a) (incl W q x) = incl W (p+q) (stableOperation W S p q a x))
    (n N : ℕ) (Y : BasedCW.{0}) (hY : Y.toBasedSpace = T n N) (hn : 0 < n) :
    ∀ a x, ordinaryFinite W r n N Y hY hn (act a x) =
      onSpaces Y.space a (ordinaryFinite W r n N Y hY hn x) := by
  intro a
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => intro x; simp [map_add, ha, hb]
  | of p a =>
    have he : (ordinaryFinite W r n N Y hY hn).comp (act (DirectSum.of _ p a)) =
        (onSpaces Y.space (DirectSum.of _ p a)).comp (ordinaryFinite W r n N Y hY hn) := by
      apply DirectSum.linearMap_ext
      intro q
      apply LinearMap.ext
      intro x
      change ordinaryFinite W r n N Y hY hn (act (DirectSum.of _ p a) (incl W q x)) = _
      rw [ha]
      exact ordinaryFinite_action_of W r S c hc onSpaces hcompare n N Y hY hn p q a x
    exact LinearMap.congr_fun he

private def blockAfterQuotient {W : StableModel} {r : Restrictions W}
    (hCW : FiniteStages.Expected.finiteBasedCW) (β : BlockStages W r)
    (e : ExteriorProducts) (n m N L : ℕ) :
    BasedMap (stageProductCW hCW n m N L).toBasedSpace (T (n+m) (N+L)) :=
  (β.β n m N L).comp (basedExteriorQuotient hCW e n m N L)

private theorem pullback_block_evaluation {W : StableModel} {r : Restrictions W}
    (hCW : FiniteStages.Expected.finiteBasedCW) (β : BlockStages W r) (e : ExteriorProducts)
    (n m N L q : ℕ) (hn : 0 < n) (x : Grade W q) :
    ((cohomologyFunctor F₂ (n+m+q : ℕ)).map (TopCat.ofHom
      (blockAfterQuotient hCW β e n m N L).hom).op)
      (ordinaryFiniteGrade W r (n+m) (N+L) q (stageCW hCW (n+m) (N+L)) rfl (by omega) x) =
    (positiveCohomology (stageProductCW hCW n m N L).space (n+m+q) (by omega)).symm
      (((reducedCohomologyFunctor F₂ (n+m+q : ℕ)).map (exteriorQuotient e n m N L).op)
        (blockPullback r β.β q n m N L x)) := by
  let E := positiveCohomology (stageProductCW hCW n m N L).space (n+m+q) (by omega)
  apply E.injective
  change ordinaryToReduced _ (n+m+q : ℕ) _ = E (E.symm _)
  rw [LinearEquiv.apply_symm_apply]
  refine (ordinaryToReduced_natural (TopCat.ofHom (blockAfterQuotient hCW β e n m N L).hom)
    (n+m+q : ℕ) _).symm.trans ?_
  erw [ordinaryFiniteGrade_stage_reduced W r hCW (n+m) (N+L) q (by omega) x]
  let βtop : (StagePair n m N L).space ⟶ (T (n+m) (N+L)).space :=
    ConcreteCategory.ofHom (C := TopCat) (β.β n m N L).hom
  have hf : TopCat.ofHom (blockAfterQuotient hCW β e n m N L).hom =
      exteriorQuotient e n m N L ≫ βtop := rfl
  rw [hf, op_comp, Functor.map_comp]
  apply congrArg (fun z => ((reducedCohomologyFunctor F₂ (n+m+q : ℕ)).map
    (exteriorQuotient e n m N L).op) z)
  unfold blockPullback evalFinite
  rw [degreeCast_apply_eq]
  rfl

private theorem block_normalization_in_product {W : StableModel} {r : Restrictions W}
    (e : ExteriorProducts) (hCW : FiniteStages.Expected.finiteBasedCW) (β : BlockStages W r)
    (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (hΔ : NormalizedDiagonal r e β Δ)
    (δ : Total W →ₗ[F₂] Total W ⊗[F₂] Total W)
    (hδ : ∀ q x, δ (incl W q x) = inclTensor W q (Δ q x))
    (n m N L : ℕ) (hn : 0 < n) (hm : 0 < m)
    (cross : Coh (T n N).space ⊗[F₂] Coh (T m L).space →ₗ[F₂]
      Coh (productSpace (T n N).space (T m L).space))
    (hcross : ∀ p q x y, cross (cohOf _ p x ⊗ₜ[F₂] cohOf _ q y) =
      cohOf _ (p + q) (cohomologyCross F₂ (T n N).space (T m L).space p q x y)) :
    ∀ x, cross (TensorProduct.map (ordinaryFinite W r n N (stageCW hCW n N) rfl hn)
        (ordinaryFinite W r m L (stageCW hCW m L) rfl hm) (δ x)) =
      absolutePullback (TopCat.ofHom (blockAfterQuotient hCW β e n m N L).hom)
        (ordinaryFinite W r (n+m) (N+L) (stageCW hCW (n+m) (N+L)) rfl (by omega) x) := by
  let R := TensorProduct.map (ordinaryFinite W r n N (stageCW hCW n N) rfl hn)
    (ordinaryFinite W r m L (stageCW hCW m L) rfl hm)
  let F := absolutePullback (TopCat.ofHom (blockAfterQuotient hCW β e n m N L).hom)
  let rp := ordinaryFinite W r (n+m) (N+L) (stageCW hCW (n+m) (N+L)) rfl (by omega)
  suffices H : cross.comp (R.comp δ) = F.comp rp from fun x => LinearMap.congr_fun H x
  apply DirectSum.linearMap_ext
  intro q
  apply LinearMap.ext
  intro x
  change cross (R (δ (incl W q x))) = F (rp (incl W q x))
  rw [hδ]
  refine (comparison_in_product r e hCW n m N L q hn hm cross hcross (Δ q x)).trans ?_
  rw [hΔ q x n m N L]
  unfold rp F
  rw [ordinaryFinite_incl]
  erw [absolutePullback_cohOf]
  exact congrArg (cohOf _ (n+m+q)) (pullback_block_evaluation hCW β e n m N L q hn x).symm

private theorem ordinaryFinite_component (W : StableModel) (r : Restrictions W) (n N p : ℕ)
    (Y : BasedCW.{0}) (hY : Y.toBasedSpace = T n N) (hn : 0 < n) :
    (DirectSum.component F₂ ℕ (CohGrade Y.space) (n+p)).comp (ordinaryFinite W r n N Y hY hn) =
      (ordinaryFiniteGrade W r n N p Y hY hn).comp (DirectSum.component F₂ ℕ (Grade W) p) := by
  classical
  apply DirectSum.linearMap_ext
  intro q
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  change (DirectSum.component F₂ ℕ (CohGrade Y.space) (n+p)) (ordinaryFinite W r n N Y hY hn
    (incl W q x)) = _
  rw [ordinaryFinite_incl]
  by_cases h : q = p
  · subst q
    unfold cohOf
    rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
  · have h' : n + q ≠ n + p := fun j => h (Nat.add_left_cancel j)
    unfold cohOf
    erw [← DirectSum.lof_eq_of F₂, DirectSum.component.of, DirectSum.component.of]
    simp [h]

private theorem tensor_map_injective_F₂ {A : Type*} {B : Type*} {C : Type*} {D : Type*}
    [AddCommGroup A] [Module F₂ A] [AddCommGroup B] [Module F₂ B]
    [AddCommGroup C] [Module F₂ C] [AddCommGroup D] [Module F₂ D]
    (f : A →ₗ[F₂] C) (g : B →ₗ[F₂] D) (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨g', hg'⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  have h : (TensorProduct.map f' g').comp (TensorProduct.map f g) = LinearMap.id := by
    rw [← TensorProduct.map_comp, hf', hg', TensorProduct.map_id]
  exact fun x y hxy =>
    ((LinearMap.congr_fun h x).symm.trans (congrArg (TensorProduct.map f' g') hxy)).trans
      (LinearMap.congr_fun h y)

set_option maxHeartbeats 1200000 in
private theorem ordinaryFinite_detects_tensors {W : StableModel} (r : Restrictions W)
    (e : ExteriorProducts) (hr : InStableRange r e)
    (hCW : FiniteStages.Expected.finiteBasedCW)
    (x y : Total W ⊗[F₂] Total W)
    (h : ∀ n N (hn : 0 < n),
      let f := ordinaryFinite W r n N (stageCW hCW n N) rfl hn
      TensorProduct.map f f x = TensorProduct.map f f y) : x = y := by
  classical
  apply tensor_components_detect x y
  intro p q
  obtain ⟨kp, hp⟩ := hr (p+p)
  obtain ⟨kq, hq⟩ := hr (q+q)
  let n := max kp kq + 1
  obtain ⟨Np, Lp, hp⟩ := hp n n (by dsimp [n]; omega) (by dsimp [n]; omega)
  obtain ⟨Nq, Lq, hq⟩ := hq n n (by dsimp [n]; omega) (by dsimp [n]; omega)
  let N := max (max Np Lp) (max Nq Lq)
  let Y := stageCW hCW n N
  have hn : 0 < n := by dsimp [n]; omega
  have hfp := ordinaryFiniteGrade_injective W r n N p Y rfl hn
    (restriction_injective_of_tensor_comparison r e p n n N N
      (hp N N (by dsimp [N]; omega) (by dsimp [N]; omega)).injective)
  have hfq := ordinaryFiniteGrade_injective W r n N q Y rfl hn
    (restriction_injective_of_tensor_comparison r e q n n N N
      (hq N N (by dsimp [N]; omega) (by dsimp [N]; omega)).injective)
  apply tensor_map_injective_F₂ _ _ hfp hfq
  let P₁ := DirectSum.component F₂ ℕ (CohGrade Y.space) (n+p)
  let P₂ := DirectSum.component F₂ ℕ (CohGrade Y.space) (n+q)
  let R := ordinaryFinite W r n N Y rfl hn
  have he := congrArg (TensorProduct.map P₁ P₂) (h n N hn)
  change TensorProduct.map P₁ P₂ (TensorProduct.map R R x) =
    TensorProduct.map P₁ P₂ (TensorProduct.map R R y) at he
  rw [TensorProduct.map_map P₁ P₂ R R, TensorProduct.map_map P₁ P₂ R R] at he
  unfold P₁ P₂ R at he
  erw [ordinaryFinite_component, ordinaryFinite_component] at he
  exact (TensorProduct.map_map _ _ _ _ x).trans
    (he.trans (TensorProduct.map_map _ _ _ _ y).symm)

private theorem ordinaryAction_extend (W : StableModel) (S : ShiftModel.{0})
    [∀ j, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j)]
    [DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)]
    [Algebra F₂ (OperationCoproduct.Specs.Total S W.D)]
    {X Y : TopCat.{0}}
    (actX : OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Coh X))
    (actY : OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Coh Y))
    (R : Total W →ₗ[F₂] Coh X) (f : Coh X →ₗ[F₂] Coh Y)
    (h : ∀ p q (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q),
      f (actX (DirectSum.of _ p a) (R (incl W q x))) =
        actY (DirectSum.of _ p a) (f (R (incl W q x)))) :
    ∀ a x, f (actX a (R x)) = actY a (f (R x)) := by
  intro a
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => intro x; simp [map_add, ha, hb]
  | of p a =>
    have he : f.comp ((actX (DirectSum.of _ p a)).comp R) =
        (actY (DirectSum.of _ p a)).comp (f.comp R) := by
      apply DirectSum.linearMap_ext
      intro q
      exact LinearMap.ext (h p q a)
    exact LinearMap.congr_fun he

private theorem ordinaryAction_on_evaluation (W : StableModel) (S : ShiftModel.{0})
    (c : ShiftedComparison S W.D) (hc : Normalized c)
    [∀ j, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j)]
    [DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)]
    [Algebra F₂ (OperationCoproduct.Specs.Total S W.D)]
    (onSpaces : ∀ X : TopCat.{0}, OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Coh X))
    (hcompare : OrdinaryAgreement W S c onSpaces)
    {X P : BasedCW.{0}} (f : BasedMap P.toBasedSpace X.toBasedSpace)
    (R : Total W →ₗ[F₂] Coh X.space) (n : ℕ) (hn : 0 < n)
    (eval : ∀ q, Grade W q → CohGrade X.space (n+q))
    (hR : ∀ q x, R (incl W q x) = cohOf X.space (n+q) (eval q x)) :
    ∀ a x, absolutePullback (TopCat.ofHom f.hom) (onSpaces X.space a (R x)) =
      onSpaces P.space a (absolutePullback (TopCat.ofHom f.hom) (R x)) :=
  ordinaryAction_extend W S (onSpaces X.space) (onSpaces P.space) R
    (absolutePullback (TopCat.ofHom f.hom)) (fun p q a x =>
      (congrArg (fun z => absolutePullback (TopCat.ofHom f.hom)
        (onSpaces X.space (DirectSum.of _ p a) z)) (hR q x)).trans
        ((ordinaryAction_pullback W S c hc onSpaces hcompare f p (n+q)
          (by omega) a (eval q x)).symm.trans
          (congrArg (fun z => onSpaces P.space (DirectSum.of _ p a)
            (absolutePullback (TopCat.ofHom f.hom) z)) (hR q x).symm)))

set_option maxHeartbeats 1000000 in
private theorem block_cartan {W : StableModel} {r : Restrictions W}
    (e : ExteriorProducts) (hCW : FiniteStages.Expected.finiteBasedCW) (β : BlockStages W r)
    (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (hΔ : NormalizedDiagonal r e β Δ) (hr : InStableRange r e)
    (δ : Total W →ₗ[F₂] Total W ⊗[F₂] Total W)
    (hδ : ∀ q x, δ (incl W q x) = inclTensor W q (Δ q x))
    (S : ShiftModel.{0}) (c : ShiftedComparison S W.D) (hc : Normalized c)
    [∀ j, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j)]
    [DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)]
    [Bialgebra F₂ (OperationCoproduct.Specs.Total S W.D)]
    (onSpaces : ∀ X : TopCat.{0}, OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Coh X))
    (hcompare : OrdinaryAgreement W S c onSpaces)
    (act : OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Total W))
    (ha : ∀ p q (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q),
      act (DirectSum.of _ p a) (incl W q x) = incl W (p+q) (stableOperation W S p q a x))
    (cross : ∀ X Y : TopCat.{0}, Coh X ⊗[F₂] Coh Y →ₗ[F₂] Coh (productSpace X Y))
    (hcross : ∀ X Y p q x y, cross X Y (cohOf X p x ⊗ₜ[F₂] cohOf Y q y) =
      cohOf (productSpace X Y) (p + q) (cohomologyCross F₂ X Y p q x y))
    (hcartan : ∀ X Y a z, onSpaces (productSpace X Y) a (cross X Y z) =
      cross X Y (OperationCoproduct.Specs.tensorAction onSpaces X Y (Bialgebra.comulAlgHom F₂ _ a) z)) :
    ∀ a x, δ (act a x) = coproductEnd act act (Bialgebra.comulAlgHom F₂ _ a) (δ x) := by
  intro a x
  apply ordinaryFinite_detects_tensors r e hr hCW
  intro n N hn
  let X := stageCW hCW n N
  let B := stageCW hCW (n+n) (N+N)
  let P := stageProductCW hCW n n N N
  let R := ordinaryFinite W r n N X rfl hn
  let RB := ordinaryFinite W r (n+n) (N+N) B rfl (by omega)
  let bmap : BasedMap P.toBasedSpace B.toBasedSpace := blockAfterQuotient hCW β e n n N N
  let f := absolutePullback (TopCat.ofHom bmap.hom)
  have hi := cross_total_injective X.space X.space (finiteFactor_stage hCW n n N N)
    (cross X.space X.space) (hcross X.space X.space)
  apply hi
  have hR := ordinaryFinite_action W r S c hc onSpaces hcompare act ha n N X rfl hn
  have hRB := ordinaryFinite_action W r S c hc onSpaces hcompare act ha (n+n) (N+N) B rfl (by omega)
  have hf := ordinaryAction_on_evaluation W S c hc onSpaces hcompare bmap RB (n+n) (by omega)
      (fun q x => ordinaryFiniteGrade W r (n+n) (N+N) q B rfl (by omega) x)
      (ordinaryFinite_incl W r (n+n) (N+N) B rfl (by omega))
  have hδ' := block_normalization_in_product e hCW β Δ hΔ δ hδ n n N N hn hn
    (cross X.space X.space) (hcross X.space X.space)
  exact cartan_transfer act (onSpaces X.space) (onSpaces X.space) (onSpaces B.space) (onSpaces P.space)
    δ R R RB f (cross X.space X.space) hR hR hRB hf hδ' (hcartan X.space X.space) a x

end StageCartan

/-- One can test in positive ranks even when the stable degree is zero. -/
private theorem tensor_eq_of_positive_stage_comparisons {W : StableModel}
    (r : Restrictions W) (e : ExteriorProducts) (hr : InStableRange r e)
    (q : ℕ) {z z' : TensorDegree W q}
    (h : ∀ n m N L : ℕ, 0 < n → 0 < m →
      comparison r e q n m N L z = comparison r e q n m N L z') : z = z' := by
  obtain ⟨k, hk⟩ := hr q
  obtain ⟨N, L, hNL⟩ := hk (k + 1) (k + 1) (by omega) (by omega)
  exact (hNL N L le_rfl le_rfl).injective (h (k + 1) (k + 1) N L (by omega) (by omega))

private theorem transportReduced_add {X Y : BasedSpace.{0}} (h : X = Y) (k : ℤ)
    (x y : Reduced Y k) :
    transportReduced h k (x + y) = transportReduced h k x + transportReduced h k y := by
  cases h
  rfl

private theorem reduced_cast_add (X : BasedSpace.{0}) {k l : ℤ} (h : k = l)
    (x y : Reduced X k) :
    cast (congrArg (fun j => ↥(Reduced X j)) h) (x + y) =
      cast (congrArg (fun j => ↥(Reduced X j)) h) x + cast (congrArg (fun j => ↥(Reduced X j)) h) y := by
  cases h
  rfl

private theorem stableOperation_add_of_ordinary (W : StableModel) (r : Restrictions W)
    (e : ExteriorProducts) (hr : InStableRange r e)
    (hCW : FiniteStages.Expected.finiteBasedCW)
    (S : ShiftModel.{0}) (c : ShiftedComparison S W.D) (hc : Normalized c)
    [∀ j, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j)]
    [DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)]
    [Algebra F₂ (OperationCoproduct.Specs.Total S W.D)]
    (onSpaces : ∀ X : TopCat.{0}, OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Coh X))
    (hcompare : ∀ (X : BasedCW.{0}) (q p : ℕ)
      (a : OperationCoproduct.Specs.Grade S W.D p) (x : CohGrade X.space q),
      ∃ y : CohGrade X.space (q + p),
        onSpaces X.space (DirectSum.of _ p a) (cohOf X.space q x) = cohOf X.space (q + p) y ∧
        ordinaryToReduced X.space (q + p : ℕ) y =
          reducedOperation W S c X p q a (ordinaryToReduced X.space q x))
    (p q : ℕ) (a b : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q) :
    stableOperation W S p q (a + b) x =
      stableOperation W S p q a x + stableOperation W S p q b x := by
  let d := p + q
  obtain ⟨k, hk⟩ := hr (d + d)
  let n := k + 1
  obtain ⟨N, L, hNL⟩ := hk n n (Nat.le_succ _) (Nat.le_succ _)
  have hinj := restriction_injective_of_tensor_comparison r e d n n N L
    (hNL N L le_rfl le_rfl).injective
  obtain ⟨Y, hy, _⟩ := hCW n N
  have hdegree : n + d = (n + q) + p := by dsimp [d]; omega
  let test (y : Grade W d) :=
    cast (congrArg (fun i : ℕ => ↥(Reduced Y.toBasedSpace i)) hdegree)
      (transportReduced hy (n + d : ℕ) (evalFinite W r n N d y))
  have htest : Function.Injective test :=
    (Equiv.cast (congrArg (fun j : ℕ => ↥(Reduced Y.toBasedSpace j)) hdegree)).injective.comp
      ((Equiv.cast (congrArg (fun Z => ↥(Reduced Z (n + d : ℕ))) hy.symm)).injective.comp
        ((Equiv.cast (congrArg (fun j => ↥(Reduced (T n N) j))
          (Nat.cast_add n d).symm)).injective.comp hinj))
  have hadd (y z : Grade W d) : test (y + z) = test y + test z := by
    unfold test evalFinite
    rw [map_add, reduced_cast_add _ (Nat.cast_add n d).symm, transportReduced_add]
    exact reduced_cast_add Y.toBasedSpace (congrArg Nat.cast hdegree) _ _
  have hop (op : OperationCoproduct.Specs.Grade S W.D p) :
      test (stableOperation W S p q op x) =
        reducedOperation W S c Y p (n+q) op
          (transportReduced hy (n+q : ℕ) (evalFinite W r n N q x)) :=
    evalFinite_action W r S c hc n N Y hy p q op x
  apply htest
  rw [hadd, hop, hop, hop]
  exact reducedOperation_add_of_ordinary W S c onSpaces hcompare Y p (n+q)
    (by dsimp [n]; omega) a b _

/-- Linearity in both inputs extends a homogeneous intertwining identity to
the total action. -/
private theorem compatible_of_homogeneous (W : StableModel) (S : ShiftModel.{0})
    [∀ j, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j)]
    [DirectSum.GSemiring (OperationCoproduct.Specs.Grade S W.D)]
    [Bialgebra F₂ (OperationCoproduct.Specs.Total S W.D)]
    (δ : Total W →ₗ[F₂] Total W ⊗[F₂] Total W)
    (act : OperationCoproduct.Specs.Total S W.D →ₐ[F₂] Module.End F₂ (Total W))
    (h : ∀ p q (a : OperationCoproduct.Specs.Grade S W.D p) (x : Grade W q),
      let b := DirectSum.of (OperationCoproduct.Specs.Grade S W.D) p a
      δ (act b (incl W q x)) =
        Module.endTensorEndAlgHom (R := F₂) (S := F₂) (A := F₂)
          (Algebra.TensorProduct.map act act (Bialgebra.comulAlgHom F₂ _ b))
          (δ (incl W q x))) :
    ∀ a x, δ (act a x) =
      Module.endTensorEndAlgHom (R := F₂) (S := F₂) (A := F₂)
        (Algebra.TensorProduct.map act act (Bialgebra.comulAlgHom F₂ _ a)) (δ x) := by
  let τ := Module.endTensorEndAlgHom (R := F₂) (S := F₂) (A := F₂) |>.comp
    ((Algebra.TensorProduct.map act act).comp (Bialgebra.comulAlgHom F₂ _))
  change ∀ a x, δ (act a x) = τ a (δ x)
  intro a
  induction a using DirectSum.induction_on with
  | zero => intro x; simp
  | add a b ha hb =>
    intro x
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | of p a =>
    have he : δ.comp (act (DirectSum.of _ p a)) = (τ (DirectSum.of _ p a)).comp δ := by
      apply DirectSum.linearMap_ext
      intro q
      exact LinearMap.ext (h p q a)
    exact LinearMap.congr_fun he

/-- Conditional derivation of the operation compatibility of the normalized
Thom block diagonal. -/
theorem blockCompatibleAction_conditional
    (hCW : FiniteStages.Expected.finiteBasedCW)
    (hOp : OperationCoproduct.Specs.Expected.operationCoproduct) :
    Specs.Expected.blockCompatibleAction := by
  intro W r e β Δ δ hΔ hr hδ O A R U hO hAW hL
  obtain ⟨S, c, G, V, sq, g, b, onSpaces, cross, hc, hunit, hmul, hsmul, _, hsquare, _, _,
    honSq, hon, hcross, hcartan⟩ := hOp W.D O A R U hO hAW hL
  letI GG : ∀ j : ℕ, AddCommGroup (OperationCoproduct.Specs.Grade S W.D j) :=
    fun j => G (spectrum W.D) j
  letI VV : ∀ j : ℕ, Module F₂ (OperationCoproduct.Specs.Grade S W.D j) :=
    fun j => V (spectrum W.D) j
  letI := g
  letI := b
  have hon' : OrdinaryAgreement W S c onSpaces := hon
  obtain ⟨act, ha⟩ := exists_stableAction W S hunit hmul
    (stableOperation_add_of_ordinary W r e hr hCW S c hc onSpaces hon')
  refine ⟨S, c, GG, VV, g, b, sq, act, onSpaces, cross, hc, hunit, hmul, hsmul,
    hsquare, honSq, hon, hcross, hcartan, ha, ?_⟩
  exact block_cartan e hCW β Δ hΔ hr δ hδ S c hc onSpaces hon' act ha cross hcross hcartan










end JointGeometry.MOCoalgebra

theorem _root_.«JointGeometry».«MOCoalgebra».«blockCompatibleAction» : _root_.«JointGeometry».«MOCoalgebra».«Specs».«Expected».«blockCompatibleAction» :=
  @_root_.«JointGeometry».«MOCoalgebra».«blockCompatibleAction_conditional» (@_root_.«JointGeometry».«MOCoalgebra».«finiteBasedCW») (@_root_.«JointGeometry».«GEO13».«operationCoproduct»)
