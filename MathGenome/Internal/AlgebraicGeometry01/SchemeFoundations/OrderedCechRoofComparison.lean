import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.OrderedCechRoofComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OrderedCechSource
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.OrderedCechRoofComparison
open Specs.SchemeFoundations.OrderedCechSource
open SchemeFoundations.OrderedCechSource
open _root_.SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
open Specs.SchemeFoundations.AffineCoverCohomology
open _root_.SchemeFoundations.LineBundleSpecs
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.OrderedCechRoofComparison

attribute [local instance] HasDerivedCategory.standard

open private homPresheafIso homPresheafUnitIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
set_option linter.style.haveILetI false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]

open private sourceMapComponent sourceMapComponent_localize
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OrderedCechSource

set_option backward.isDefEq.respectTransparency false in
/-- On each open, sections of the internal Hom are the local linear maps. -/
def internalHomCoefficients (E W : X.Modules) : LocalCoefficients E W (internalHom E W) where
  toLocal V := ((PresheafOfModules.evaluation X.ringCatSheaf.obj (op V)).mapIso (homPresheafIso E W).symm).toLinearEquiv
  naturality {V V'} i x := by
    change (homPresheafIso E W).inv.app (op V') ((internalHom E W).val.map i.op x) =
      (homPresheaf E W).map i.op ((homPresheafIso E W).inv.app (op V) x)
    exact PresheafOfModules.naturality_apply (homPresheafIso E W).inv i.op x

set_option backward.isDefEq.respectTransparency false in
theorem internalHomCoefficients_eq (E W : X.Modules) :
    IsInternalHomCoefficients (internalHomCoefficients E W) := by
  intro V g
  exact congr($(congrArg (fun t ↦ PresheafOfModules.Hom.app t (op V))
    (homPresheafIso E W).hom_inv_id) g)

set_option backward.isDefEq.respectTransparency false in
/-- Sections are maps from the structure sheaf. -/
def unitCoefficients (F : X.Modules) : LocalCoefficients (unit X) F F where
  toLocal V := ((PresheafOfModules.evaluation X.ringCatSheaf.obj (op V)).mapIso (homPresheafUnitIso F).symm).toLinearEquiv
  naturality {V W} i x := by
    change (homPresheafUnitIso F).inv.app (op W) (F.val.map i.op x) =
      (homPresheaf (unit X) F).map i.op ((homPresheafUnitIso F).inv.app (op V) x)
    exact PresheafOfModules.naturality_apply (homPresheafUnitIso F).inv i.op x

set_option backward.isDefEq.respectTransparency false in
theorem unitCoefficients_eq (F : X.Modules) : IsUnitCoefficients (unitCoefficients F) := by
  intro V x
  exact congr($(congrArg (fun t ↦ PresheafOfModules.Hom.app t (op V))
    (homPresheafUnitIso F).inv_hom_id) x)

section Roofs

variable {U : J → X.Opens}

private theorem cochainClosed {M N F : X.Modules} (p : X ⟶ Spec A)
    (K : CechSource U M) (L : LocalCoefficients M N F) (n : ℕ)
    (z : (Cech p U F).cycles n) :
    K.chain.d (n + 1) n ≫ (K.localize n N).symm
      (fun t ↦ L.toLocal (tupleOpen U t) ((Cech p U F).iCycles n z t)) = 0 := by
  apply (K.localize (n + 1) N).injective
  funext t
  rw [K.boundary, map_zero, Pi.zero_apply]
  have hz : (Cech p U F).d n (n + 1) ((Cech p U F).iCycles n z) t = 0 := by
    rw [← ConcreteCategory.comp_apply, iCycles_d]
    rfl
  rw [cechDifferential_apply] at hz
  have ht := (congrArg (L.toLocal (tupleOpen U t)) hz).trans
    ((L.toLocal (tupleOpen U t)).map_zero)
  simp only [map_sum, map_zsmul] at ht
  rw [← ht]
  apply Finset.sum_congr rfl
  intro i _
  rw [AddEquiv.apply_symm_apply]
  exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (L.naturality _ _).symm

private abbrev chainInt {M : X.Modules} (K : CechSource U M) :=
  K.chain.extend ComplexShape.embeddingDownNat

private abbrev chainTermIso {M : X.Modules} (K : CechSource U M) (n : ℕ) :
    (chainInt K).X (-(n : ℤ)) ≅ K.chain.X n :=
  K.chain.extendXIso ComplexShape.embeddingDownNat (by simp)

private def targetTermIso (N : X.Modules) (n : ℕ) :
    ((single N)⟦(n : ℤ)⟧).X (-(n : ℤ)) ≅ N :=
  (single N).shiftFunctorObjXIso n (-(n : ℤ)) 0 (by simp) ≪≫
    singleObjXSelf (.up ℤ) 0 N

set_option backward.isDefEq.respectTransparency false in
private def mapToShiftedSingle {M N : X.Modules} (K : CechSource U M) (n : ℕ)
    (f : K.chain.X n ⟶ N) (hf : K.chain.d (n + 1) n ≫ f = 0) :
    chainInt K ⟶ (single N)⟦(n : ℤ)⟧ where
  f i := if hi : i = -(n : ℤ) then
      ((chainInt K).XIsoOfEq hi).hom ≫ (chainTermIso K n).hom ≫ f ≫
        (targetTermIso N n).inv ≫ (((single N)⟦(n : ℤ)⟧).XIsoOfEq hi).inv
    else 0
  comm' i j hij := by
    have hzero : ((single N)⟦(n : ℤ)⟧).d i j = 0 := by
      change (n : ℤ).negOnePow • (single N).d (i + n) (j + n) = 0
      simp
    rw [hzero, Limits.comp_zero]
    split_ifs with hj
    · have hi : i = -((n + 1 : ℕ) : ℤ) := by
        change i + 1 = j at hij
        omega
      clear hij
      subst j
      subst i
      rw [K.chain.extend_d_eq (e := ComplexShape.embeddingDownNat)
        (by simp : ComplexShape.embeddingDownNat.f (n + 1) = -((n + 1 : ℕ) : ℤ))
        (by simp : ComplexShape.embeddingDownNat.f n = -(n : ℤ))]
      simp only [XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id,
        Category.assoc, chainTermIso, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (K.chain.d (n + 1) n) f, hf, Limits.zero_comp, Limits.comp_zero]
    · exact Limits.comp_zero.symm

theorem cochain_hasRoof {M N F : X.Modules} (p : X ⟶ Spec A) (K : CechSource U M)
    (L : LocalCoefficients M N F) (n : ℕ) (z : (Cech p U F).cycles n) :
    ∃ f : chainInt K ⟶ (single N)⟦(n : ℤ)⟧,
      ∀ t : Fin (n + 1) ↪o J, K.localize n N (roofComponent K n f) t =
        roofSign n • L.toLocal (tupleOpen U t) (((Cech p U F).iCycles n z) t) := by
  let g := (K.localize n N).symm (fun t ↦ L.toLocal (tupleOpen U t) ((Cech p U F).iCycles n z t))
  let f := roofSign n • g
  have hf : K.chain.d (n + 1) n ≫ f = 0 := by
    simp only [f, Preadditive.comp_zsmul, g, cochainClosed p K L n z, smul_zero]
  refine ⟨mapToShiftedSingle K n f hf, ?_⟩
  intro t
  have hcomp : roofComponent K n (mapToShiftedSingle K n f hf) = f := by
    simp [roofComponent, mapToShiftedSingle, targetTermIso, chainTermIso]
  rw [hcomp, show f = roofSign n • g from rfl, map_zsmul, Pi.smul_apply]
  exact congrArg (roofSign n • ·) (congrFun ((K.localize n N).apply_symm_apply _) t)

set_option backward.isDefEq.respectTransparency false in
/-- The component of a map into a shifted single complex kills the
preceding differential. -/
theorem roofComponent_closed {M N : X.Modules} (K : CechSource U M) (n : ℕ)
    (f : chainInt K ⟶ (single N)⟦(n : ℤ)⟧) :
    K.chain.d (n + 1) n ≫ roofComponent K n f = 0 := by
  let i := -((n + 1 : ℕ) : ℤ)
  let j := -(n : ℤ)
  have hd : ((single N)⟦(n : ℤ)⟧).d i j = 0 := by
    change (n : ℤ).negOnePow • (single N).d (i + n) (j + n) = 0
    simp
  have hf : (chainInt K).d i j ≫ f.f j = 0 := by
    rw [← f.comm i j, hd, Limits.comp_zero]
  rw [K.chain.extend_d_eq (e := ComplexShape.embeddingDownNat)
    (i := n + 1) (j := n) (i' := i) (j' := j) (by simp [i]) (by simp [j])] at hf
  apply (cancel_epi (chainTermIso K (n + 1)).hom).mp
  have he := congrArg (fun g : (chainInt K).X i ⟶ ((single N)⟦(n : ℤ)⟧).X j ↦
    g ≫ (targetTermIso N n).hom) hf
  simpa only [roofComponent, targetTermIso, chainTermIso, Category.assoc, Iso.trans_hom,
    Limits.zero_comp, Limits.comp_zero] using he

set_option backward.isDefEq.respectTransparency false in
/-- A map into a shifted single complex is determined by its one component. -/
theorem roofComponent_injective {M N : X.Modules} (K : CechSource U M) (n : ℕ) :
    Function.Injective (roofComponent (N := N) K n) := by
  intro f g h
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = -(n : ℤ)
  · subst i
    apply (cancel_epi (chainTermIso K n).inv).mp
    apply (cancel_mono (targetTermIso N n).hom).mp
    simpa only [roofComponent, targetTermIso, chainTermIso, Iso.trans_hom, Category.assoc] using h
  · let e := (single N).shiftFunctorObjXIso n i (i + n) rfl
    exact ((isZero_single_obj_X (.up ℤ) 0 N (i + n) (by omega)).of_iso e).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
/-- The chain map representing a cocycle is additive in that cocycle. -/
def cocycleRoofMap {M N F : X.Modules} (p : X ⟶ Spec A) (K : CechSource U M)
    (L : LocalCoefficients M N F) (n : ℕ) :
    (Cech p U F).cycles n →+ (chainInt K ⟶ (single N)⟦(n : ℤ)⟧) where
  toFun z := (cochain_hasRoof p K L n z).choose
  map_zero' := by
    apply roofComponent_injective K n
    apply (K.localize n N).injective
    funext t
    rw [(cochain_hasRoof p K L n 0).choose_spec t]
    simp only [roofComponent, zero_f_apply, Limits.comp_zero, Limits.zero_comp, map_zero,
      Pi.zero_apply]
    change roofSign n • (L.toLocal (tupleOpen U t)) 0 = 0
    rw [(L.toLocal (tupleOpen U t)).map_zero, smul_zero]
  map_add' z z' := by
    apply roofComponent_injective K n
    apply (K.localize n N).injective
    funext t
    rw [(cochain_hasRoof p K L n (z + z')).choose_spec t]
    rw [show roofComponent K n ((cochain_hasRoof p K L n z).choose +
        (cochain_hasRoof p K L n z').choose) =
          roofComponent K n (cochain_hasRoof p K L n z).choose +
          roofComponent K n (cochain_hasRoof p K L n z').choose from by
      simp [roofComponent, Preadditive.comp_add, Preadditive.add_comp]]
    rw [(K.localize n N).map_add]
    change _ = (K.localize n N) (roofComponent K n (cochain_hasRoof p K L n z).choose) t +
      (K.localize n N) (roofComponent K n (cochain_hasRoof p K L n z').choose) t
    rw [(cochain_hasRoof p K L n z).choose_spec t, (cochain_hasRoof p K L n z').choose_spec t]
    rw [map_add, Pi.add_apply]
    rw [(L.toLocal (tupleOpen U t)).map_add, smul_add]

set_option backward.isDefEq.respectTransparency false in
/-- Localization of the chain map representing a cocycle, with the fixed roof
normalization. -/
def cocycleClassMap {M N F : X.Modules} (p : X ⟶ Spec A) (K : CechSource U M)
    (L : LocalCoefficients M N F) (n : ℕ) :
    (Cech p U F).cycles n →+ (inDerived M ⟶ (inDerived N)⟦(n : ℤ)⟧) where
  toFun z := roof K n (cocycleRoofMap p K L n z)
  map_zero' := by
    letI := (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules K.augment).2 K.quasiIso
    simp [roof]
  map_add' x y := by
    letI := (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules K.augment).2 K.quasiIso
    simp [roof, Preadditive.comp_add, Preadditive.add_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A differential in the augmented chain gives a null-homotopic map to
the corresponding shifted single complex. -/
theorem boundaryRoof_null {M N : X.Modules} (K : CechSource U M) (n : ℕ)
    (f : chainInt K ⟶ (single N)⟦((n + 1 : ℕ) : ℤ)⟧)
    (g : K.chain.X n ⟶ N)
    (hf : roofComponent K (n + 1) f = K.chain.d (n + 1) n ≫ g) :
    Nonempty (Homotopy f 0) := by
  classical
  let D := (single N)⟦((n + 1 : ℕ) : ℤ)⟧
  let a := -((n + 1 : ℕ) : ℤ)
  let b := -(n : ℤ)
  have hab : (ComplexShape.up ℤ).Rel a b := by change a + 1 = b; dsimp [a, b]; omega
  let h (i j : ℤ) (_ : (ComplexShape.up ℤ).Rel j i) :
      (chainInt K).X i ⟶ D.X j :=
    if hi : i = b then if hj : j = a then
      ((chainInt K).XIsoOfEq hi).hom ≫ (chainTermIso K n).hom ≫ g ≫
        (targetTermIso N (n + 1)).inv ≫ (D.XIsoOfEq hj).inv
    else 0 else 0
  have hh : (Homotopy.nullHomotopicMap' h).f a =
      (chainInt K).d a b ≫ (chainTermIso K n).hom ≫ g ≫ (targetTermIso N (n + 1)).inv := by
    have hzero : ∀ i j, D.d i j = 0 := by
      intro i j
      change ((n + 1 : ℕ) : ℤ).negOnePow • (single N).d (i + (n + 1 : ℕ)) (j + (n + 1 : ℕ)) = 0
      simp
    have hnext : (ComplexShape.up ℤ).next a = b := (ComplexShape.up ℤ).next_eq' hab
    simp only [Homotopy.nullHomotopicMap', Homotopy.nullHomotopicMap, dNext, prevD,
      AddMonoidHom.mk'_apply, hzero, Limits.comp_zero, add_zero, hnext, hab, dite_true, h,
      XIsoOfEq_rfl, Iso.refl_inv]
    simp only [d_comp_XIsoOfEq_hom_assoc]
    exact congrArg (fun q : N ⟶ D.X a ↦ (chainInt K).d a b ≫ (chainTermIso K n).hom ≫ g ≫ q)
      (Category.comp_id _)
  have hg : f = Homotopy.nullHomotopicMap' h := by
    apply roofComponent_injective K (n + 1)
    rw [hf]
    change _ = (chainTermIso K (n + 1)).inv ≫
      (Homotopy.nullHomotopicMap' h).f a ≫ (targetTermIso N (n + 1)).hom
    have hd := K.chain.extend_d_eq (e := ComplexShape.embeddingDownNat)
      (i := n + 1) (j := n) (i' := a) (j' := b) (by simp [a]) (by simp [b])
    rw [hh, hd]
    simp [chainTermIso, Category.assoc]
  exact ⟨hg.symm ▸ Homotopy.nullHomotopy' h⟩

set_option backward.isDefEq.respectTransparency false in
private theorem cocycleClassMap_toCycles {M N F : X.Modules} (p : X ⟶ Spec A)
    (K : CechSource U M) (L : LocalCoefficients M N F) (n : ℕ)
    (x : (Cech p U F).X ((ComplexShape.up ℕ).prev n)) :
    cocycleClassMap p K L n ((Cech p U F).toCycles _ n x) = 0 := by
  cases n with
  | zero =>
    rw [(Cech p U F).toCycles_eq_zero (i := (ComplexShape.up ℕ).prev 0) (j := 0) (by simp)]
    change cocycleClassMap p K L 0 0 = 0
    exact map_zero _
  | succ n =>
    have hn : (ComplexShape.up ℕ).prev (n + 1) = n :=
      (ComplexShape.up ℕ).prev_eq' (by simp)
    revert x
    rw [hn]
    intro x
    let C := Cech p U F
    let z := C.toCycles n (n + 1) x
    let g := (K.localize n N).symm fun t ↦ L.toLocal (tupleOpen U t) (x t)
    have hz : C.iCycles (n + 1) z = C.d n (n + 1) x := by
      change C.iCycles (n + 1) (C.toCycles n (n + 1) x) = _
      rw [← ConcreteCategory.comp_apply, toCycles_i]
    have hf : roofComponent K (n + 1) (cocycleRoofMap p K L (n + 1) z) =
        K.chain.d (n + 1) n ≫ (roofSign (n + 1) • g) := by
      apply (K.localize (n + 1) N).injective
      funext t
      change K.localize (n + 1) N (roofComponent K (n + 1)
        (cochain_hasRoof p K L (n + 1) z).choose) t = _
      rw [(cochain_hasRoof p K L (n + 1) z).choose_spec t, hz, cechDifferential_apply,
        Preadditive.comp_zsmul, map_zsmul, Pi.smul_apply, K.boundary]
      congr 1
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, L.naturality]
      dsimp only [g]
      rw [AddEquiv.apply_symm_apply]
    obtain ⟨h⟩ := boundaryRoof_null K n _ _ hf
    have hq := DerivedCategory.Q_map_eq_of_homotopy X.Modules h
    change roof K (n + 1) (cocycleRoofMap p K L (n + 1) z) = 0
    simp only [roof, hq, Functor.map_zero, Limits.comp_zero, Limits.zero_comp]

private abbrev liftedGroups (A : CommRingCat.{u}) :=
  forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

private def liftedCocycleMap {M N F : X.Modules} (p : X ⟶ Spec A) (K : CechSource U M)
    (L : LocalCoefficients M N F) (n : ℕ) :
    (liftedGroups A).obj ((Cech p U F).cycles n) ⟶
      AddCommGrpCat.of (inDerived M ⟶ (inDerived N)⟦(n : ℤ)⟧) :=
  AddCommGrpCat.ofHom ((cocycleClassMap p K L n).comp AddEquiv.ulift.toAddMonoidHom)

set_option backward.isDefEq.respectTransparency false in
private def classToDerivedDesc {M N F : X.Modules} (p : X ⟶ Spec A) (K : CechSource U M)
    (L : LocalCoefficients M N F) (n : ℕ) :
    {g : (liftedGroups A).obj ((Cech p U F).homology n) ⟶
      AddCommGrpCat.of (inDerived M ⟶ (inDerived N)⟦(n : ℤ)⟧) //
      (liftedGroups A).map ((Cech p U F).homologyπ n) ≫ g = liftedCocycleMap p K L n} := by
  let C := Cech p U F
  let G := liftedGroups A
  let hc := CokernelCofork.mapIsColimit _
    (C.homologyIsCokernel ((ComplexShape.up ℕ).prev n) (j := n) rfl) G
  have hf : G.map (C.toCycles _ n) ≫ liftedCocycleMap p K L n = 0 :=
    AddCommGrpCat.ext (fun x ↦ cocycleClassMap_toCycles p K L n x.down)
  exact CokernelCofork.IsColimit.desc' hc _ hf

/-- The map on Čech cohomology defined by the normalized roofs. -/
def classToDerived {M N F : X.Modules} (p : X ⟶ Spec A) (K : CechSource U M)
    (L : LocalCoefficients M N F) (n : ℕ) :
    (Cech p U F).homology n →+ (inDerived M ⟶ (inDerived N)⟦(n : ℤ)⟧) :=
  (classToDerivedDesc p K L n).val.hom.comp AddEquiv.ulift.symm.toAddMonoidHom

set_option backward.isDefEq.respectTransparency false in
theorem classToDerived_class {M N F : X.Modules} (p : X ⟶ Spec A) (K : CechSource U M)
    (L : LocalCoefficients M N F) (n : ℕ) (z : (Cech p U F).cycles n) :
    classToDerived p K L n ((Cech p U F).homologyπ n z) = cocycleClassMap p K L n z :=
  congr($( (classToDerivedDesc p K L n).property ) (ULift.up z))

set_option backward.isDefEq.respectTransparency false in
private theorem roofComponent_sourceMap {M N : X.Modules} (K K' : CechSource U M) (n : ℕ)
    (f : chainInt K' ⟶ (single N)⟦(n : ℤ)⟧) :
    roofComponent K n (sourceMapInt K K' ≫ f) =
      sourceMapComponent K K' n ≫ roofComponent K' n f := by
  simp only [roofComponent, sourceMapInt, comp_f,
    extendMap_f (sourceMap K K') _ (by simp : ComplexShape.embeddingDownNat.f n = -(n : ℤ)),
    Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem roof_sourceMap {M N : X.Modules} (K K' : CechSource U M) (n : ℕ)
    (f : chainInt K' ⟶ (single N)⟦(n : ℤ)⟧) :
    roof K n (sourceMapInt K K' ≫ f) = roof K' n f := by
  let Q := DerivedCategory.Q (C := X.Modules)
  letI : IsIso (Q.map K.augment) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules K.augment).2 K.quasiIso
  letI : IsIso (Q.map K'.augment) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules K'.augment).2 K'.quasiIso
  have h : inv (Q.map K.augment) ≫ Q.map (sourceMapInt K K') = inv (Q.map K'.augment) := by
    apply (cancel_mono (Q.map K'.augment)).mp
    rw [Category.assoc, ← Q.map_comp, sourceMap_augment, IsIso.inv_hom_id, IsIso.inv_hom_id]
  change inv (Q.map K.augment) ≫ Q.map (sourceMapInt K K' ≫ f) ≫ _ =
    inv (Q.map K'.augment) ≫ Q.map f ≫ _
  simp only [Q.map_comp, Category.assoc, reassoc_of% h]

set_option backward.isDefEq.respectTransparency false in
theorem classToDerived_independent {M N F : X.Modules} (p : X ⟶ Spec A)
    (K K' : CechSource U M) (L : LocalCoefficients M N F) (n : ℕ) :
    classToDerived p K L n = classToDerived p K' L n := by
  ext c
  have hs : Function.Surjective ((Cech p U F).homologyπ n) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨z, rfl⟩ := hs c
  rw [classToDerived_class, classToDerived_class]
  let f := (cochain_hasRoof p K L n z).choose
  let g := (cochain_hasRoof p K' L n z).choose
  change roof K n f = roof K' n g
  have heq : f = sourceMapInt K K' ≫ g := by
    apply roofComponent_injective K n
    apply (K.localize n N).injective
    funext t
    rw [(cochain_hasRoof p K L n z).choose_spec t, roofComponent_sourceMap,
      sourceMapComponent_localize, (cochain_hasRoof p K' L n z).choose_spec t]
  rw [heq, roof_sourceMap]

theorem classComparison_of_bijective {M N F : X.Modules} (p : X ⟶ Spec A)
    (K : CechSource U M) (L : LocalCoefficients M N F)
    (h : ∀ n : ℕ, Function.Bijective (classToDerived p K L n)) :
    IsClassComparison p U L (fun n ↦ AddEquiv.ofBijective _ (h n)) := by
  intro K' n z
  refine ⟨(cochain_hasRoof p K' L n z).choose, (cochain_hasRoof p K' L n z).choose_spec, ?_⟩
  change classToDerived p K L n ((Cech p U F).homologyπ n z) = _
  rw [classToDerived_independent p K K' L n, classToDerived_class]
  rfl

/-- The normalized roof condition determines the comparison on every class. -/
theorem classComparison_unique {M N F : X.Modules} (p : X ⟶ Spec A)
    (K : CechSource U M) (L : LocalCoefficients M N F)
    (e e' : ∀ n : ℕ, (Cech p U F).homology n ≃+
      (inDerived M ⟶ (inDerived N)⟦(n : ℤ)⟧))
    (he : IsClassComparison p U L e) (he' : IsClassComparison p U L e') :
    e = e' := by
  funext n
  ext x
  have hsur : Function.Surjective ((Cech p U F).homologyπ n) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨z, rfl⟩ := hsur x
  obtain ⟨f, hf, ef⟩ := he K n z
  obtain ⟨g, hg, eg⟩ := he' K n z
  have hfg : f = g := by
    apply roofComponent_injective K n
    apply (K.localize n N).injective
    funext t
    rw [hf, hg]
  rw [ef, eg, hfg]

end Roofs

section TotalComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open CochainComplex.HomComplex
open CochainComplex (HomComplex)
open HomologicalComplex₂

variable {U : J → X.Opens} {M : X.Modules}

/-- A family of local identifications compatible with the target variable. -/
private structure Coefficients (T : X.Modules ⥤ X.Modules) where
  localize (N : X.Modules) : LocalCoefficients M N (T.obj N)
  post {N N' : X.Modules} (g : N ⟶ N') (V : X.Opens) (z : Γ(T.obj N, V)) :
    (localize N').toLocal V ((T.map g).app V z) =
      postcompose g ((localize N).toLocal V z)

variable (p : X ⟶ Spec A) (K : CechSource U M)

private def localCochainEquiv {N F : X.Modules} (L : LocalCoefficients M N F) (a : ℕ) :
    (Cech p U F).X a ≃+ (K.chain.X a ⟶ N) :=
  (AddEquiv.piCongrRight fun t : Fin (a + 1) ↪o J ↦
    (L.toLocal (tupleOpen U t)).toAddEquiv).trans (K.localize a N).symm

private theorem localCochainEquiv_apply {N F : X.Modules} (L : LocalCoefficients M N F)
    (a : ℕ) (z : (Cech p U F).X a) (t : Fin (a + 1) ↪o J) :
    K.localize a N (localCochainEquiv p K L a z) t = L.toLocal (tupleOpen U t) (z t) :=
  congrFun ((K.localize a N).apply_symm_apply _) t

private theorem localCochainEquiv_d {N F : X.Modules} (L : LocalCoefficients M N F)
    (a : ℕ) (z : (Cech p U F).X a) :
    localCochainEquiv p K L (a + 1) ((Cech p U F).d a (a + 1) z) =
      K.chain.d (a + 1) a ≫ localCochainEquiv p K L a z := by
  apply (K.localize (a + 1) N).injective
  funext t
  rw [K.boundary, localCochainEquiv_apply, cechDifferential_apply]
  simp only [localCochainEquiv_apply, map_sum, map_zsmul, L.naturality]

private theorem localCochainEquiv_post {T : X.Modules ⥤ X.Modules}
    (L : Coefficients (M := M) T) {N N' : X.Modules} (g : N ⟶ N')
    (a : ℕ) (z : (Cech p U (T.obj N)).X a) :
    localCochainEquiv p K (L.localize N') a (((orderedCechValue p U).map (T.map g)).f a z) =
      localCochainEquiv p K (L.localize N) a z ≫ g := by
  apply (K.localize a N').injective
  funext t
  rw [K.naturality, localCochainEquiv_apply, localCochainEquiv_apply]
  exact L.post g _ (z t)

private def doubleSign (a b : ℕ) : ℤˣ :=
  (↑(a * (a + 1) / 2 + a * b) : ℤ).negOnePow

private theorem doubleSign_succ_left (a b : ℕ) :
    doubleSign (a + 1) b = (↑a + ↑b + 1 : ℤ).negOnePow * doubleSign a b := by
  have triangle (n : ℕ) : n * (n + 1) / 2 = ∑ i ∈ Finset.range (n + 1), i := by
    rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm (n + 1)]
  simp only [doubleSign, triangle]
  rw [Finset.sum_range_succ, Nat.add_mul]
  simp [Int.negOnePow_add, mul_assoc, mul_comm, mul_left_comm]

private theorem doubleSign_succ_right (a b : ℕ) :
    doubleSign a (b + 1) = (↑a : ℤ).negOnePow * doubleSign a b := by
  simp [doubleSign, Nat.mul_add, Int.negOnePow_add, mul_assoc, mul_comm, mul_left_comm]

private theorem doubleSign_zero_right (a : ℕ) : (doubleSign a 0 : ℤ) = roofSign a := by
  simp only [doubleSign, Nat.mul_zero, Nat.add_zero, roofSign, Int.coe_negOnePow_natCast]

private theorem doubleSign_zero_left (b : ℕ) : doubleSign 0 b = 1 := by
  simp [doubleSign]

variable {N : X.Modules} (I : InjectiveResolution N)
variable {T : X.Modules ⥤ X.Modules} [T.Additive] (L : Coefficients (M := M) T)

private abbrev imageComplex := (T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex

private abbrev doubleNat := resolutionDouble (X := Over.mk p) U (imageComplex I (T := T))

private abbrev doubleInt := extendDouble (doubleNat (U := U) p I (T := T))

private abbrev targetTerm (b : ℕ) : (resolutionInt I).X (b : ℤ) ≅ I.cocomplex.X b :=
  I.cocomplex.extendXIso intEmbedding (by simp [intEmbedding])

private theorem doubleInt_d₁ (a b : ℕ) :
    ((doubleInt (U := U) p I (T := T)).d (a : ℤ) ((a + 1 : ℕ) : ℤ)).f (b : ℤ) ≫
      (doubleComponentIso (doubleNat (U := U) p I (T := T)) (a + 1) b).hom =
    (doubleComponentIso (doubleNat (U := U) p I (T := T)) a b).hom ≫
      (Cech p U (T.obj (I.cocomplex.X b))).d a (a + 1) := by
  let E := doubleNat (U := U) p I (T := T)
  let F := intEmbedding.extendFunctor (ModuleCat.{u} A)
  let H := (F.mapHomologicalComplex (.up ℕ)).obj E
  let e (j : ℕ) : ((H.extend intEmbedding).X (j : ℤ)) ≅ (E.X j).extend intEmbedding :=
    H.extendXIso intEmbedding (by simp [intEmbedding])
  let k (j : ℕ) : ((E.X j).extend intEmbedding).X (b : ℤ) ≅ (E.X j).X b :=
    (E.X j).extendXIso intEmbedding (by simp [intEmbedding])
  have hd : (H.extend intEmbedding).d (a : ℤ) ((a+1 : ℕ) : ℤ) =
      (e a).hom ≫ extendMap (E.d a (a+1)) intEmbedding ≫ (e (a+1)).inv :=
    H.extend_d_eq intEmbedding (by simp [intEmbedding]) (by simp [intEmbedding])
  change ((H.extend intEmbedding).d (a : ℤ) ((a+1 : ℕ) : ℤ)).f (b : ℤ) ≫
      (e (a+1)).hom.f (b : ℤ) ≫ (k (a+1)).hom =
    (e a).hom.f (b : ℤ) ≫ (k a).hom ≫ (E.d a (a+1)).f b
  rw [hd]
  have he : (e (a+1)).inv.f (b : ℤ) ≫ (e (a+1)).hom.f (b : ℤ) = 𝟙 _ := by
    rw [← comp_f, Iso.inv_hom_id, id_f]
  simp only [comp_f, Category.assoc, he, Category.id_comp]
  rw [extendMap_f _ _ (show intEmbedding.f b = (b : ℤ) by simp [intEmbedding])]
  change _ ≫ ((k a).hom ≫ (E.d a (a+1)).f b ≫ (k (a+1)).inv) ≫ _ = _
  simp

private theorem doubleInt_d₂ (a b : ℕ) :
    ((doubleInt (U := U) p I (T := T)).X (a : ℤ)).d (b : ℤ) ((b + 1 : ℕ) : ℤ) ≫
      (doubleComponentIso (doubleNat (U := U) p I (T := T)) a (b + 1)).hom =
    (doubleComponentIso (doubleNat (U := U) p I (T := T)) a b).hom ≫
      (((orderedCechValue p U).map (T.map (I.cocomplex.d b (b + 1)))).f a) := by
  let E := doubleNat (U := U) p I (T := T)
  let F := intEmbedding.extendFunctor (ModuleCat.{u} A)
  let H := (F.mapHomologicalComplex (.up ℕ)).obj E
  let e : ((H.extend intEmbedding).X (a : ℤ)) ≅ (E.X a).extend intEmbedding :=
    H.extendXIso intEmbedding (by simp [intEmbedding])
  let k (j : ℕ) : ((E.X a).extend intEmbedding).X (j : ℤ) ≅ (E.X a).X j :=
    (E.X a).extendXIso intEmbedding (by simp [intEmbedding])
  change (((H.extend intEmbedding).X (a : ℤ)).d (b : ℤ) ((b+1 : ℕ) : ℤ)) ≫
    e.hom.f ((b + 1 : ℕ) : ℤ) ≫ (k (b+1)).hom =
    e.hom.f (b : ℤ) ≫ (k b).hom ≫ (E.X a).d b (b+1)
  rw [← Category.assoc, ← e.hom.comm, Category.assoc]
  have hd : ((E.X a).extend intEmbedding).d (b : ℤ) ((b+1 : ℕ) : ℤ) =
      (k b).hom ≫ (E.X a).d b (b+1) ≫ (k (b+1)).inv :=
    (E.X a).extend_d_eq intEmbedding (by simp [intEmbedding]) (by simp [intEmbedding])
  rw [hd]
  simp

private theorem doubleInt_zero (a b : ℤ) (h : a < 0 ∨ b < 0) :
    IsZero (((doubleInt (U := U) p I (T := T)).X a).X b) := by
  let D := doubleNat (U := U) p I (T := T)
  let E := ((intEmbedding.extendFunctor (ModuleCat.{u} A)).mapHomologicalComplex (.up ℕ)).obj D
  change IsZero (((E.extend intEmbedding).X a).X b)
  by_cases ha : a < 0
  · have hz := E.isZero_extend_X intEmbedding a
      ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 a).2 ha)
    exact Functor.map_isZero (HomologicalComplex.eval _ _ b) hz
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt ha)
    have hb := h.resolve_left ha
    let e := (HomologicalComplex.eval _ _ b).mapIso
      (E.extendXIso intEmbedding (show intEmbedding.f k = (k : ℤ) by simp [intEmbedding]))
    exact ((D.X k).isZero_extend_X intEmbedding b
      ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 b).2 hb)).of_iso e

private def entryArrow (a b : ℕ)
    (z : ((doubleInt (U := U) p I (T := T)).X (a : ℤ)).X (b : ℤ)) :
    (chainInt K).X (-(a : ℤ)) ⟶ (resolutionInt I).X (b : ℤ) :=
  (chainTermIso K a).hom ≫
    localCochainEquiv p K (L.localize _) a
      ((doubleComponentIso (doubleNat p I (T := T)) a b).hom z) ≫
    (targetTerm I b).inv

private def signedEntry (a b : ℕ) (n : ℤ) :
    ((doubleInt (U := U) p I (T := T)).X (a : ℤ)).X (b : ℤ) →+
      Cochain (chainInt K) (resolutionInt I) n where
  toFun z := doubleSign a b • Cochain.single (entryArrow p K I L a b z) n
  map_zero' := by simp only [entryArrow, map_zero, Limits.comp_zero, Limits.zero_comp,
    Cochain.single_zero, smul_zero]
  map_add' x y := by
    unfold entryArrow
    rw [map_add, (localCochainEquiv p K (L.localize _) a).map_add,
      Preadditive.add_comp, Preadditive.comp_add, ← smul_add]
    congr 1
    apply Cochain.ext
    intro i j hij
    by_cases hi : i = -(a : ℤ)
    · subst i
      by_cases hj : j = (b : ℤ)
      · obtain rfl : j = (b : ℤ) := hj
        simp only [Cochain.single_v, Cochain.add_v]
      · simp [Cochain.single_v_eq_zero' _ _ _ _ _ hj]
    · simp [Cochain.single_v_eq_zero _ _ _ _ _ hi]

local notation "D" => doubleInt (U := U) p I (T := T)
private abbrev underlying (A : CommRingCat.{u}) : ModuleCat.{u} A ⥤ AddCommGrpCat.{u} :=
  forget₂ _ _

local notation "G" => underlying A

private def entry (a b n : ℤ) :
    (G).obj (((D).X a).X b) ⟶ (HomComplex (chainInt K) (resolutionInt I)).X n :=
  if ha : 0 ≤ a then
    if hb : 0 ≤ b then
      AddCommGrpCat.ofHom ((signedEntry p K I L a.toNat b.toNat n).comp
        ((G).map ((D).XXIsoOfEq _ _ _ (Int.toNat_of_nonneg ha).symm
          (Int.toNat_of_nonneg hb).symm).hom).hom)
    else 0
  else 0

private theorem entry_nat (a b : ℕ) (n : ℤ)
    (z : (G).obj (((D).X (a : ℤ)).X (b : ℤ))) :
    entry p K I L a b n z = signedEntry p K I L a b n z := by
  simp [entry, HomologicalComplex₂.XXIsoOfEq]

private def totalCofan (n : ℤ) :=
  (D).toGradedObject.cofanMapObj (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)) n

private def totalCofanIsColimit (n : ℤ) :
    IsColimit ((G).mapCocone (totalCofan (U := U) p I (T := T) n)) :=
  isColimitOfPreserves G
    ((D).toGradedObject.isColimitCofanMapObj (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)) n)

private def totalToHomTerm (n : ℤ) :
    (G).obj (((D).total (.up ℤ)).X n) ⟶ (HomComplex (chainInt K) (resolutionInt I)).X n :=
  (totalCofanIsColimit (U := U) p I (T := T) n).desc
    { pt := _
      ι := Discrete.natTrans (fun i ↦ entry p K I L i.as.val.1 i.as.val.2 n) }

private theorem summand_totalToHomTerm (a b n : ℤ) (h : a + b = n) :
    (G).map ((D).ιTotal (.up ℤ) a b n h) ≫ totalToHomTerm p K I L n = entry p K I L a b n :=
  (totalCofanIsColimit (U := U) p I (T := T) n).fac _ ⟨⟨a,b⟩, h⟩

private abbrev liftComplex := (G).mapHomologicalComplex (.up ℤ)

private theorem entryArrow_d₁ (a b : ℕ)
    (z : (((D).X (a : ℤ)).X (b : ℤ))) :
    entryArrow p K I L (a + 1) b (((D).d a ((a + 1 : ℕ) : ℤ)).f b z) =
      (chainInt K).d (-((a + 1 : ℕ) : ℤ)) (-(a : ℤ)) ≫ entryArrow p K I L a b z := by
  have he := congr($(doubleInt_d₁ (U := U) p I (T := T) a b) z)
  simp only [ConcreteCategory.comp_apply] at he
  have hd : (chainInt K).d (-((a + 1 : ℕ) : ℤ)) (-(a : ℤ)) =
      (chainTermIso K (a + 1)).hom ≫ K.chain.d (a + 1) a ≫ (chainTermIso K a).inv :=
    K.chain.extend_d_eq _ (by simp) (by simp)
  simp only [entryArrow, hd, Category.assoc, Iso.inv_hom_id_assoc]
  let x : (Cech p U (T.obj (I.cocomplex.X b))).X a :=
    (doubleComponentIso (doubleNat p I (T := T)) a b).hom z
  rw [he]
  change (chainTermIso K (a+1)).hom ≫
    localCochainEquiv p K (L.localize (I.cocomplex.X b)) (a+1)
      ((Cech p U (T.obj (I.cocomplex.X b))).d a (a+1) x) ≫ (targetTerm I b).inv =
    (chainTermIso K (a+1)).hom ≫ K.chain.d (a+1) a ≫
      localCochainEquiv p K (L.localize (I.cocomplex.X b)) a x ≫ (targetTerm I b).inv
  rw [localCochainEquiv_d p K (L.localize (I.cocomplex.X b)) a x, Category.assoc]

private theorem entryArrow_d₂ (a b : ℕ)
    (z : (((D).X (a : ℤ)).X (b : ℤ))) :
    entryArrow p K I L a (b + 1) (((D).X a).d b ((b + 1 : ℕ) : ℤ) z) =
      entryArrow p K I L a b z ≫ (resolutionInt I).d (b : ℤ) ((b + 1 : ℕ) : ℤ) := by
  have he := congr($(doubleInt_d₂ (U := U) p I (T := T) a b) z)
  simp only [ConcreteCategory.comp_apply] at he
  have hd : (resolutionInt I).d (b : ℤ) ((b + 1 : ℕ) : ℤ) =
      (targetTerm I b).hom ≫ I.cocomplex.d b (b + 1) ≫ (targetTerm I (b + 1)).inv :=
    I.cocomplex.extend_d_eq _ (by simp [intEmbedding]) (by simp [intEmbedding])
  simp only [entryArrow, hd, Category.assoc, Iso.inv_hom_id_assoc]
  let x : (Cech p U (T.obj (I.cocomplex.X b))).X a :=
    (doubleComponentIso (doubleNat p I (T := T)) a b).hom z
  rw [he]
  exact congrArg (fun y ↦ (chainTermIso K a).hom ≫ y ≫ (targetTerm I (b+1)).inv)
    (localCochainEquiv_post p K L (I.cocomplex.d b (b+1)) a x) |>.trans
      (congrArg ((chainTermIso K a).hom ≫ ·) (Category.assoc _ _ _))

private theorem signedEntry_d (a b : ℕ)
    (z : (((D).X (a : ℤ)).X (b : ℤ))) :
    δ ((a : ℤ) + b) ((a : ℤ) + b + 1)
      (signedEntry p K I L a b ((a : ℤ) + b) z) =
    signedEntry p K I L (a + 1) b ((a : ℤ) + b + 1)
      (((D).d (a : ℤ) ((a + 1 : ℕ) : ℤ)).f (b : ℤ) z) +
    (a : ℤ).negOnePow • signedEntry p K I L a (b + 1) ((a : ℤ) + b + 1)
      (((D).X (a : ℤ)).d (b : ℤ) ((b + 1 : ℕ) : ℤ) z) := by
  let m : ℤ := (a : ℤ) + b + 1
  have h₁ := entryArrow_d₁ p K I L a b z
  have h₂ := entryArrow_d₂ p K I L a b z
  simp only [signedEntry, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [h₁, h₂, δ_units_smul, Cochain.δ_single _ _ _ rfl (-((a + 1 : ℕ) : ℤ))
    ((b + 1 : ℕ) : ℤ) (by push_cast; omega) (by simp)]
  rw [smul_add, smul_smul, smul_smul, doubleSign_succ_left, doubleSign_succ_right, ← mul_assoc]
  rw [mul_comm (doubleSign a b) m.negOnePow, Int.units_mul_self, one_mul]
  exact add_comm _ _

private def totalToHom :
    (liftComplex (A := A)).obj ((D).total (.up ℤ)) ⟶ HomComplex (chainInt K) (resolutionInt I) where
  f := totalToHomTerm p K I L
  comm' n m h := by
    change n + 1 = m at h
    subst m
    apply (totalCofanIsColimit (U := U) p I (T := T) n).hom_ext
    rintro ⟨⟨a,b⟩, hab⟩
    change a + b = n at hab
    change (G).map ((D).ιTotal (.up ℤ) a b n hab) ≫ _ =
      (G).map ((D).ιTotal (.up ℤ) a b n hab) ≫ _
    by_cases ha : 0 ≤ a
    · by_cases hb : 0 ≤ b
      · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
        obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb
        subst n
        have h₁ : (ComplexShape.up ℤ).Rel (a : ℤ) ((a + 1 : ℕ) : ℤ) := by
          change (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ)
          simp
        have h₂ : (ComplexShape.up ℤ).Rel (b : ℤ) ((b + 1 : ℕ) : ℤ) := by
          change (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ)
          simp
        change _ = (G).map ((D).ιTotal (.up ℤ) (a : ℤ) (b : ℤ) _ rfl) ≫
          (G).map (((D).total (.up ℤ)).d _ _) ≫ totalToHomTerm p K I L _
        rw [← Category.assoc _ (totalToHomTerm p K I L _), summand_totalToHomTerm, ← (G).map_comp_assoc, total_d, Preadditive.comp_add,
          ι_D₁, ι_D₂, d₁_eq D (.up ℤ) h₁ _ _ (by change _ + _ = _; push_cast; omega),
          d₂_eq D (.up ℤ) _ h₂ _ (by change _ + _ = _; push_cast; omega)]
        change _ = (G).map (1 • _ + (a : ℤ).negOnePow • _) ≫ _
        rw [one_smul, Functor.map_add, Functor.map_units_smul, Preadditive.add_comp,
          Linear.units_smul_comp, (G).map_comp, (G).map_comp, Category.assoc, Category.assoc,
          summand_totalToHomTerm, summand_totalToHomTerm]
        apply AddCommGrpCat.ext
        intro z
        change δ ((a : ℤ) + b) ((a : ℤ) + b + 1)
          (entry p K I L a b _ z) =
          entry p K I L ((a+1 : ℕ) : ℤ) b _ (((D).d a ((a+1 : ℕ) : ℤ)).f b z) +
            (a : ℤ).negOnePow •
              entry p K I L a ((b+1 : ℕ) : ℤ) _ (((D).X a).d b ((b+1 : ℕ) : ℤ) z)
        rw [entry_nat, entry_nat, entry_nat]
        exact signedEntry_d p K I L a b z
      · exact ((G).map_isZero (doubleInt_zero p I (T := T) a b (Or.inr (lt_of_not_ge hb)))).eq_of_src _ _
    · exact ((G).map_isZero (doubleInt_zero p I (T := T) a b (Or.inl (lt_of_not_ge ha)))).eq_of_src _ _


private def globalLocalEquiv (M N : X.Modules) : (M ⟶ N) ≃+ HomOn M N (⊤ : X.Opens) where
  toFun f := restrictMap f ⊤
  invFun g :=
    { val :=
      { app V := ModuleCat.ofHom
          { toFun := g.val.apply (Over.mk V.unop.leTop)
            map_add' := fun x y ↦ (g.val.app (op (Over.mk V.unop.leTop))).hom.map_add x y
            map_smul' := g.map_smul (Over.mk V.unop.leTop) }
        naturality := fun {V W} i ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
          let j : Over.mk W.unop.leTop ⟶ Over.mk V.unop.leTop := Over.homMk i.unop
          exact congr($(g.val.naturality j.op) x)) } }
  left_inv f := by ext V x; rfl
  right_inv g := by
    apply FiniteLocallyFreeDualTensorSpecs.localHom_ext
    intro V x
    have h : V.left.leTop = V.hom := Subsingleton.elim _ _
    cases V
    cases h
    rfl
  map_add' f g := by
    apply FiniteLocallyFreeDualTensorSpecs.localHom_ext
    intro V x
    rfl

private theorem restrictMap_postcompose {N N' : X.Modules} (f : M ⟶ N) (g : N ⟶ N')
    (V : X.Opens) : restrictMap (f ≫ g) V = postcompose g (restrictMap f V) := by
  apply FiniteLocallyFreeDualTensorSpecs.localHom_ext
  intro W x
  rfl

private theorem restrictMap_restrict {N : X.Modules} (f : M ⟶ N) {V W : X.Opens} (i : W ⟶ V) :
    (restrictMap f V).restrict i = restrictMap f W := by
  apply FiniteLocallyFreeDualTensorSpecs.localHom_ext
  intro S x
  rfl

private def globalCochainEquiv {F N : X.Modules} (L : LocalCoefficients M N F) :
    Γ(F, (⊤ : X.Opens)) ≃+ (M ⟶ N) :=
  (L.toLocal ⊤).toAddEquiv.trans (globalLocalEquiv M N).symm

private theorem globalCochainEquiv_apply {F N : X.Modules} (L : LocalCoefficients M N F)
    (z : Γ(F, (⊤ : X.Opens))) (V : X.Opens) :
    restrictMap (globalCochainEquiv L z) V = L.toLocal V (F.presheaf.map V.leTop.op z) := by
  rw [L.naturality, ← restrictMap_restrict (globalCochainEquiv L z) V.leTop]
  exact congrArg (HomOn.restrict V.leTop) ((globalLocalEquiv M N).apply_symm_apply _)

private theorem globalCochainEquiv_post {N N' : X.Modules} (g : N ⟶ N')
    (z : Γ(T.obj N, (⊤ : X.Opens))) :
    globalCochainEquiv (L.localize N') ((T.map g).app ⊤ z) =
      globalCochainEquiv (L.localize N) z ≫ g := by
  apply (globalLocalEquiv M N').injective
  change _ = restrictMap (_ ≫ g) ⊤
  rw [restrictMap_postcompose]
  change (globalLocalEquiv M N') ((globalLocalEquiv M N').symm _) =
    postcompose g ((globalLocalEquiv M N) ((globalLocalEquiv M N).symm _))
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact L.post g ⊤ z

private theorem internalCoefficients_map {M M' N N' : X.Modules} (f : M' ⟶ M) (g : N ⟶ N')
    (V : X.Opens) (z : Γ(internalHom M N, V)) :
    (internalHomCoefficients M' N').toLocal V ((mapInternalHom f g).app V z) =
      postcompose g (precompose f ((internalHomCoefficients M N).toLocal V z)) := by
  let w := (internalHomCoefficients M N).toLocal V z
  have hz : (homToSheaf M N).app (op V) w = z :=
    ((internalHomCoefficients M N).toLocal V).injective
      (internalHomCoefficients_eq M N V w)
  rw [← hz, SchemeFoundations.FiniteLocallyFreeDualTensor.mapInternalHom_section,
    internalHomCoefficients_eq, internalHomCoefficients_eq]
  apply FiniteLocallyFreeDualTensorSpecs.localHom_ext
  intro W x
  rfl

private def internalCoefficientFamily (M : X.Modules) :
    Coefficients (M := M) (internalHomFunctor M) where
  localize := internalHomCoefficients M
  post g V z :=
    (internalCoefficients_map (𝟙 M) g V z).trans
      (congrArg (postcompose g) (FiniteLocallyFreeDualTensorSpecs.localHom_ext fun _ _ ↦ rfl))

private def unitCoefficientFamily (X : Scheme.{u}) : Coefficients (M := unit X) (𝟭 X.Modules) where
  localize := unitCoefficients
  post {N N'} g V z := by
    change (unitCoefficients N').toLocal V (g.app V z) =
      postcompose g ((unitCoefficients N).toLocal V z)
    apply ((unitCoefficients N').toLocal V).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change g.app V z = g.app V (((unitCoefficients N).toLocal V z).val.apply
      (Over.mk (𝟙 V)) (1 : Γ(X, V)))
    rw [unitCoefficients_eq]


private abbrev sectionImage :=
  ((sectionsFunctor (Over.mk p)).mapHomologicalComplex (.up ℕ)).obj (imageComplex I (T := T))

private abbrev sectionInt := (sectionImage p I (T := T)).extend intEmbedding

private abbrev sectionTerm (n : ℕ) : (sectionInt p I (T := T)).X (n : ℤ) ≅
    (sectionImage p I (T := T)).X n :=
  (sectionImage p I (T := T)).extendXIso intEmbedding (by simp [intEmbedding])

private def sectionHomEquiv (n : ℤ) :
    ((G).obj ((sectionInt p I (T := T)).X n)) ≃+
      Cochain (single M) (resolutionInt I) n :=
  if hn : 0 ≤ n then
    let i := n.toNat
    let h : intEmbedding.f i = n := by simpa [intEmbedding, i] using Int.toNat_of_nonneg hn
    let e := (sectionImage p I (T := T)).extendXIso intEmbedding h
    let f := I.cocomplex.extendXIso intEmbedding h
    ((G).mapIso e).addCommGroupIsoToAddEquiv.trans
      ((globalCochainEquiv (L.localize (I.cocomplex.X i))).trans
        ((CategoryTheory.Linear.homCongr ℤ (Iso.refl M) f.symm).toAddEquiv.trans (Cochain.fromSingleEquiv (zero_add n)).symm))
  else
    let h := (ComplexShape.notMem_range_embeddingUpIntGE_iff 0 n).2 (lt_of_not_ge hn)
    let hz : IsZero ((G).obj ((sectionInt p I (T := T)).X n)) :=
      (G).map_isZero ((sectionImage p I (T := T)).isZero_extend_X intEmbedding n h)
    let hw : IsZero (AddCommGrpCat.of (M ⟶ (resolutionInt I).X n)) :=
      AddCommGrpCat.isZero_iff_subsingleton.2
        ⟨fun _ _ ↦ (I.cocomplex.isZero_extend_X intEmbedding n h).eq_of_tgt _ _⟩
    (hz.iso hw).addCommGroupIsoToAddEquiv.trans (Cochain.fromSingleEquiv (zero_add n)).symm

private theorem sectionHomEquiv_nat (n : ℕ) (z : (G).obj ((sectionInt p I (T := T)).X (n : ℤ))) :
    sectionHomEquiv p I L (n : ℤ) z =
      Cochain.fromSingleMk
        (globalCochainEquiv (L.localize (I.cocomplex.X n)) ((sectionTerm p I n).hom z) ≫
          (targetTerm I n).inv) (zero_add (n : ℤ)) := by
  simp [sectionHomEquiv, CategoryTheory.Linear.homCongr, targetTerm, sectionTerm]
  rfl

private def sectionToHom :
    (liftComplex (A := A)).obj (sectionInt p I (T := T)) ≅ HomComplex (single M) (resolutionInt I) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (sectionHomEquiv p I L n).toAddCommGrpIso)
    (fun n m h ↦ by
      change n + 1 = m at h
      subst m
      by_cases hn : 0 ≤ n
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        have hd := (sectionImage p I (T := T)).extend_d_eq intEmbedding
          (show intEmbedding.f j = (j : ℤ) by simp [intEmbedding])
          (show intEmbedding.f (j + 1) = (j : ℤ) + 1 by simp [intEmbedding])
        have hi := I.cocomplex.extend_d_eq intEmbedding
          (show intEmbedding.f j = (j : ℤ) by simp [intEmbedding])
          (show intEmbedding.f (j + 1) = (j : ℤ) + 1 by simp [intEmbedding])
        apply AddCommGrpCat.ext
        intro z
        change δ (j : ℤ) ((j : ℤ) + 1) (sectionHomEquiv p I L _ z) =
          sectionHomEquiv p I L ((j : ℤ) + 1) ((sectionInt p I (T := T)).d _ _ z)
        simp only [← Int.natCast_succ, sectionHomEquiv_nat]
        rw [Cochain.δ_fromSingleMk _ _ ((j + 1 : ℕ) : ℤ) ((j + 1 : ℕ) : ℤ) (zero_add _)]
        rw [show (sectionInt p I (T := T)).d (j : ℤ) ((j + 1 : ℕ) : ℤ) =
          (sectionTerm p I j).hom ≫ (sectionImage p I (T := T)).d j (j+1) ≫
            (sectionTerm p I (j+1)).inv from hd,
          show (resolutionInt I).d (j : ℤ) ((j+1 : ℕ) : ℤ) =
            (targetTerm I j).hom ≫ I.cocomplex.d j (j+1) ≫ (targetTerm I (j+1)).inv from hi]
        congr 1
        simp only [ConcreteCategory.comp_apply, Category.assoc, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id, ConcreteCategory.id_apply]
        rw [← ConcreteCategory.comp_apply (sectionTerm p I (j+1)).inv
          (sectionTerm p I (j+1)).hom, Iso.inv_hom_id, ConcreteCategory.id_apply]
        change _ = globalCochainEquiv (L.localize (I.cocomplex.X (j + 1)))
          ((T.map (I.cocomplex.d j (j + 1))).app ⊤ ((sectionTerm p I j).hom z)) ≫ _
        rw [globalCochainEquiv_post, Category.assoc]
      · exact ((G).map_isZero ((sectionImage p I (T := T)).isZero_extend_X intEmbedding n
          ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 n).2 (lt_of_not_ge hn)))).eq_of_src _ _)

private theorem resolutionAugment_quasiIso : QuasiIso (resolutionAugment I) := by
  unfold resolutionAugment
  infer_instance

private instance resolutionInt_injective (n : ℤ) : Injective ((resolutionInt I).X n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact Injective.of_iso (targetTerm I i).symm (I.injective i)
  · exact (I.cocomplex.isZero_extend_X intEmbedding n
      ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 n).2 (lt_of_not_ge hn))).injective

private instance resolutionInt_kInjective : (resolutionInt I).IsKInjective := by
  exact CochainComplex.isKInjective_of_injective (resolutionInt I) 0

private def localizedHom (P : CochainComplex X.Modules ℤ) (n : ℤ) :
    CohomologyClass P (resolutionInt I) n ≃+
      (DerivedCategory.Q.obj P ⟶ (DerivedCategory.Q.obj (resolutionInt I))⟦n⟧) :=
  let e := CohomologyClass.homAddEquiv (K := P) (L := resolutionInt I) (n := n)
  let f := AddEquiv.ofBijective
    (DerivedCategory.Qh.mapAddHom) (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient _ _).obj P) ((resolutionInt I)⟦n⟧))
  let g := CategoryTheory.Linear.homCongr ℤ ((DerivedCategory.quotientCompQhIso X.Modules).app P)
    (((DerivedCategory.quotientCompQhIso X.Modules).app ((resolutionInt I)⟦n⟧)) ≪≫
      (DerivedCategory.Q.commShiftIso n).app (resolutionInt I))
  e.trans (f.trans g.toAddEquiv)

private theorem localizedHom_mk {P : CochainComplex X.Modules ℤ} {n : ℤ}
    (f : P ⟶ (resolutionInt I)⟦n⟧) :
    localizedHom I P n (CohomologyClass.mk (Cocycle.equivHomShift f)) =
      DerivedCategory.Q.map f ≫ (DerivedCategory.Q.commShiftIso n).hom.app (resolutionInt I) := by
  simp [localizedHom, CohomologyClass.homAddEquiv, CohomologyClass.toHom_mk, CategoryTheory.Linear.homCongr]


private def mappedHomologyData (C : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) :
    (((liftComplex (A := A)).obj C).sc n).LeftHomologyData :=
  (ShortComplex.LeftHomologyData.canonical (C.sc n)).map G

private def homologyVia {C : CochainComplex (ModuleCat.{u} A) ℤ}
    {P R : CochainComplex X.Modules ℤ} (φ : (liftComplex (A := A)).obj C ⟶ HomComplex P R)
    (n : ℤ) : (C.homology n) →+ CohomologyClass P R n :=
  (ShortComplex.leftHomologyMap' ((shortComplexFunctor _ _ n).map φ)
    (mappedHomologyData C n) (leftHomologyData P R n)).hom

private theorem homologyVia_cycle {C : CochainComplex (ModuleCat.{u} A) ℤ}
    {P R : CochainComplex X.Modules ℤ} (φ : (liftComplex (A := A)).obj C ⟶ HomComplex P R)
    (n : ℤ) (z : C.cycles n) (y : Cocycle P R n)
    (h : φ.f n (C.iCycles n z) = (y : Cochain P R n)) :
    homologyVia φ n (C.homologyπ n z) = CohomologyClass.mk y := by
  let d := ShortComplex.leftHomologyMapData ((shortComplexFunctor _ _ n).map φ)
    (mappedHomologyData C n) (leftHomologyData P R n)
  have hi := congr($d.commi z)
  change (↑(show Cocycle P R n from d.φK z) : Cochain P R n) = φ.f n (C.iCycles n z) at hi
  have hc : (show Cocycle P R n from d.φK z) = y := Cocycle.ext (hi.trans h)
  have hp := congr($d.commπ z)
  change homologyVia φ n (C.homologyπ n z) = CohomologyClass.mk (d.φK z) at hp
  exact hp.trans (congrArg CohomologyClass.mk hc)

private theorem homologyVia_bijective {C : CochainComplex (ModuleCat.{u} A) ℤ}
    {P R : CochainComplex X.Modules ℤ} (e : (liftComplex (A := A)).obj C ≅ HomComplex P R) (n : ℤ) :
    Function.Bijective (homologyVia e.hom n) :=
  ((ShortComplex.leftHomologyMapIso' ((shortComplexFunctor _ _ n).mapIso e)
    (mappedHomologyData C n) (leftHomologyData P R n)).addCommGroupIsoToAddEquiv).bijective

private theorem equivHomShift_v {P R : CochainComplex X.Modules ℤ} {n : ℤ} (f : P ⟶ R⟦n⟧)
    (i j : ℤ) (h : i + n = j) :
    ((Cocycle.equivHomShift f : Cocycle P R n) : Cochain P R n).v i j h =
      f.f i ≫ (R.shiftFunctorObjXIso n i j h.symm).hom := by
  simp [Cocycle.equivHomShift_apply, Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero i)]

private def precompHomComplex {P P' R : CochainComplex X.Modules ℤ} (f : P' ⟶ P) :
    HomComplex P R ⟶ HomComplex P' R where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z ↦ (Cochain.ofHom f).comp z (zero_add n)
      map_zero' := by simp
      map_add' _ _ := by simp }
  comm' n m _ := AddCommGrpCat.ext fun z ↦ δ_ofHom_comp f z m

private theorem apply_axis {C : CochainComplex (ModuleCat.{u} A) ℤ}
    (a : C ⟶ (D).total (.up ℤ)) (n : ℤ) (i j : ℕ) (h : (i : ℤ) + j = n)
    (g : C.X n ⟶ (Cech p U (T.obj (I.cocomplex.X j))).X i)
    (ha : a.f n = g ≫ (doubleComponentIso (doubleNat p I (T := T)) i j).inv ≫
      (D).ιTotal (.up ℤ) (i : ℤ) (j : ℤ) n h) (z : C.X n) :
    (totalToHom p K I L).f n (a.f n z) =
      doubleSign i j • Cochain.single ((chainTermIso K i).hom ≫
        localCochainEquiv p K (L.localize _) i (g z) ≫ (targetTerm I j).inv) n := by
  have he := congr($(summand_totalToHomTerm p K I L i j n h)
    ((doubleComponentIso (doubleNat p I (T := T)) i j).inv (g z)))
  change (totalToHom p K I L).f n
    ((D).ιTotal (.up ℤ) (i : ℤ) (j : ℤ) n h
      ((doubleComponentIso (doubleNat p I (T := T)) i j).inv (g z))) =
    entry p K I L i j n ((doubleComponentIso (doubleNat p I (T := T)) i j).inv (g z)) at he
  rw [entry_nat] at he
  rw [ha]
  simp only [ConcreteCategory.comp_apply]
  refine he.trans ?_
  simp only [signedEntry, AddMonoidHom.coe_mk, ZeroHom.coe_mk, entryArrow,
    ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]

set_option maxHeartbeats 1000000 in
private theorem apply_section_axis {C : CochainComplex (ModuleCat.{u} A) ℤ}
    (a : C ⟶ (D).total (.up ℤ)) (n : ℕ)
    (g : C.X (n : ℤ) ⟶ (sectionImage p I (T := T)).X n)
    (ha : a.f (n : ℤ) = g ≫ sectionAugmentation (X := Over.mk p) U (T.obj (I.cocomplex.X n)) ≫
      (doubleComponentIso (doubleNat p I (T := T)) 0 n).inv ≫
      (D).ιTotal (.up ℤ) 0 (n : ℤ) (n : ℤ) (zero_add _)) (z : C.X (n : ℤ)) :
    (totalToHom p K I L).f (n : ℤ) (a.f (n : ℤ) z) =
      (precompHomComplex K.augment).f (n : ℤ)
        (Cochain.fromSingleMk
          (globalCochainEquiv (L.localize _) (g z) ≫ (targetTerm I n).inv) (zero_add _)) := by
  let a₀ := sectionAugmentation (X := Over.mk p) U (T.obj (I.cocomplex.X n))
  have h := apply_axis p K I L a (n : ℤ) 0 n (zero_add _) (g ≫ a₀)
    (Category.assoc g a₀ _ ▸ ha)
  rw [h,
    doubleSign_zero_left, one_smul]
  have hloc : localCochainEquiv p K (L.localize _) 0
      ((g ≫ sectionAugmentation (X := Over.mk p) U (T.obj (I.cocomplex.X n))) z) =
      (chainTermIso K 0).inv ≫ K.augment.f 0 ≫
        (singleObjXSelf (.up ℤ) 0 M).hom ≫ globalCochainEquiv (L.localize _) (g z) := by
    apply (K.localize 0 _).injective
    funext t
    rw [localCochainEquiv_apply]
    let x := globalCochainEquiv (L.localize (I.cocomplex.X n)) (g z)
    let k := ((chainTermIso K 0).inv ≫ K.augment.f 0) ≫ (singleObjXSelf (.up ℤ) 0 M).hom
    have he : (chainTermIso K 0).inv ≫ K.augment.f 0 ≫
        (singleObjXSelf (.up ℤ) 0 M).hom ≫ x = k ≫ x := by
      simp only [k, Category.assoc]
    rw [he, K.naturality]
    have haug : K.localize 0 M k t = restrictMap (𝟙 M) (tupleOpen U t) := K.augment_component t
    rw [haug]
    change (L.localize (I.cocomplex.X n)).toLocal (tupleOpen U t) (a₀ (g z) t) = _
    have hlocal := globalCochainEquiv_apply (L.localize (I.cocomplex.X n)) (g z) (tupleOpen U t)
    erw [sectionAugmentation_apply, ← hlocal]
    apply FiniteLocallyFreeDualTensorSpecs.localHom_ext
    intro V y
    simp [restrictMap, postcompose, AdditiveHomOn.apply, x]
  erw [hloc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  apply Cochain.ext
  intro i j hij
  change (Cochain.single _ (n : ℤ)).v i j hij =
    ((Cochain.ofHom K.augment).comp (Cochain.fromSingleMk _ (zero_add (n : ℤ)))
      (zero_add (n : ℤ))).v i j hij
  rw [Cochain.comp_v _ _ _ i i j (add_zero _) hij, Cochain.ofHom_v]
  by_cases hi : i = 0
  · obtain rfl := hi
    obtain rfl : j = (n : ℤ) := by simpa using hij.symm
    simp [Category.assoc]
  · rw [Cochain.single_v_eq_zero _ _ _ _ _ (by simpa using hi),
      Cochain.fromSingleMk_v_eq_zero _ _ _ _ _ hi, Limits.comp_zero]

private theorem resolutionAugment_component :
    (singleObjXSelf (.up ℤ) 0 N).inv ≫ (resolutionAugment I).f 0 ≫ (targetTerm I 0).hom =
      (singleObjXSelf (.up ℕ) 0 N).inv ≫ I.ι.f 0 := by
  unfold resolutionAugment
  rw [comp_f, extendSingleIso_inv_f, extendMap_f _ _ (by simp [intEmbedding] :
    intEmbedding.f 0 = (0 : ℤ))]
  simp [Category.assoc, targetTerm]

private theorem cochain_shifted_roof (n : ℕ) (r : chainInt K ⟶ (single N)⟦(n : ℤ)⟧) :
    (↑(Cocycle.equivHomShift (r ≫ (resolutionAugment I)⟦(n : ℤ)⟧')) :
      Cochain (chainInt K) (resolutionInt I) (n : ℤ)) =
    Cochain.single ((chainTermIso K n).hom ≫ roofComponent K n r ≫
      ((singleObjXSelf (.up ℕ) 0 N).inv ≫ I.ι.f 0) ≫ (targetTerm I 0).inv) (n : ℤ) := by
  rw [Cocycle.equivHomShift_comp_shift]
  apply Cochain.ext
  intro i j hij
  change (((↑(Cocycle.equivHomShift r) : Cochain (chainInt K) (single N) (n : ℤ))).comp
    (Cochain.ofHom (resolutionAugment I)) (add_zero (n : ℤ))).v i j hij = _
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, equivHomShift_v]
  by_cases hi : i = -(n : ℤ)
  · obtain rfl := hi
    obtain rfl : j = 0 := by omega
    have hs := Cochain.single_v
      ((chainTermIso K n).hom ≫ roofComponent K n r ≫
        ((singleObjXSelf (.up ℕ) 0 N).inv ≫ I.ι.f 0) ≫ (targetTerm I 0).inv) (n : ℤ) hij
    erw [hs]
    have haug : (singleObjXSelf (.up ℤ) 0 N).inv ≫ (resolutionAugment I).f 0 =
        ((singleObjXSelf (.up ℕ) 0 N).inv ≫ I.ι.f 0) ≫ (targetTerm I 0).inv :=
      (cancel_mono (targetTerm I 0).hom).mp (by simp [Category.assoc, resolutionAugment_component])
    change _ = (chainTermIso K n).hom ≫
      ((chainTermIso K n).inv ≫ r.f (-(n : ℤ)) ≫
        ((single N).shiftFunctorObjXIso (n : ℤ) (-(n : ℤ)) 0 (by simp)).hom ≫
        (singleObjXSelf (.up ℤ) 0 N).hom) ≫ _ ≫ _
    rw [← haug]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  · rw [Cochain.single_v_eq_zero _ _ _ _ _ hi]
    have hj : j ≠ 0 := by omega
    rw [(isZero_single_obj_X (.up ℤ) 0 N j hj).eq_of_tgt
      (r.f i ≫ ((single N).shiftFunctorObjXIso (n : ℤ) i j hij.symm).hom) 0, Limits.zero_comp]

private theorem single_units_smul {P R : CochainComplex X.Modules ℤ} {i j : ℤ}
    (f : P.X i ⟶ R.X j) (n : ℤ) (u : ℤˣ) :
    u • Cochain.single f n = Cochain.single (u • f) n := by
  apply Cochain.ext
  intro p q h
  by_cases hp : p = i
  · obtain rfl := hp
    by_cases hq : q = j
    · obtain rfl := hq
      simp
    · rw [Cochain.units_smul_v, Cochain.single_v_eq_zero' _ _ _ _ _ hq,
        Cochain.single_v_eq_zero' _ _ _ _ _ hq, smul_zero]
  · rw [Cochain.units_smul_v, Cochain.single_v_eq_zero _ _ _ _ _ hp,
      Cochain.single_v_eq_zero _ _ _ _ _ hp, smul_zero]

private theorem apply_cech_axis {C : CochainComplex (ModuleCat.{u} A) ℤ}
    (b : C ⟶ (D).total (.up ℤ)) (n : ℕ)
    (g : C.X (n : ℤ) ⟶ (Cech p U (T.obj N)).X n)
    (ha : b.f (n : ℤ) = g ≫ ((orderedCechValue p U).map
        (T.map ((singleObjXSelf (.up ℕ) 0 N).inv ≫ I.ι.f 0))).f n ≫
      (doubleComponentIso (doubleNat p I (T := T)) n 0).inv ≫
      (D).ιTotal (.up ℤ) (n : ℤ) 0 (n : ℤ) (add_zero _))
    (z : C.X (n : ℤ)) (r : chainInt K ⟶ (single N)⟦(n : ℤ)⟧)
    (hr : roofComponent K n r = roofSign n • localCochainEquiv p K (L.localize _) n (g z)) :
    (totalToHom p K I L).f (n : ℤ) (b.f (n : ℤ) z) =
      ((Cocycle.equivHomShift (r ≫ (resolutionAugment I)⟦(n : ℤ)⟧') :
        Cocycle (chainInt K) (resolutionInt I) (n : ℤ)) : Cochain (chainInt K) (resolutionInt I) (n : ℤ)) := by
  let η₀ := (singleObjXSelf (.up ℕ) 0 N).inv ≫ I.ι.f 0
  let b₀ := ((orderedCechValue p U).map (T.map η₀)).f n
  have h := apply_axis p K I L b (n : ℤ) n 0 (add_zero _) (g ≫ b₀)
    (Category.assoc g b₀ _ ▸ ha)
  rw [h, cochain_shifted_roof K I n r, single_units_smul]
  have hpost := localCochainEquiv_post p K L η₀ n (g z)
  erw [ConcreteCategory.comp_apply, hpost, hr, ← doubleSign_zero_right]
  let k := localCochainEquiv p K (L.localize N) n (g z)
  have he : (doubleSign n 0 : ℤ) •
        ((chainTermIso K n).hom ≫ k ≫ η₀ ≫ (targetTerm I 0).inv) =
      (chainTermIso K n).hom ≫ ((doubleSign n 0 : ℤ) • k) ≫ η₀ ≫ (targetTerm I 0).inv := by
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  exact congrArg (fun f ↦ Cochain.single f (n : ℤ)) he

private abbrev castDegree (n : ℕ) : intEmbedding.f n = (n : ℤ) := by simp [intEmbedding]

private theorem extend_cycle_component (C : CochainComplex (ModuleCat.{u} A) ℕ)
    (n : ℕ) (z : C.cycles n) :
    (C.extendXIso intEmbedding (castDegree n)).hom
        ((C.extend intEmbedding).iCycles (n : ℤ) ((C.extendCyclesIso intEmbedding (castDegree n)).inv z)) =
      C.iCycles n z := by
  have h : (C.extendCyclesIso intEmbedding (castDegree n)).inv ≫
      (C.extend intEmbedding).iCycles (n : ℤ) ≫ (C.extendXIso intEmbedding (castDegree n)).hom =
      C.iCycles n := by
    rw [← extendCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]
  exact congr($h z)

private theorem extend_cycle_homology (C : CochainComplex (ModuleCat.{u} A) ℕ)
    (n : ℕ) (z : C.cycles n) :
    (C.extend intEmbedding).homologyπ (n : ℤ) ((C.extendCyclesIso intEmbedding (castDegree n)).inv z) =
      (C.extendHomologyIso intEmbedding (castDegree n)).inv (C.homologyπ n z) :=
  congr($(homologyπ_extendHomologyIso_inv (K := C) (e := intEmbedding) (castDegree n)) z).symm

private theorem cycleMap_component {C C' : CochainComplex (ModuleCat.{u} A) ℤ}
    (f : C ⟶ C') (n : ℤ) (z : C.cycles n) :
    C'.iCycles n (cyclesMap f n z) = f.f n (C.iCycles n z) :=
  congr($(cyclesMap_i f n) z)

private theorem homologyMap_cycle {C C' : CochainComplex (ModuleCat.{u} A) ℤ}
    (f : C ⟶ C') (n : ℤ) (z : C.cycles n) :
    homologyMap f n (C.homologyπ n z) = C'.homologyπ n (cyclesMap f n z) :=
  congr($(homologyπ_naturality f n) z)

private def globalResolutionComparison (n : ℕ) :
    (sectionImage p I (T := T)).homology n ≃+
      (inDerived M ⟶ (DerivedCategory.Q.obj (resolutionInt I))⟦(n : ℤ)⟧) :=
  let e := (sectionImage p I (T := T)).extendHomologyIso intEmbedding (castDegree n)
  let e' := ((G).mapIso e.symm).addCommGroupIsoToAddEquiv
  e'.trans ((AddEquiv.ofBijective (homologyVia (sectionToHom p I L).hom (n : ℤ))
    (homologyVia_bijective (sectionToHom p I L) (n : ℤ))).trans (localizedHom I (single M) (n : ℤ)))

private theorem globalResolutionComparison_cycle (n : ℕ)
    (z : (sectionImage p I (T := T)).cycles n) :
    ∃ f : single M ⟶ (resolutionInt I)⟦(n : ℤ)⟧,
      (Cochain.fromSingleEquiv (zero_add (n : ℤ)))
        ((Cocycle.equivHomShift f : Cocycle (single M) (resolutionInt I) (n : ℤ)) : Cochain (single M) (resolutionInt I) (n : ℤ)) =
        globalCochainEquiv (L.localize _) ((sectionImage p I (T := T)).iCycles n z) ≫
          (targetTerm I n).inv ∧
      globalResolutionComparison p I L n ((sectionImage p I (T := T)).homologyπ n z) =
        DerivedCategory.Q.map f ≫ (DerivedCategory.Q.commShiftIso (n : ℤ)).hom.app (resolutionInt I) := by
  let C := sectionImage p I (T := T)
  let z' := (C.extendCyclesIso intEmbedding (castDegree n)).inv z
  let φ := (sectionToHom p I L).hom
  let y : Cocycle (single M) (resolutionInt I) (n : ℤ) :=
    Cocycle.mk (φ.f (n : ℤ) ((sectionInt p I (T := T)).iCycles (n : ℤ) z'))
      ((n : ℤ) + 1) rfl (by
        -- The source cycles are taken before forgetting the base ring.
        have hz : (sectionInt p I (T := T)).d (n : ℤ) ((n : ℤ) + 1)
            ((sectionInt p I (T := T)).iCycles (n : ℤ) z') = 0 := by
          have hv : (sectionInt p I (T := T)).iCycles (n : ℤ) ≫
              (sectionInt p I (T := T)).d (n : ℤ) ((n : ℤ) + 1) = 0 := by
            exact iCycles_d _ _ _
          rw [← ConcreteCategory.comp_apply, hv]
          rfl
        have hc := congr($(φ.comm (n : ℤ) ((n : ℤ) + 1)) ((sectionInt p I (T := T)).iCycles (n : ℤ) z'))
        change δ (n : ℤ) ((n : ℤ) + 1) (φ.f (n : ℤ)
          ((sectionInt p I (T := T)).iCycles (n : ℤ) z')) =
          φ.f ((n : ℤ) + 1) ((sectionInt p I (T := T)).d _ _
            ((sectionInt p I (T := T)).iCycles (n : ℤ) z')) at hc
        rw [hc, hz, map_zero])
  have hy : (y : Cochain _ _ _) = Cochain.fromSingleMk
      (globalCochainEquiv (L.localize _) (C.iCycles n z) ≫ (targetTerm I n).inv) (zero_add (n : ℤ)) := by
    change sectionHomEquiv p I L _ ((sectionInt p I (T := T)).iCycles _ z') = _
    rw [sectionHomEquiv_nat]
    exact congrArg (fun v ↦ Cochain.fromSingleMk (globalCochainEquiv (L.localize _) v ≫
      (targetTerm I n).inv) (zero_add (n : ℤ))) (extend_cycle_component C n z)
  refine ⟨Cocycle.equivHomShift.symm y, ?_, ?_⟩
  · rw [AddEquiv.apply_symm_apply, hy, Cochain.fromSingleEquiv_fromSingleMk]
  · rw [← localizedHom_mk, AddEquiv.apply_symm_apply]
    change localizedHom I _ _
      (homologyVia φ (n : ℤ) ((C.extendHomologyIso intEmbedding (castDegree n)).inv (C.homologyπ n z))) = _
    rw [← extend_cycle_homology C n z]
    exact congrArg (localizedHom I (single M) (n : ℤ)) (homologyVia_cycle φ _ z' y rfl)

private def imageResolution (η : (CochainComplex.single₀ X.Modules).obj (T.obj N) ⟶ imageComplex I (T := T))
    (hι : QuasiIso η) (hinj : ∀ n, Injective ((imageComplex I (T := T)).X n)) :
    InjectiveResolution (T.obj N) where
  cocomplex := imageComplex I
  injective := hinj
  ι := η
  quasiIso := hι

private theorem cechAxisOnCycle
    (b : (Cech p U (T.obj N)).extend intEmbedding ⟶ (D).total (.up ℤ)) (n : ℕ)
    (hb : b.f (n : ℤ) = ((Cech p U (T.obj N)).extendXIso intEmbedding (castDegree n)).hom ≫
      ((orderedCechValue p U).map (T.map ((singleObjXSelf (.up ℕ) 0 N).inv ≫ I.ι.f 0))).f n ≫
      (doubleComponentIso (doubleNat p I (T := T)) n 0).inv ≫
      (D).ιTotal (.up ℤ) (n : ℤ) 0 (n : ℤ) (add_zero _))
    (z : (Cech p U (T.obj N)).cycles n) (r : chainInt K ⟶ (single N)⟦(n : ℤ)⟧)
    (hr : ∀ t : Fin (n + 1) ↪o J, K.localize n N (roofComponent K n r) t =
      roofSign n • (L.localize N).toLocal (tupleOpen U t) ((Cech p U (T.obj N)).iCycles n z t)) :
    homologyVia (totalToHom p K I L) (n : ℤ)
      (homologyMap b (n : ℤ) (((Cech p U (T.obj N)).extend intEmbedding).homologyπ (n : ℤ)
        (((Cech p U (T.obj N)).extendCyclesIso intEmbedding (castDegree n)).inv z))) =
      CohomologyClass.mk (Cocycle.equivHomShift (r ≫ (resolutionAugment I)⟦(n : ℤ)⟧')) := by
  let C := Cech p U (T.obj N)
  let z' := (C.extendCyclesIso intEmbedding (castDegree n)).inv z
  change homologyVia (totalToHom p K I L) (n : ℤ)
    (homologyMap b (n : ℤ) ((C.extend intEmbedding).homologyπ (n : ℤ) z')) = _
  rw [homologyMap_cycle b (n : ℤ) z']
  apply homologyVia_cycle
  have hr' : roofComponent K n r = roofSign n • localCochainEquiv p K (L.localize N) n
      ((C.extendXIso intEmbedding (castDegree n)).hom ((C.extend intEmbedding).iCycles (n : ℤ) z')) := by
    have h : (C.extendXIso intEmbedding (castDegree n)).hom
        ((C.extend intEmbedding).iCycles (n : ℤ) z') = C.iCycles n z := extend_cycle_component C n z
    rw [h]
    apply (K.localize n N).injective
    funext t
    rw [hr, map_zsmul, Pi.smul_apply, localCochainEquiv_apply]
  exact (congrArg ((totalToHom p K I L).f (n : ℤ)) (cycleMap_component b (n : ℤ) z')).trans
    (apply_cech_axis p K I L b n (C.extendXIso intEmbedding (castDegree n)).hom hb
      ((C.extend intEmbedding).iCycles (n : ℤ) z') r hr')

private theorem sectionAxisOnCycle
    (a : sectionInt p I (T := T) ⟶ (D).total (.up ℤ)) (n : ℕ)
    (ha : a.f (n : ℤ) = (sectionTerm p I n).hom ≫
      sectionAugmentation (X := Over.mk p) U (T.obj (I.cocomplex.X n)) ≫
      (doubleComponentIso (doubleNat p I (T := T)) 0 n).inv ≫
      (D).ιTotal (.up ℤ) 0 (n : ℤ) (n : ℤ) (zero_add _))
    (w : (sectionImage p I (T := T)).cycles n)
    (g : single M ⟶ (resolutionInt I)⟦(n : ℤ)⟧)
    (hg : (Cochain.fromSingleEquiv (zero_add (n : ℤ)))
      (↑(Cocycle.equivHomShift g) : Cochain (single M) (resolutionInt I) (n : ℤ)) =
      globalCochainEquiv (L.localize _) ((sectionImage p I (T := T)).iCycles n w) ≫ (targetTerm I n).inv) :
    homologyVia (totalToHom p K I L) (n : ℤ)
      (homologyMap a (n : ℤ) ((sectionInt p I (T := T)).homologyπ (n : ℤ)
        (((sectionImage p I (T := T)).extendCyclesIso intEmbedding (castDegree n)).inv w))) =
      CohomologyClass.mk (Cocycle.equivHomShift (K.augment ≫ g)) := by
  let S := sectionImage p I (T := T)
  let w' := (S.extendCyclesIso intEmbedding (castDegree n)).inv w
  change homologyVia (totalToHom p K I L) (n : ℤ)
    (homologyMap a (n : ℤ) ((S.extend intEmbedding).homologyπ (n : ℤ) w')) = _
  rw [homologyMap_cycle a (n : ℤ) w']
  apply homologyVia_cycle
  refine (congrArg ((totalToHom p K I L).f (n : ℤ)) (cycleMap_component a (n : ℤ) w')).trans ?_
  refine (apply_section_axis p K I L a n (sectionTerm p I n).hom ha
    ((sectionInt p I (T := T)).iCycles (n : ℤ) w')).trans ?_
  have h : (sectionTerm p I n).hom ((sectionInt p I (T := T)).iCycles (n : ℤ) w') =
      S.iCycles n w := extend_cycle_component S n w
  rw [h, ← hg, Cochain.fromSingleMk_fromSingleEquiv, Cocycle.equivHomShift_comp]
  rfl

set_option maxHeartbeats 1100000 in
private theorem compareResolution
    (η : (CochainComplex.single₀ X.Modules).obj (T.obj N) ⟶ imageComplex I (T := T))
    (hη : QuasiIso η) (hinj : ∀ n, Injective ((imageComplex I (T := T)).X n))
    (h₀ : η.f 0 = T.map ((singleObjXSelf (.up ℕ) 0 N).inv ≫ I.ι.f 0))
    (e : ∀ n : ℕ, (Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue p ⊤ n).obj
      (T.obj N) ≅ (Cech p U (T.obj N)).homology n)
    (he : IsResolutionComparison p U (imageResolution I η hη hinj) e) (n : ℕ) :
    ∃ κ : (Cech p U (T.obj N)).homology n ≃+
        (inDerived M ⟶ (DerivedCategory.Q.obj (resolutionInt I))⟦(n : ℤ)⟧),
      (∀ x, κ x = classToDerived p K (L.localize N) n x ≫
        (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map (resolutionAugment I))) ∧
      ∀ z : (sectionImage p I (T := T)).cycles n,
        κ ((e n).hom
          ((Specs.SchemeFoundations.AffineCoverCohomology.sectionCohomologyIso p n).hom.app _
            ((InjectiveResolution.isoRightDerivedObj (C := (Over.mk p).left.Modules)
              (imageResolution I η hη hinj) (sectionsFunctor (Over.mk p)) n).inv
              ((sectionImage p I (T := T)).homologyπ n z)))) =
          globalResolutionComparison p I L n ((sectionImage p I (T := T)).homologyπ n z) := by
  let C := Cech p U (T.obj N)
  let S := sectionImage p I (T := T)
  let B := imageResolution I η hη hinj
  let e₁ : C.homology n ≅ S.homology n := (e n).symm ≪≫
    (sectionCohomologyIso p n).symm.app _ ≪≫
      InjectiveResolution.isoRightDerivedObj (C := (Over.mk p).left.Modules)
        B (sectionsFunctor (Over.mk p)) n
  let κ := ((G).mapIso e₁).addCommGroupIsoToAddEquiv.trans (globalResolutionComparison p I L n)
  refine ⟨κ, ?_, ?_⟩
  · obtain ⟨a, b, _, _, ha, hb, hab, _⟩ := he
    intro x
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance x
    obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (S.homologyπ n)).mp inferInstance (e₁.hom x)
    obtain ⟨g, hg, hcmp⟩ := globalResolutionComparison_cycle p I L n w
    obtain ⟨r, hr⟩ := cochain_hasRoof p K (L.localize N) n z
    let z' := (C.extendCyclesIso intEmbedding (castDegree n)).inv z
    let w' := (S.extendCyclesIso intEmbedding (castDegree n)).inv w
    have htotal : homologyMap b (n : ℤ) ((C.extend intEmbedding).homologyπ _ z') =
        homologyMap a (n : ℤ) ((S.extend intEmbedding).homologyπ _ w') := by
      change homologyMap b (n : ℤ) ((C.extend intEmbedding).homologyπ _ z') =
        homologyMap a (n : ℤ) ((S.extend intEmbedding).homologyπ _ w')
      erw [extend_cycle_homology C n z, extend_cycle_homology S n w, hz, hw]
      have hh : (C.extendHomologyIso intEmbedding (castDegree n)).inv ≫ homologyMap b (n : ℤ) =
          e₁.hom ≫ (S.extendHomologyIso intEmbedding (castDegree n)).inv ≫ homologyMap a (n : ℤ) := by
        let s₁ := (sectionCohomologyIso p n).inv.app (T.obj N)
        let s₂ := (InjectiveResolution.isoRightDerivedObj (C := (Over.mk p).left.Modules)
          B (sectionsFunctor (Over.mk p)) n).hom
        have he₁ : (e n).hom ≫ e₁.hom = s₁ ≫ s₂ := by
          change (e n).hom ≫ ((e n).inv ≫ s₁ ≫ s₂) = _
          exact (e n).hom_inv_id_assoc _
        apply (cancel_epi (e n).hom).mp
        rw [← Category.assoc (e n).hom e₁.hom, he₁, Category.assoc]
        exact hab n
      exact congr($hh x)
    have hb' : b.f (n : ℤ) = (C.extendXIso intEmbedding (castDegree n)).hom ≫
        ((orderedCechValue p U).map (T.map ((singleObjXSelf (.up ℕ) 0 N).inv ≫ I.ι.f 0))).f n ≫
        (doubleComponentIso (doubleNat p I (T := T)) n 0).inv ≫
        (D).ιTotal (.up ℤ) (n : ℤ) 0 (n : ℤ) (add_zero _) := by
      exact (hb n).trans (congrArg (fun t ↦ (C.extendXIso intEmbedding (castDegree n)).hom ≫
        ((orderedCechValue p U).map t).f n ≫ (doubleComponentIso (doubleNat p I (T := T)) n 0).inv ≫
        (D).ιTotal (.up ℤ) (n : ℤ) 0 (n : ℤ) (add_zero _)) h₀)
    have hl := cechAxisOnCycle p K I L b n hb' z r hr
    have hh := sectionAxisOnCycle p K I L a n (ha n) w g hg
    have h := hl.symm.trans ((congrArg (homologyVia (totalToHom p K I L) (n : ℤ)) htotal).trans hh)
    have hD := congrArg (localizedHom I (chainInt K) (n : ℤ)) h
    rw [localizedHom_mk, localizedHom_mk] at hD
    let Q := DerivedCategory.Q (C := X.Modules)
    letI : IsIso (Q.map K.augment) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 K.quasiIso
    have hroof : classToDerived p K (L.localize N) n x = roof K n r := by
      rw [← hz, classToDerived_class]
      change roof K n (cocycleRoofMap p K (L.localize N) n z) = roof K n r
      apply congrArg (roof K n)
      apply roofComponent_injective K n
      apply (K.localize n N).injective
      funext t
      exact ((cochain_hasRoof p K (L.localize N) n z).choose_spec t).trans (hr t).symm
    change globalResolutionComparison p I L n (e₁.hom x) = _
    rw [← hw, hcmp, hroof]
    have hD' := congrArg (inv (Q.map K.augment) ≫ ·) hD
    simp only [Functor.map_comp, Category.assoc] at hD'
    have hcancel : inv (Q.map K.augment) ≫ DerivedCategory.Q.map K.augment ≫
        DerivedCategory.Q.map g ≫ (Q.commShiftIso (n : ℤ)).hom.app (resolutionInt I) =
        DerivedCategory.Q.map g ≫ (Q.commShiftIso (n : ℤ)).hom.app (resolutionInt I) :=
      IsIso.inv_hom_id_assoc _ _
    rw [Functor.commShiftIso_hom_naturality, hcancel] at hD'
    simpa only [roof, Category.assoc] using hD'.symm
  · intro z
    change globalResolutionComparison p I L n (e₁.hom _) = _
    have h : e₁.hom (e₁.inv (S.homologyπ n z)) = S.homologyπ n z :=
      congr($(e₁.inv_hom_id) (S.homologyπ n z))
    exact congrArg (globalResolutionComparison p I L n) h


private theorem resolvedComparison
    (η : (CochainComplex.single₀ X.Modules).obj (T.obj N) ⟶ imageComplex I (T := T))
    (hη : QuasiIso η) (hinj : ∀ n, Injective ((imageComplex I (T := T)).X n))
    (h₀ : η.f 0 = T.map ((singleObjXSelf (.up ℕ) 0 N).inv ≫ I.ι.f 0))
    (e : ∀ n : ℕ, (Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue p ⊤ n).obj
      (T.obj N) ≅ (Cech p U (T.obj N)).homology n)
    (he : IsResolutionComparison p U (imageResolution I η hη hinj) e) :
    ∃ bij : ∀ n : ℕ, Function.Bijective (classToDerived p K (L.localize N) n),
      IsCanonicalComparison p U I (imageResolution I η hη hinj)
        (fun n ↦ L.localize (I.cocomplex.X n)) e
        (fun n ↦ AddEquiv.ofBijective _ (bij n)) := by
  let Q := DerivedCategory.Q (C := X.Modules)
  have hq : IsIso (Q.map (resolutionAugment I)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (resolutionAugment_quasiIso I)
  let k (n : ℕ) := (compareResolution p K I L η hη hinj h₀ e he n)
  let κ (n : ℕ) := (k n).choose
  let s (n : ℕ) := (CategoryTheory.Linear.homCongr ℤ (Iso.refl (inDerived M))
    ((shiftFunctor _ (n : ℤ)).mapIso (asIso (Q.map (resolutionAugment I))))).toAddEquiv
  have hs (n : ℕ) (x : (Cech p U (T.obj N)).homology n) :
      s n (classToDerived p K (L.localize N) n x) = κ n x := by
    simpa [s, κ, CategoryTheory.Linear.homCongr] using ((k n).choose_spec.1 x).symm
  have hb (n : ℕ) : Function.Bijective (classToDerived p K (L.localize N) n) := by
    have hf : (s n) ∘ classToDerived p K (L.localize N) n = κ n := funext (hs n)
    exact (Function.Bijective.of_comp_iff' (s n).bijective _).mp (hf ▸ (κ n).bijective)
  refine ⟨hb, ?_⟩
  intro n z
  obtain ⟨f, hf, hg⟩ := globalResolutionComparison_cycle p I L n z
  refine ⟨f, ?_, ?_⟩
  · have h : (singleObjXSelf (.up ℤ) 0 M).inv ≫ f.f 0 ≫
        ((resolutionInt I).shiftFunctorObjXIso (n : ℤ) 0 (n : ℤ) (zero_add _).symm).hom =
          globalCochainEquiv (L.localize _) ((sectionImage p I (T := T)).iCycles n z) ≫
            (targetTerm I n).inv := by
      change (singleObjXSelf (.up ℤ) 0 M).inv ≫
        ((↑(Cocycle.equivHomShift f) : Cochain (single M) (resolutionInt I) (n : ℤ)).v
          0 (n : ℤ) (zero_add _)) = _ at hf
      rw [equivHomShift_v] at hf
      exact hf
    simp only [Category.assoc]
    have h' := congrArg (fun v ↦ v ≫ (targetTerm I n).hom) h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
    rw [h']
    exact (globalLocalEquiv M _).apply_symm_apply _
  · exact ((k n).choose_spec.1 _).symm.trans (((k n).choose_spec.2 z).trans hg)

private theorem mappedResolutionComponent [T.PreservesHomology] [T.PreservesInjectiveObjects] :
    (mapResolution T I).ι.f 0 = T.map ((singleObjXSelf (.up ℕ) 0 N).inv ≫ I.ι.f 0) := by
  simp only [mapResolution, comp_f, singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, Functor.map_comp, Category.assoc]
  change (singleObjXSelf (.up ℕ) 0 (T.obj N)).hom ≫ _ = _
  rfl

private theorem internalResolved (hM : IsFiniteLocallyFree M)
    (hN : N.IsQuasicoherent) (e : CoverComparison p U)
    (he : ∀ (F : X.Modules) (hF : F.IsQuasicoherent) (B : InjectiveResolution F),
      IsResolutionComparison p U B (e F hF)) :
    ∃ hF : (internalHom M N).IsQuasicoherent,
      ∃ hA : (internalHomFunctor M).Additive,
        letI := hA
        ∃ hH : (internalHomFunctor M).PreservesHomology,
          letI := hH
          ∃ hI : (internalHomFunctor M).PreservesInjectiveObjects,
            letI := hI
            ∃ b : ∀ n, Function.Bijective (classToDerived p K (internalHomCoefficients M N) n),
              ∀ I : InjectiveResolution N,
                IsCanonicalComparison p U I (mapResolution (internalHomFunctor M) I)
                  (fun n ↦ internalHomCoefficients M (I.cocomplex.X n)) (e _ hF)
                  (fun n ↦ AddEquiv.ofBijective _ (b n)) := by
  let hF := SchemeFoundations.FiniteLocallyFreeDualTensor.internalHom_isQuasicoherent M N hM hN
  obtain ⟨hA, hL, hC⟩ := SchemeFoundations.FiniteLocallyFreeDualTensor.internalHom_exact M hM
  letI := hA
  letI := hL
  letI := hC
  let hH : (internalHomFunctor M).PreservesHomology := inferInstance
  let hI := SchemeFoundations.FiniteLocallyFreeDualTensor.internalHom_preservesInjectives M hM
  letI := hH
  letI := hI
  refine ⟨hF, hA, hH, hI, ?_⟩
  have step (I : InjectiveResolution N) :=
    resolvedComparison p K I (internalCoefficientFamily M)
      (mapResolution (internalHomFunctor M) I).ι
      (mapResolution (internalHomFunctor M) I).quasiIso
      (mapResolution (internalHomFunctor M) I).injective
      (mappedResolutionComponent I (T := internalHomFunctor M))
      (e _ hF) (he _ hF (mapResolution (internalHomFunctor M) I))
  obtain ⟨b, _⟩ := step (injectiveResolution N)
  exact ⟨b, fun I ↦ (step I).choose_spec⟩

private theorem unitResolved (K : CechSource U (unit X))
    (hN : N.IsQuasicoherent) (e : CoverComparison p U)
    (he : ∀ (F : X.Modules) (hF : F.IsQuasicoherent) (B : InjectiveResolution F),
      IsResolutionComparison p U B (e F hF)) :
    ∃ b : ∀ n, Function.Bijective (classToDerived p K (unitCoefficients N) n),
      ∀ I : InjectiveResolution N,
        IsCanonicalComparison p U I I (fun n ↦ unitCoefficients (I.cocomplex.X n))
          (e N hN) (fun n ↦ AddEquiv.ofBijective _ (b n)) := by
  have step (I : InjectiveResolution N) :=
    resolvedComparison p K I (unitCoefficientFamily X) I.ι I.quasiIso I.injective
      (by simp [singleObjXSelf, singleObjXIsoOfEq]) (e N hN) (he N hN I)
  obtain ⟨b, _⟩ := step (injectiveResolution N)
  exact ⟨b, fun I ↦ (step I).choose_spec⟩

end TotalComparison

section Naturality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {U : J → X.Opens} {M M' N N' : X.Modules}
variable (K : CechSource U M) (K' : CechSource U M') (f : M' ⟶ M)

private theorem precompose_restrict {P : X.Modules} {V W : X.Opens}
    (i : W ⟶ V) (a : HomOn M P V) :
    (precompose f a).restrict i = precompose f (a.restrict i) :=
  FiniteLocallyFreeDualTensorSpecs.localHom_ext fun _ _ ↦ rfl

private theorem precompose_postcompose {P Q : X.Modules} (g : P ⟶ Q) {V : X.Opens}
    (a : HomOn M P V) :
    precompose f (postcompose g a) = postcompose g (precompose f a) :=
  FiniteLocallyFreeDualTensorSpecs.localHom_ext fun _ _ ↦ rfl

private def precomposeAdd {P : X.Modules} (V : X.Opens) : HomOn M P V →+ HomOn M' P V where
  toFun := precompose f
  map_zero' := FiniteLocallyFreeDualTensorSpecs.localHom_ext fun _ _ ↦ rfl
  map_add' _ _ := FiniteLocallyFreeDualTensorSpecs.localHom_ext fun _ _ ↦ rfl

private def coefficientSourceTerm (n : ℕ) : K'.chain.X n ⟶ K.chain.X n :=
  (K'.localize n _).symm fun t ↦ precompose f (K.localize n _ (𝟙 _) t)

private theorem coefficientSourceTerm_localize (n : ℕ) {P : X.Modules}
    (g : K.chain.X n ⟶ P) (t : Fin (n + 1) ↪o J) :
    K'.localize n P (coefficientSourceTerm K K' f n ≫ g) t = precompose f (K.localize n P g t) := by
  rw [K'.naturality, coefficientSourceTerm, AddEquiv.apply_symm_apply, ← precompose_postcompose,
    ← K.naturality, Category.id_comp]

private def coefficientSourceMap : K'.chain ⟶ K.chain where
  f := coefficientSourceTerm K K' f
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    apply (K'.localize (j+1) (K.chain.X j)).injective
    funext t
    change K'.localize _ _ (coefficientSourceTerm K K' f _ ≫ K.chain.d _ _) t =
      K'.localize _ _ (K'.chain.d _ _ ≫ coefficientSourceTerm K K' f _) t
    rw [coefficientSourceTerm_localize, K'.boundary, ← Category.comp_id (K.chain.d _ _),
      K.boundary]
    change precomposeAdd f _ _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [map_zsmul]
    change (-1 : ℤ)^ (v : ℕ) •
      precompose f ((K.localize j _ (𝟙 _) (v.succAboveOrderEmb.trans t)).restrict
        (homOfLE (tupleOpen_le U t v.succAboveOrderEmb))) = _
    rw [← precompose_restrict, coefficientSourceTerm, AddEquiv.apply_symm_apply]

private abbrev singleMap {P Q : X.Modules} (g : P ⟶ Q) :=
  (CochainComplex.singleFunctor X.Modules 0).map g

private abbrev coefficientSourceMapInt :=
  extendMap (coefficientSourceMap K K' f) ComplexShape.embeddingDownNat

private theorem coefficientSourceMap_augment :
    coefficientSourceMapInt K K' f ≫ K.augment = K'.augment ≫ singleMap f := by
  apply HomologicalComplex.to_single_hom_ext
  apply (cancel_epi (chainTermIso K' 0).inv).mp
  apply (cancel_mono (singleObjXSelf (.up ℤ) 0 M).hom).mp
  simp only [comp_f, Category.assoc]
  change _ ≫ (extendMap (coefficientSourceMap K K' f) ComplexShape.embeddingDownNat).f 0 ≫ _ ≫ _ =
    _ ≫ K'.augment.f 0 ≫ (singleMap f).f 0 ≫ _
  rw [extendMap_f _ _ (by simp : ComplexShape.embeddingDownNat.f 0 = (0 : ℤ))]
  simp only [Category.assoc, chainTermIso, Iso.inv_hom_id_assoc, singleMap,
    CochainComplex.singleFunctor, single_map_f_self]
  apply (K'.localize 0 M).injective
  funext t
  simp only [coefficientSourceMap, Iso.inv_hom_id, Category.comp_id]
  have hh := coefficientSourceTerm_localize K K' f 0
    ((chainTermIso K 0).inv ≫ K.augment.f 0 ≫ (singleObjXSelf (.up ℤ) 0 M).hom) t
  rw [hh, ← Category.assoc, K.augment_component]
  have haug := K'.augment_component t
  change _ = K'.localize 0 M (((chainTermIso K' 0).inv ≫ K'.augment.f 0 ≫
    (singleObjXSelf (.up ℤ) 0 M').hom) ≫ f) t
  rw [K'.naturality]
  have he : K'.localize 0 M' ((chainTermIso K' 0).inv ≫ K'.augment.f 0 ≫
      (singleObjXSelf (.up ℤ) 0 M').hom) t = restrictMap (𝟙 M') (tupleOpen U t) := by
    simpa only [Category.assoc, chainTermIso] using haug
  rw [he]
  apply FiniteLocallyFreeDualTensorSpecs.localHom_ext
  intro V x
  simp [precompose, postcompose, restrictMap, AdditiveHomOn.apply]

private theorem roofComponent_coefficientSourceMap (n : ℕ)
    (g : chainInt K ⟶ (single N)⟦(n : ℤ)⟧) :
    roofComponent K' n (coefficientSourceMapInt K K' f ≫ g) =
      coefficientSourceTerm K K' f n ≫ roofComponent K n g := by
  simp only [roofComponent, coefficientSourceMapInt, comp_f,
    extendMap_f (coefficientSourceMap K K' f) _
      (by simp : ComplexShape.embeddingDownNat.f n = -(n : ℤ)),
    Category.assoc, Iso.inv_hom_id_assoc]
  rfl

private theorem roofComponent_postcompose (n : ℕ) (a : chainInt K ⟶ (single N)⟦(n : ℤ)⟧)
    (g : N ⟶ N') :
    roofComponent K n (a ≫ (shiftFunctor _ (n : ℤ)).map (singleMap g)) =
      roofComponent K n a ≫ g := by
  simp only [roofComponent, comp_f, Category.assoc]
  rw [CochainComplex.shiftFunctor_map_f']
  have h := XIsoOfEq_hom_naturality (singleMap g) (show -(n : ℤ) + n = 0 by simp)
  change (singleMap g).f (-(n : ℤ) + n) ≫
    ((single N').shiftFunctorObjXIso (n : ℤ) (-(n : ℤ)) 0 (by simp)).hom = _ at h
  rw [reassoc_of% h]
  simp [singleMap, CochainComplex.singleFunctor, single_map_f_self, Category.assoc]

private theorem classToDerived_naturality (p : X ⟶ Spec A)
    {F F' : X.Modules} (L : LocalCoefficients M N F) (L' : LocalCoefficients M' N' F')
    (g : N ⟶ N') (h : F ⟶ F')
    (hL : ∀ V (x : Γ(F, V)), L'.toLocal V (h.app V x) =
      postcompose g (precompose f (L.toLocal V x)))
    (n : ℕ) (x : (Cech p U F).homology n) :
    classToDerived p K' L' n (homologyMap ((orderedCechValue p U).map h) n x) =
      DerivedCategory.Q.map (singleMap f) ≫ classToDerived p K L n x ≫
        (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map (singleMap g)) := by
  have hs : Function.Surjective ((Cech p U F).homologyπ n) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨z, rfl⟩ := hs x
  let hC := (orderedCechValue p U).map h
  let z' := cyclesMap hC n z
  have hp : homologyMap hC n ((Cech p U F).homologyπ n z) =
      (Cech p U F').homologyπ n z' :=
    congr($(homologyπ_naturality hC n) z)
  rw [hp, classToDerived_class, classToDerived_class]
  obtain ⟨a, ha⟩ := cochain_hasRoof p K L n z
  obtain ⟨a', ha'⟩ := cochain_hasRoof p K' L' n z'
  have ha₀ : cocycleRoofMap p K L n z = a := by
    apply roofComponent_injective K n
    apply (K.localize n N).injective
    funext t
    exact ((cochain_hasRoof p K L n z).choose_spec t).trans (ha t).symm
  have ha₁ : cocycleRoofMap p K' L' n z' = a' := by
    apply roofComponent_injective K' n
    apply (K'.localize n N').injective
    funext t
    exact ((cochain_hasRoof p K' L' n z').choose_spec t).trans (ha' t).symm
  have ha₂ : a' = (coefficientSourceMapInt K K' f ≫ a) ≫
      (shiftFunctor _ (n : ℤ)).map (singleMap g) := by
    apply roofComponent_injective K' n
    apply (K'.localize n N').injective
    funext t
    rw [ha', roofComponent_postcompose, K'.naturality, roofComponent_coefficientSourceMap,
      coefficientSourceTerm_localize, ha]
    have hz : (Cech p U F').iCycles n z' = hC.f n ((Cech p U F).iCycles n z) :=
      congr($(cyclesMap_i hC n) z)
    rw [hz]
    change roofSign n • L'.toLocal _ (h.app _ _) = _
    rw [hL]
    let a := L.toLocal (tupleOpen U t) ((Cech p U F).iCycles n z t)
    change roofSign n • postcompose g (precompose f a) =
      postcompose g (precompose f (roofSign n • a))
    rw [← precompose_postcompose, ← precompose_postcompose]
    change roofSign n • precomposeAdd f _ (postcompose g a) =
      precomposeAdd f _ (postcompose g (roofSign n • a))
    rw [← map_zsmul]
    congr 1
    apply FiniteLocallyFreeDualTensorSpecs.localHom_ext
    intro V s
    change roofSign n • g.app V.left (a.val.apply V s) =
      g.app V.left (roofSign n • a.val.apply V s)
    exact ((g.app V.left).hom.map_zsmul _ _).symm
  change roof K' n (cocycleRoofMap p K' L' n z') = _ ≫ roof K n (cocycleRoofMap p K L n z) ≫ _
  rw [ha₀, ha₁, ha₂]
  let Q := DerivedCategory.Q (C := X.Modules)
  letI : IsIso (Q.map K.augment) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules K.augment).2 K.quasiIso
  letI : IsIso (Q.map K'.augment) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules K'.augment).2 K'.quasiIso
  have hcmp : inv (Q.map K'.augment) ≫ Q.map (coefficientSourceMapInt K K' f) =
      Q.map (singleMap f) ≫ inv (Q.map K.augment) := by
    apply (cancel_mono (Q.map K.augment)).mp
    rw [Category.assoc, ← Q.map_comp, coefficientSourceMap_augment, Q.map_comp,
      IsIso.inv_hom_id_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  simp only [roof, Functor.map_comp, Category.assoc, Functor.commShiftIso_hom_naturality_assoc]
  rw [reassoc_of% hcmp, Functor.commShiftIso_hom_naturality]

end Naturality


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
theorem orderedRoofComparison : orderedRoofComparisonType.{u} := by
  intro A X p _ J _ _ U hU hAff
  obtain ⟨e, e_natural, he⟩ :=
    SchemeFoundations.AffineCoverCohomology.separatedCoverComparison p U hU hAff
  let K (M : X.Modules) := (orderedSource U hU M).choose
  let b (M N : X.Modules) (hM : IsFiniteLocallyFree M) (hN : N.IsQuasicoherent) :=
    (((internalResolved p (K M) hM hN e he).choose_spec.choose_spec.choose_spec.choose_spec).choose)
  let b' (N : X.Modules) (hN : N.IsQuasicoherent) := (unitResolved p (K (unit X)) hN e he).choose
  refine ⟨e, internalHomCoefficients, unitCoefficients,
    (fun M N hM hN n ↦ AddEquiv.ofBijective _ (b M N hM hN n)),
    (fun N hN n ↦ AddEquiv.ofBijective _ (b' N hN n)),
    e_natural, he, internalHomCoefficients_eq, unitCoefficients_eq, ?_, ?_, ?_, ?_⟩
  · intro M N hM hN
    refine ⟨classComparison_of_bijective p (K M) _ (b M N hM hN), ?_⟩
    obtain ⟨hF, hA, hH, hI, _, h⟩ := internalResolved p (K M) hM hN e he
    exact ⟨hF, hA, hH, hI, h⟩
  · intro N hN
    exact ⟨classComparison_of_bijective p (K (unit X)) _ (b' N hN),
      (unitResolved p (K (unit X)) hN e he).choose_spec⟩
  · intro M M' N N' f g hM hM' hN hN' n x
    exact classToDerived_naturality (K M) (K M') f p
      (internalHomCoefficients M N) (internalHomCoefficients M' N') g (mapInternalHom f g)
      (internalCoefficients_map f g) n x
  · intro N N' g hN hN' n x
    simpa [singleMap] using classToDerived_naturality (K (unit X)) (K (unit X)) (𝟙 _) p
      (unitCoefficients N) (unitCoefficients N') g g
      (fun V z ↦ ((unitCoefficientFamily X).post g V z).trans
        (congrArg (postcompose g) (FiniteLocallyFreeDualTensorSpecs.localHom_ext fun _ _ ↦ rfl))) n x

end SchemeFoundations.OrderedCechRoofComparison
