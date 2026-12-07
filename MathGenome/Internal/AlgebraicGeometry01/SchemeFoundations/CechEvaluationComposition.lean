import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CechEvaluationComposition
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OrderedCechRoofComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OrderedCechSource
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.CechEvaluationComposition
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open Specs.SchemeFoundations.OrderedCechSource
open Specs.SchemeFoundations.OrderedCechRoofComparison
open SchemeFoundations.OrderedCechSource
open SchemeFoundations.OrderedCechRoofComparison
open _root_.SchemeFoundations.LineBundleSpecs
open _root_.SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.CechEvaluationComposition

attribute [local instance] HasDerivedCategory.standard

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]
variable {U : J → X.Opens}

open private postcompose_restrict restrictMap_restrict
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OrderedCechSource
open private cochainClosed chainInt chainTermIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OrderedCechRoofComparison

section RoofLifts

variable {U : J → X.Opens}

private theorem roofSign_add (a b : ℕ) :
    roofSign (a + b) = ((-1 : ℤ) ^ (a * b)) * roofSign a * roofSign b := by
  have triangular (n : ℕ) : n * (n + 1) / 2 = ∑ i ∈ Finset.range (n + 1), i := by
    rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm (n + 1)]
  have add_triangle (n : ℕ) (m : ℕ) :
      ∑ i ∈ Finset.range (n + m + 1), i =
        n * m + (∑ i ∈ Finset.range (n + 1), i) + ∑ i ∈ Finset.range (m + 1), i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show n + (m + 1) + 1 = (n + m + 1) + 1 by omega, Finset.sum_range_succ, ih,
        Finset.sum_range_succ (fun i : ℕ ↦ i) (m + 1), Nat.mul_succ]
      omega
  simp only [roofSign, triangular, add_triangle, pow_add]

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- Composition of roofs when the left numerator lifts to the shifted
source complex of the right roof. -/
theorem roof_comp_of_lift {M N P : X.Modules} (K : CechSource U M) (L : CechSource U N)
    (a b : ℕ) (f : chainInt K ⟶ (chainInt L)⟦(a : ℤ)⟧)
    (g : chainInt L ⟶ (single P)⟦(b : ℤ)⟧) :
    roof K (a + b) (ShiftedHom.comp f g (by omega)) =
      shiftedComposition a b (roof K a (f ≫ (shiftFunctor _ (a : ℤ)).map L.augment))
        (roof L b g) := by
  let Q := DerivedCategory.Q (C := X.Modules)
  letI : IsIso (Q.map K.augment) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules K.augment).2 K.quasiIso
  letI : IsIso (Q.map L.augment) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules L.augment).2 L.quasiIso
  let h : (b : ℤ) + a = ((a + b : ℕ) : ℤ) := by omega
  change inv (Q.map K.augment) ≫ (ShiftedHom.comp f g h).map Q =
    ShiftedHom.comp
      (inv (Q.map K.augment) ≫ (show ShiftedHom (chainInt K) (single N) (a : ℤ) from
        f ≫ (shiftFunctor _ (a : ℤ)).map L.augment).map Q)
      (inv (Q.map L.augment) ≫ (show ShiftedHom (chainInt L) (single P) (b : ℤ) from g).map Q) h
  rw [ShiftedHom.map_comp]
  simp only [ShiftedHom.comp, ShiftedHom.map, Functor.map_comp, Category.assoc]
  rw [Functor.commShiftIso_hom_naturality_assoc]
  simp only [← Functor.map_comp_assoc, IsIso.hom_inv_id_assoc]

end RoofLifts

section FrontAndBack

private theorem succAbove_val {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  simp [Fin.succAbove, Fin.lt_def, apply_ite Fin.val]

/-- Deleting a vertex before the shared index deletes a front vertex and
moves the back face one place to the right. -/
theorem front_delete_before (a b : ℕ) (i : Fin (b + 1)) :
    (Front a b).trans ((Front a (b + 1) i.castSucc).succAboveOrderEmb) =
      i.castSucc.succAboveOrderEmb.trans (Front a (b + 1)) := by
  ext j : 1
  apply Fin.ext
  change ((Front a (b + 1) i.castSucc).succAbove ((Front a b) j)).val =
    ((Front a (b + 1)) (i.castSucc.succAbove j)).val
  simp only [succAbove_val, Front, Fin.castLEOrderEmb_apply, Fin.val_castLE, Fin.val_castSucc]

theorem back_delete_before (a b : ℕ) (i : Fin (b + 1)) :
    (Back a b).trans ((Front a (b + 1) i.castSucc).succAboveOrderEmb) =
      Back a (b + 1) := by
  ext j : 1
  apply Fin.ext
  change ((Front a (b + 1) i.castSucc).succAbove ((Back a b) j)).val = b + 1 + j.val
  rw [succAbove_val]
  change (if b + j.val < i.val then b + j.val else b + j.val + 1) = b + 1 + j.val
  have hi := i.isLt
  split_ifs <;> omega

/-- Deleting a vertex after the shared index leaves the front face unchanged. -/
theorem front_delete_after (a b : ℕ) (i : Fin (a + 1)) :
    (Front a b).trans ((Back a (b + 1) i).succAboveOrderEmb) =
      (Front a b).trans Fin.castSuccOrderEmb := by
  ext j : 1
  apply Fin.ext
  change ((Back a (b + 1) i).succAbove ((Front a b) j)).val = j.val
  rw [succAbove_val]
  change (if j.val < b + 1 + i.val then j.val else j.val + 1) = j.val
  have hj := j.isLt
  split_ifs <;> omega

/-- The back face containing the shared index, before the deletion. -/
private abbrev extendedBack (a b : ℕ) : Fin (a + 2) ↪o Fin (a + (b + 1) + 1) :=
  (Fin.natAddOrderEmb b).trans (Fin.castOrderIso (by omega)).toOrderEmbedding

theorem back_delete_after (a b : ℕ) (i : Fin (a + 1)) :
    (Back a b).trans ((Back a (b + 1) i).succAboveOrderEmb) =
      i.succ.succAboveOrderEmb.trans (extendedBack a b) := by
  ext j : 1
  apply Fin.ext
  change ((Back a (b + 1) i).succAbove ((Back a b) j)).val =
    b + (i.succ.succAbove j).val
  rw [succAbove_val, succAbove_val]
  change (if b + j.val < b + 1 + i.val then b + j.val else b + j.val + 1) =
    b + (if j.val < i.val + 1 then j.val else j.val + 1)
  split_ifs <;> omega


variable {U : J → X.Opens}

/-- Composition of module maps over the same open. -/
def composeLocal {M N P : X.Modules} {V : X.Opens}
    (f : HomOn M N V) (g : HomOn N P V) : HomOn M P V :=
  ⟨f.val ≫ g.val, fun W r s ↦ by
    change g.val.apply W (f.val.apply W (r • s)) = r • g.val.apply W (f.val.apply W s)
    rw [f.map_smul, g.map_smul]⟩

private theorem postcompose_composeLocal {M N P P' : X.Modules} {V : X.Opens}
    (h : P ⟶ P') (f : HomOn M N V) (g : HomOn N P V) :
    postcompose h (composeLocal f g) = composeLocal f (postcompose h g) :=
  localHom_ext fun _ _ ↦ rfl

/-- The component of the lifting map before inserting the shift sign. It applies
the given local morphism on the back face and lands in the front-face summand. -/
def backFaceMap {M N : X.Modules} (K : CechSource U M) (L : CechSource U N)
    (a b : ℕ) (x : ∀ t : Fin (a + 1) ↪o J, HomOn M N (tupleOpen U t)) :
    K.chain.X (a + b) ⟶ L.chain.X b :=
  (K.localize (a + b) (L.chain.X b)).symm fun t ↦
    composeLocal
      ((x ((Back a b).trans t)).restrict (homOfLE (tupleOpen_le U t (Back a b))))
      ((L.localize b (L.chain.X b) (𝟙 _) ((Front a b).trans t)).restrict
        (homOfLE (tupleOpen_le U t (Front a b))))

theorem backFaceMap_localize {M N P : X.Modules} (K : CechSource U M) (L : CechSource U N)
    (a b : ℕ) (x : ∀ t : Fin (a + 1) ↪o J, HomOn M N (tupleOpen U t))
    (g : L.chain.X b ⟶ P) (t : Fin (a + b + 1) ↪o J) :
    K.localize (a + b) P (backFaceMap K L a b x ≫ g) t =
      composeLocal
        ((x ((Back a b).trans t)).restrict (homOfLE (tupleOpen_le U t (Back a b))))
        ((L.localize b P g ((Front a b).trans t)).restrict
          (homOfLE (tupleOpen_le U t (Front a b)))) := by
  rw [K.naturality]
  simp only [backFaceMap, AddEquiv.apply_symm_apply, postcompose_composeLocal,
    postcompose_restrict]
  rw [← L.naturality, Category.id_comp]

private theorem composeLocal_restrict {M N P : X.Modules} {V W : X.Opens}
    (j : W ⟶ V) (f : HomOn M N V) (g : HomOn N P V) :
    (composeLocal f g).restrict j = composeLocal (f.restrict j) (g.restrict j) :=
  localHom_ext fun _ _ ↦ rfl

private def restrictLocalAdd {M N : X.Modules} {V W : X.Opens} (j : W ⟶ V) :
    HomOn M N V →+ HomOn M N W where
  toFun f := f.restrict j
  map_zero' := localHom_ext fun _ _ ↦ rfl
  map_add' _ _ := localHom_ext fun _ _ ↦ rfl

private def composeLocalLeft {M N P : X.Modules} {V : X.Opens}
    (g : HomOn N P V) : HomOn M N V →+ HomOn M P V where
  toFun f := composeLocal f g
  map_zero' := localHom_ext fun W _ ↦ map_zero (show Γ(N, W.left) →+ Γ(P, W.left) from (g.val.app (op W)).hom)
  map_add' _ _ := localHom_ext fun W _ ↦ map_add (show Γ(N, W.left) →+ Γ(P, W.left) from (g.val.app (op W)).hom) _ _

private def composeLocalRight {M N P : X.Modules} {V : X.Opens}
    (f : HomOn M N V) : HomOn N P V →+ HomOn M P V where
  toFun g := composeLocal f g
  map_zero' := localHom_ext fun _ _ ↦ rfl
  map_add' _ _ := localHom_ext fun _ _ ↦ rfl

private theorem restrictLocal_comp {M N : X.Modules} {V W Z : X.Opens}
    (j : Z ⟶ W) (k : W ⟶ V) (g : HomOn M N V) :
    (g.restrict k).restrict j = g.restrict (j ≫ k) :=
  localHom_ext fun _ _ ↦ rfl

private abbrev LocalFamily (U : J → X.Opens) (M N : X.Modules) (n : ℕ) :=
  ∀ t : Fin (n + 1) ↪o J, HomOn M N (tupleOpen U t)

/-- Pull the local cochain on a face back to the full intersection. -/
private def restrictToTuple {M N : X.Modules} {m n : ℕ}
    (x : LocalFamily U M N m) (t : Fin (n + 1) ↪o J)
    (e : Fin (m + 1) ↪o Fin (n + 1)) : HomOn M N (tupleOpen U t) :=
  (x (e.trans t)).restrict (homOfLE (tupleOpen_le U t e))

private theorem restrictToTuple_trans {M N : X.Modules} {m n l : ℕ}
    (x : LocalFamily U M N m) (t : Fin (l + 1) ↪o J)
    (a : Fin (m + 1) ↪o Fin (n + 1)) (b : Fin (n + 1) ↪o Fin (l + 1)) :
    (restrictToTuple x (b.trans t) a).restrict (homOfLE (tupleOpen_le U t b)) =
      restrictToTuple x t (a.trans b) := by
  simp only [restrictToTuple, restrictLocal_comp, RelEmbedding.trans_assoc]
  congr 1

private def localDifferential {M N : X.Modules} {n : ℕ}
    (x : LocalFamily U M N n) : LocalFamily U M N (n + 1) :=
  fun t ↦ ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    restrictToTuple x t i.succAboveOrderEmb

private theorem restrictToTuple_differential {M N : X.Modules} {m n : ℕ}
    (x : LocalFamily U M N m) (t : Fin (n + 1) ↪o J)
    (e : Fin (m + 2) ↪o Fin (n + 1)) :
    restrictToTuple (localDifferential x) t e =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        restrictToTuple x t (i.succAboveOrderEmb.trans e) := by
  change restrictLocalAdd (homOfLE (tupleOpen_le U t e)) (∑ i : Fin (m + 2),
      (-1 : ℤ) ^ (i : ℕ) • restrictToTuple x (e.trans t) i.succAboveOrderEmb) = _
  simp only [map_sum, map_zsmul]
  simp only [restrictLocalAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, restrictToTuple_trans]

private def localCup {M N P : X.Modules} {a b : ℕ}
    (x : LocalFamily U M N a) (y : LocalFamily U N P b) : LocalFamily U M P (a + b) :=
  fun t ↦ composeLocal (restrictToTuple x t (Back a b)) (restrictToTuple y t (Front a b))

private theorem front_delete_last (a b : ℕ) :
    (Fin.last (b + 1)).succAboveOrderEmb.trans (Front a (b + 1)) =
      (Front a b).trans Fin.castSuccOrderEmb := by
  ext j : 1
  apply Fin.ext
  change ((Front a (b + 1)) ((Fin.last (b + 1)).succAbove j)).val = j.val
  simp [Front, Fin.succAbove_last]

private theorem back_delete_first (a b : ℕ) :
    (0 : Fin (a + 2)).succAboveOrderEmb.trans (extendedBack a b) = Back a (b + 1) := by
  ext j : 1
  apply Fin.ext
  change ((extendedBack a b) ((0 : Fin (a + 2)).succAbove j)).val =
    ((Back a (b + 1)) j).val
  rw [Fin.succAbove_zero]
  change b + (j.val + 1) = b + 1 + j.val
  omega

private theorem sum_deletion_blocks {B : Type*} [AddCommMonoid B] (a b : ℕ)
    (f : Fin (a + (b + 1) + 1) → B) :
    (∑ i, f i) = (∑ i : Fin (b + 1), f (Front a (b + 1) i.castSucc)) +
      ∑ i : Fin (a + 1), f (Back a (b + 1) i) := by
  let e := finCongr (show (b + 1) + (a + 1) = a + (b + 1) + 1 by omega)
  rw [← Fintype.sum_equiv e (fun i ↦ f (e i)) f (fun _ ↦ rfl), Fin.sum_univ_add]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem localDifferential_cup {M N P : X.Modules} {a b : ℕ}
    (x : LocalFamily U M N a) (y : LocalFamily U N P b) (t : Fin (a + (b + 1) + 1) ↪o J) :
    localDifferential (localCup x y) t =
      composeLocal (restrictToTuple x t (Back a (b + 1)))
        (restrictToTuple (localDifferential y) t (Front a (b + 1))) +
      (-1 : ℤ) ^ b • composeLocal (restrictToTuple (localDifferential x) t (extendedBack a b))
        (restrictToTuple y t ((Front a b).trans Fin.castSuccOrderEmb)) := by
  change (∑ i : Fin (a + (b + 1) + 1),
    (-1 : ℤ) ^ (i : ℕ) • restrictToTuple (localCup x y) t i.succAboveOrderEmb) = _
  rw [sum_deletion_blocks a b (fun i ↦
    (-1 : ℤ) ^ (i : ℕ) • restrictToTuple (localCup x y) t i.succAboveOrderEmb)]
  have hbefore (i : Fin (b + 1)) :
      restrictToTuple (localCup x y) t (Front a (b + 1) i.castSucc).succAboveOrderEmb =
        composeLocal (restrictToTuple x t (Back a (b + 1)))
          (restrictToTuple y t (i.castSucc.succAboveOrderEmb.trans (Front a (b + 1)))) := by
    change (composeLocal
      (restrictToTuple x (_ : Fin (a + b + 1) ↪o J) (Back a b))
      (restrictToTuple y _ (Front a b))).restrict _ = _
    rw [composeLocal_restrict, restrictToTuple_trans, restrictToTuple_trans,
      back_delete_before, front_delete_before]
  have hafter (i : Fin (a + 1)) :
      restrictToTuple (localCup x y) t (Back a (b + 1) i).succAboveOrderEmb =
        composeLocal (restrictToTuple x t (i.succ.succAboveOrderEmb.trans (extendedBack a b)))
          (restrictToTuple y t ((Front a b).trans Fin.castSuccOrderEmb)) := by
    change (composeLocal
      (restrictToTuple x (_ : Fin (a + b + 1) ↪o J) (Back a b))
      (restrictToTuple y _ (Front a b))).restrict _ = _
    rw [composeLocal_restrict, restrictToTuple_trans, restrictToTuple_trans,
      back_delete_after, front_delete_after]
  -- Complete both deletion sums. The terms at the common vertex cancel.
  let c := composeLocal (restrictToTuple x t (Back a (b + 1)))
    (restrictToTuple y t ((Front a b).trans Fin.castSuccOrderEmb))
  let q (i : Fin (b + 2)) :=
    (-1 : ℤ) ^ (i : ℕ) • composeLocal (restrictToTuple x t (Back a (b + 1)))
      (restrictToTuple y t (i.succAboveOrderEmb.trans (Front a (b + 1))))
  let r (i : Fin (a + 2)) :=
    (-1 : ℤ) ^ (i : ℕ) •
      composeLocal (restrictToTuple x t (i.succAboveOrderEmb.trans (extendedBack a b)))
        (restrictToTuple y t ((Front a b).trans Fin.castSuccOrderEmb))
  have h₁ : (∑ i : Fin (b + 1),
      (-1 : ℤ) ^ (i : ℕ) • restrictToTuple (localCup x y) t
        (Front a (b + 1) i.castSucc).succAboveOrderEmb) = ∑ i : Fin (b + 1), q i.castSucc := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hbefore]
    rfl
  have h₂ : (∑ i : Fin (a + 1),
      (-1 : ℤ) ^ (b + 1 + (i : ℕ)) • restrictToTuple (localCup x y) t
        (Back a (b + 1) i).succAboveOrderEmb) = (-1 : ℤ) ^ b • ∑ i : Fin (a + 1), r i.succ := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hafter, show b + 1 + (i : ℕ) = b + (i : ℕ) + 1 by omega]
    simp only [r, Fin.val_succ, Nat.add_assoc, pow_add, mul_smul]
  change (∑ i : Fin (b + 1), (-1 : ℤ) ^ (i : ℕ) •
    restrictToTuple (localCup x y) t (Front a (b + 1) i.castSucc).succAboveOrderEmb) +
    (∑ i : Fin (a + 1), (-1 : ℤ) ^ (b + 1 + (i : ℕ)) •
      restrictToTuple (localCup x y) t (Back a (b + 1) i).succAboveOrderEmb) =
    composeLocalRight (restrictToTuple x t (Back a (b + 1)))
      (restrictToTuple (localDifferential y) t (Front a (b + 1))) +
    (-1 : ℤ) ^ b • composeLocalLeft (restrictToTuple y t ((Front a b).trans Fin.castSuccOrderEmb))
      (restrictToTuple (localDifferential x) t (extendedBack a b))
  rw [h₁, h₂, restrictToTuple_differential, restrictToTuple_differential]
  simp only [map_sum, map_zsmul]
  change _ = (∑ i, q i) + (-1 : ℤ) ^ b • ∑ i, r i
  rw [Fin.sum_univ_castSucc q, Fin.sum_univ_succ r, smul_add]
  have hq : q (Fin.last (b + 1)) = -((-1 : ℤ) ^ b • c) := by
    simp [q, c, front_delete_last, pow_succ, mul_neg, mul_one]
  have hr : r 0 = c := by simp [r, c, back_delete_first]
  rw [hq, hr]
  abel

set_option backward.isDefEq.respectTransparency false in
private theorem backFaceMap_boundary {M N : X.Modules} (K : CechSource U M) (L : CechSource U N)
    (a b : ℕ) (x : LocalFamily U M N a) (hx : localDifferential x = 0) :
    K.chain.d (a + (b + 1)) (a + b) ≫ backFaceMap K L a b x =
      backFaceMap K L a (b + 1) x ≫ L.chain.d (b + 1) b := by
  let y : LocalFamily U N (L.chain.X b) b := L.localize b (L.chain.X b) (𝟙 _)
  have hz : L.localize (b + 1) (L.chain.X b) (L.chain.d (b + 1) b) =
      localDifferential y := by
    funext t
    rw [← Category.comp_id (L.chain.d (b + 1) b), L.boundary]
    rfl
  apply (K.localize (a + (b + 1)) (L.chain.X b)).injective
  funext t
  change K.localize (a + b + 1) (L.chain.X b)
    (K.chain.d (a + b + 1) (a + b) ≫ backFaceMap K L a b x) t = _
  rw [K.boundary, backFaceMap_localize, hz]
  have hlocal : K.localize (a + b) (L.chain.X b) (backFaceMap K L a b x) = localCup x y :=
    (K.localize (a + b) (L.chain.X b)).apply_symm_apply _
  rw [hlocal]
  change localDifferential (localCup x y) t = _
  rw [localDifferential_cup, hx]
  have hzero : restrictToTuple (0 : LocalFamily U M N (a + 1)) t (extendedBack a b) = 0 := by
    exact (restrictLocalAdd _).map_zero
  rw [hzero]
  change _ + (-1 : ℤ) ^ b • composeLocalLeft _ 0 = _
  rw [map_zero, smul_zero, add_zero]
  rfl

private theorem cocycle_localDifferential {M N F : X.Modules} (p : X ⟶ Spec A)
    (K : CechSource U M) (S : LocalCoefficients M N F) (a : ℕ) (z : (Cech p U F).cycles a) :
    localDifferential (fun t ↦ S.toLocal (tupleOpen U t) ((Cech p U F).iCycles a z t)) = 0 := by
  let f := (K.localize a N).symm
    (fun t ↦ S.toLocal (tupleOpen U t) ((Cech p U F).iCycles a z t))
  have he := congrArg (K.localize (a + 1) N) (cochainClosed p K S a z)
  funext t
  have ht := congrFun he t
  rw [K.boundary, map_zero] at ht
  simpa only [localDifferential, restrictToTuple, f, AddEquiv.apply_symm_apply] using ht

private abbrev shiftChainTermIso {M : X.Modules} (K : CechSource U M)
    (a b : ℕ) (i : ℤ) (h : -(b : ℤ) = i + a) :
    ((chainInt K)⟦(a : ℤ)⟧).X i ≅ K.chain.X b :=
  K.chain.extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f b = i + (a : ℤ) by simpa using h)

private def liftSign (a b : ℕ) : ℤ := ((-1 : ℤ) ^ (a * b)) * roofSign a

private theorem liftSign_succ (a b : ℕ) :
    liftSign a (b + 1) = liftSign a b * (-1 : ℤ) ^ a := by
  simp only [liftSign, Nat.mul_succ, pow_add]
  ring

private def signedLiftTerm {M N : X.Modules} (K : CechSource U M) (L : CechSource U N)
    (a : ℕ) (x : LocalFamily U M N a) (i : ℤ) (b : ℕ) (h : -(b : ℤ) = i + a) :
    (chainInt K).X i ⟶ ((chainInt L)⟦(a : ℤ)⟧).X i :=
  (K.chain.extendXIso ComplexShape.embeddingDownNat (i := a + b)
    (by simp; omega)).hom ≫ (liftSign a b • backFaceMap K L a b x) ≫
      (shiftChainTermIso L a b i h).inv

private def signedLiftComponent {M N : X.Modules} (K : CechSource U M) (L : CechSource U N)
    (a : ℕ) (x : LocalFamily U M N a) (i : ℤ) :
    (chainInt K).X i ⟶ ((chainInt L)⟦(a : ℤ)⟧).X i :=
  if hi : i + a ≤ 0 then signedLiftTerm K L a x i (-(i + (a : ℤ))).toNat (by omega)
  else 0

set_option backward.isDefEq.respectTransparency false in
private theorem signedLiftComponent_at {M N : X.Modules} (K : CechSource U M) (L : CechSource U N)
    (a b : ℕ) (x : LocalFamily U M N a) :
    signedLiftComponent K L a x (-((a + b : ℕ) : ℤ)) =
      (chainTermIso K (a + b)).hom ≫ (liftSign a b • backFaceMap K L a b x) ≫
        (shiftChainTermIso L a b (-((a + b : ℕ) : ℤ)) (by omega)).inv := by
  unfold signedLiftComponent
  rw [dite_eq_left (by omega)]
  have h : (-( -((a + b : ℕ) : ℤ) + (a : ℤ))).toNat = b := by omega
  have he (c : ℕ) (hc : c = b) (ht : -(c : ℤ) = -((a + b : ℕ) : ℤ) + a) :
      signedLiftTerm K L a x (-((a + b : ℕ) : ℤ)) c ht =
        (chainTermIso K (a + b)).hom ≫ (liftSign a b • backFaceMap K L a b x) ≫
          (shiftChainTermIso L a b (-((a + b : ℕ) : ℤ)) (by omega)).inv := by
    subst c
    rfl
  exact he _ h _

set_option backward.isDefEq.respectTransparency false in
/-- The signed Alexander–Whitney lift, as a map to the shifted chain. -/
def signedBackFaceLift {M N : X.Modules} (K : CechSource U M) (L : CechSource U N)
    (a : ℕ) (x : LocalFamily U M N a) (hx : localDifferential x = 0) :
    chainInt K ⟶ (chainInt L)⟦(a : ℤ)⟧ where
  f := signedLiftComponent K L a x
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases hj : j + a ≤ 0
    · obtain ⟨b, hj'⟩ : ∃ b : ℕ, j = -((a + b : ℕ) : ℤ) :=
        ⟨(-(j + (a : ℤ))).toNat, by omega⟩
      have hi' : i = -((a + (b + 1) : ℕ) : ℤ) := by omega
      clear hij hj
      subst i
      subst j
      rw [signedLiftComponent_at, signedLiftComponent_at, CochainComplex.shiftFunctor_obj_d']
      have hd₁ := K.chain.extend_d_eq (e := ComplexShape.embeddingDownNat)
        (i := a + (b + 1)) (j := a + b)
        (i' := -((a + (b + 1) : ℕ) : ℤ)) (j' := -((a + b : ℕ) : ℤ)) (by simp) (by simp)
      have hd₂ := L.chain.extend_d_eq (e := ComplexShape.embeddingDownNat)
        (i := b + 1) (j := b)
        (show ComplexShape.embeddingDownNat.f (b + 1) = -((a + (b + 1) : ℕ) : ℤ) + a by
          simp)
        (show ComplexShape.embeddingDownNat.f b = -((a + b : ℕ) : ℤ) + a by simp)
      rw [hd₁, hd₂]
      simp only [Units.smul_def, Int.coe_negOnePow_natCast, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp, Category.assoc, shiftChainTermIso, chainTermIso,
        Iso.inv_hom_id_assoc, smul_smul]
      rw [reassoc_of% (backFaceMap_boundary K L a b x hx), liftSign_succ]
      have hsign : (-1 : ℤ) ^ a * (liftSign a b * (-1 : ℤ) ^ a) = liftSign a b := by
        calc
          _ = liftSign a b * (((-1 : ℤ) ^ a) ^ 2) := by ring
          _ = _ := by rw [← pow_mul, Nat.mul_comm a 2, pow_mul]; simp
      rw [hsign]
    · have hz : IsZero (((chainInt L)⟦(a : ℤ)⟧).X j) :=
        L.chain.isZero_extend_X ComplexShape.embeddingDownNat (j + a) (fun n hn ↦ by
          simp at hn
          omega)
      exact hz.eq_of_tgt _ _

private theorem extendXIso_inv_XIsoOfEq {M : X.Modules}
    (K : CechSource U M) (b : ℕ) (i : ℤ) (h : -(b : ℤ) = i) :
    (K.chain.extendXIso ComplexShape.embeddingDownNat (by simpa using h)).inv ≫
      ((chainInt K).XIsoOfEq h.symm).hom = (chainTermIso K b).inv := by
  subst i
  simp

private theorem back_zero (a : ℕ) : Back a 0 = RelEmbedding.refl _ := by
  ext i : 1
  apply Fin.ext
  exact Nat.zero_add i.val

private theorem restrictToTuple_refl {M N : X.Modules} {a : ℕ}
    (x : LocalFamily U M N a) (t : Fin (a + 1) ↪o J) :
    restrictToTuple x t (RelEmbedding.refl _) = x t := by
  unfold restrictToTuple
  simp only [RelEmbedding.refl_trans]
  exact localHom_ext fun _ _ ↦ rfl

set_option backward.isDefEq.respectTransparency false in
private theorem signedBackFaceLift_augment_component {M N : X.Modules}
    (K : CechSource U M) (L : CechSource U N) (a : ℕ) (x : LocalFamily U M N a)
    (hx : localDifferential x = 0) :
    ∀ t : Fin (a + 1) ↪o J, K.localize a N
      (roofComponent K a (signedBackFaceLift K L a x hx ≫
        (shiftFunctor _ (a : ℤ)).map L.augment)) t = roofSign a • x t := by
  intro t
  let i := -(a : ℤ)
  have h₀ : (0 : ℤ) = i + a := by dsimp only [i]; omega
  have hf : (signedBackFaceLift K L a x hx).f i =
      (chainTermIso K a).hom ≫ (roofSign a • backFaceMap K L a 0 x) ≫
        (shiftChainTermIso L a 0 i h₀).inv := by
    simpa only [i, liftSign, Nat.add_zero, Nat.mul_zero, pow_zero, one_mul, signedBackFaceLift] using
      signedLiftComponent_at K L a 0 x
  have hc : roofComponent K a (signedBackFaceLift K L a x hx ≫
          (shiftFunctor _ (a : ℤ)).map L.augment) =
      (roofSign a • backFaceMap K L a 0 x) ≫ ((chainTermIso L 0).inv ≫
        L.augment.f 0 ≫ (singleObjXSelf (.up ℤ) 0 N).hom) := by
    unfold roofComponent
    rw [comp_f, CochainComplex.shiftFunctor_map_f', hf]
    simp only [CochainComplex.shiftFunctorObjXIso, Category.assoc, chainTermIso, Iso.inv_hom_id_assoc]
    rw [XIsoOfEq_hom_naturality_assoc]
    have he := extendXIso_inv_XIsoOfEq L 0 (i + a) h₀
    simp only [shiftChainTermIso, reassoc_of% he, chainTermIso]
  rw [hc, Preadditive.zsmul_comp, map_zsmul, Pi.smul_apply]
  congr 1
  have ha := backFaceMap_localize K L a 0 x
    ((chainTermIso L 0).inv ≫ L.augment.f 0 ≫ (singleObjXSelf (.up ℤ) 0 N).hom) t
  refine ha.trans ?_
  rw [← Category.assoc, L.augment_component, restrictMap_restrict]
  change composeLocal (restrictToTuple x t (Back a 0))
    (restrictMap (𝟙 N) (tupleOpen U t)) = x t
  rw [back_zero, restrictToTuple_refl]
  exact localHom_ext fun _ _ ↦ rfl

private theorem shiftedXIsoOfEq_hom (D : CochainComplex X.Modules ℤ) (b : ℤ)
    {i j : ℤ} (h : i = j) :
    ((D⟦b⟧).XIsoOfEq h).hom = (D.XIsoOfEq (congrArg (· + b) h)).hom := by
  subst j
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem roofComponent_comp_signedBackFaceLift {M N P : X.Modules}
    (K : CechSource U M) (L : CechSource U N)
    (a b : ℕ) (x : LocalFamily U M N a) (hx : localDifferential x = 0)
    (g : chainInt L ⟶ (single P)⟦(b : ℤ)⟧) :
    roofComponent K (a + b) (ShiftedHom.comp (signedBackFaceLift K L a x hx) g (by omega)) =
      (liftSign a b • backFaceMap K L a b x) ≫ roofComponent L b g := by
  let i := -((a + b : ℕ) : ℤ)
  let j := -(b : ℤ)
  have h : j = i + a := by dsimp only [i, j]; omega
  have hm : (b : ℤ) + a = ((a + b : ℕ) : ℤ) := by omega
  have hf : (signedBackFaceLift K L a x hx).f i =
      (chainTermIso K (a + b)).hom ≫ (liftSign a b • backFaceMap K L a b x) ≫
        (shiftChainTermIso L a b i h).inv := signedLiftComponent_at K L a b x
  have hshift :
      ((shiftFunctorAdd' (CochainComplex X.Modules ℤ) (b : ℤ) (a : ℤ) ((a + b : ℕ) : ℤ) hm).inv.app
          (single P)).f i ≫
        ((single P).shiftFunctorObjXIso ((a + b : ℕ) : ℤ) i 0 (by dsimp only [i]; omega)).hom =
      (((single P)⟦(b : ℤ)⟧).XIsoOfEq h.symm).hom ≫
        ((single P).shiftFunctorObjXIso (b : ℤ) j 0 (by dsimp only [j]; omega)).hom := by
    rw [CochainComplex.shiftFunctorAdd'_inv_app_f', shiftedXIsoOfEq_hom]
    simp only [CochainComplex.shiftFunctorObjXIso, XIsoOfEq_hom_comp_XIsoOfEq_hom]
  change (chainTermIso K (a + b)).inv ≫ (signedBackFaceLift K L a x hx).f i ≫
    g.f (i + a) ≫
    ((shiftFunctorAdd' (CochainComplex X.Modules ℤ) (b : ℤ) (a : ℤ) ((a + b : ℕ) : ℤ) hm).inv.app
      (single P)).f i ≫
    ((single P).shiftFunctorObjXIso ((a + b : ℕ) : ℤ) i 0 (by dsimp only [i]; omega)).hom ≫
    (singleObjXSelf (.up ℤ) 0 P).hom = _
  simp only [hf, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hshift, XIsoOfEq_hom_naturality_assoc]
  have he := extendXIso_inv_XIsoOfEq L b (i + a) h
  rw [shiftChainTermIso, reassoc_of% he]
  rfl

/-- Evaluating the composite on the unit recovers the specified ordered
Čech formula on the corresponding cochain component. -/
theorem backFaceMap_evaluate (p : X ⟶ Spec A) {E W : X.Modules}
    (K : CechSource U (unit X)) (L : CechSource U E)
    (S : LocalCoefficients (unit X) E E) (hS : IsUnitCoefficients S)
    (T : LocalCoefficients E W (internalHom E W)) (a b : ℕ)
    (x : (Cech p U E).X a) (y : (Cech p U (internalHom E W)).X b)
    (t : Fin (a + b + 1) ↪o J) :
    let f := backFaceMap K L a b (fun v ↦ S.toLocal _ (x v))
    let g := (L.localize b W).symm (fun v ↦ T.toLocal _ (y v))
    (K.localize (a + b) W (f ≫ g) t).val.apply (Over.mk (𝟙 _))
      (1 : Γ(X, tupleOpen U t)) = evaluateOnTuple p U T a b x y t := by
  dsimp only
  rw [backFaceMap_localize, AddEquiv.apply_symm_apply]
  let V := tupleOpen U t
  let j : V ⟶ tupleOpen U ((Back a b).trans t) :=
    homOfLE (tupleOpen_le U t (Back a b))
  let g := (T.toLocal _ (y ((Front a b).trans t))).restrict
    (homOfLE (tupleOpen_le U t (Front a b)))
  change g.val.apply (Over.mk (𝟙 V))
      (((S.toLocal _ (x ((Back a b).trans t))).restrict j).val.apply (Over.mk (𝟙 V))
        (1 : Γ(X, V))) =
    g.val.apply (Over.mk (𝟙 V)) (E.presheaf.map j.op (x ((Back a b).trans t)))
  exact congrArg (g.val.apply (Over.mk (𝟙 V)))
    ((congrArg (fun q : HomOn (unit X) E V ↦ q.val.apply (Over.mk (𝟙 V)) (1 : Γ(X, V)))
      (S.naturality j (x ((Back a b).trans t))).symm).trans (hS V _))

/-- The shifted lifting sign combines with both roof normalizations to
produce the normalization of the evaluated cochain in total degree. -/
theorem signedBackFaceMap_evaluate (p : X ⟶ Spec A) {E W : X.Modules}
    (K : CechSource U (unit X)) (L : CechSource U E)
    (S : LocalCoefficients (unit X) E E) (hS : IsUnitCoefficients S)
    (T : LocalCoefficients E W (internalHom E W)) (a b : ℕ)
    (x : (Cech p U E).X a) (y : (Cech p U (internalHom E W)).X b)
    (t : Fin (a + b + 1) ↪o J) :
    let f := (((-1 : ℤ) ^ (a * b)) * roofSign a) •
      backFaceMap K L a b (fun v ↦ S.toLocal _ (x v))
    let g := roofSign b • (L.localize b W).symm (fun v ↦ T.toLocal _ (y v))
    (K.localize (a + b) W (f ≫ g) t).val.apply (Over.mk (𝟙 _))
      (1 : Γ(X, tupleOpen U t)) = roofSign (a + b) • evaluateOnTuple p U T a b x y t := by
  dsimp only
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← roofSign_add,
    map_zsmul, Pi.smul_apply]
  let k : HomOn (unit X) W (tupleOpen U t) :=
    K.localize (a + b) W (backFaceMap K L a b (fun v ↦ S.toLocal _ (x v)) ≫
      (L.localize b W).symm (fun v ↦ T.toLocal _ (y v))) t
  let ε : HomOn (unit X) W (tupleOpen U t) →+ Γ(W, tupleOpen U t) :=
    AddMonoidHom.mk'
      (fun q ↦ q.val.apply (Over.mk (𝟙 _)) (1 : Γ(X, tupleOpen U t)))
      (fun _ _ ↦ rfl)
  change ε (roofSign (a + b) • k) = _
  rw [map_zsmul]
  exact congrArg (roofSign (a + b) • ·) (backFaceMap_evaluate p K L S hS T a b x y t)

private theorem roofSign_sq (n : ℕ) : roofSign n * roofSign n = 1 := by
  rw [← pow_two, roofSign, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem cycle_of_roof_coordinates {M N F : X.Modules} (p : X ⟶ Spec A)
    (K : CechSource U M) (S : LocalCoefficients M N F) (n : ℕ)
    (f : chainInt K ⟶ (single N)⟦(n : ℤ)⟧) (v : (Cech p U F).X n)
    (hv : ∀ t, K.localize n N (roofComponent K n f) t = roofSign n • S.toLocal _ (v t)) :
    ∃ z : (Cech p U F).cycles n, (Cech p U F).iCycles n z = v := by
  let C := Cech p U F
  have hclosed : C.d n (n + 1) v = 0 := by
    funext t
    apply (S.toLocal (tupleOpen U t)).injective
    change (S.toLocal (tupleOpen U t)) (C.d n (n + 1) v t) =
      (S.toLocal (tupleOpen U t)) (0 : Γ(F, tupleOpen U t))
    rw [cechDifferential_apply, map_zero, map_sum]
    have he : (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (K.localize n N (roofComponent K n f) (i.succAboveOrderEmb.trans t)).restrict
          (homOfLE (tupleOpen_le U t i.succAboveOrderEmb))) = 0 := by
      rw [← K.boundary, roofComponent_closed, map_zero, Pi.zero_apply]
    simp_rw [hv] at he
    have he' := congrArg (roofSign n • ·) he
    rw [smul_zero, Finset.smul_sum] at he'
    refine Eq.trans (Finset.sum_congr rfl (fun i _ ↦ ?_)) he'
    rw [map_zsmul, S.naturality]
    change _ = roofSign n • ((-1 : ℤ) ^ (i : ℕ) •
      restrictLocalAdd _ (roofSign n • S.toLocal _ (v (i.succAboveOrderEmb.trans t))))
    rw [map_zsmul]
    have hs : roofSign n * (((-1 : ℤ) ^ (i : ℕ)) * roofSign n) = (-1 : ℤ) ^ (i : ℕ) := by
      rw [mul_left_comm, roofSign_sq, mul_one]
    simp only [← mul_smul, hs]
    rfl
  have hker : v ∈ LinearMap.ker (C.sc n).g.hom := by
    rw [LinearMap.mem_ker]
    change C.d n ((ComplexShape.up ℕ).next n) v = 0
    rwa [(ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)]
  refine ⟨(C.sc n).moduleCatCyclesIso.inv ⟨v, hker⟩, ?_⟩
  exact (C.sc n).moduleCatCyclesIso_inv_iCycles_apply ⟨v, hker⟩

private theorem unitEvaluation_injective {F : X.Modules} (V : X.Opens)
    (S : LocalCoefficients (unit X) F F) (hS : IsUnitCoefficients S) :
    Function.Injective (fun q : HomOn (unit X) F V ↦
      q.val.apply (Over.mk (𝟙 V)) (1 : Γ(X, V))) := by
  intro q r he
  obtain ⟨x, rfl⟩ := (S.toLocal V).surjective q
  obtain ⟨y, rfl⟩ := (S.toLocal V).surjective r
  exact congrArg (S.toLocal V) ((hS V x).symm.trans (he.trans (hS V y)))

set_option backward.isDefEq.respectTransparency false in
/-- The ordered cup on cocycles maps to composition of their derived classes. -/
theorem classToDerived_cup (p : X ⟶ Spec A) {E W : X.Modules}
    (K : CechSource U (unit X)) (L : CechSource U E)
    (S : LocalCoefficients (unit X) E E) (hS : IsUnitCoefficients S)
    (T : LocalCoefficients E W (internalHom E W))
    (R : LocalCoefficients (unit X) W W) (hR : IsUnitCoefficients R) (a b : ℕ)
    (x : (Cech p U E).cycles a) (y : (Cech p U (internalHom E W)).cycles b) :
    ∃ z : (Cech p U W).cycles (a + b),
      (∀ t, (Cech p U W).iCycles (a + b) z t =
        evaluateOnTuple p U T a b
          ((Cech p U E).iCycles a x) ((Cech p U (internalHom E W)).iCycles b y) t) ∧
      classToDerived p K R (a + b) ((Cech p U W).homologyπ (a + b) z) =
        shiftedComposition a b
          (classToDerived p K S a ((Cech p U E).homologyπ a x))
          (classToDerived p L T b
            ((Cech p U (internalHom E W)).homologyπ b y)) := by
  let u := fun t ↦ S.toLocal (tupleOpen U t) ((Cech p U E).iCycles a x t)
  let f := signedBackFaceLift K L a u (cocycle_localDifferential p K S a x)
  let g := cocycleRoofMap p L T b y
  let h := ShiftedHom.comp f g (c := ((a + b : ℕ) : ℤ)) (by omega)
  let v : (Cech p U W).X (a + b) := fun t ↦
    evaluateOnTuple p U T a b ((Cech p U E).iCycles a x) ((Cech p U (internalHom E W)).iCycles b y) t
  have hg : roofComponent L b g = roofSign b • (L.localize b W).symm
      (fun t ↦ T.toLocal _ ((Cech p U (internalHom E W)).iCycles b y t)) := by
    apply (L.localize b W).injective
    funext t
    exact ((cochain_hasRoof p L T b y).choose_spec t).trans (by rw [map_zsmul, Pi.smul_apply, AddEquiv.apply_symm_apply])
  have hh (t : Fin (a + b + 1) ↪o J) :
      K.localize (a + b) W (roofComponent K (a + b) h) t = roofSign (a + b) • R.toLocal _ (v t) := by
    apply unitEvaluation_injective _ R hR
    let ev : HomOn (unit X) W (tupleOpen U t) →+ _ := AddMonoidHom.mk'
      (fun q ↦ q.val.apply (Over.mk (𝟙 _)) (1 : Γ(X, tupleOpen U t))) (fun _ _ ↦ rfl)
    change ev (K.localize (a + b) W (roofComponent K (a + b) h) t) =
      ev (roofSign (a + b) • R.toLocal _ (v t))
    rw [map_zsmul]
    have hr : ev (R.toLocal _ (v t)) = v t := hR _ _
    rw [hr]
    dsimp only [h, f]
    rw [roofComponent_comp_signedBackFaceLift, hg]
    exact signedBackFaceMap_evaluate p K L S hS T a b
      ((Cech p U E).iCycles a x) ((Cech p U (internalHom E W)).iCycles b y) t
  obtain ⟨z, hz⟩ := cycle_of_roof_coordinates p K R (a + b) h v hh
  refine ⟨z, fun t ↦ congrFun hz t, ?_⟩
  have eh : cocycleRoofMap p K R (a + b) z = h := by
    apply roofComponent_injective K (a + b)
    apply (K.localize (a + b) W).injective
    funext t
    change K.localize (a + b) W (roofComponent K (a + b)
      (cochain_hasRoof p K R (a + b) z).choose) t = _
    rw [(cochain_hasRoof p K R (a + b) z).choose_spec t, hz, hh]
  have ef : cocycleRoofMap p K S a x = f ≫ (shiftFunctor _ (a : ℤ)).map L.augment := by
    apply roofComponent_injective K a
    apply (K.localize a E).injective
    funext t
    exact ((cochain_hasRoof p K S a x).choose_spec t).trans
      (signedBackFaceLift_augment_component K L a u _ t).symm
  rw [classToDerived_class, classToDerived_class, classToDerived_class]
  change roof K (a + b) (cocycleRoofMap p K R (a + b) z) =
    shiftedComposition a b (roof K a (cocycleRoofMap p K S a x)) (roof L b g)
  rw [eh, ef]
  exact roof_comp_of_lift K L a b f g

end FrontAndBack

section CupPairing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]
variable {p : X ⟶ Spec A} {U : J → X.Opens} {E W : X.Modules}

private theorem evaluateOnTuple_smul_left
    (L : LocalCoefficients E W (internalHom E W)) (a b : ℕ) (r : A)
    (x : (Cech p U E).X a) (y : (Cech p U (internalHom E W)).X b)
    (t : Fin (a + b + 1) ↪o J) :
    evaluateOnTuple p U L a b (r • x) y t =
      groundRingHomOpen (Over.mk p) (tupleOpen U t) r • evaluateOnTuple p U L a b x y t := by
  let V := tupleOpen U t
  let i : V ⟶ tupleOpen U ((Front a b).trans t) :=
    homOfLE (tupleOpen_le U t (Front a b))
  let j : V ⟶ tupleOpen U ((Back a b).trans t) :=
    homOfLE (tupleOpen_le U t (Back a b))
  let g := (L.toLocal _ (y ((Front a b).trans t))).restrict i
  let s : Γ(E, tupleOpen U ((Back a b).trans t)) := x ((Back a b).trans t)
  let ev (s' : Γ(E, V)) : Γ(W, V) := g.val.apply (Over.mk (𝟙 V)) s'
  change ev (E.presheaf.map j.op
      (groundRingHomOpen (Over.mk p) (tupleOpen U ((Back a b).trans t)) r • s)) =
    groundRingHomOpen (Over.mk p) V r • ev (E.presheaf.map j.op s)
  have hs : X.presheaf.map j.op (groundRingHomOpen (Over.mk p) _ r) =
      groundRingHomOpen (Over.mk p) V r :=
    congrArg (fun f : A →+* Γ(X, V) ↦ f r) (localScalars_comp (X := Over.mk p) j).symm
  rw [E.map_smul, hs]
  exact g.map_smul (Over.mk (𝟙 V)) _ _

private theorem evaluateOnTuple_smul_right
    (L : LocalCoefficients E W (internalHom E W)) (a b : ℕ) (r : A)
    (x : (Cech p U E).X a) (y : (Cech p U (internalHom E W)).X b)
    (t : Fin (a + b + 1) ↪o J) :
    evaluateOnTuple p U L a b x (r • y) t =
      groundRingHomOpen (Over.mk p) (tupleOpen U t) r • evaluateOnTuple p U L a b x y t := by
  let V := tupleOpen U t
  let i : V ⟶ tupleOpen U ((Front a b).trans t) :=
    homOfLE (tupleOpen_le U t (Front a b))
  let j : V ⟶ tupleOpen U ((Back a b).trans t) :=
    homOfLE (tupleOpen_le U t (Back a b))
  let s : Γ(E, V) := E.presheaf.map j.op (x ((Back a b).trans t))
  let z : Γ(internalHom E W, tupleOpen U ((Front a b).trans t)) := y ((Front a b).trans t)
  let ev (g : HomOn E W V) : Γ(W, V) := g.val.apply (Over.mk (𝟙 V)) s
  change ev ((L.toLocal _ (groundRingHomOpen (Over.mk p) (tupleOpen U ((Front a b).trans t)) r •
        z)).restrict i) =
    groundRingHomOpen (Over.mk p) V r • ev ((L.toLocal _ z).restrict i)
  have hs : X.presheaf.map i.op (groundRingHomOpen (Over.mk p) _ r) =
      groundRingHomOpen (Over.mk p) V r :=
    congrArg (fun f : A →+* Γ(X, V) ↦ f r) (localScalars_comp (X := Over.mk p) i).symm
  rw [← L.naturality, ← L.naturality, (internalHom E W).map_smul, hs, map_smul]
  change X.presheaf.map (𝟙 (op V)) (groundRingHomOpen (Over.mk p) V r) •
      ev (L.toLocal V ((internalHom E W).presheaf.map i.op z)) = _
  rw [X.presheaf.map_id]
  rfl

/-- Compatibility of the ordered cochain evaluation with the normalized
derived comparison on cohomology classes. -/
def CupCocycleComparison (L : LocalCoefficients E W (internalHom E W))
    (alpha : ∀ a, (Cech p U E).homology a ≃+
      (inDerived (unit X) ⟶ (inDerived E)⟦(a : ℤ)⟧))
    (beta : ∀ b, (Cech p U (internalHom E W)).homology b ≃+
      (inDerived E ⟶ (inDerived W)⟦(b : ℤ)⟧))
    (gamma : ∀ c, (Cech p U W).homology c ≃+
      (inDerived (unit X) ⟶ (inDerived W)⟦(c : ℤ)⟧)) : Prop :=
  ∀ (a b : ℕ) (x : (Cech p U E).cycles a) (y : (Cech p U (internalHom E W)).cycles b),
    ∃ z : (Cech p U W).cycles (a + b),
      (∀ t, (Cech p U W).iCycles (a + b) z t =
        evaluateOnTuple p U L a b ((Cech p U E).iCycles a x)
          ((Cech p U (internalHom E W)).iCycles b y) t) ∧
      gamma (a + b) ((Cech p U W).homologyπ (a + b) z) =
        shiftedComposition a b (alpha a ((Cech p U E).homologyπ a x))
          (beta b ((Cech p U (internalHom E W)).homologyπ b y))

variable (e : CohomologyComparison p U)
variable (hE : E.IsQuasicoherent) (hD : (internalHom E W).IsQuasicoherent) (hW : W.IsQuasicoherent)
variable (alpha : ∀ a, (Cech p U E).homology a ≃+
  (inDerived (unit X) ⟶ (inDerived E)⟦(a : ℤ)⟧))
variable (beta : ∀ b, (Cech p U (internalHom E W)).homology b ≃+
  (inDerived E ⟶ (inDerived W)⟦(b : ℤ)⟧))
variable (gamma : ∀ c, (Cech p U W).homology c ≃+
  (inDerived (unit X) ⟶ (inDerived W)⟦(c : ℤ)⟧))

private def cupValue (a b : ℕ) (x : H p E a) (y : H p (internalHom E W) b) :
    H p W (a + b) :=
  (e W hW (a + b)).inv ((gamma (a + b)).symm
    (shiftedComposition a b (alpha a ((e E hE a).hom x))
      (beta b ((e (internalHom E W) hD b).hom y))))

private def cycleToBase {F : X.Modules} (hF : F.IsQuasicoherent) (n : ℕ) :
    (Cech p U F).cycles n ⟶ H p F n :=
  (Cech p U F).homologyπ n ≫ (e F hF n).inv

private theorem cycleToBase_surjective {F : X.Modules} (hF : F.IsQuasicoherent) (n : ℕ) :
    Function.Surjective (cycleToBase e hF n) := by
  unfold cycleToBase
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

private theorem cycleToBase_smul {F : X.Modules} (hF : F.IsQuasicoherent) (n : ℕ)
    (r : A) (z : (Cech p U F).cycles n) :
    cycleToBase e hF n (r • z) = r • cycleToBase e hF n z :=
  (cycleToBase e hF n).hom.map_smul r z

variable {L : LocalCoefficients E W (internalHom E W)}
variable (hc : CupCocycleComparison (p := p) (U := U) L alpha beta gamma)

include hc in
private theorem cupValue_onCocycles (a b : ℕ) (x : (Cech p U E).cycles a)
    (y : (Cech p U (internalHom E W)).cycles b) :
    ∃ z : (Cech p U W).cycles (a + b),
      (∀ t, (Cech p U W).iCycles (a + b) z t =
        evaluateOnTuple p U L a b ((Cech p U E).iCycles a x)
          ((Cech p U (internalHom E W)).iCycles b y) t) ∧
      cupValue e hE hD hW alpha beta gamma a b (cycleToBase e hE a x) (cycleToBase e hD b y) =
        cycleToBase e hW (a + b) z := by
  obtain ⟨z, hz, hcomp⟩ := hc a b x y
  refine ⟨z, hz, ?_⟩
  simp only [cupValue, cycleToBase, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  rw [← hcomp, AddEquiv.symm_apply_apply]

private theorem iCycles_smul {F : X.Modules} (n : ℕ) (r : A) (z : (Cech p U F).cycles n)
    (t : Fin (n + 1) ↪o J) :
    (Cech p U F).iCycles n (r • z) t =
      groundRingHomOpen (Over.mk p) (tupleOpen U t) r •
        (show Γ(F, tupleOpen U t) from (Cech p U F).iCycles n z t) :=
  congr($(((Cech p U F).iCycles n).hom.map_smul r z) t)

include hc in
private theorem cupValue_smul_left (a b : ℕ) (r : A) (x : H p E a)
    (y : H p (internalHom E W) b) :
    cupValue e hE hD hW alpha beta gamma a b (r • x) y =
      r • cupValue e hE hD hW alpha beta gamma a b x y := by
  obtain ⟨x, rfl⟩ := cycleToBase_surjective e hE a x
  obtain ⟨y, rfl⟩ := cycleToBase_surjective e hD b y
  obtain ⟨z, hz, hcz⟩ := cupValue_onCocycles e hE hD hW alpha beta gamma hc a b x y
  obtain ⟨v, hv, hcv⟩ := cupValue_onCocycles e hE hD hW alpha beta gamma hc a b (r • x) y
  have h : v = r • z := by
    apply (ModuleCat.mono_iff_injective ((Cech p U W).iCycles (a + b))).mp inferInstance
    funext t
    rw [hv t, iCycles_smul (p := p) (U := U), hz t]
    have he : (Cech p U E).iCycles a (r • x) = r • (Cech p U E).iCycles a x :=
      ((Cech p U E).iCycles a).hom.map_smul r x
    rw [he, evaluateOnTuple_smul_left]
  rw [← cycleToBase_smul, hcv, hcz, h, cycleToBase_smul]

include hc in
private theorem cupValue_smul_right (a b : ℕ) (r : A) (x : H p E a)
    (y : H p (internalHom E W) b) :
    cupValue e hE hD hW alpha beta gamma a b x (r • y) =
      r • cupValue e hE hD hW alpha beta gamma a b x y := by
  obtain ⟨x, rfl⟩ := cycleToBase_surjective e hE a x
  obtain ⟨y, rfl⟩ := cycleToBase_surjective e hD b y
  obtain ⟨z, hz, hcz⟩ := cupValue_onCocycles e hE hD hW alpha beta gamma hc a b x y
  obtain ⟨v, hv, hcv⟩ := cupValue_onCocycles e hE hD hW alpha beta gamma hc a b x (r • y)
  have h : v = r • z := by
    apply (ModuleCat.mono_iff_injective ((Cech p U W).iCycles (a + b))).mp inferInstance
    funext t
    rw [hv t, iCycles_smul (p := p) (U := U), hz t]
    have he : (Cech p U (internalHom E W)).iCycles b (r • y) =
        r • (Cech p U (internalHom E W)).iCycles b y :=
      ((Cech p U (internalHom E W)).iCycles b).hom.map_smul r y
    rw [he, evaluateOnTuple_smul_right]
  rw [← cycleToBase_smul, hcv, hcz, h, cycleToBase_smul]

/-- Evaluate the ordered cup product with the base ring action on both inputs. -/
def baseCup (a b : ℕ) : H p E a →ₗ[A] H p (internalHom E W) b →ₗ[A] H p W (a + b) where
  toFun x :=
    { toFun := cupValue e hE hD hW alpha beta gamma a b x
      map_add' y y' := by
        simp [cupValue, shiftedComposition, Preadditive.comp_add, Preadditive.add_comp]
      map_smul' r y := cupValue_smul_right e hE hD hW alpha beta gamma hc a b r x y }
  map_add' x x' := LinearMap.ext fun y ↦ by
    change cupValue e hE hD hW alpha beta gamma a b (x + x') y =
      cupValue e hE hD hW alpha beta gamma a b x y + cupValue e hE hD hW alpha beta gamma a b x' y
    simp [cupValue, shiftedComposition, Preadditive.add_comp]
  map_smul' r x := LinearMap.ext fun y ↦
    cupValue_smul_left e hE hD hW alpha beta gamma hc a b r x y

theorem baseCup_onCocycles (a b : ℕ) (x : (Cech p U E).cycles a)
    (y : (Cech p U (internalHom E W)).cycles b) :
    ∃ z : (Cech p U W).cycles (a + b),
      (∀ t, (Cech p U W).iCycles (a + b) z t =
        evaluateOnTuple p U L a b ((Cech p U E).iCycles a x)
          ((Cech p U (internalHom E W)).iCycles b y) t) ∧
      baseCup e hE hD hW alpha beta gamma hc a b
          ((e E hE a).inv ((Cech p U E).homologyπ a x))
          ((e (internalHom E W) hD b).inv ((Cech p U (internalHom E W)).homologyπ b y)) =
        (e W hW (a + b)).inv ((Cech p U W).homologyπ (a + b) z) :=
  cupValue_onCocycles e hE hD hW alpha beta gamma hc a b x y

theorem baseCup_composition (a b : ℕ) (x : H p E a) (y : H p (internalHom E W) b) :
    gamma (a + b) ((e W hW (a + b)).hom (baseCup e hE hD hW alpha beta gamma hc a b x y)) =
      shiftedComposition a b (alpha a ((e E hE a).hom x))
        (beta b ((e (internalHom E W) hD b).hom y)) := by
  change gamma (a + b) ((e W hW (a + b)).hom (cupValue e hE hD hW alpha beta gamma a b x y)) = _
  simp [cupValue]
  exact (gamma (a + b)).apply_symm_apply _

end CupPairing

private theorem mapCohomology_comp (p : X ⟶ Spec A) (n : ℕ) {E F G : X.Modules}
    (f : E ⟶ F) (g : F ⟶ G) (x : H p E n) :
    (baseCohomologyValue p ⊤ n).map g ((baseCohomologyValue p ⊤ n).map f x) =
      (baseCohomologyValue p ⊤ n).map (f ≫ g) x := by
  rw [Functor.map_comp]
  rfl

private theorem tensorComparisonCohomology (p : X ⟶ Spec A) (n : ℕ)
    {E E' W W' : X.Modules} (f : E' ⟶ E) (g : W ⟶ W')
    {η : tensor (dual E) W ⟶ internalHom E W}
    {η' : tensor (dual E') W' ⟶ internalHom E' W'}
    (h : mapTensor (mapInternalHom f (𝟙 (unit X))) g ≫ η' = η ≫ mapInternalHom f g)
    (x : H p (tensor (dual E) W) n) :
    (baseCohomologyValue p ⊤ n).map η'
        ((baseCohomologyValue p ⊤ n).map (mapTensor (mapInternalHom f (𝟙 (unit X))) g) x) =
      (baseCohomologyValue p ⊤ n).map (mapInternalHom f g)
        ((baseCohomologyValue p ⊤ n).map η x) := by
  exact (mapCohomology_comp p n _ _ x).trans
    ((congrArg (fun k ↦ (baseCohomologyValue p ⊤ n).map k x) h).trans
      (mapCohomology_comp p n _ _ x).symm)

/-- The dual-tensor coefficients of the evaluation pairing are quasi-coherent. -/
theorem tensor_quasicoherent {E W : X.Modules}
    (η : tensor (dual E) W ≅ internalHom E W) (h : (internalHom E W).IsQuasicoherent) :
    (tensor (dual E) W).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso η.symm h

private theorem mapInternalHom_isHomMap {E E' W W' : X.Modules}
    (f : E' ⟶ E) (g : W ⟶ W') : IsHomMap f g (mapInternalHom f g) := by
  intro V z
  have h : mapLocalHom f g z = postcompose g (precompose f z) :=
    localHom_ext fun _ _ ↦ rfl
  exact (SchemeFoundations.FiniteLocallyFreeDualTensor.mapInternalHom_section f g V z).trans
    (congrArg (fun k ↦ (homToSheaf E' W').app (op V) k) h)

/-- The local formula determines the induced map on internal Hom. -/
theorem homMap_eq_mapInternalHom {E E' W W' : X.Modules} {f : E' ⟶ E} {g : W ⟶ W'}
    {h : internalHom E W ⟶ internalHom E' W'} (hh : IsHomMap f g h) :
    h = mapInternalHom f g := by
  apply Scheme.Modules.hom_ext
  intro V
  apply AddCommGrpCat.ext
  intro x
  let L := internalHomCoefficients E W
  have hx : (homToSheaf E W).app (op V) (L.toLocal V x) = x :=
    (L.toLocal V).injective (internalHomCoefficients_eq E W V (L.toLocal V x))
  rw [← hx, hh V, mapInternalHom_isHomMap f g V]

private theorem dualTensorIso_eval {E W : X.Modules} (hE : IsFiniteLocallyFree E)
    (L : LocalCoefficients E W (internalHom E W)) (hL : IsInternalHomCoefficients L)
    (V : X.Opens) (f : HomOn E (unit X) V) (w : Γ(W, V)) (s : Γ(E, V)) :
    (L.toLocal V ((SchemeFoundations.FiniteLocallyFreeDualTensor.dualTensorIso E W hE).hom.app V
      (tensorSection (dual E) W V ((homToSheaf E (unit X)).app (op V) f) w))).val.apply
        (Over.mk (𝟙 V)) s = (show Γ(X, V) from f.val.apply (Over.mk (𝟙 V)) s) • w := by
  obtain ⟨g, hg, h⟩ :=
    SchemeFoundations.FiniteLocallyFreeDualTensor.dualTensorHom_isComparison E W V f w
  rw [show (SchemeFoundations.FiniteLocallyFreeDualTensor.dualTensorIso E W hE).hom =
    SchemeFoundations.FiniteLocallyFreeDualTensor.dualTensorHom E W by rfl, hg, hL V g]
  refine (h (Over.mk (𝟙 V)) s).trans ?_
  have hw : restrictSection (𝟙 V) w = w := by
    change W.presheaf.map (𝟙 (op V)) w = w
    simp
  exact congrArg (fun z : Γ(W, V) ↦ (show Γ(X, V) from f.val.apply (Over.mk (𝟙 V)) s) • z) hw

section TensorCup

variable {p : X ⟶ Spec A} {U : J → X.Opens} {e : CohomologyComparison p U}
variable {E E' W W' : X.Modules} {hW : W.IsQuasicoherent} {hW' : W'.IsQuasicoherent}

/-- Compatibility with composition in dual-tensor coefficients. -/
theorem tensorCup_composition (P : EvaluationPairing p U e E W hW)
    (a b : ℕ) (x : H p E a) (y : H p (tensor (dual E) W) b) :
    P.gamma (a + b) ((e W hW (a + b)).hom (P.tensorCup a b x y)) =
      shiftedComposition a b (P.alpha a ((e E P.hE a).hom x))
        (P.beta b ((e (internalHom E W) P.hD b).hom
          ((baseCohomologyValue p ⊤ b).map P.dualTensor.hom y))) :=
  P.composition a b x ((baseCohomologyValue p ⊤ b).map P.dualTensor.hom y)

/-- Postcomposition compatibility for the cup pairing with dual-tensor coefficients. -/
theorem tensorCup_postcompose (P : EvaluationPairing p U e E W hW)
    (P' : EvaluationPairing p U e E W' hW') (g : W ⟶ W')
    (hη : mapTensor (mapInternalHom (𝟙 E) (𝟙 (unit X))) g ≫ P'.dualTensor.hom =
      P.dualTensor.hom ≫ mapInternalHom (𝟙 E) g)
    (a b : ℕ)
    (hc : ∀ (x : H p E a) (y : H p (internalHom E W) b),
      (baseCohomologyValue p ⊤ (a + b)).map g (P.cup a b x y) =
        P'.cup a b x ((baseCohomologyValue p ⊤ b).map (mapInternalHom (𝟙 E) g) y))
    (x : H p E a) (y : H p (tensor (dual E) W) b) :
    (baseCohomologyValue p ⊤ (a + b)).map g (P.tensorCup a b x y) =
      P'.tensorCup a b x ((baseCohomologyValue p ⊤ b).map
        (mapTensor (mapInternalHom (𝟙 E) (𝟙 (unit X))) g) y) := by
  exact (hc x ((baseCohomologyValue p ⊤ b).map P.dualTensor.hom y)).trans
    (congrArg (P'.cup a b x) (tensorComparisonCohomology p b (𝟙 E) g hη y).symm)

/-- Middle-variable compatibility for the cup pairing with dual-tensor coefficients. -/
theorem tensorCup_precompose (P : EvaluationPairing p U e E W hW)
    (P' : EvaluationPairing p U e E' W hW) (f : E ⟶ E')
    (hη : mapTensor (mapInternalHom f (𝟙 (unit X))) (𝟙 W) ≫ P.dualTensor.hom =
      P'.dualTensor.hom ≫ mapInternalHom f (𝟙 W))
    (a b : ℕ)
    (hc : ∀ (x : H p E a) (y : H p (internalHom E' W) b),
      P'.cup a b ((baseCohomologyValue p ⊤ a).map f x) y =
        P.cup a b x ((baseCohomologyValue p ⊤ b).map (mapInternalHom f (𝟙 W)) y))
    (x : H p E a) (y : H p (tensor (dual E') W) b) :
    P'.tensorCup a b ((baseCohomologyValue p ⊤ a).map f x) y =
      P.tensorCup a b x ((baseCohomologyValue p ⊤ b).map
        (mapTensor (mapInternalHom f (𝟙 (unit X))) (𝟙 W)) y) := by
  exact (hc x ((baseCohomologyValue p ⊤ b).map P'.dualTensor.hom y)).trans
    (congrArg (P.cup a b x) (tensorComparisonCohomology p b f (𝟙 W) hη y).symm)

/-- The ordered evaluation formula on cochains with dual-tensor coefficients. -/
theorem tensorCup_onCocycles (P : EvaluationPairing p U e E W hW)
    (hT : (tensor (dual E) W).IsQuasicoherent)
    (he : ∀ {F G : X.Modules} (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent)
      (f : F ⟶ G) (q : ℕ),
      (baseCohomologyValue p ⊤ q).map f ≫ (e G hG q).hom =
        (e F hF q).hom ≫ homologyMap ((orderedCechValue p U).map f) q)
    (a b : ℕ) (x : (Cech p U E).cycles a)
    (y : (Cech p U (tensor (dual E) W)).cycles b) :
    ∃ z : (Cech p U W).cycles (a + b),
      (∀ t, (Cech p U W).iCycles (a + b) z t =
        evaluateOnTuple p U P.localHom a b ((Cech p U E).iCycles a x)
          (((orderedCechValue p U).map P.dualTensor.hom).f b
            ((Cech p U (tensor (dual E) W)).iCycles b y)) t) ∧
      P.tensorCup a b ((e E P.hE a).inv ((Cech p U E).homologyπ a x))
        ((e (tensor (dual E) W) hT b).inv
          ((Cech p U (tensor (dual E) W)).homologyπ b y)) =
        (e W hW (a + b)).inv ((Cech p U W).homologyπ (a + b) z) := by
  let k := (orderedCechValue p U).map P.dualTensor.hom
  let y' := cyclesMap k b y
  obtain ⟨z, hz, hcup⟩ := P.onCocycles a b x y'
  refine ⟨z, ?_, ?_⟩
  · have hc : (Cech p U (internalHom E W)).iCycles b y' =
        k.f b ((Cech p U (tensor (dual E) W)).iCycles b y) :=
      DFunLike.congr_fun (congrArg (fun f ↦ f.hom) (cyclesMap_i k b)) y
    intro t
    simpa only [hc] using hz t
  · let z₀ := (Cech p U (tensor (dual E) W)).homologyπ b y
    have hc : (baseCohomologyValue p ⊤ b).map P.dualTensor.hom
        ((e (tensor (dual E) W) hT b).inv z₀) =
        (e (internalHom E W) P.hD b).inv
          ((Cech p U (internalHom E W)).homologyπ b y') := by
      apply (e (internalHom E W) P.hD b).toLinearEquiv.injective
      change (e (internalHom E W) P.hD b).hom
          ((baseCohomologyValue p ⊤ b).map P.dualTensor.hom
            ((e (tensor (dual E) W) hT b).inv z₀)) =
        (e (internalHom E W) P.hD b).hom
          ((e (internalHom E W) P.hD b).inv
            ((Cech p U (internalHom E W)).homologyπ b y'))
      rw [Iso.inv_hom_id_apply, ← ConcreteCategory.comp_apply, he hT P.hD]
      rw [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
      exact DFunLike.congr_fun (congrArg (fun f ↦ f.hom) (homologyπ_naturality k b)) y
    unfold EvaluationPairing.tensorCup
    change P.cup a b ((e E P.hE a).inv ((Cech p U E).homologyπ a x))
      ((baseCohomologyValue p ⊤ b).map P.dualTensor.hom
        ((e (tensor (dual E) W) hT b).inv z₀)) = _
    rw [hc]
    exact hcup

end TensorCup

section Comparisons

variable {p : X ⟶ Spec A}

private theorem comparison_eq_classToDerived {M N F : X.Modules} (K : CechSource U M)
    (L : LocalCoefficients M N F) {c : ∀ n : ℕ, (Cech p U F).homology n ≃+
      (inDerived M ⟶ (inDerived N)⟦(n : ℤ)⟧)}
    (hc : IsClassComparison p U L c) (n : ℕ) (z : (Cech p U F).cycles n) :
    c n ((Cech p U F).homologyπ n z) = classToDerived p K L n ((Cech p U F).homologyπ n z) := by
  obtain ⟨f, hf, he⟩ := hc K n z
  have h : f = (cochain_hasRoof p K L n z).choose := by
    apply roofComponent_injective K n
    apply (K.localize n N).injective
    funext t
    rw [hf, (cochain_hasRoof p K L n z).choose_spec t]
  rw [he, h, classToDerived_class]
  rfl

private abbrev derivedMap {M N : X.Modules} (f : M ⟶ N) :
    inDerived M ⟶ inDerived N :=
  DerivedCategory.Q.map ((CochainComplex.singleFunctor X.Modules 0).map f)

private theorem shiftedComposition_postcompose {M N P Q : X.Modules} (a b : ℕ)
    (f : inDerived M ⟶ (inDerived N)⟦(a : ℤ)⟧)
    (g : inDerived N ⟶ (inDerived P)⟦(b : ℤ)⟧)
    (h : inDerived P ⟶ inDerived Q) :
    shiftedComposition a b f g ≫ (shiftFunctor _ ((a + b : ℕ) : ℤ)).map h =
      shiftedComposition a b f (g ≫ (shiftFunctor _ (b : ℤ)).map h) := by
  simp only [shiftedComposition, Functor.map_comp, Category.assoc]
  congr 2
  exact ((shiftFunctorAdd' _ (b : ℤ) (a : ℤ) ((a + b : ℕ) : ℤ) (by omega)).inv.naturality h).symm

private theorem shiftedComposition_precompose {M N N' P : X.Modules} (a b : ℕ)
    (f : inDerived M ⟶ (inDerived N)⟦(a : ℤ)⟧) (h : inDerived N ⟶ inDerived N')
    (g : inDerived N' ⟶ (inDerived P)⟦(b : ℤ)⟧) :
    shiftedComposition a b (f ≫ (shiftFunctor _ (a : ℤ)).map h) g =
      shiftedComposition a b f (h ≫ g) := by
  simp [shiftedComposition, Functor.map_comp, Category.assoc]

private theorem comparison_map_apply {e : CohomologyComparison p U}
    (he : ∀ {F G : X.Modules} (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent)
        (f : F ⟶ G) (n : ℕ),
        (baseCohomologyValue p ⊤ n).map f ≫ (e G hG n).hom =
          (e F hF n).hom ≫ homologyMap ((orderedCechValue p U).map f) n)
    {F G : X.Modules} (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent) (f : F ⟶ G)
    (n : ℕ) (x : H p F n) :
    (e G hG n).hom ((baseCohomologyValue p ⊤ n).map f x) =
      homologyMap ((orderedCechValue p U).map f) n ((e F hF n).hom x) :=
  ConcreteCategory.congr_hom (he hF hG f n) x

end Comparisons

section CupNaturality

variable {p : X ⟶ Spec A} {e : CohomologyComparison p U}

private theorem pairing_postcompose {E W W' : X.Modules}
    {hW : W.IsQuasicoherent} {hW' : W'.IsQuasicoherent}
    (P : EvaluationPairing p U e E W hW) (P' : EvaluationPairing p U e E W' hW')
    (g : W ⟶ W') (a b : ℕ) (x : H p E a) (y : H p (internalHom E W) b)
    (hα : P'.alpha a ((e E P'.hE a).hom x) = P.alpha a ((e E P.hE a).hom x))
    (hβ : P'.beta b ((e _ P'.hD b).hom ((baseCohomologyValue p ⊤ b).map (mapInternalHom (𝟙 E) g) y)) =
      P.beta b ((e _ P.hD b).hom y) ≫ (shiftFunctor _ (b : ℤ)).map (derivedMap g))
    (hγ : ∀ z : H p W (a + b),
      P'.gamma (a + b) ((e W' hW' (a + b)).hom ((baseCohomologyValue p ⊤ (a + b)).map g z)) =
        P.gamma (a + b) ((e W hW (a + b)).hom z) ≫
          (shiftFunctor _ ((a + b : ℕ) : ℤ)).map (derivedMap g)) :
    (baseCohomologyValue p ⊤ (a + b)).map g (P.cup a b x y) =
      P'.cup a b x ((baseCohomologyValue p ⊤ b).map (mapInternalHom (𝟙 E) g) y) := by
  apply ((e W' hW' (a + b)).toLinearEquiv.injective)
  apply (P'.gamma (a + b)).injective
  change P'.gamma (a + b) ((e W' hW' (a + b)).hom _) =
    P'.gamma (a + b) ((e W' hW' (a + b)).hom _)
  rw [hγ, P.composition, P'.composition, hα, hβ, shiftedComposition_postcompose]

private theorem pairing_precompose {E E' W : X.Modules} {hW : W.IsQuasicoherent}
    (P : EvaluationPairing p U e E W hW) (P' : EvaluationPairing p U e E' W hW)
    (f : E ⟶ E') (a b : ℕ) (x : H p E a) (y : H p (internalHom E' W) b)
    (hα : P'.alpha a ((e E' P'.hE a).hom ((baseCohomologyValue p ⊤ a).map f x)) =
      P.alpha a ((e E P.hE a).hom x) ≫ (shiftFunctor _ (a : ℤ)).map (derivedMap f))
    (hβ : P.beta b ((e _ P.hD b).hom ((baseCohomologyValue p ⊤ b).map (mapInternalHom f (𝟙 W)) y)) =
      derivedMap f ≫ P'.beta b ((e _ P'.hD b).hom y))
    (hγ : P'.gamma (a + b) = P.gamma (a + b)) :
    P'.cup a b ((baseCohomologyValue p ⊤ a).map f x) y =
      P.cup a b x ((baseCohomologyValue p ⊤ b).map (mapInternalHom f (𝟙 W)) y) := by
  apply ((e W hW (a + b)).toLinearEquiv.injective)
  apply (P'.gamma (a + b)).injective
  change P'.gamma (a + b) ((e W hW (a + b)).hom _) =
    P'.gamma (a + b) ((e W hW (a + b)).hom _)
  calc
    _ = shiftedComposition a b
        (P.alpha a ((e E P.hE a).hom x) ≫ (shiftFunctor _ (a : ℤ)).map (derivedMap f))
        (P'.beta b ((e _ P'.hD b).hom y)) := by rw [P'.composition, hα]
    _ = _ := by rw [shiftedComposition_precompose, hγ, P.composition, hβ]

end CupNaturality

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Cup evaluation of ordered Čech classes agrees with shifted composition
under the injective-resolution comparisons, naturally in both coefficients. -/
theorem evaluationComposition : evaluationCompositionType.{u} := by
  intro A X p _ J _ _ U hU hAff
  obtain ⟨e, L, S, c, s, he, heRes, hL, hS, hc, hs, hcNat, hsNat⟩ :=
    orderedRoofComparison p U hU hAff
  have sources (M : X.Modules) : Nonempty (CechSource U M) := by
    obtain ⟨K, _⟩ := orderedSource U hU M
    exact ⟨K⟩
  let P (E W : X.Modules) (hE : IsFiniteLocallyFree E) (hW : W.IsQuasicoherent) :
      EvaluationPairing p U e E W hW := by
    let hE' := FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent E hE
    let hD := FiniteLocallyFreeDualTensor.internalHom_isQuasicoherent E W hE hW
    let α := s E hE'
    let β := c E W hE hW
    let γ := s W hW
    have hCup : CupCocycleComparison (p := p) (U := U) (L E W) α β γ := by
      intro a b x y
      let K := (sources (unit X)).some
      let K' := (sources E).some
      obtain ⟨z, hz, hz'⟩ := classToDerived_cup p K K' (S E) (hS E) (L E W) (S W) (hS W) a b x y
      refine ⟨z, hz, ?_⟩
      rw [comparison_eq_classToDerived K (S W) (hs W hW).1,
        comparison_eq_classToDerived K (S E) (hs E hE').1,
        comparison_eq_classToDerived K' (L E W) (hc E W hE hW).1]
      exact hz'
    refine
      { localHom := L E W
        localSource := S E
        localTarget := S W
        hE := hE'
        hD := hD
        alpha := α
        beta := β
        gamma := γ
        cup := baseCup e hE' hD hW α β γ hCup
        dualTensor := FiniteLocallyFreeDualTensor.dualTensorIso E W hE
        dualTensor_eq := dualTensorIso_eval hE (L E W) (hL E W)
        localHom_eq := hL E W
        localSource_eq := hS E
        localTarget_eq := hS W
        source := sources _
        middle := sources _
        alpha_eq := (hs E hE').1
        beta_eq := (hc E W hE hW).1
        gamma_eq := (hs W hW).1
        alpha_canonical := ⟨S, rfl, hS, (hs E hE').2⟩
        beta_canonical := ?_
        gamma_canonical := ⟨S, rfl, hS, (hs W hW).2⟩
        onCocycles := baseCup_onCocycles e hE' hD hW α β γ hCup
        composition := baseCup_composition e hE' hD hW α β γ hCup }
    obtain ⟨_, hA, hH, hI, hCanonical⟩ := (hc E W hE hW).2
    exact ⟨L E, rfl, hL E, hA, hH, hI, hCanonical⟩
  refine ⟨e, P, @mapInternalHom _, ?_, he, heRes, ?_, ?_, ?_⟩
  · intro E E' W W' f g
    exact mapInternalHom_isHomMap f g
  · intro E W W' hE hW hW' g a b x y
    apply pairing_postcompose (P E W hE hW) (P E W' hE hW')
    · rfl
    · change c E W' hE hW' b ((e _ _ b).hom _) =
        c E W hE hW b ((e _ _ b).hom y) ≫ (shiftFunctor _ (b : ℤ)).map (derivedMap g)
      let hD := (P E W hE hW).hD
      let hD' := (P E W' hE hW').hD
      rw [comparison_map_apply he hD hD']
      simpa only [CategoryTheory.Functor.map_id, Category.id_comp, derivedMap] using
        (hcNat (𝟙 E) g hE hE hW hW' b ((e _ hD b).hom y))
    · intro z
      change s W' hW' (a + b) ((e W' hW' (a + b)).hom _) =
        s W hW (a + b) ((e W hW (a + b)).hom z) ≫
          (shiftFunctor _ ((a + b : ℕ) : ℤ)).map (derivedMap g)
      rw [comparison_map_apply he hW hW']
      exact hsNat g hW hW' (a + b) ((e W hW (a + b)).hom z)
  · intro E E' W hE hE' hW f a b x y
    apply pairing_precompose (P E W hE hW) (P E' W hE' hW)
    · change s E' _ a ((e E' _ a).hom _) =
        s E _ a ((e E _ a).hom x) ≫ (shiftFunctor _ (a : ℤ)).map (derivedMap f)
      let hF := (P E W hE hW).hE
      let hG := (P E' W hE' hW).hE
      rw [comparison_map_apply he hF hG]
      exact hsNat f hF hG a ((e E hF a).hom x)
    · change c E W hE hW b ((e _ _ b).hom _) =
        derivedMap f ≫ c E' W hE' hW b ((e _ _ b).hom y)
      let hD := (P E W hE hW).hD
      let hD' := (P E' W hE' hW).hD
      rw [comparison_map_apply he hD' hD]
      simpa only [CategoryTheory.Functor.map_id, Category.comp_id, derivedMap] using
        (hcNat f (𝟙 W) hE' hE hW hW b ((e _ hD' b).hom y))
    · rfl
  · intro E E' W W' hE hE' hW hW' f g
    exact FiniteLocallyFreeDualTensor.dualTensorHom_natural f g

end SchemeFoundations.CechEvaluationComposition
