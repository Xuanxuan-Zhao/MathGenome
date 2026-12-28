import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DLinearSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Matrix.Transvection

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.LocalOrientation P202Specs.PrismHomotopy
namespace JointTopology.DLinearSign
open DiskSpec DiskProduct LinearSignSpec
open private interpolate interpolate_nonzero end_ne represents_unique rep_zsmul isoQuasi
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
universe u v
variable {n : ℕ} {V W : Type} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
variable (R : Type u) [CommRing R]

theorem extension : extension_type.{u,v} := by
  intro R _ S _ φ n V _ _ _ b s f
  unfold orientedChain
  have h {X : TopCat.{0}} (a : Chains R X n) :
      change R φ (s.val • a) = s.val • change R φ a :=
    map_zsmul (Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom) _ _
  rw [h, change_push, (coefficients R S φ).1]

instance (b : E n ≃L[ℝ] V) : IsIso (induced b) := by
  refine ⟨⟨induced b.symm,?_,?_⟩⟩
  · apply PairMap.ext
    ext x
    exact b.symm_apply_apply x
  · apply PairMap.ext
    ext x
    exact b.apply_symm_apply x

def localCube (f : cube n ⟶ diskPair n) := f ≫ intoLocal n

def model (n : ℕ) : relativeHomology R R (punctured n) n :=
  (relativeHomologyFunctor R R n).map (localCube (radial n).choose) (boxClass R n)

lemma radialEq {f g : cube n ⟶ diskPair n} (hf : Radial n f) (hg : Radial n g) :
    (relativeHomologyFunctor R R n).map (localCube f) =
    (relativeHomologyFunctor R R n).map (localCube g) := by
  suffices H : PairHomotopy (localCube f) (localCube g) from
    (P202.PrismHomotopy.relativeHomology R R H _).1
  refine ⟨interpolate _ _,?_⟩
  intro t z
  obtain ⟨i,hi⟩ := z.property
  obtain ⟨a,ha,h⟩ := hf.2 z.val
  obtain ⟨b,hb,k⟩ := hg.2 z.val
  exact interpolate_nonzero _ _ _ _ i a b _ ha hb (end_ne hi) (h i) (k i)

lemma boxRep (n : ℕ) : Represents R (cube n) (boxChain R n) (boxClass R n) :=
  ⟨boxCycle R n,rfl⟩

lemma modelRep {f : cube n ⟶ diskPair n} (hf : Radial n f) :
    Represents R (punctured n) (push R (localCube f) (boxChain R n)) (model R n) := by
  unfold model
  rw [radialEq R (radial n).choose_spec hf]
  exact represents_push R _ (boxRep R n)

def framed (b : E n ≃L[ℝ] V) :=
  (relativeHomologyFunctor R R n).map (induced b) (model R n)

lemma oriented (b : E n ≃L[ℝ] V) (s : ℤˣ) :
    Oriented R b s (s.val • framed R b) := by
  intro f hf
  apply rep_zsmul
  have h := represents_push R (induced b) (modelRep R hf)
  rw [← push_comp] at h
  exact h

lemma oriented_eq (b : E n ≃L[ℝ] V) (s : ℤˣ) {x} (hx : Oriented R b s x) :
    x = s.val • framed R b :=
  represents_unique R (hx _ (radial n).choose_spec)
    (oriented R b s _ (radial n).choose_spec) rfl

theorem generators : generators_type.{u} := by
  intro R _ n V _ _ _ b s
  refine ⟨_,⟨oriented R b s,?_⟩,fun x hx => oriented_eq R b s hx.1⟩
  obtain ⟨f,hf⟩ := radial n
  obtain ⟨x,hx,hg⟩ := fundamental_push R (induced b) (isoQuasi R _)
    ((comparison R n).2.2 f hf).2
  have he : x = framed R b :=
    represents_unique R hx (represents_push R (induced b) (modelRep R hf)) rfl
  rw [← he]
  rcases Int.units_eq_one_or s with h|h
  · simpa [h]
  · simp only [h,Units.val_neg,Units.val_one,neg_one_smul]
    unfold IsGenerator
    simpa [Function.comp_def] using (Equiv.neg _).bijective.comp hg

open private act act_comp bd_act cross_end detect_apply HasTop support_map cross_act
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

def flipCube (d : Fin n → ℝ) : cube n ⟶ cube n where
  map := TopCat.ofHom ⟨fun x : Cube n => fun i =>
    if 0 < d i then x i else unitInterval.symm (x i), by
      apply continuous_pi
      intro i
      by_cases h : 0 < d i <;> simp only [h, ↓reduceIte] <;> fun_prop⟩
  mapsTo := by
    rintro x ⟨i,h⟩
    refine ⟨i,?_⟩
    change (if 0 < d i then x i else unitInterval.symm (x i)) = 0 ∨
      (if 0 < d i then x i else unitInterval.symm (x i)) = 1
    split
    · exact h
    · rcases h with h|h <;> simp [h]

lemma intervalBd :
    boundary R R (cube 1).space 0 (boxChain R 1) =
    act R (putLast 0 1) 0 (boxChain R 0) - act R (putLast 0 0) 0 (boxChain R 0) := by
  have h := P202.EilenbergZilber.boundary_shuffle_zero_left R (cube 0).space
    (cube 1).space 0 (boxChain R 0) (Finsupp.single edge 1)
  rw [interval R] at h
  rw [show boxChain R 1 = push R (joinCube 0 1) (cross R (boxChain R 0) (Finsupp.single edge 1)) from rfl]
  unfold push
  erw [bd_act R (joinCube 0 1).map 0, h]
  change act R (joinCube 0 1).map 0 (cross R (boxChain R 0) (endpoint R 1 - endpoint R 0)) = _
  unfold cross
  rw [TensorProduct.tmul_sub,map_sub,map_sub]
  exact congrArg₂ (· - ·) (cross_end R (boxChain R 0) 1) (cross_end R (boxChain R 0) 0)

def sg (x : ℝ) : ℤ := if 0 < x then 1 else -1

lemma intervalFlip (d : Fin 1 → ℝ) :
    (relativeHomologyFunctor R R 1).map (flipCube d) (boxClass R 1) =
      sg (d 0) • boxClass R 1 := by
  by_cases hd : 0 < d 0
  · have he : flipCube d = 𝟙 _ := by
      apply PairMap.ext
      ext x
      funext i
      fin_cases i
      exact ite_eq_left hd
    simp [sg,hd,he]
  have swap (t : unitInterval) :
      putLast 0 t ≫ (flipCube d).map = putLast 0 (unitInterval.symm t) := by
    ext x
    funext i
    fin_cases i
    change (if 0 < d 0 then _ else unitInterval.symm ((putLast 0 t x) (Fin.last 0))) =
      putLast 0 _ x (Fin.last 0)
    rw [ite_eq_right hd,put_last,put_last]
  have ht : HasTop R 0 (push R (flipCube d) (boxChain R 1)) ((-1 : ℤ) • boxChain R 0) := by
    obtain ⟨b,hb⟩ := support_map R (rest 0) (putLast 0 0)
      (fun x => Or.inr (put_last x 0)) (boxChain R 0)
    refine ⟨b,?_⟩
    unfold push
    erw [bd_act R (flipCube d).map 0,intervalBd,map_sub,act_comp,act_comp,
      swap,swap,unitInterval.symm_zero,unitInterval.symm_one,hb,map_zsmul,neg_one_smul,sub_eq_add_neg]
  obtain ⟨x,hx,he⟩ := detect_apply R ht (rep_zsmul R _ (boxRep R 0))
  have he' := represents_unique R (represents_push R (flipCube d) (boxRep R 1)) hx rfl
  apply detect_injective R 0
  erw [he',he,map_zsmul,detect_box]
  simp [sg,hd]


lemma sg_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : sg (a*b) = sg a * sg b := by
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with k|k
  · simp [sg,h.not_gt,k.not_gt,mul_pos_of_neg_of_neg h k]
  · simp [sg,h.not_gt,k,(mul_neg_of_neg_of_pos h k).not_gt]
  · simp [sg,h,k.not_gt,(mul_neg_of_pos_of_neg h k).not_gt]
  · simp [sg,h,k,mul_pos h k]

lemma flipJoin (d : Fin (n+1) → ℝ) :
    joinCube n 1 ≫ flipCube d =
    prodMap (flipCube (fun i : Fin n => d i.castSucc))
      (flipCube (fun _ : Fin 1 => d (Fin.last n))) ≫ joinCube n 1 := by
  apply PairMap.ext
  ext x
  funext i
  change (if 0 < d i then Fin.append x.1 x.2 i else unitInterval.symm (Fin.append x.1 x.2 i)) =
    Fin.append (fun j : Fin n => if 0 < d j.castSucc then x.1 j else unitInterval.symm (x.1 j))
      (fun j : Fin 1 => if 0 < d (Fin.last n) then x.2 j else unitInterval.symm (x.2 j)) i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; rfl
  · rw [Fin.append_right,Fin.append_right]
    fin_cases j
    rfl

lemma sameFlip (d : Fin n → ℝ) (z : ℤ)
    (h : (relativeHomologyFunctor R R n).map (flipCube d) (boxClass R n) = z • boxClass R n) :
    Same R (cube n) (push R (flipCube d) (boxChain R n)) ((z : R) • boxChain R n) := by
  rw [Int.cast_smul_eq_zsmul]
  exact ⟨_,represents_push R _ (boxRep R n),h.symm ▸ rep_zsmul R z (boxRep R n)⟩

lemma cubeFlip (d : Fin n → ℝ) (hd : (∏ i, d i) ≠ 0) :
    (relativeHomologyFunctor R R n).map (flipCube d) (boxClass R n) =
      sg (∏ i, d i) • boxClass R n := by
  induction n with
  | zero =>
    have he : flipCube d = 𝟙 _ := by
      apply PairMap.ext
      ext x
      funext i
      exact Fin.elim0 i
    simp [he,sg]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc] at hd ⊢
    obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hd
    rw [sg_mul hp hq]
    let a := fun i : Fin m => d i.castSucc
    let b := fun _ : Fin 1 => d (Fin.last m)
    let z := sg (∏ i, a i)
    let w := sg (d (Fin.last m))
    obtain ⟨ho,⟨y,hy,hy'⟩,_⟩ := ordered R m 1
    have hc := ho.2 (z : R) (w : R) _ _ (sameFlip R a z (ih a hp))
      (sameFlip R b w (intervalFlip R b))
    obtain ⟨x,hx,hx'⟩ := hc
    rw [← Int.cast_mul,Int.cast_smul_eq_zsmul] at hx'
    have h₁ := represents_push R (joinCube m 1) hx
    have h₂ := represents_push R (joinCube m 1) hx'
    have he : push R (prodMap (flipCube a) (flipCube b))
        (cross R (boxChain R m) (boxChain R 1)) =
        cross R (push R (flipCube a) (boxChain R m)) (push R (flipCube b) (boxChain R 1)) :=
      cross_act R _ _ _ _
    rw [← he,← push_comp,← flipJoin d,push_comp] at h₁
    have h₃ := represents_push R (flipCube d) hy
    have ey := represents_unique R hy' (boxRep R (m+1)) rfl
    subst y
    refine (represents_unique R h₃ h₁ rfl).trans ?_
    apply represents_unique R h₂ (rep_zsmul R (z*w) hy)
    unfold push
    rw [map_zsmul]

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

lemma matDet (M : Mat n) : LinearMap.det (Matrix.toEuclideanLin M) = M.det :=
  LinearMap.det_toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis M

lemma matNonzero (M : Mat n) (h : M.det ≠ 0) (x : E n) (hx : x ≠ 0) :
    Matrix.toEuclideanLin M x ≠ 0 := by
  intro e
  apply h
  rw [← matDet,LinearMap.det_eq_zero_iff_ker_ne_bot]
  exact fun he => hx (LinearMap.ker_eq_bot'.mp he x e)

def matMap (M : Mat n) (h : M.det ≠ 0) : punctured n ⟶ punctured n where
  map := TopCat.ofHom ⟨Matrix.toEuclideanLin M, (Matrix.toEuclideanLin M).continuous_of_finiteDimensional⟩
  mapsTo := fun x => matNonzero M h x

def transPath (T : Matrix.TransvectionStruct (Fin n) ℝ) :
    PairHomotopy (𝟙 (punctured n)) (matMap T.toMatrix (by simp)) where
  homotopy := interpolate _ _
  preserves := by
    intro t z
    let x : E n := z.val
    let M := Matrix.transvection T.i T.j ((t : ℝ) * T.c)
    have hm : M.det ≠ 0 := by
      rw [Matrix.det_transvection_of_ne _ _ T.hij]
      exact one_ne_zero
    have h : M = (1 - (t : ℝ)) • (1 : Mat n) + (t : ℝ) • T.toMatrix := by
      unfold M Matrix.TransvectionStruct.toMatrix Matrix.transvection
      rw [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul,Matrix.smul_single,smul_eq_mul]
    have he := matNonzero M hm x z.property
    rw [h,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,Matrix.toEuclideanLin,Matrix.toLpLin_one] at he
    exact he

def diagPath (d : Fin n → ℝ) (h : (Matrix.diagonal d).det ≠ 0)
    {f : cube n ⟶ diskPair n} (hf : Radial n f) :
    PairHomotopy (localCube f ≫ matMap _ h) (flipCube d ≫ localCube f) where
  homotopy := interpolate _ _
  preserves := by
    intro t z
    obtain ⟨i,hi⟩ := z.property
    let x : Cube n := z.val
    let y : Cube n := (flipCube d).map x
    obtain ⟨a,ha,ha'⟩ := hf.2 x
    obtain ⟨b,hb,hb'⟩ := hf.2 y
    have hd : d i ≠ 0 := by
      rw [Matrix.det_diagonal,Finset.prod_ne_zero_iff] at h
      exact h i (Finset.mem_univ _)
    have hc : 2 * (y i : ℝ) - 1 ≠ 0 := by
      apply end_ne
      change (if 0 < d i then x i else unitInterval.symm (x i)) = 0 ∨
        (if 0 < d i then x i else unitInterval.symm (x i)) = 1
      split
      · exact hi
      · change x i = 0 ∨ x i = 1 at hi
        rcases hi with he|he <;> simp [he]
    refine interpolate_nonzero _ _ _ _ i (|d i| * a) b _ (mul_pos (abs_pos.mpr hd) ha)
      hb hc ?_ (hb' i)
    change (Matrix.diagonal d).mulVec (⇑(f.map x).val) i = _
    rw [Matrix.mulVec_diagonal,ha']
    change d i * (a * (2 * (x i : ℝ) - 1)) =
      |d i| * a * (2 * ((if 0 < d i then x i else unitInterval.symm (x i) : unitInterval) : ℝ) - 1)
    rcases lt_or_gt_of_ne hd with h'|h'
    · rw [abs_of_neg h',ite_eq_right h'.not_gt,unitInterval.coe_symm_eq]
      ring
    · rw [abs_of_pos h',ite_eq_left h',mul_assoc]

theorem matAction (M : Mat n) (h : M.det ≠ 0) :
    (relativeHomologyFunctor R R n).map (matMap M h) (model R n) =
      sg M.det • model R n := by
  revert h
  refine Matrix.diagonal_transvection_induction (fun N => ∀ hn : N.det ≠ 0,
    (relativeHomologyFunctor R R n).map (matMap N hn) (model R n) =
      sg N.det • model R n) M ?_ ?_ ?_
  · intro d _ h
    have he := (P202.PrismHomotopy.relativeHomology R R
      (diagPath d h (radial n).choose_spec) (n : ℤ)).1
    rw [Functor.map_comp,Functor.map_comp] at he
    have hd := h
    rw [Matrix.det_diagonal] at hd
    unfold model
    rw [← ModuleCat.comp_apply,he,ModuleCat.comp_apply,cubeFlip R d hd,map_zsmul,Matrix.det_diagonal]
  · intro T h
    have he := (P202.PrismHomotopy.relativeHomology R R (transPath T) (n : ℤ)).1
    rw [← he,CategoryTheory.Functor.map_id]
    simp [sg]
  · intro A B ha hb h
    rw [Matrix.det_mul] at h
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
    have h' : (A*B).det ≠ 0 := by rwa [Matrix.det_mul]
    have he : matMap (A*B) h' = matMap B b ≫ matMap A a := by
      apply PairMap.ext
      ext x
      change Matrix.toLpLin 2 2 (A*B) x = _
      rw [Matrix.toLpLin_mul_same]
      rfl
    rw [he,Functor.map_comp,ModuleCat.comp_apply,hb b,map_zsmul,ha a,
      smul_smul,Matrix.det_mul,sg_mul a b,mul_comm (sg B.det)]

theorem linearAction (a : E n ≃L[ℝ] E n) :
    (relativeHomologyFunctor R R n).map (induced a) (model R n) =
      sign a • model R n := by
  obtain ⟨M,hM⟩ := Matrix.toEuclideanLin.surjective a.toLinearEquiv.toLinearMap
  have hd : (LinearEquiv.det a.toLinearEquiv).val = M.det := by
    rw [LinearEquiv.coe_det,← matDet,hM]
  have h : M.det ≠ 0 := hd ▸ (LinearEquiv.det a.toLinearEquiv).ne_zero
  have he : induced a = matMap M h := by
    apply PairMap.ext
    ext x
    exact (DFunLike.congr_fun hM x).symm
  unfold sign
  rw [he,hd]
  exact matAction R M h

theorem action : action_type.{u} := by
  intro R _ n V W _ _ _ _ _ _ b c a s t x y hx hy
  let A := (b.trans a).trans c.symm
  have he : induced b ≫ induced a = induced A ≫ induced c := by
    apply PairMap.ext
    ext z
    exact (c.apply_symm_apply (a (b z))).symm
  rw [oriented_eq R b s hx,oriented_eq R c t hy,map_zsmul]
  unfold framed
  rw [← ModuleCat.comp_apply,← Functor.map_comp,he,Functor.map_comp,
    ModuleCat.comp_apply,linearAction,map_zsmul,smul_smul,smul_smul]
  change (s.val * sign A) • _ = (s.val * t.val * sign A * t.val) • _
  rcases Int.units_eq_one_or t with h|h <;> simp [h]


lemma sign_zero (a : E 0 ≃L[ℝ] E 0) : sign a = 1 := by
  simp [sign,LinearEquiv.coe_det,LinearMap.det_eq_one_of_subsingleton]

lemma action_charTwo [CharP R 2] (b : E n ≃L[ℝ] V) (c : E n ≃L[ℝ] W) (a : V ≃L[ℝ] W)
    (s t : ℤˣ) (x : relativeHomology R R (localPair V 0) n)
    (y : relativeHomology R R (localPair W 0) n)
    (hx : Oriented R b s x) (hy : Oriented R c t y) :
    (relativeHomologyFunctor R R n).map (induced a) x = y := by
  have h : (-1 : R) = 1 := by
    apply neg_eq_iff_add_eq_zero.mpr
    simpa [one_add_one_eq_two] using (CharP.cast_eq_zero R 2)
  rw [action R n V W b c a s t x y hx hy,← Int.cast_smul_eq_zsmul R]
  unfold sign
  rcases Int.units_eq_one_or s with hs|hs <;>
    rcases Int.units_eq_one_or t with ht|ht <;> split <;> simp [hs,ht,h]

end JointTopology.DLinearSign
