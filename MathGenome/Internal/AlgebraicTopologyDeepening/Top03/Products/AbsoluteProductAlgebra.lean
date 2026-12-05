import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.AbsoluteProductAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Graded.External

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.CohomologyCrossProduct
/-! The multiplicative comparison in the absolute case. -/

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open scoped DirectSum TensorProduct
open P202Specs.SingularChains (ordinaryFunctor)
open P202Specs.RelativeSingularChains
open P202Specs.RelativeCupProduct (HR forget relativePullback)
open P202Specs.CohomologyPairs
open P202Specs.CupProduct
open P202Specs.GoodPairQuotient (emptyPair)
open P202Specs.AlexanderWhitney (Diagonal productSpace firstProjection secondProjection)
open Top03Specs.AbsoluteProductAlgebra
open Top03.Products.Expected (productSubspaces)

namespace Top03.Products

universe u v

theorem emptyCohomology_quotient_conditional : empty_quotient_type.{u,v} := by
  intro k _ X n
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem emptyCohomology_natural_conditional : empty_natural_type.{u,v} := by
  intro k _ X Y f n a
  let F := dualComplexFunctor k k (ComplexShape.down ℤ) ⋙ homologyFunctor _ _ (n : ℤ)
  have h := congrArg (fun m => F.map m.op)
    (projection_map (ordinaryFunctor k k) (emptyMap f))
  simp only [op_comp, Functor.map_comp] at h
  exact congrArg (fun m => ModuleCat.Hom.hom m a) h

set_option backward.isDefEq.respectTransparency false in
theorem absoluteCross_cup_conditional
    (absolute : Top03Specs.CohomologyCrossProduct.absolute_type.{u,v}) :
    cross_cup_type.{u,v} := by
  intro k _ X Y p q a b
  simp only [cross, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_coe]
  refine (absolute k (emptyPair X) (emptyPair Y) (empty_open X) (empty_open Y) p q
    ((emptyCohomology k X p).symm a) ((emptyCohomology k Y q).symm b)
    ((cupRing k).ring (productSpace X Y))).trans ?_
  have ha : forget k (emptyPair X) p ((emptyCohomology k X p).symm a) = a :=
    (emptyCohomology k X p).apply_symm_apply a
  have hb : forget k (emptyPair Y) q ((emptyCohomology k Y q).symm b) = b :=
    (emptyCohomology k Y q).apply_symm_apply b
  rw [ha, hb]
  rfl

variable (k : Type u) [CommRing k]

local instance ordinaryGradedRing (X : TopCat.{v}) : DirectSum.GRing (H k X) :=
  ((cupRing k).ring X).gradedRing

local instance ordinaryGradedAlgebra (X : TopCat.{v}) : DirectSum.GAlgebra k (H k X) :=
  ((cupRing k).ring X).algebra

private abbrev incl (X : TopCat.{v}) (p : ℕ) := DirectSum.lof k ℕ (H k X) p

private theorem incl_product (X : TopCat.{v}) (p q : ℕ) (a : H k X p) (b : H k X q) :
    incl k X (p+q) (((cupRing k).ring X).product p q a b) =
      incl k X p a * incl k X q b := by
  simp only [incl, DirectSum.lof_eq_of, DirectSum.of_mul_of, ((cupRing k).ring X).product_eq]

private theorem incl_pullback {X Y : TopCat.{v}} (f : X ⟶ Y) (p : ℕ) (a : H k Y p) :
    incl k X p (hPullback k f p a) = (cupRing k).pullback f (incl k Y p a) :=
  ((cupRing k).pullback_homogeneous f p a).symm

private theorem incl_commute (X : TopCat.{v}) (p q : ℕ) (a : H k X p) (b : H k X q) :
    incl k X p a * incl k X q b = (-1 : ℤ)^(p*q) • (incl k X q b * incl k X p a) := by
  rw [← incl_product, ← incl_product, ← map_zsmul]
  exact DirectSum.of_eq_of_gradedMonoid_eq (((cupRing k).ring X).graded_commutative p q a b)

private theorem incl_unit (X : TopCat.{v}) :
    incl k X 0 (cupUnit k X) = 1 := rfl

private theorem incl_cast (X : TopCat.{v}) {m n : ℕ} (h : m = n) (a : H k X m) :
    incl k X n (h ▸ a) = incl k X m a := by
  subst n
  rfl

private theorem incl_injective (X : TopCat.{v}) (n : ℕ) :
    Function.Injective (incl k X n) :=
  DirectSum.of_injective n

private theorem incl_cross (h : cross_cup_type.{u,v}) (X Y : TopCat.{v})
    (p q : ℕ) (a : H k X p) (b : H k Y q) :
    incl k (productSpace X Y) (p+q) (cross k X Y p q (a ⊗ₜ[k] b)) =
      (cupRing k).pullback (firstProjection X Y) (incl k X p a) *
      (cupRing k).pullback (secondProjection X Y) (incl k Y q b) := by
  rw [h, incl_product, incl_pullback, incl_pullback]

theorem absoluteCross_mul_conditional
    (absolute : Top03Specs.CohomologyCrossProduct.absolute_type.{u,v}) :
    homogeneous_mul_type.{u,v} := by
  intro k _ X Y p q p' q' a b a' b'
  have h := absoluteCross_cup_conditional absolute
  apply incl_injective k (productSpace X Y) ((p+p')+(q+q'))
  rw [incl_cast, incl_product, map_zsmul]
  simp only [incl_cross k h, incl_product, map_mul]
  let x := (cupRing k).pullback (firstProjection X Y) (incl k X p a)
  let y := (cupRing k).pullback (secondProjection X Y) (incl k Y q b)
  let x' := (cupRing k).pullback (firstProjection X Y) (incl k X p' a')
  let y' := (cupRing k).pullback (secondProjection X Y) (incl k Y q' b')
  change (x * y) * (x' * y') = (-1 : ℤ)^(q*p') • ((x*x') * (y*y'))
  have hs : y * x' = (-1 : ℤ)^(q*p') • (x' * y) := by
    dsimp only [y, x']
    rw [← incl_pullback, ← incl_pullback, incl_commute]
  calc
    (x * y) * (x' * y') = x * ((y * x') * y') := by simp only [mul_assoc]
    _ = (-1 : ℤ)^(q*p') • ((x*x') * (y*y')) := by
      rw [hs, smul_mul_assoc, mul_smul_comm]
      simp only [mul_assoc]

theorem absoluteCross_one_conditional
    (absolute : Top03Specs.CohomologyCrossProduct.absolute_type.{u,v}) :
    homogeneous_one_type.{u,v} := by
  intro k _ X Y
  apply incl_injective k (productSpace X Y) 0
  rw [incl_cross k (absoluteCross_cup_conditional absolute) X Y 0 0, incl_unit, incl_unit, incl_unit]
  simp


section TensorAlgebra

variable (X Y : TopCat.{v})

private def diagonalIndex : (Σ n : ℕ, Diagonal n) ≃ ℕ × ℕ where
  toFun i := i.2.val
  invFun i := ⟨i.1+i.2, ⟨i,rfl⟩⟩
  left_inv := by
    rintro ⟨_, ⟨i, rfl⟩⟩
    rfl
  right_inv _ := rfl

/-- Grouping the bidegrees of the exterior tensor product by their sum. -/
private def tensorTotalEquiv : Total k X Y ≃ₗ[k] (HStar k X ⊗[k] HStar k Y) :=
  (DirectSum.sigmaLcurryEquiv (δ := fun n (i : Diagonal n) => Bidegree k X Y i.val) k).symm ≪≫ₗ
    DirectSum.lequivCongrLeft k diagonalIndex ≪≫ₗ
      (TensorProduct.directSum k k (H k X) (H k Y)).symm

private theorem tensorTotalEquiv_pure (p q : ℕ) (a : H k X p) (b : H k Y q) :
    tensorTotalEquiv k X Y (pure k X Y p q a b) = incl k X p a ⊗ₜ[k] incl k Y q b := by
  let i : Diagonal (p+q) := ⟨(p,q), rfl⟩
  let z : Bidegree k X Y (p,q) := a ⊗ₜ[k] b
  have hc :
      (DirectSum.sigmaLcurryEquiv (δ := fun n (j : Diagonal n) => Bidegree k X Y j.val) k).symm
        (pure k X Y p q a b) =
        DirectSum.lof k _ (fun j : Σ n : ℕ, Diagonal n => Bidegree k X Y j.2.val) ⟨p+q,i⟩ z := by
    apply (LinearEquiv.symm_apply_eq _).mpr
    exact (DirectSum.sigmaCurry_of (δ := fun n (j : Diagonal n) => Bidegree k X Y j.val) ⟨p+q,i⟩ z).symm
  have hi :
      DirectSum.lequivCongrLeft k diagonalIndex
        (DirectSum.lof k _ (fun j : Σ n : ℕ, Diagonal n => Bidegree k X Y j.2.val) ⟨p+q,i⟩ z) =
        DirectSum.lof k _ (Bidegree k X Y) (p,q) z :=
    DirectSum.lequivCongrLeft_lof k (e := diagonalIndex) (k := (p,q))
      (M := fun j : Σ n : ℕ, Diagonal n => Bidegree k X Y j.2.val) rfl z z rfl
  change (TensorProduct.directSum k k (H k X) (H k Y)).symm
    (DirectSum.lequivCongrLeft k diagonalIndex
      ((DirectSum.sigmaLcurryEquiv (δ := fun n (j : Diagonal n) => Bidegree k X Y j.val) k).symm
        (pure k X Y p q a b))) = _
  rw [hc, hi]
  exact TensorProduct.directSum_symm_lof_tmul k k p a q b

/-- The transported Koszul multiplication is bilinear on the two direct sums. -/
private def totalMul : Total k X Y →ₗ[k] Total k X Y →ₗ[k] Total k X Y :=
  (((TensorProduct.gradedMul k (H k X) (H k Y)).compl₁₂ (tensorTotalEquiv k X Y).toLinearMap
    (tensorTotalEquiv k X Y).toLinearMap).compr₂ (tensorTotalEquiv k X Y).symm.toLinearMap)

private theorem totalMul_pure (p q p' q' : ℕ) (a : H k X p) (b : H k Y q)
    (a' : H k X p') (b' : H k Y q') :
    totalMul k X Y (pure k X Y p q a b) (pure k X Y p' q' a' b') =
      (-1 : ℤ)^(q*p') • pure k X Y (p+p') (q+q')
        (((cupRing k).ring X).product p p' a a') (((cupRing k).ring Y).product q q' b b') := by
  apply (tensorTotalEquiv k X Y).injective
  simp only [totalMul, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, map_zsmul, tensorTotalEquiv_pure]
  rw [TensorProduct.tmul_of_gradedMul_of_tmul, ← incl_product, ← incl_product]
  simp only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

private def unitGrade : Grade k X Y 0 :=
  DirectSum.lof k _ (fun i : Diagonal 0 => Bidegree k X Y i.val) ⟨(0,0), rfl⟩
    (cupUnit k X ⊗ₜ[k] cupUnit k Y)

private abbrev ofGrade (n : ℕ) := DirectSum.lof k ℕ (Grade k X Y) n

private def totalUnit : Total k X Y := ofGrade k X Y 0 (unitGrade k X Y)

private theorem totalMul_assoc (x y z : Total k X Y) :
    totalMul k X Y (totalMul k X Y x y) z = totalMul k X Y x (totalMul k X Y y z) := by
  apply (tensorTotalEquiv k X Y).injective
  simp only [totalMul, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact TensorProduct.gradedMul_assoc _ _ _ _ _

private theorem tensorTotalEquiv_unit : tensorTotalEquiv k X Y (totalUnit k X Y) = 1 := by
  change tensorTotalEquiv k X Y (pure k X Y 0 0 (cupUnit k X) (cupUnit k Y)) = 1
  rw [tensorTotalEquiv_pure, incl_unit, incl_unit]
  rfl

private theorem totalMul_unit_left (x : Total k X Y) :
    totalMul k X Y (totalUnit k X Y) x = x := by
  apply (tensorTotalEquiv k X Y).injective
  simp only [totalMul, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, tensorTotalEquiv_unit]
  exact TensorProduct.one_gradedMul _ _ _

private theorem totalMul_unit_right (x : Total k X Y) :
    totalMul k X Y x (totalUnit k X Y) = x := by
  apply (tensorTotalEquiv k X Y).injective
  simp only [totalMul, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, tensorTotalEquiv_unit]
  exact TensorProduct.gradedMul_one _ _ _


private theorem grade_ext {n : ℕ} {M : Type*} [AddCommMonoid M] [Module k M]
    {f g : Grade k X Y n →ₗ[k] M}
    (h : ∀ (i : Diagonal n) (a : H k X i.val.1) (b : H k Y i.val.2),
      f (DirectSum.lof k _ _ i (a ⊗ₜ[k] b)) = g (DirectSum.lof k _ _ i (a ⊗ₜ[k] b))) :
    f = g := by
  apply DirectSum.linearMap_ext
  intro i
  apply TensorProduct.ext'
  exact h i

private theorem total_ext {M : Type*} [AddCommMonoid M] [Module k M]
    {f g : Total k X Y →ₗ[k] M}
    (h : ∀ p q a b, f (pure k X Y p q a b) = g (pure k X Y p q a b)) :
    f = g := by
  apply DirectSum.linearMap_ext
  intro n
  apply grade_ext
  rintro ⟨⟨p,q⟩, rfl⟩
  exact h p q

private def gradeMul (i j : ℕ) : Grade k X Y i →ₗ[k] Grade k X Y j →ₗ[k] Grade k X Y (i+j) :=
  ((totalMul k X Y).compl₁₂ (ofGrade k X Y i) (ofGrade k X Y j)).compr₂
    (DirectSum.component k ℕ (Grade k X Y) (i+j))

private theorem ofGrade_mul (i j : ℕ) (a : Grade k X Y i) (b : Grade k X Y j) :
    ofGrade k X Y (i+j) (gradeMul k X Y i j a b) =
      totalMul k X Y (ofGrade k X Y i a) (ofGrade k X Y j b) := by
  let f := (gradeMul k X Y i j).compr₂ (ofGrade k X Y (i+j))
  let g := (totalMul k X Y).compl₁₂ (ofGrade k X Y i) (ofGrade k X Y j)
  suffices f = g from LinearMap.congr_fun (LinearMap.congr_fun this a) b
  apply grade_ext
  rintro ⟨⟨p,q⟩, rfl⟩ x y
  apply grade_ext
  rintro ⟨⟨p',q'⟩, rfl⟩ x' y'
  dsimp only [f, g, gradeMul, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  change ofGrade k X Y _ (DirectSum.component k ℕ (Grade k X Y) _
    (totalMul k X Y (pure k X Y p q x y) (pure k X Y p' q' x' y'))) =
      totalMul k X Y (pure k X Y p q x y) (pure k X Y p' q' x' y')
  rw [totalMul_pure]
  have hd : (p + p') + (q + q') = (p + q) + (p' + q') := by omega
  simp only [map_zsmul]
  have hp (n m : ℕ) (h : n = m) (z : Grade k X Y n) :
      ofGrade k X Y m (DirectSum.component k ℕ (Grade k X Y) m (ofGrade k X Y n z)) =
        ofGrade k X Y n z := by
    subst m
    rw [DirectSum.component.lof_self]
  exact congrArg ((-1 : ℤ)^(q*p') • ·) (hp _ _ hd _)

private theorem graded_eq {i j : ℕ} {a : Grade k X Y i} {b : Grade k X Y j}
    (h : i = j) (hab : ofGrade k X Y i a = ofGrade k X Y j b) :
    GradedMonoid.mk i a = GradedMonoid.mk j b := by
  subst j
  exact congrArg (GradedMonoid.mk i) (DirectSum.of_injective i hab)

private theorem grade_one_mul (i : ℕ) (a : Grade k X Y i) :
    GradedMonoid.mk (0+i) (gradeMul k X Y 0 i (unitGrade k X Y) a) =
      GradedMonoid.mk i a := by
  apply graded_eq k X Y (Nat.zero_add i)
  rw [ofGrade_mul]
  exact totalMul_unit_left k X Y _

private theorem grade_mul_one (i : ℕ) (a : Grade k X Y i) :
    GradedMonoid.mk (i+0) (gradeMul k X Y i 0 a (unitGrade k X Y)) =
      GradedMonoid.mk i a := by
  apply graded_eq k X Y (Nat.add_zero i)
  rw [ofGrade_mul]
  exact totalMul_unit_right k X Y _

private theorem grade_mul_assoc (i j l : ℕ) (a : Grade k X Y i)
    (b : Grade k X Y j) (c : Grade k X Y l) :
    GradedMonoid.mk ((i+j)+l) (gradeMul k X Y (i+j) l (gradeMul k X Y i j a b) c) =
      GradedMonoid.mk (i+(j+l)) (gradeMul k X Y i (j+l) a (gradeMul k X Y j l b c)) := by
  apply graded_eq k X Y (Nat.add_assoc i j l)
  simp only [ofGrade_mul, totalMul_assoc]

local instance tensorGradedRing : DirectSum.GRing (Grade k X Y) :=
  P202.CupProduct.gradedRingOfBilinear k _ (gradeMul k X Y) (unitGrade k X Y)
    (grade_one_mul k X Y) (grade_mul_one k X Y) (grade_mul_assoc k X Y)

local instance tensorGradedAlgebra : DirectSum.GAlgebra k (Grade k X Y) :=
  P202.CupProduct.gradedAlgebraOfBilinear k _ (gradeMul k X Y) (unitGrade k X Y)
    (grade_one_mul k X Y) (grade_mul_one k X Y) (grade_mul_assoc k X Y)

private theorem mul_eq_totalMul (a b : Total k X Y) : a * b = totalMul k X Y a b := by
  haveI : SMulCommClass k (Total k X Y) (Total k X Y) :=
    Algebra.to_smulCommClass (R := k) (A := ⨁ n, Grade k X Y n)
  haveI : IsScalarTower k (Total k X Y) (Total k X Y) :=
    IsScalarTower.right (R := k) (A := ⨁ n, Grade k X Y n)
  suffices (LinearMap.mul k (Total k X Y)) = totalMul k X Y from
    LinearMap.congr_fun (LinearMap.congr_fun this a) b
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  apply DirectSum.linearMap_ext
  intro j
  apply LinearMap.ext
  intro y
  change ofGrade k X Y i x * ofGrade k X Y j y = totalMul k X Y (ofGrade k X Y i x) (ofGrade k X Y j y)
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of]
  exact ofGrade_mul k X Y i j x y


private theorem crossTotal_pure (p q : ℕ) (a : H k X p) (b : H k Y q) :
    crossTotal k X Y (pure k X Y p q a b) =
      incl k (productSpace X Y) (p+q) (cross k X Y p q (a ⊗ₜ[k] b)) := by
  change DirectSum.lmap (crossGrade k X Y) (ofGrade k X Y (p+q)
    (DirectSum.lof k _ (fun i : Diagonal (p+q) => Bidegree k X Y i.val)
      ⟨(p,q), rfl⟩ (a ⊗ₜ[k] b))) = _
  rw [DirectSum.lmap_lof]
  unfold crossGrade
  rw [DirectSum.toModule_lof]
  rfl

private theorem crossTotal_mul (h : homogeneous_mul_type.{u,v}) (x y : Total k X Y) :
    crossTotal k X Y (totalMul k X Y x y) = crossTotal k X Y x * crossTotal k X Y y := by
  let f := (totalMul k X Y).compr₂ (crossTotal k X Y)
  let g := (LinearMap.mul k (HStar k (productSpace X Y))).compl₁₂
    (crossTotal k X Y) (crossTotal k X Y)
  suffices f = g from LinearMap.congr_fun (LinearMap.congr_fun this x) y
  apply total_ext
  intro p q a b
  apply total_ext
  intro p' q' a' b'
  dsimp only [f, g, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  rw [totalMul_pure, map_zsmul, crossTotal_pure, crossTotal_pure, crossTotal_pure, ← incl_product]
  have hm := congrArg (incl k (productSpace X Y) ((p+p')+(q+q'))) (h k X Y p q p' q' a b a' b')
  rw [incl_cast, map_zsmul] at hm
  exact hm.symm

end TensorAlgebra

theorem absoluteProductAlgebra_conditional
    (absolute : Top03Specs.CohomologyCrossProduct.absolute_type.{u,v}) :
    product_algebra_type.{u,v} := by
  intro k _ X Y
  refine ⟨{ gradedRing := tensorGradedRing k X Y
            algebra := tensorGradedAlgebra k X Y
            one_eq := rfl
            mul_pure := ?_
            cross_one := ?_
            cross_mul := ?_ }⟩
  · intro p q p' q' a b a' b'
    rw [mul_eq_totalMul, totalMul_pure]
  · change crossTotal k X Y (pure k X Y 0 0 (cupUnit k X) (cupUnit k Y)) = 1
    rw [crossTotal_pure k X Y 0 0, absoluteCross_one_conditional absolute, incl_unit]
  · intro x y
    rw [mul_eq_totalMul]
    exact crossTotal_mul k X Y (absoluteCross_mul_conditional absolute) x y

end Top03.Products

universe v8_closure_8f7e47c7e20aaa04_u0 v8_closure_8f7e47c7e20aaa04_u1
theorem _root_.«Top03».«Products».«absoluteCross_cup» : _root_.«Top03Specs».«AbsoluteProductAlgebra».«cross_cup_type».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1} :=
  @_root_.«Top03».«Products».«absoluteCross_cup_conditional».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1} (@_root_.«Top03».«Products».«cohomologyCrossProduct_absolute».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1})
theorem _root_.«Top03».«Products».«absoluteCross_mul» : _root_.«Top03Specs».«AbsoluteProductAlgebra».«homogeneous_mul_type».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1} :=
  @_root_.«Top03».«Products».«absoluteCross_mul_conditional».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1} (@_root_.«Top03».«Products».«cohomologyCrossProduct_absolute».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1})
theorem _root_.«Top03».«Products».«absoluteCross_one» : _root_.«Top03Specs».«AbsoluteProductAlgebra».«homogeneous_one_type».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1} :=
  @_root_.«Top03».«Products».«absoluteCross_one_conditional».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1} (@_root_.«Top03».«Products».«cohomologyCrossProduct_absolute».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1})
theorem _root_.«Top03».«Products».«absoluteProductAlgebra» : _root_.«Top03Specs».«AbsoluteProductAlgebra».«product_algebra_type».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1} :=
  @_root_.«Top03».«Products».«absoluteProductAlgebra_conditional».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1} (@_root_.«Top03».«Products».«cohomologyCrossProduct_absolute».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1})
theorem _root_.«Top03».«Products».«emptyCohomology_natural» : _root_.«Top03Specs».«AbsoluteProductAlgebra».«empty_natural_type».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1} :=
  @_root_.«Top03».«Products».«emptyCohomology_natural_conditional».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1}
theorem _root_.«Top03».«Products».«emptyCohomology_quotient» : _root_.«Top03Specs».«AbsoluteProductAlgebra».«empty_quotient_type».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1} :=
  @_root_.«Top03».«Products».«emptyCohomology_quotient_conditional».{v8_closure_8f7e47c7e20aaa04_u0, v8_closure_8f7e47c7e20aaa04_u1}
