import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RhMonodromy

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Localization.Module

noncomputable section
open CategoryTheory
namespace GeoVolumeTwo.RhOpen
open RH Rh AnalyticD
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator in
theorem flow_deriv {C : Conn} (P : Frame C) (w : ℂ) :
    HasDerivAt (flow P) (-P.A * flow P w) w := by
  unfold flow
  simpa only [flow, smul_neg, neg_smul] using hasDerivAt_exp_smul_const' (-P.A) w

theorem flow_zero {C : Conn} (P : Frame C) : flow P 0 = 1 := by
  simp [flow]

def turnIso {C : Conn} (P : Frame C) : Space P ≅ Space P := by
  let M := flow P (2 * Real.pi * Complex.I)
  have h : IsUnit M := Matrix.isUnit_exp _
  refine ⟨turn P, ModuleCat.ofHom (↑(h.unit⁻¹) : Matrix (Fin P.n) (Fin P.n) ℂ).mulVecLin, ?_, ?_⟩
  · apply ModuleCat.hom_ext
    change (↑(h.unit⁻¹) : Matrix (Fin P.n) (Fin P.n) ℂ).mulVecLin.comp
      (h.unit.val.mulVecLin) = LinearMap.id
    rw [← Matrix.mulVecLin_mul, Units.inv_mul, Matrix.mulVecLin_one]
  · apply ModuleCat.hom_ext
    change h.unit.val.mulVecLin.comp
      (↑(h.unit⁻¹) : Matrix (Fin P.n) (Fin P.n) ℂ).mulVecLin = LinearMap.id
    rw [← Matrix.mulVecLin_mul, Units.mul_inv, Matrix.mulVecLin_one]

structure Marking (V : Vec) (t : V ⟶ V) where
  L : LocalSystems
  T : Rh.fiber (ls L) ≅ Rh.fiber (ls L)
  pos : Positive (ls L) T
  e : Rh.fiber (ls L) ≅ V
  eqn : T.hom ≫ e.hom = e.hom ≫ t

theorem marking_exists {C : Conn} (P : Frame C) : Nonempty (Marking (Space P) (turn P)) := by
  obtain ⟨L,T,e,h,k⟩ := RhMonodromy.realizes (Space P) (turnIso P)
  exact ⟨⟨⟨L.val,L.property⟩,T,h,e,k⟩⟩

namespace Marking
variable {V W : Vec} {t : V ⟶ V} {s : W ⟶ W}
  (M : Marking V t) (N : Marking W s)

abbrev act {X Y : LocalSystems} (f : X ⟶ Y) := (stalk Rh.base).map f.hom

theorem ext_map {f g : M.L ⟶ N.L} (h : act f ≫ N.e.hom = act g ≫ N.e.hom) : f = g := by
  apply ObjectProperty.hom_ext
  exact RhMonodromy.LogCover.faithful (L := ls M.L) (M := ls N.L) _ _
    ((cancel_mono N.e.hom).mp h)

theorem lift (u : V ⟶ W) (h : t ≫ u = u ≫ s) :
    ∃ f : M.L ⟶ N.L, act f ≫ N.e.hom = M.e.hom ≫ u := by
  have k : M.T.hom ≫ (M.e.hom ≫ u ≫ N.e.inv) =
      (M.e.hom ≫ u ≫ N.e.inv) ≫ N.T.hom := by
    apply (cancel_mono N.e.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, N.eqn,
      Iso.inv_hom_id_assoc]
    rw [← Category.assoc, M.eqn, Category.assoc, h]
  obtain ⟨f,hf,_⟩ := RhMonodromy.fullyFaithful (ls M.L) (ls N.L) _ _ M.pos N.pos _ k
  refine ⟨ObjectProperty.homMk f, ?_⟩
  change Rh.action (L := ls M.L) (M := ls N.L) f ≫ N.e.hom = _
  rw [hf]
  simp

theorem act_id (X : LocalSystems) : act (𝟙 X) = 𝟙 _ :=
  (stalk Rh.base).map_id X.obj

theorem act_comp {X Y Z : LocalSystems} (f : X ⟶ Y) (g : Y ⟶ Z) :
    act (f ≫ g) = act f ≫ act g := (stalk Rh.base).map_comp f.hom g.hom

theorem iso (u : V ≅ W) (h : t ≫ u.hom = u.hom ≫ s) : Nonempty (M.L ≅ N.L) := by
  obtain ⟨f,hf⟩ := M.lift N u.hom h
  obtain ⟨g,hg⟩ := N.lift M u.inv (by
    apply (cancel_epi u.hom).mp
    rw [← Category.assoc, ← h]
    simp)
  refine ⟨⟨f,g,M.ext_map M ?_,N.ext_map N ?_⟩⟩
  · rw [act_comp, act_id, Category.assoc, hg, ← Category.assoc, hf]
    simp
  · rw [act_comp, act_id, Category.assoc, hf, ← Category.assoc, hg]
    simp

theorem intertwine (f : M.L ⟶ N.L) :
    t ≫ (M.e.inv ≫ act f ≫ N.e.hom) = (M.e.inv ≫ act f ≫ N.e.hom) ≫ s := by
  have h : M.T.hom ≫ act f = act f ≫ N.T.hom :=
    RhMonodromy.intertwines (ls M.L) (ls N.L) _ _ M.pos N.pos f.hom
  apply (cancel_epi M.e.hom).mp
  rw [← Category.assoc, ← M.eqn]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, h, Category.assoc, N.eqn]

end Marking

/-- Algebraic comparison in a family of constant frames. -/
structure Comparison (P : ∀ C, Frame C) : Prop where
  identity : ∀ C, atOne (P C) (P C) (𝟙 C) = 𝟙 _
  comp : ∀ {C D E} (f : C ⟶ D) (g : D ⟶ E),
    atOne (P C) (P E) (f ≫ g) = atOne (P C) (P D) f ≫ atOne (P D) (P E) g
  comm : ∀ {C D} (f : C ⟶ D),
    turn (P C) ≫ atOne (P C) (P D) f = atOne (P C) (P D) f ≫ turn (P D)
  bij : ∀ C D (u : Space (P C) ⟶ Space (P D)), turn (P C) ≫ u = u ≫ turn (P D) →
    ∃! f : C ⟶ D, atOne (P C) (P D) f = u
  surj : ∀ (V : Vec) [FiniteDimensional ℂ V] (T : V ≅ V),
    ∃ (C : Conn) (e : Space (P C) ≅ V), turn (P C) ≫ e.hom = e.hom ≫ T.hom

open Marking
namespace Comparison
variable {P : ∀ C, Frame C} (a : Comparison P)
  (M : ∀ C, Marking (Space (P C)) (turn (P C)))

def induced (a : Comparison P) {C D : Conn} (f : C ⟶ D) : (M C).L ⟶ (M D).L :=
  ((M C).lift (M D) _ (a.comm f)).choose

theorem induced_spec {C D : Conn} (f : C ⟶ D) :
    act (a.induced M f) ≫ (M D).e.hom = (M C).e.hom ≫ atOne (P C) (P D) f :=
  ((M C).lift (M D) _ (a.comm f)).choose_spec

def functor (a : Comparison P) : Conn ⥤ LocalSystems where
  obj C := (M C).L
  map f := a.induced M f
  map_id C := by
    apply (M C).ext_map (M C)
    rw [a.induced_spec, a.identity, act_id, Category.id_comp, Category.comp_id]
  map_comp {C D E} f g := by
    apply (M C).ext_map (M E)
    rw [a.induced_spec, a.comp, act_comp, Category.assoc, a.induced_spec,
      ← Category.assoc (act _), a.induced_spec, Category.assoc]

def horizontal : Horizontal (a.functor M) where
  frame := P
  value C := (M C).e
  initial _ := flow_zero _
  ode _ := flow_deriv _
  transport C := ⟨(M C).T,(M C).pos,(M C).eqn⟩
  natural f := a.induced_spec M f

theorem isEquivalence : (a.functor M).IsEquivalence := by
  constructor
  · constructor
    intro C D f g h
    change a.induced M f = a.induced M g at h
    have v := a.induced_spec M f
    rw [h, a.induced_spec] at v
    exact ((a.bij C D _ (a.comm f)).unique rfl ((cancel_epi (M C).e.hom).mp v))
  · constructor
    intro C D g
    change (M C).L ⟶ (M D).L at g
    obtain ⟨f,hf,_⟩ := a.bij C D _ ((M C).intertwine (M D) g)
    refine ⟨f,(M C).ext_map (M D) ?_⟩
    change act (a.induced M f) ≫ _ = _
    rw [a.induced_spec, hf, Iso.hom_inv_id_assoc]
  · constructor
    intro L
    obtain ⟨fin, ⟨T,hT,_⟩⟩ := RhMonodromy.existsPositive (ls L)
    let N : Marking (Rh.fiber (ls L)) T.hom := ⟨L,T,hT,Iso.refl _,by simp⟩
    obtain ⟨C,e,h⟩ := a.surj _ T
    exact ⟨C,(M C).iso N e h⟩

include a in
theorem conclude : Specs.GeoVolumeTwo.RhOpen.equivalence := by
  let m := fun C => (marking_exists (P C)).some
  exact ⟨a.functor m, ⟨a.horizontal m⟩, a.isEquivalence m⟩

include a in
theorem realize : Specs.GeoVolumeTwo.RhOpen.realization := by
  intro V _ T
  obtain ⟨C,e,h⟩ := a.surj V T
  exact ⟨C,P C,e,h⟩

end Comparison

open RatFunc
abbrev R := Algebra.adjoin ℂ ({Z,Z⁻¹} : Set K)

theorem regular_eval {x : K} (hx : x ∈ R) :
    x.denom.eval₂ (RingHom.id ℂ) 1 ≠ 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · simp [Z]
    · have e : x = Z⁻¹ := hx
      rw [e]
      intro h
      have h' := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _
        (denom_inv_dvd (show Z ≠ 0 from RatFunc.X_ne_zero)) h
      simp [Z] at h'
  | algebraMap a => simp
  | add x y _ _ i j =>
    intro h
    have k := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (denom_add_dvd x y) h
    exact mul_ne_zero i j (by rwa [Polynomial.eval₂_mul] at k)
  | mul x y _ _ i j =>
    intro h
    have k := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (denom_mul_dvd x y) h
    exact mul_ne_zero i j (by rwa [Polynomial.eval₂_mul] at k)

def ev : R →+* ℂ where
  toFun x := RatFunc.eval (RingHom.id ℂ) 1 x.val
  map_one' := eval_one _ _
  map_zero' := eval_zero _ _
  map_add' x y := eval_add _ _ (regular_eval x.property) (regular_eval y.property)
  map_mul' x y := eval_mul _ _ (regular_eval x.property) (regular_eval y.property)

variable {C D B : Conn}

theorem Frame.mem (P : Frame C) (j : Fin P.n) : P.b j ∈ C.sections := by
  rw [P.lattice]
  intro i
  rw [Module.Basis.repr_self,Finsupp.single_apply]
  split
  · exact R.one_mem
  · exact R.zero_mem

def coefficients (P : Frame C) (Q : Frame D) (f : C ⟶ D) : Matrix (Fin Q.n) (Fin P.n) R :=
  Matrix.of fun i j => ⟨Q.b.repr ((Arrow.lin f) (P.b j)) i,
    (Q.lattice _).mp ((Arrow.integral f) _ (P.mem j)) i⟩

theorem coefficients_map (P : Frame C) (Q : Frame D) (f : C ⟶ D) :
    (coefficients P Q f).map R.val = LinearMap.toMatrix P.b Q.b (Arrow.lin f) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  rfl

theorem coefficients_id (P : Frame C) : coefficients P P (𝟙 C) = 1 := by
  apply Matrix.map_injective (show Function.Injective R.val from Subtype.val_injective)
  dsimp only
  rw [coefficients_map]
  change LinearMap.toMatrix P.b P.b LinearMap.id = _
  simp

theorem coefficients_comp (P : Frame C) (Q : Frame D) (S : Frame B)
    (f : C ⟶ D) (g : D ⟶ B) :
    coefficients P S (f ≫ g) = coefficients Q S g * coefficients P Q f := by
  apply Matrix.map_injective (show Function.Injective R.val from Subtype.val_injective)
  dsimp only
  rw [coefficients_map, Matrix.map_mul, coefficients_map, coefficients_map]
  exact LinearMap.toMatrix_comp P.b Q.b S.b (Arrow.lin g) (Arrow.lin f)

theorem atOne_id (P : Frame C) : atOne P P (𝟙 C) = 𝟙 _ := by
  apply ModuleCat.hom_ext
  change ((coefficients P P (𝟙 C)).map ev).mulVecLin = LinearMap.id
  simp [coefficients_id]

theorem atOne_comp (P : Frame C) (Q : Frame D) (S : Frame B)
    (f : C ⟶ D) (g : D ⟶ B) :
    atOne P S (f ≫ g) = atOne P Q f ≫ atOne Q S g := by
  apply ModuleCat.hom_ext
  change ((coefficients P S (f ≫ g)).map ev).mulVecLin =
    ((coefficients Q S g).map ev).mulVecLin.comp ((coefficients P Q f).map ev).mulVecLin
  rw [coefficients_comp P Q S, Matrix.map_mul, Matrix.mulVecLin_mul]

def defect (f : C.V →ₗ[K] D.V) : C.V →+ D.V :=
  (f.toAddMonoidHom.comp C.nabla) - (D.nabla.comp f.toAddMonoidHom)

theorem defect_Z (f : C.V →ₗ[K] D.V) (v : C.V) :
    defect f (Z • v) = Z • defect f v := by
  change f (C.nabla (Z • v)) - D.nabla (f (Z • v)) =
    Z • (f (C.nabla v) - D.nabla (f v))
  rw [C.coordinate, map_smul, D.coordinate, map_add, map_smul, add_sub_add_left_eq_sub, smul_sub]

theorem defect_poly (f : C.V →ₗ[K] D.V) (v : C.V) (p : Polynomial ℂ) :
    defect f (algebraMap (Polynomial ℂ) K p • v) =
      algebraMap (Polynomial ℂ) K p • defect f v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_smul, map_add, hp, hq, add_smul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, mul_smul, mul_smul]
    have ha (w : C.V) : defect f (RatFunc.C a • w) = RatFunc.C a • defect f w := by
      change f (C.nabla (algebraMap ℂ K a • w)) - D.nabla (f (algebraMap ℂ K a • w)) =
        algebraMap ℂ K a • (f (C.nabla w) - D.nabla (f w))
      rw [C.constant, map_smul, map_smul, D.constant, smul_sub]
    rw [ha]
    congr 1
    change defect f (Z ^ n • v) = Z ^ n • defect f v
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_smul,mul_smul,defect_Z,ih]

def defectLinear (f : C.V →ₗ[K] D.V) : C.V →ₗ[K] D.V where
  __ := defect f
  map_smul' x v := by
    change defect f (x • v) = x • defect f v
    have h := RatFunc.denom_ne_zero x
    have k := (IsFractionRing.injective (Polynomial ℂ) K).ne h
    rw [map_zero] at k
    have hx := (eq_div_iff k).mp (RatFunc.num_div_denom x).symm
    rw [mul_comm] at hx
    apply smul_right_injective D.V k
    dsimp only
    rw [← defect_poly, ← mul_smul, ← mul_smul, hx, defect_poly]

theorem horizontal_of_basis (P : Frame C) (f : C.V →ₗ[K] D.V)
    (h : ∀ j, f (Z • C.nabla (P.b j)) = Z • D.nabla (f (P.b j))) :
    ∀ v, f (C.nabla v) = D.nabla (f v) := by
  have eq : defectLinear f = 0 := by
    apply P.b.ext
    intro j
    change f (C.nabla (P.b j)) - D.nabla (f (P.b j)) = 0
    apply sub_eq_zero.mpr
    apply smul_right_injective D.V (show Z ≠ 0 from RatFunc.X_ne_zero)
    dsimp only
    rw [← map_smul,h]
  intro v
  exact sub_eq_zero.mp (DFunLike.congr_fun eq v)

theorem integral_of_basis (P : Frame C) (Q : Frame D) (f : C.V →ₗ[K] D.V)
    (h : ∀ j, f (P.b j) ∈ D.sections) :
    ∀ v ∈ C.sections, f v ∈ D.sections := by
  intro v hv
  rw [Q.lattice]
  intro i
  rw [← P.b.sum_repr v]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact R.sum_mem fun j _ => R.mul_mem ((P.lattice v).mp hv j) ((Q.lattice _).mp (h j) i)

variable (P : Frame C) (Q : Frame D) (U : Matrix (Fin Q.n) (Fin P.n) ℂ)

def constantMap : C.V →ₗ[K] D.V := Matrix.toLin P.b Q.b (U.map (algebraMap ℂ K))

theorem constantMap_apply (j : Fin P.n) :
    constantMap P Q U (P.b j) = ∑ i, algebraMap ℂ K (U i j) • Q.b i := by
  simp [constantMap,Matrix.toLin_self]

theorem constantMap_integral (j : Fin P.n) :
    constantMap P Q U (P.b j) ∈ D.sections := by
  rw [Q.lattice]
  intro i
  rw [← LinearMap.toMatrix_apply]
  simp only [constantMap,LinearMap.toMatrix_toLin,Matrix.map_apply]
  exact R.algebraMap_mem _

theorem constantMap_horizontal (h : U * P.A = Q.A * U) :
    ∀ v, constantMap P Q U (C.nabla v) = D.nabla (constantMap P Q U v) := by
  apply horizontal_of_basis P
  intro j
  have e := congrArg (fun M : Matrix (Fin Q.n) (Fin P.n) ℂ =>
    ∑ i, algebraMap ℂ K (M i j) • Q.b i) h
  simp only [Matrix.mul_apply,map_sum,Finset.sum_smul,map_mul,mul_smul] at e
  rw [P.residue, map_sum, constantMap_apply, map_sum, Finset.smul_sum]
  simp only [map_smul,constantMap_apply,D.constant]
  conv_lhs =>
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    enter [2,i,2,k]
    rw [smul_comm]
  conv_rhs =>
    enter [2,i]
    rw [smul_comm, Q.residue, Finset.smul_sum]
    enter [2,k]
    rw [smul_comm]
  rw [e, Finset.sum_comm]

def constantArrow (h : U * P.A = Q.A * U) : C ⟶ D :=
  (⟨constantMap P Q U, integral_of_basis P Q _ (constantMap_integral P Q U),
    constantMap_horizontal P Q U h⟩ : Arrow C D)

theorem constantArrow_atOne (h : U * P.A = Q.A * U) :
    atOne P Q (constantArrow P Q U h) = ModuleCat.ofHom U.mulVecLin := by
  apply ModuleCat.hom_ext
  change (Matrix.of fun i j =>
    RatFunc.eval (RingHom.id ℂ) 1 (Q.b.repr (constantMap P Q U (P.b j)) i)).mulVecLin = _
  apply congrArg Matrix.mulVecLin
  ext i j
  rw [Matrix.of_apply, ← LinearMap.toMatrix_apply]
  simp [constantMap]

open scoped Matrix.Norms.Operator in
theorem flow_intertwine (h : U * P.A = Q.A * U) (w : ℂ) :
    U * flow P w = flow Q w * U := by
  let l : Matrix (Fin P.n) (Fin P.n) ℂ →+ Matrix (Fin Q.n) (Fin P.n) ℂ :=
    ⟨⟨fun X => U * X, Matrix.mul_zero _⟩, Matrix.mul_add U⟩
  let r : Matrix (Fin Q.n) (Fin Q.n) ℂ →+ Matrix (Fin Q.n) (Fin P.n) ℂ :=
    ⟨⟨fun X => X * U, Matrix.zero_mul _⟩, fun X Y => Matrix.add_mul X Y U⟩
  have hl : Continuous l := continuous_const.matrix_mul continuous_id
  have hr : Continuous r := continuous_id.matrix_mul continuous_const
  have hp (n : ℕ) : U * ((-w) • P.A) ^ n = ((-w) • Q.A) ^ n * U := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,Matrix.mul_smul,h,
        Matrix.mul_assoc,Matrix.smul_mul]
  have a := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-w) • P.A)).map l hl
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-w) • Q.A)).map r hr
  apply a.unique
  convert b using 1
  · simp only [neg_smul] at hp
    exact funext fun n => by simp [l,r,Matrix.mul_smul,Matrix.smul_mul,hp]
  · rfl

theorem turn_intertwine (h : U * P.A = Q.A * U) :
    turn P ≫ ModuleCat.ofHom U.mulVecLin = ModuleCat.ofHom U.mulVecLin ≫ turn Q := by
  apply ModuleCat.hom_ext
  exact (Matrix.mulVecLin_mul U _).symm.trans
    ((congrArg Matrix.mulVecLin (flow_intertwine P Q U h _)).trans (Matrix.mulVecLin_mul _ _))

/-- What remains to check in normalized frames: every horizontal arrow has
constant coefficients commuting with the residues, and intertwiners for
the residues and exponentials coincide. -/
structure NormalForms (p : ∀ X, Frame X) : Prop where
  constant : ∀ {X Y : Conn} (f : X ⟶ Y),
    ∃ (u : Matrix (Fin (p Y).n) (Fin (p X).n) ℂ)
      (h : u * (p X).A = (p Y).A * u), f = constantArrow (p X) (p Y) u h
  logs : ∀ X Y (u : Matrix (Fin (p Y).n) (Fin (p X).n) ℂ),
    turn (p X) ≫ ModuleCat.ofHom u.mulVecLin =
      ModuleCat.ofHom u.mulVecLin ≫ turn (p Y) → u * (p X).A = (p Y).A * u
  models : ∀ (V : Vec) [FiniteDimensional ℂ V] (T : V ≅ V),
    ∃ (X : Conn) (e : Space (p X) ≅ V), turn (p X) ≫ e.hom = e.hom ≫ T.hom

theorem NormalForms.comparison {p : ∀ X, Frame X} (a : NormalForms p) :
    Comparison p where
  identity X := atOne_id _
  comp {X Y Z} f g := atOne_comp _ _ _ f g
  comm {X Y} f := by
    obtain ⟨u,h,rfl⟩ := a.constant f
    rw [constantArrow_atOne]
    exact turn_intertwine _ _ _ h
  bij X Y v hv := by
    obtain ⟨u,hu⟩ := Matrix.toLin'.surjective
      (show (Fin (p X).n → ℂ) →ₗ[ℂ] (Fin (p Y).n → ℂ) from v.hom)
    have e : ModuleCat.ofHom u.mulVecLin = v := ModuleCat.hom_ext hu
    rw [← e] at hv
    have h := a.logs X Y u hv
    refine ⟨constantArrow _ _ u h, (constantArrow_atOne _ _ _ h).trans e, ?_⟩
    intro f hf
    obtain ⟨w,k,rfl⟩ := a.constant f
    rw [constantArrow_atOne, ← e] at hf
    have eq : w = u := Matrix.toLin'.injective (congrArg ModuleCat.Hom.hom hf)
    subst w
    rfl
  surj := a.models

end GeoVolumeTwo.RhOpen

namespace GeoVolumeTwo.RhOpen
open RH Rh AnalyticD
set_option backward.isDefEq.respectTransparency false

namespace Model
open Polynomial TrivSqZeroExt
open scoped nonZeroDivisors

def jetPoly : ℂ[X] →ₐ[ℂ] TrivSqZeroExt K K :=
  aeval (⟨Z,Z⟩ : TrivSqZeroExt K K)

theorem firstPoly : (fstHom ℂ K K).comp jetPoly = Algebra.algHom ℂ ℂ[X] K := by
  apply Polynomial.algHom_ext
  simp [jetPoly,Z]
  exact RatFunc.algebraMap_X.symm

theorem jetUnit (p : ℂ[X]⁰) : IsUnit (jetPoly p.val) := by
  rw [isUnit_iff_isUnit_fst]
  change IsUnit (((fstHom ℂ K K).comp jetPoly) p.val)
  rw [firstPoly]
  exact IsLocalization.map_units K p

def jet : K →ₐ[ℂ] TrivSqZeroExt K K := IsLocalization.liftAlgHom jetUnit

theorem jet_eq (p : ℂ[X]) : jet (algebraMap ℂ[X] K p) = jetPoly p := by
  simp [jet]

theorem jet_fst (x : K) : (jet x).fst = x := by
  have h : (fstHom ℂ K K).comp jet = AlgHom.id ℂ K := by
    apply IsLocalization.algHom_ext ℂ[X]⁰
    ext
    change (jet (algebraMap ℂ[X] K X)).fst = algebraMap ℂ[X] K X
    rw [jet_eq, jetPoly, aeval_X, RatFunc.algebraMap_X]
    rfl
  exact DFunLike.congr_fun h x

def δ : Derivation ℂ K K where
  toFun x := (jet x).snd
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change (jet (x*y)).snd = x * (jet y).snd + y * (jet x).snd
    rw [map_mul,snd_mul,jet_fst,jet_fst]
    simp [mul_comm]

theorem δ_Z : δ Z = Z := by
  change (jet RatFunc.X).snd = _
  rw [← RatFunc.algebraMap_X,jet_eq,jetPoly,aeval_X]
  rfl

def dvr (e : EndPoint) : Subalgebra ℂ K where
  carrier := localDVR e
  zero_mem' := ⟨0,1,by simp, by simp⟩
  one_mem' := ⟨1,1,by simp, by simp⟩
  algebraMap_mem' c := ⟨Polynomial.C c,1,by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p,q,hq,rfl⟩ ⟨r,s,hs,rfl⟩
    by_cases a : aeval (parameter e) q = 0
    · exact ⟨r,s,hs,by simp [a]⟩
    by_cases b : aeval (parameter e) s = 0
    · exact ⟨p,q,hq,by simp [b]⟩
    exact ⟨p*s+q*r,q*s,by simpa using mul_ne_zero hq hs, by
      simp only [map_mul,map_add]
      rw [div_add_div _ _ a b]⟩
  mul_mem' := by
    rintro _ _ ⟨p,q,hq,rfl⟩ ⟨r,s,hs,rfl⟩
    exact ⟨p*r,q*s,by simpa using mul_ne_zero hq hs, by simp [div_mul_div_comm]⟩

theorem δ_param (e : EndPoint) : δ (parameter e) ∈ dvr e := by
  have h : parameter e ∈ dvr e := ⟨X,1,by simp, by simp⟩
  cases e with
  | zero => exact δ_Z.symm ▸ h
  | infinity =>
    change δ Z⁻¹ ∈ _
    rw [Derivation.leibniz_inv,δ_Z,smul_eq_mul,neg_mul,pow_two,mul_assoc,
      inv_mul_cancel₀ (show Z ≠ 0 from RatFunc.X_ne_zero),mul_one]
    exact (dvr _).neg_mem h

theorem δ_dvr (e : EndPoint) (x : K) (hx : x ∈ dvr e) : δ x ∈ dvr e := by
  have hp (p : ℂ[X]) : aeval (parameter e) p ∈ dvr e := ⟨p,1,by simp,by simp⟩
  have hd (p : ℂ[X]) : δ (aeval (parameter e) p) ∈ dvr e := by
    rw [Derivation.comp_aeval_eq,smul_eq_mul]
    exact (dvr e).mul_mem (hp _) (δ_param _)
  obtain ⟨p,q,hq,rfl⟩ := hx
  rw [Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  exact (dvr e).mul_mem ((dvr e).pow_mem (show (aeval (parameter e) q)⁻¹ ∈ dvr e from
    ⟨1,q,hq,by simp⟩) _) ((dvr e).sub_mem ((dvr e).mul_mem (hp _) (hd _))
      ((dvr e).mul_mem (hp _) (hd _)))

abbrev laur := Algebra.adjoin ℂ ({Z,Z⁻¹} : Set K)

theorem δ_laur (x : K) (hx : x ∈ laur) : δ x ∈ laur := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    have h := Algebra.subset_adjoin (R := ℂ) hy
    rcases hy with rfl | hy
    · rwa [δ_Z]
    · have e : y = Z⁻¹ := hy
      rw [e,Derivation.leibniz_inv,δ_Z,smul_eq_mul]
      exact laur.mul_mem (laur.neg_mem (laur.pow_mem (e ▸ h) _))
        (Algebra.subset_adjoin (by simp))
  | algebraMap a => rw [Derivation.map_algebraMap]; exact laur.zero_mem
  | add x y _ _ i j => rw [map_add]; exact laur.add_mem i j
  | mul x y hx hy i j =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact laur.add_mem (laur.mul_mem hx j) (laur.mul_mem hy i)

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)

def op (v : Fin n → K) (i : Fin n) : K :=
  δ (v i) + ∑ j, algebraMap ℂ K (A i j) * v j

theorem op_mul (a : K) (v : Fin n → K) (i : Fin n) :
    op A (a • v) i = a * op A v i + δ a * v i := by
  simp only [op,Pi.smul_apply,smul_eq_mul,Derivation.leibniz,mul_add,Finset.mul_sum]
  simp_rw [mul_left_comm (algebraMap ℂ K _) a]
  ring

theorem nz : Z ≠ 0 := RatFunc.X_ne_zero

def generic : GenericConnection where
  V := ModuleCat.of K (Fin n → K)
  finite := by change FiniteDimensional K (Fin n → K); infer_instance
  nabla := {
    toFun := fun v i => Z⁻¹ * op A v i
    map_zero' := by change (fun i => Z⁻¹ * op A (0 : Fin n → K) i) = (0 : Fin n → K); ext; simp [op]
    map_add' := by
      intro v w
      ext i
      simp only [op,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
      ring }
  constant := by
    intro a v
    change (fun i => Z⁻¹ * op A (algebraMap ℂ K a • v) i) =
      algebraMap ℂ K a • (fun i => Z⁻¹ * op A v i)
    funext i
    rw [op_mul,Derivation.map_algebraMap,Pi.smul_apply,smul_eq_mul]
    ring
  coordinate := by
    intro v
    change (fun i => Z⁻¹ * op A (Z • v) i) = v + Z • (fun i => Z⁻¹ * op A v i)
    funext i
    rw [op_mul,δ_Z,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [nz]
    ring

def grid (S : Subalgebra ℂ K) : Set (Fin n → K) := {v | ∀ i, v i ∈ S}

theorem grid_lattice (S : Subalgebra ℂ K) :
    Lattice (generic A) S (grid S) := by
  let b := Pi.basisFun K (Fin n)
  refine ⟨n,b,b.span_eq,?_⟩
  change ∀ v : Fin n → K, (∀ i, v i ∈ S) ↔
    ∃ a : Fin n → K, (∀ i, a i ∈ S) ∧ v = ∑ i, a i • b i
  intro v
  constructor
  · intro hv
    exact ⟨v,hv,by simpa [b] using (b.sum_repr v).symm⟩
  · rintro ⟨a,ha,rfl⟩ i
    simpa [b,Pi.basisFun_apply,Pi.single_apply,eq_comm] using ha i

theorem op_mem (S : Subalgebra ℂ K) (hd : ∀ x ∈ S, δ x ∈ S)
    (v : Fin n → K) (hv : v ∈ grid S) (i : Fin n) : op A v i ∈ S :=
  S.add_mem (hd _ (hv i)) (S.sum_mem fun j _ => S.mul_mem (S.algebraMap_mem _) (hv j))

def conn : Conn where
  toGenericConnection := generic A
  sections := grid laur
  bundle := grid_lattice A laur
  stable := by
    intro v hv i
    exact laur.mul_mem (show Z⁻¹ ∈ laur from Algebra.subset_adjoin (by simp))
      (op_mem A laur δ_laur v hv i)
  regular := by
    intro e
    refine ⟨grid (dvr e),grid_lattice A (dvr e),?_⟩
    intro v hv
    have eq : Z • (generic A).nabla v = op A v := by
      funext i
      exact mul_inv_cancel_left₀ nz _
    have h := op_mem A (dvr e) (δ_dvr e) v hv
    cases e with
    | zero => rw [localEuler,eq]; exact h
    | infinity => rw [localEuler,eq]; exact fun i => (dvr _).neg_mem (h i)

def frame : Frame (conn A) where
  n := n
  b := Pi.basisFun K (Fin n)
  lattice := by
    intro v
    change (∀ i, v i ∈ laur) ↔ ∀ i, (Pi.basisFun K (Fin n)).repr v i ∈ LaurentRing
    simp only [Pi.basisFun_repr]
    rfl
  A := A
  residue := by
    intro j
    change Z • (fun i => Z⁻¹ * op A (Pi.basisFun K (Fin n) j) i) =
      ∑ i, algebraMap ℂ K (A i j) • Pi.basisFun K (Fin n) i
    funext k
    rw [Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ nz]
    simp [op,Pi.basisFun_apply,Pi.single_apply,eq_comm,apply_ite δ]

end Model
open NormedSpace Filter Topology
namespace Logarithm
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

theorem exp_nhds : Set.range (exp : B → B) ∈ 𝓝 (1 : B) := by
  have h := (hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := B)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (fun x => ⟨x,rfl⟩))
  rw [exp_zero] at h
  rw [← h]
  exact Filter.mem_map.mpr (Filter.Eventually.of_forall fun x => ⟨x,rfl⟩)

theorem locally (hc : ∀ x y : B, Commute x y) (x : B) (hu : IsUnit x) :
    ∀ᶠ y in 𝓝 x, y ∈ Set.range exp ↔ x ∈ Set.range exp := by
  let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  obtain ⟨u,rfl⟩ := hu
  have t : Tendsto (fun y : B => ↑(u⁻¹) * y) (𝓝 u.val) (𝓝 1) := by
    have a : Continuous (fun y : B => ↑(u⁻¹) * y) := by fun_prop
    have b := a.tendsto u.val
    rw [Units.inv_mul] at b
    exact b
  filter_upwards [t exp_nhds] with y hy
  obtain ⟨v,hv⟩ := hy
  change exp v = ↑(u⁻¹) * y at hv
  have e : y = u.val * exp v := by rw [hv,← mul_assoc,Units.mul_inv,one_mul]
  rw [e]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a + -v, ?_⟩
    rw [exp_add_of_commute (hc _ _),ha,mul_assoc,← exp_add_of_commute (hc _ _),
      add_neg_cancel,exp_zero,mul_one]
  · rintro ⟨a,ha⟩
    exact ⟨a+v,by rw [exp_add_of_commute (hc _ _), ha]⟩

theorem exists_of_connected (hc : ∀ x y : B, Commute x y) {s : Set B}
    (hs : IsPreconnected s) (hu : ∀ x ∈ s, IsUnit x) (h1 : 1 ∈ s) :
    s ⊆ Set.range exp := by
  let r := Set.range (exp : B → B)
  have h : s ⊆ interior r ∪ interior rᶜ := by
    intro x hx
    have l := locally hc x (hu x hx)
    by_cases e : x ∈ r
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (l.mono fun y hy => hy.mpr e))
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr (l.mono fun y hy => mt hy.mp e))
  rcases hs.subset_or_subset isOpen_interior isOpen_interior
      (disjoint_compl_right.mono interior_subset interior_subset) h with h|h
  · exact h.trans interior_subset
  · exact False.elim ((interior_subset (h h1)) ⟨0,exp_zero⟩)

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def line (T : Mat n) (z : ℂ) : Mat n := 1 - z • (1 - T)

theorem connected (T : Mat n) :
    IsPreconnected {z : ℂ | IsUnit (line T z)} := by
  let s := {z : ℂ | IsUnit (line T z)}
  have fin : sᶜ.Finite := by
    apply ((Matrix.finite_spectrum (1 - T)).preimage
      (inv_injective.injOn : Set.InjOn (fun z : ℂ => z⁻¹) _)).subset
    intro z hz
    change ¬ IsUnit (line T z) at hz
    have hn : z ≠ 0 := by rintro rfl; simp [line] at hz
    apply spectrum.mem_iff.mpr
    intro h
    apply hz
    have hu := (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ (Mat n))
    convert hu.mul h using 1
    rw [mul_sub, ← map_mul, mul_inv_cancel₀ hn,map_one,← Algebra.smul_def]
    rfl
  have h := fin.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  rw [compl_compl] at h
  exact h.isConnected.isPreconnected


open scoped Matrix.Norms.Operator in
theorem matrix_log (T : Mat n) (hT : IsUnit T) : ∃ X : Mat n, exp X = T := by
  let S := Algebra.adjoin ℂ ({T} : Set (Mat n))
  let t : S := ⟨T,Algebra.subset_adjoin (by simp)⟩
  let f : ℂ → S := fun z => 1 - z • (1 - t)
  let s := {z : ℂ | IsUnit (line T z)}
  have hf : Continuous f := by unfold f; fun_prop
  have hs := (connected T).image f hf.continuousOn
  have h1 : (1 : S) ∈ f '' s := ⟨0,by simp [s,line],by simp [f]⟩
  have ht : t ∈ f '' s := ⟨1,by simpa [s,line] using hT,by simp [f]⟩
  have hu : ∀ a ∈ f '' s, IsUnit a := by
    rintro _ ⟨z,hz,rfl⟩
    have : IsArtinianRing S := isArtinian_of_tower ℂ (inferInstance : IsArtinian ℂ S)
    apply IsArtinianRing.isUnit_iff_isRightRegular.mpr
    intro a b e
    change IsUnit (line T z) at hz
    apply Subtype.ext
    exact hz.isRegular.2 (congrArg S.val e)
  have hc (x y : S) : Commute x y := IsMulCommutative.is_comm.comm x y
  let : CompleteSpace S := FiniteDimensional.complete ℂ S
  obtain ⟨x,hx⟩ := exists_of_connected hc hs hu h1 ht
  let : NormedAlgebra ℚ S := NormedAlgebra.restrictScalars ℚ ℂ S
  exact ⟨S.val x, (NormedSpace.map_exp S.val continuous_subtype_val x).symm.trans
    (congrArg S.val hx)⟩
end Logarithm

theorem realize_matrix {n : ℕ} (T : Logarithm.Mat n) (hT : IsUnit T) :
    ∃ A : Logarithm.Mat n, flow (Model.frame A) (2 * Real.pi * Complex.I) = T := by
  obtain ⟨X,hX⟩ := Logarithm.matrix_log T hT
  let c : ℂ := -(2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    unfold c
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  refine ⟨c⁻¹ • X,?_⟩
  change exp (c • c⁻¹ • X) = T
  rw [smul_inv_smul₀ hc,hX]

theorem realization : Specs.GeoVolumeTwo.RhOpen.realization := by
  intro V _ T
  let n := Module.finrank ℂ V
  let W := ModuleCat.of ℂ (Fin n → ℂ)
  let e : W ≅ V := (Module.finBasis ℂ V).equivFun.symm.toModuleIso
  let S := e ≪≫ T ≪≫ e.symm
  obtain ⟨M,hM⟩ := Matrix.toLin'.surjective
    (show (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) from S.hom.hom)
  obtain ⟨N,hN⟩ := Matrix.toLin'.surjective
    (show (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) from S.inv.hom)
  have hm : M * N = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,hM,hN,Matrix.toLin'_one]
    exact congrArg ModuleCat.Hom.hom S.inv_hom_id
  have hn : N * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,hM,hN,Matrix.toLin'_one]
    exact congrArg ModuleCat.Hom.hom S.hom_inv_id
  obtain ⟨A,hA⟩ := realize_matrix M ⟨⟨M,N,hm,hn⟩,rfl⟩
  refine ⟨Model.conn A,Model.frame A,e,?_⟩
  have k : turn (Model.frame A) = S.hom := by
    unfold turn
    rw [hA]
    exact ModuleCat.hom_ext hM
  rw [k]
  simp [S]

end GeoVolumeTwo.RhOpen

noncomputable section
open CategoryTheory
namespace GeoVolumeTwo.RhOpen.Logarithm
open NormedSpace Module
open scoped Matrix.Norms.Operator
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (d : V →L[ℂ] V)

local instance completeV : CompleteSpace V := FiniteDimensional.complete ℂ V

theorem exp_apply_sum (v : V) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (d^n) v) (exp d v) := by
  let a := ContinuousLinearMap.apply ℂ V v
  exact (exp_series_hasSum_exp' (𝕂 := ℂ) d).map a a.continuous

theorem exp_eigen (v : V) (c : ℂ) (h : d v = c • v) :
    exp d v = Complex.exp c • v := by
  have hp (n : ℕ) : (d^n) v = c^n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h,smul_smul,pow_succ]
  rw [Complex.exp_eq_exp_ℂ]
  apply (exp_apply_sum d v).unique
  simp_rw [hp]
  simpa only [smul_eq_mul, mul_smul] using
    (exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v

theorem exp_order_two (v : V) (h : d (d v) = 0) : exp d v = v + d v := by
  apply (exp_apply_sum d v).unique
  have e : ∀ n ∉ ({0,1} : Finset ℕ), (n.factorial : ℂ)⁻¹ • (d^n) v = 0 := by
    intro n hn
    simp at hn
    obtain ⟨m,rfl⟩ : ∃ m, n = m + 2 := ⟨n-2,by omega⟩
    rw [pow_add,pow_two,mul_apply_eq_comp,mul_apply_eq_comp,
      h,map_zero,smul_zero]
  simpa using hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (f := fun n : ℕ => (n.factorial : ℂ)⁻¹ • (d^n) v) e

def fixed : Submodule ℂ V := LinearMap.ker ((exp d).toLinearMap - LinearMap.id)

omit [FiniteDimensional ℂ V] in
theorem fixed_iff (v : V) : v ∈ fixed d ↔ exp d v = v := by
  rw [fixed,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  rfl

def onFixed : End ℂ (fixed d) := d.toLinearMap.restrict (by
  intro v hv
  rw [fixed_iff] at hv ⊢
  have h := (Commute.refl d).exp_left
  change exp d (d v) = d v
  rw [← mul_apply_eq_comp,h.eq,mul_apply_eq_comp,hv])

theorem fixed_nil (x : fixed d) (h : onFixed d (onFixed d x) = 0) : onFixed d x = 0 := by
  have hx := (fixed_iff d x).mp x.property
  rw [exp_order_two d x.val (congrArg Subtype.val h)] at hx
  exact Subtype.ext (add_left_cancel (hx.trans (add_zero x.val).symm))

abbrev period : ℂ := 2 * Real.pi * Complex.I

theorem fixed_zero
    (h : ∀ (n : ℤ) (v : V), d v = ((n : ℂ) * period) • v → d v = 0)
    (v : V) (hv : exp d v = v) : d v = 0 := by
  let f := onFixed d
  have he (μ : ℂ) (x : fixed d) (hx : f x = μ • x) : f x = 0 := by
    by_cases hx0 : x.val = 0
    · rw [show x = 0 from Subtype.ext hx0,map_zero]
    have hy : d x.val = μ • x.val := congrArg Subtype.val hx
    have hz := (fixed_iff d x).mp x.property
    rw [exp_eigen d _ _ hy] at hz
    have hm : Complex.exp μ = 1 := smul_left_injective ℂ hx0 (hz.trans (one_smul ℂ x.val).symm)
    obtain ⟨n,rfl⟩ := Complex.exp_eq_one_iff.mp hm
    exact Subtype.ext (h n _ hy)
  have htop : (⊤ : Submodule ℂ (fixed d)) ≤ LinearMap.ker f := by
    rw [← f.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro μ x hx
    rw [LinearMap.mem_ker]
    obtain ⟨k,hk⟩ := (End.mem_maxGenEigenspace f μ x).mp hx
    clear hx
    induction k generalizing x with
    | zero => simp at hk; rw [hk,map_zero]
    | succ k ih =>
      rw [pow_succ,End.mul_apply] at hk
      have eq := ih hk
      rw [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,map_sub,map_smul,
        sub_eq_zero] at eq
      exact fixed_nil d x (he μ _ eq)
  exact congrArg Subtype.val (LinearMap.mem_ker.mp (htop
    (show (⟨v,(fixed_iff d v).mpr hv⟩ : fixed d) ∈ ⊤ from trivial)))

def opExp (f : V →L[ℂ] V) := exp f

variable {m n : ℕ}
abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

def left (A : Mat m) : Rect m n →L[ℂ] Rect m n where
  toFun X := A * X
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _
  cont := continuous_const.matrix_mul continuous_id

def right (A : Mat n) : Rect m n →L[ℂ] Rect m n where
  toFun X := X * A
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _
  cont := continuous_id.matrix_mul continuous_const

theorem exp_left (A : Mat m) (X : Rect m n) :
    opExp (left (n := n) A) X = exp A * X := by
  have h (k : ℕ) : (left A ^ k) X = A ^ k * X := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',Matrix.mul_assoc]; rfl
  let a : Mat m →+ Rect m n :=
    ⟨⟨fun Y => Y * X,Matrix.zero_mul _⟩,fun _ _ => Matrix.add_mul _ _ _⟩
  apply (exp_apply_sum (left A) X).unique
  change HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (left A ^ k) X) _
  simp_rw [h, ← Matrix.smul_mul]
  exact (exp_series_hasSum_exp' (𝕂 := ℂ) A).map a (continuous_id.matrix_mul continuous_const)

theorem exp_right (A : Mat n) (X : Rect m n) :
    opExp (right (m := m) A) X = X * exp A := by
  have h (k : ℕ) : (right A ^ k) X = X * A ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,pow_succ,← Matrix.mul_assoc]; rfl
  let a : Mat n →+ Rect m n :=
    ⟨⟨fun Y => X * Y,Matrix.mul_zero _⟩,fun _ _ => Matrix.mul_add _ _ _⟩
  apply (exp_apply_sum (right A) X).unique
  change HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (right A ^ k) X) _
  simp_rw [h, ← Matrix.mul_smul]
  exact (exp_series_hasSum_exp' (𝕂 := ℂ) A).map a (continuous_const.matrix_mul continuous_id)

theorem diff_zero (l r : V →L[ℂ] V) (hc : Commute l r)
    (h : ∀ (k : ℤ) (v : V), (l-r) v = ((k : ℂ)*period) • v → (l-r) v = 0)
    (x : V) (hx : opExp l x = opExp r x) : (l-r) x = 0 := by
  apply fixed_zero _ h x
  change exp l x = exp r x at hx
  let : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [sub_eq_add_neg,add_comm,exp_add_of_commute hc.symm.neg_left,mul_apply_eq_comp,hx,
    ← mul_apply_eq_comp,← exp_add_of_commute (Commute.refl r).neg_left,neg_add_cancel,
    exp_zero,one_apply_eq_self]

def Nonresonant (A : Mat n) (B : Mat m) : Prop :=
  ∀ (k : ℤ) (U : Rect m n), U * A - B * U = (k : ℂ) • U → U * A = B * U

theorem period_ne : period ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

theorem recover {A : Mat n} {B : Mat m} (h : Nonresonant A B)
    (X : Rect m n) (hx : X * exp ((-period) • A) = exp ((-period) • B) * X) :
    X * A = B * X := by
  let l : Rect m n →L[ℂ] Rect m n := left ((-period) • B)
  let r : Rect m n →L[ℂ] Rect m n := right ((-period) • A)
  have hc : Commute l r := by
    apply ContinuousLinearMap.ext
    intro v
    exact (Matrix.mul_assoc ((-period) • B) v ((-period) • A)).symm
  have he (v : Rect m n) : (l-r) v = period • (v * A - B * v) := by
    change ((-period) • B) * v - v * ((-period) • A) = _
    rw [Matrix.smul_mul,Matrix.mul_smul,neg_smul,neg_smul,smul_sub]
    abel
  have hk (k : ℤ) (v : Rect m n) (e : (l-r) v = ((k : ℂ)*period) • v) : (l-r) v = 0 := by
    rw [he,mul_comm (k : ℂ),mul_smul period (k : ℂ)] at e
    rw [he,h k v (smul_right_injective _ period_ne e),sub_self,smul_zero]
  have eq : opExp l X = opExp r X := by
    unfold l r
    rw [exp_left,exp_right,hx]
  have hu := diff_zero l r hc hk X eq
  change (l-r) X = 0 at hu
  rw [he] at hu
  exact sub_eq_zero.mp ((smul_eq_zero.mp hu).resolve_left period_ne)

theorem recover_turn {C D : Conn} (P : Frame C) (Q : Frame D)
    (h : Nonresonant P.A Q.A) (u : Rect Q.n P.n)
    (hu : turn P ≫ ModuleCat.ofHom u.mulVecLin = ModuleCat.ofHom u.mulVecLin ≫ turn Q) :
    u * P.A = Q.A * u := by
  apply recover h
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
  exact congrArg ModuleCat.Hom.hom hu

end GeoVolumeTwo.RhOpen.Logarithm
noncomputable section
open CategoryTheory
namespace GeoVolumeTwo.RhOpen
open RH Module
set_option backward.isDefEq.respectTransparency false

namespace Laurent
open Model
def power (k : ℤ) := Z ^ k

theorem weight (k : ℤ) : δ (power k) = (k : ℂ) • power k := by
  rw [power, Derivation.leibniz_zpow, δ_Z,smul_eq_mul,← zpow_add_one₀ nz,
    sub_add_cancel,Int.cast_smul_eq_zsmul]

theorem independent : LinearIndependent ℂ power := by
  apply End.eigenvectors_linearIndependent' δ.toLinearMap (fun k : ℤ => (k : ℂ)) Int.cast_injective
  intro k
  exact ⟨End.mem_eigenspace_iff.mpr (weight k),zpow_ne_zero _ nz⟩

abbrev span := Submodule.span ℂ (Set.range power)

theorem mem_span {x : K} (hx : x ∈ R) : x ∈ span := by
  have hi (k : ℤ) : power k ∈ span := Submodule.subset_span ⟨k,rfl⟩
  have h : ∀ y ∈ span, x * y ∈ span := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k,rfl⟩ : x ∈ Set.range power := by
        rcases hx with rfl|hx
        · exact ⟨1,by simp [power]⟩
        · exact ⟨-1,by simp [power,show x = Z⁻¹ from hx]⟩
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨l,rfl⟩ := hy
        simpa [power,zpow_add₀ nz] using hi (k+l)
      | zero => simp
      | add _ _ _ _ i j => rw [mul_add]; exact span.add_mem i j
      | smul a _ _ i => rw [mul_smul_comm]; exact span.smul_mem a i
    | algebraMap a =>
      intro y hy
      rw [← Algebra.smul_def]
      exact span.smul_mem _ hy
    | add x y _ _ i j =>
      intro z hz
      rw [add_mul]
      exact span.add_mem (i _ hz) (j _ hz)
    | mul x y _ _ i j =>
      intro z hz
      rw [mul_assoc]
      exact i _ (j _ hz)
  simpa [power] using h _ (hi 0)

def expansion : K →ₗ[ℂ] ℤ →₀ ℂ :=
  (Finsupp.linearCombination ℂ power).leftInverse


def coeff (k : ℤ) : K →ₗ[ℂ] ℂ := (Finsupp.lapply k).comp expansion

theorem coeff_power (k l : ℤ) : coeff k (power l) = if l = k then 1 else 0 := by
  have e := LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr independent) (Finsupp.single l 1)
  rw [Finsupp.linearCombination_single,one_smul] at e
  change expansion (power l) = _ at e
  change expansion (power l) k = _
  rw [e,Finsupp.single_apply]

theorem coeff_δ (k : ℤ) {x : K} (hx : x ∈ R) :
    coeff k (δ x) = (k : ℂ) * coeff k x := by
  replace hx := mem_span hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    rw [weight,map_smul,coeff_power]
    split <;> simp_all
  | zero => simp
  | add _ _ _ _ i j => rw [map_add,map_add,map_add,i,j,mul_add]
  | smul a y _ i =>
    change coeff k (δ.toLinearMap (a • y)) = _
    rw [map_smul,map_smul,map_smul]
    change a • coeff k (δ y) = _
    rw [i,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem recover {x : K} (hx : x ∈ R) (h : ∀ k ≠ 0, coeff k x = 0) :
    x = algebraMap ℂ K (coeff 0 x) := by
  have e : expansion x = Finsupp.single 0 (coeff 0 x) := by
    ext k
    rw [Finsupp.single_apply]
    by_cases hk : k = 0
    · subst k; rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right (Ne.symm hk)]; exact h k hk
  have a := mem_span hx
  rw [span,← Finsupp.range_linearCombination] at a
  obtain ⟨y,rfl⟩ := a
  unfold expansion at e
  rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr independent)] at e
  conv_lhs => rw [e,Finsupp.linearCombination_single,power,zpow_zero,Algebra.smul_def,mul_one]

def E (C : Conn) (v : C.V) := Z • C.nabla v

theorem E_mul (C : Conn) {x : K} (hx : x ∈ R) :
    ∀ v : C.V, E C (x • v) = δ x • v + x • E C v := by
  induction hx using Algebra.adjoin_induction with
  | algebraMap a =>
    intro v
    rw [Derivation.map_algebraMap,zero_smul,zero_add,E,E,C.constant,smul_comm]
  | add x y _ _ i j =>
    intro v
    have ha (a b : C.V) : E C (a+b) = E C a + E C b := by simp [E,smul_add]
    rw [add_smul,ha,i,j,map_add,add_smul,add_smul]
    abel
  | mul x y _ _ i j =>
    intro v
    rw [mul_smul,i,j,Derivation.leibniz,add_smul,smul_eq_mul,smul_eq_mul,smul_add,
      mul_smul,mul_smul,mul_smul, smul_comm y (δ x)]
    abel
  | mem x hx =>
    have hz (v : C.V) : E C (Z • v) = Z • v + Z • E C v := by
      rw [E,E,C.coordinate,smul_add]
    rcases hx with rfl|hx
    · rw [δ_Z]; exact hz
    intro v
    rw [show x = Z⁻¹ from hx,Derivation.leibniz_inv,δ_Z,smul_eq_mul,
      neg_mul,pow_two,mul_assoc,inv_mul_cancel₀ nz,mul_one,neg_smul]
    have e := hz (Z⁻¹ • v)
    rw [smul_inv_smul₀ nz] at e
    apply smul_right_injective C.V nz
    dsimp only
    rw [smul_add,smul_neg,smul_inv_smul₀ nz,smul_inv_smul₀ nz,e]
    abel

variable {C D : Conn} (P : Frame C) (Q : Frame D)

theorem coordinates (i : Fin Q.n) (v : D.V) (hv : v ∈ D.sections) :
    Q.b.coord i (E D v) =
    δ (Q.b.coord i v) + ∑ j, algebraMap ℂ K (Q.A i j) * Q.b.coord j v := by
  have eq (j : Fin Q.n) : Q.b.coord i (E D (Q.b j)) = algebraMap ℂ K (Q.A i j) := by
    rw [E,Q.residue,map_sum]
    simp [Basis.coord_apply, Finsupp.single_apply,eq_comm]
  have hE : E D v = ∑ j, E D (Q.b.coord j v • Q.b j) := by
    unfold E
    rw [← Finset.smul_sum, ← map_sum]
    simp only [Basis.coord_apply, Q.b.sum_repr]
  rw [hE,map_sum]
  have hj (j : Fin Q.n) :
      Q.b.coord i (E D (Q.b.coord j v • Q.b j)) =
      (if j = i then δ (Q.b.coord i v) else 0) + algebraMap ℂ K (Q.A i j) * Q.b.coord j v := by
    rw [E_mul D (x := Q.b.coord j v) ((Q.lattice _).mp hv j),map_add,map_smul,map_smul,eq,smul_eq_mul,smul_eq_mul,
      mul_comm (Q.b.coord j v)]
    simp only [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    split <;> simp_all
  simp_rw [hj]
  simp [Finset.sum_add_distrib]

def coefficientMatrix (f : C ⟶ D) (k : ℤ) : Matrix (Fin Q.n) (Fin P.n) ℂ :=
  Matrix.of fun i j => coeff k (Q.b.coord i (Arrow.lin f (P.b j)))

theorem coeff_const_mul (k : ℤ) (a : ℂ) (x : K) :
    coeff k (algebraMap ℂ K a * x) = a * coeff k x := by
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

theorem relation (f : C ⟶ D) (k : ℤ) :
    coefficientMatrix P Q f k * P.A - Q.A * coefficientMatrix P Q f k =
      (k : ℂ) • coefficientMatrix P Q f k := by
  ext i j
  have he : Arrow.lin f (Z • C.nabla (P.b j)) = E D (Arrow.lin f (P.b j)) := by
    rw [map_smul,Arrow.horizontal]; rfl
  have hv := Arrow.integral f _ (P.mem j)
  rw [P.residue,map_sum] at he
  have e := congrArg (Q.b.coord i) he
  rw [coordinates Q i _ hv,map_sum] at e
  have eq := congrArg (coeff k) e
  simp only [map_smul,smul_eq_mul,map_sum,map_add,coeff_const_mul,
    coeff_δ k (show Q.b.coord i (Arrow.lin f (P.b j)) ∈ R from (Q.lattice _).mp hv i)] at eq
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.smul_apply,coefficientMatrix,
    Matrix.of_apply,smul_eq_mul]
  rw [sub_eq_iff_eq_add]
  simpa only [mul_comm] using eq

theorem constant (f : C ⟶ D) (h : Logarithm.Nonresonant P.A Q.A) :
    ∃ (u : Matrix (Fin Q.n) (Fin P.n) ℂ) (hu : u * P.A = Q.A * u),
      f = constantArrow P Q u hu := by
  have he (k : ℤ) := h k _ (relation P Q f k)
  have hz (k : ℤ) (hk : k ≠ 0) : coefficientMatrix P Q f k = 0 := by
    have e := relation P Q f k
    rw [he,sub_self,eq_comm] at e
    exact (smul_eq_zero.mp e).resolve_left (Int.cast_ne_zero.mpr hk)
  refine ⟨_,he 0,?_⟩
  apply Arrow.ext
  apply (LinearMap.toMatrix P.b Q.b).injective
  change LinearMap.toMatrix P.b Q.b (Arrow.lin f) =
    LinearMap.toMatrix P.b Q.b (constantMap P Q (coefficientMatrix P Q f 0))
  rw [constantMap,LinearMap.toMatrix_toLin]
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply]
  apply recover ((Q.lattice _).mp (Arrow.integral f _ (P.mem j)) i)
  intro k hk
  exact congrArg (fun u : Matrix (Fin Q.n) (Fin P.n) ℂ => u i j) (hz k hk)

end Laurent
end GeoVolumeTwo.RhOpen

namespace GeoVolumeTwo.RhOpen.Logarithm
open NormedSpace
open scoped Matrix.Norms.Operator
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem periodic_diff (l r : V →L[ℂ] V) (hc : Commute l r)
    (k : ℤ) (x : V) (hx : (l-r) x = ((k : ℂ)*period) • x) : opExp l x = opExp r x := by
  let : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℂ _
  have eq := exp_eigen (l-r) x _ hx
  rw [Complex.exp_eq_one_iff.mpr ⟨k,rfl⟩, one_smul] at eq
  have h : Commute r (l-r) := hc.symm.sub_right (Commute.refl _)
  unfold opExp
  conv_lhs =>
    rw [show l = r + (l-r) by abel,exp_add_of_commute h,mul_apply_eq_comp,eq]

theorem shift_turn {n m : ℕ} {A : Mat n} {B : Mat m}
    (X : Rect m n) (k : ℤ) (hx : X * A - B * X = (k : ℂ) • X) :
    X * exp ((-period) • A) = exp ((-period) • B) * X := by
  let l : Rect m n →L[ℂ] Rect m n := left ((-period) • B)
  let r : Rect m n →L[ℂ] Rect m n := right ((-period) • A)
  have hc : Commute l r := by
    apply ContinuousLinearMap.ext
    intro v
    exact (Matrix.mul_assoc ((-period) • B) v ((-period) • A)).symm
  have e : (l-r) X = ((k : ℂ)*period) • X := by
    change ((-period) • B) * X - X * ((-period) • A) = _
    rw [Matrix.smul_mul,Matrix.mul_smul,neg_smul,neg_smul,
      mul_comm (k : ℂ),mul_smul period (k : ℂ),← hx,smul_sub]
    abel
  rw [← exp_left,← exp_right]
  exact (periodic_diff l r hc k X e).symm
end GeoVolumeTwo.RhOpen.Logarithm

namespace GeoVolumeTwo.RhOpen
open RH Logarithm
set_option backward.isDefEq.respectTransparency false
namespace Laurent
theorem eval_power (k : ℤ) (h : power k ∈ R) : ev ⟨power k,h⟩ = 1 := by
  have hz : Z ∈ R := Algebra.subset_adjoin (by simp)
  have hi : Z⁻¹ ∈ R := Algebra.subset_adjoin (by simp)
  let z : R := ⟨Z,hz⟩
  let w : R := ⟨Z⁻¹,hi⟩
  have ez : ev z = 1 := RatFunc.eval_X _ _
  have ew : ev w = 1 := by
    have e : z*w = 1 := Subtype.ext (mul_inv_cancel₀ Model.nz)
    simpa [ez] using congrArg ev e
  cases k with
  | ofNat n =>
    rw [show (⟨power _,h⟩ : R) = z ^ n from Subtype.ext (zpow_natCast Z n)]
    simp [ez]
  | negSucc n =>
    have e : (⟨power _,h⟩ : R) = w ^ (n+1) := by
      apply Subtype.ext
      change Z ^ (Int.negSucc n) = Z⁻¹ ^ (n+1)
      rw [zpow_negSucc,inv_pow]
    rw [e,map_pow,ew,one_pow]

theorem power_mem (k : ℤ) : power k ∈ R := by
  cases k with
  | ofNat n =>
    simp only [power,Int.ofNat_eq_natCast,zpow_natCast]
    exact R.pow_mem (Algebra.subset_adjoin (by simp)) _
  | negSucc n =>
    rw [power,zpow_negSucc,← inv_pow]
    exact R.pow_mem (Algebra.subset_adjoin (by simp)) _

theorem evaluate (x : R) (s : Finset ℤ) (h : (expansion x.val).support ⊆ s) :
    ev x = ∑ k ∈ s, coeff k x.val := by
  let p : ℤ → R := fun k => ⟨power k,power_mem k⟩
  have a := mem_span x.property
  rw [span,← Finsupp.range_linearCombination] at a
  have eq : Finsupp.linearCombination ℂ power (expansion x.val) = x.val := by
    obtain ⟨y,hy⟩ := a
    rw [← hy,expansion,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr independent)]
  have e : x = ∑ k ∈ s, algebraMap ℂ R (coeff k x.val) * p k := by
    apply Subtype.ext
    change x.val = R.val _
    rw [map_sum]
    simp only [map_mul,AlgHom.commutes]
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at eq
    refine eq.symm.trans ?_
    rw [Finset.sum_subset h (by
      intro k _ hk
      rw [Finsupp.notMem_support_iff.mp hk,zero_smul])]
    apply Finset.sum_congr rfl
    intro k _
    rw [Algebra.smul_def]
    rfl
  conv_lhs => rw [e,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul,eval_power k (power_mem k),mul_one]
  exact RatFunc.eval_C _ _

variable {C D : Conn} (P : Frame C) (Q : Frame D)

theorem turn_natural (f : C ⟶ D) :
    turn P ≫ atOne P Q f = atOne P Q f ≫ turn Q := by
  let M := coefficients P Q f
  let s := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j =>
    (expansion (M i j).val).support
  have e : M.map ev = ∑ k ∈ s, coefficientMatrix P Q f k := by
    ext i j
    rw [Matrix.map_apply, Matrix.sum_apply]
    apply evaluate
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hk⟩⟩
  apply ModuleCat.hom_ext
  change (M.map ev).mulVecLin.comp (flow P period).mulVecLin =
    (flow Q period).mulVecLin.comp (M.map ev).mulVecLin
  rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul,e,Matrix.sum_mul,Matrix.mul_sum]
  exact congrArg Matrix.mulVecLin (Finset.sum_congr rfl fun k _ =>
    shift_turn _ k (relation P Q f k))

def changeFrame (S : Frame C) : Space P ≅ Space S where
  hom := atOne P S (𝟙 C)
  inv := atOne S P (𝟙 C)
  hom_inv_id := by rw [← atOne_comp,Category.id_comp,atOne_id]
  inv_hom_id := by rw [← atOne_comp,Category.id_comp,atOne_id]

end Laurent

theorem equivalence_of_nonresonant (p : ∀ X, Frame X)
    (h : ∀ X Y, Nonresonant (p X).A (p Y).A) :
    Specs.GeoVolumeTwo.RhOpen.equivalence := by
  apply Comparison.conclude (P := p)
  apply NormalForms.comparison
  refine ⟨fun {X Y} f => Laurent.constant _ _ f (h X Y),
    fun X Y => recover_turn _ _ (h X Y), ?_⟩
  intro V _ T
  obtain ⟨C,P,e,he⟩ := realization V T
  refine ⟨C,Laurent.changeFrame (p C) P ≪≫ e, ?_⟩
  simp only [Iso.trans_hom, Laurent.changeFrame]
  rw [← Category.assoc,Laurent.turn_natural,Category.assoc,he,Category.assoc]

end GeoVolumeTwo.RhOpen

noncomputable section
open CategoryTheory
namespace GeoVolumeTwo.RhOpen
open RH Module Logarithm
set_option backward.isDefEq.respectTransparency false
namespace Bands
def strip (k : ℤ) : Set ℂ := {x | ⌊x.re⌋ = k}

section
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N]
def band (f : Module.End ℂ M) (k : ℤ) := ⨆ μ ∈ strip k, f.maxGenEigenspace μ

theorem shift_gen (f : Module.End ℂ M) (g : Module.End ℂ N) (u : M →ₗ[ℂ] N)
    (k : ℤ) (h : ∀ v, g (u v) = u (f v) + (k : ℂ) • u v) (μ : ℂ) (x : M)
    (hx : x ∈ f.maxGenEigenspace μ) : u x ∈ g.maxGenEigenspace (μ+k) := by
  obtain ⟨n,hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp hx
  apply (End.mem_maxGenEigenspace _ _ _).mpr
  refine ⟨n,?_⟩
  have e (j : ℕ) : ((g - (μ + k) • 1)^j) (u x) = u (((f - μ • 1)^j) x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,ih]
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,map_sub,map_smul,h]
      rw [add_smul]
      abel
  rw [e,hn,map_zero]

theorem shift (f : Module.End ℂ M) (g : Module.End ℂ N) (u : M →ₗ[ℂ] N)
    (k : ℤ) (h : ∀ v, g (u v) = u (f v) + (k : ℂ) • u v) (x : M)
    (hx : x ∈ band f 0) : u x ∈ band g k := by
  suffices band f 0 ≤ (band g k).comap u from this hx
  apply iSup_le
  intro μ
  apply iSup_le
  intro hμ v hv
  have hk : μ + k ∈ strip k := by
    change ⌊μ.re⌋ = 0 at hμ
    simp [strip,Int.floor_add_intCast,hμ]
  exact (le_iSup₂_of_le (μ+k) hk le_rfl : g.maxGenEigenspace (μ+k) ≤ band g k)
    (shift_gen f g u k h μ v hv)

theorem stable (f : Module.End ℂ M) (x : M) (hx : x ∈ band f 0) : f x ∈ band f 0 :=
  shift f f f 0 (by simp) x hx

theorem disjoint (f : Module.End ℂ M) (i j : ℤ) (h : i ≠ j) :
    Disjoint (band f i) (band f j) := by
  apply f.independent_maxGenEigenspace.disjoint_biSup_biSup
  exact Set.disjoint_left.mpr fun _ a b => h (Eq.trans (Eq.symm a) b)
end

local instance complexMod (V : RationalSpace) : Module ℂ V :=
  Module.compHom V (algebraMap ℂ K)
local instance tower (V : RationalSpace) : IsScalarTower ℂ K V := IsScalarTower.of_compHom _ _ _

variable (C : Conn)
def euler : Module.End ℂ C.V where
  toFun := Laurent.E C
  map_add' _ _ := by simp [Laurent.E,smul_add]
  map_smul' a v := by
    change Z • C.nabla (algebraMap ℂ K a • v) = algebraMap ℂ K a • Z • C.nabla v
    rw [C.constant,smul_comm]

def translate (k : ℤ) : Module.End ℂ C.V :=
  (Laurent.power k • (LinearMap.id : C.V →ₗ[K] C.V)).restrictScalars ℂ

theorem euler_translate (k : ℤ) (v : C.V) :
    euler C (translate C k v) = translate C k (euler C v) + (k : ℂ) • translate C k v := by
  change Laurent.E C (Laurent.power k • v) =
    Laurent.power k • Laurent.E C v + (k : ℂ) • Laurent.power k • v
  rw [Laurent.E_mul C (Laurent.power_mem k),Laurent.weight,smul_assoc,add_comm]

def rest (k : ℤ) := ⨆ μ ∈ (strip k)ᶜ, (euler C).maxGenEigenspace μ

theorem remainder (k : ℤ) (v : C.V) (hv : v ∈ band (euler C) 0)
    (a : K) (ha : a ∈ R) :
    a • v - Laurent.coeff k a • translate C k v ∈ rest C k := by
  replace ha := Laurent.mem_span ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,rfl⟩ := ha
    rw [Laurent.coeff_power]
    split
    · subst l
      rw [one_smul]
      change Laurent.power k • v - Laurent.power k • v ∈ _; simp
    · rename_i h
      rw [zero_smul,sub_zero]
      have le : band (euler C) l ≤ rest C k := by
        apply iSup₂_le
        intro μ hμ
        exact le_iSup₂_of_le μ (show μ ∈ (strip k)ᶜ from fun hk =>
          h (Eq.trans (Eq.symm hμ) hk)) le_rfl
      exact le (shift _ _ _ l (euler_translate C l) _ hv)
  | zero => simp
  | add _ _ _ _ i j =>
    rw [add_smul,map_add,add_smul,add_sub_add_comm]
    exact (rest C k).add_mem i j
  | smul a _ _ i =>
    rw [smul_assoc,map_smul,smul_assoc,← smul_sub]
    exact (rest C k).smul_mem a i

theorem coeff_relation {ι : Type} {v : ι → C.V} (hv : ∀ i, v i ∈ band (euler C) 0)
    (s : Finset ι) (g : ι → K) (hg : ∀ i, g i ∈ R) (hs : ∑ i ∈ s, g i • v i = 0)
    (k : ℤ) : ∑ i ∈ s, Laurent.coeff k (g i) • v i = 0 := by
  let w := ∑ i ∈ s, Laurent.coeff k (g i) • v i
  have hw : w ∈ band (euler C) 0 :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i)
  have h₁ := shift _ _ _ k (euler_translate C k) _ hw
  have h₂ : translate C k w ∈ rest C k := by
    have e := (rest C k).sum_mem (t := s) (fun i _ => remainder C k _ (hv i) _ (hg i))
    rw [Finset.sum_sub_distrib,hs,zero_sub,Submodule.neg_mem_iff] at e
    simpa only [w,map_sum,map_smul] using e
  have h₃ : Disjoint (band (euler C) k) (rest C k) :=
    (euler C).independent_maxGenEigenspace.disjoint_biSup_biSup disjoint_compl_right
  have e : Laurent.power k • w = 0 := Submodule.disjoint_def.mp h₃ _ h₁ h₂
  exact (smul_eq_zero.mp e).resolve_left (zpow_ne_zero _ Model.nz)

open Polynomial in
theorem poly_mem (p : Polynomial ℂ) : algebraMap (Polynomial ℂ) K p ∈ R := by
  induction p using Polynomial.induction_on' with
  | add _ _ i j => rw [map_add]; exact R.add_mem i j
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    exact R.mul_mem (R.algebraMap_mem a) (R.pow_mem (Algebra.subset_adjoin (by simp [Z])) _)

theorem independent {ι : Type} {v : ι → C.V} (hv : ∀ i, v i ∈ band (euler C) 0)
    (hi : LinearIndependent ℂ v) : LinearIndependent K v := by
  let : Module (Polynomial ℂ) C.V := Module.compHom _ (algebraMap _ K)
  let : IsScalarTower (Polynomial ℂ) K C.V := IsScalarTower.of_compHom _ _ _
  rw [← LinearIndependent.iff_fractionRing (Polynomial ℂ) K,linearIndependent_iff']
  intro s g hg i hsi
  let a := fun i => algebraMap (Polynomial ℂ) K (g i)
  have h (k : ℤ) : Laurent.coeff k (a i) = 0 :=
    linearIndependent_iff'.mp hi s _ (coeff_relation C hv s a (fun j => poly_mem _) hg k) i hsi
  apply IsFractionRing.injective (Polynomial ℂ) K
  change a i = _
  rw [Laurent.recover (x := a i) (poly_mem (g i)) (fun k _ => h k),h,map_zero,map_zero]

theorem linear_sections (S : Subalgebra ℂ K) (L : Set C.V)
    (h : Lattice C.toGenericConnection S L) :
    (0 : C.V) ∈ L ∧ (∀ x ∈ L, ∀ y ∈ L, x+y ∈ L) ∧
    (∀ a ∈ S, ∀ x ∈ L, a • x ∈ L) := by
  obtain ⟨n,b,_,hb⟩ := h
  refine ⟨(hb _).mpr ⟨0,fun _ => S.zero_mem,by simp⟩, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := (hb _).mp hx
    obtain ⟨c,hc,rfl⟩ := (hb _).mp hy
    exact (hb _).mpr ⟨fun i => a i + c i,fun i => S.add_mem (ha i) (hc i),
      by simp [add_smul,Finset.sum_add_distrib]⟩
  · intro a ha x hx
    obtain ⟨c,hc,rfl⟩ := (hb _).mp hx
    exact (hb _).mpr ⟨fun i => a * c i,fun i => S.mul_mem ha (hc i),
      by simp [mul_smul,Finset.smul_sum]⟩

def sections : Submodule ℂ C.V where
  carrier := C.sections
  zero_mem' := (linear_sections C R _ C.bundle).1
  add_mem' := fun hx hy => (linear_sections C R _ C.bundle).2.1 _ hx _ hy
  smul_mem' a _ hx := (linear_sections C R _ C.bundle).2.2 _ (R.algebraMap_mem a) _ hx

theorem sections_mul (a : K) (ha : a ∈ R) (v : C.V) (hv : v ∈ sections C) :
    a • v ∈ sections C := (linear_sections C R _ C.bundle).2.2 a ha _ hv

def core := band (euler C) 0 ⊓ sections C

theorem core_stable (v : C.V) (hv : v ∈ core C) : euler C v ∈ core C :=
  ⟨stable _ _ hv.1, sections_mul C _ (show Z ∈ R from Algebra.subset_adjoin (by simp))
    _ (C.stable v hv.2)⟩

theorem basis_independent {ι : Type} (b : Basis ι ℂ (core C)) :
    LinearIndependent K (fun i => (b i).val) :=
  independent C (fun i => (b i).property.1)
    (b.linearIndependent.map' _ (core C).ker_subtype)

instance core_finite : FiniteDimensional ℂ (core C) := by
  have := C.finite
  let b := Basis.ofVectorSpace ℂ (core C)
  have := (basis_independent C b).finite
  exact Module.Finite.of_basis b

def LocallyFinite : Prop :=
  ∀ x ∈ sections C, x ∈ ⨆ μ : ℂ, (euler C).maxGenEigenspace μ ⊓ sections C

theorem generate (lf : LocallyFinite C) (p : Submodule ℂ C.V)
    (hc : core C ≤ p) (hm : ∀ a ∈ R, ∀ x ∈ p, a • x ∈ p) : sections C ≤ p := by
  have h : (⨆ μ : ℂ, (euler C).maxGenEigenspace μ ⊓ sections C) ≤ p := by
    apply iSup_le
    intro μ v hv
    let k : ℤ := -⌊μ.re⌋
    have hk : μ + k ∈ strip 0 := by
      simp [strip,k]
      exact ⟨Int.floor_le _, by linarith [Int.lt_floor_add_one μ.re]⟩
    have he := shift_gen _ _ _ k (euler_translate C k) μ v hv.1
    have hx : translate C k v ∈ core C :=
      ⟨(le_iSup₂_of_le _ hk le_rfl : (euler C).maxGenEigenspace (μ+k) ≤
        band (euler C) 0) he, sections_mul C _ (Laurent.power_mem _) _ hv.2⟩
    have hy := hm _ (Laurent.power_mem (-k)) _ (hc hx)
    change Z ^ (-k) • Z ^ k • v ∈ p at hy
    rwa [← mul_smul,← zpow_add₀ Model.nz,neg_add_cancel,zpow_zero,one_smul] at hy
  exact fun x hx => h (lf x hx)

theorem core_span {n : ℕ} (b : Basis (Fin n) ℂ (core C))
    (p : Submodule ℂ C.V) (hp : ∀ i, (b i).val ∈ p) : core C ≤ p := by
  intro x hx
  let y : core C := ⟨x,hx⟩
  change (core C).subtype y ∈ p
  rw [← b.sum_repr y,map_sum]
  exact p.sum_mem fun i _ => by rw [map_smul]; exact p.smul_mem _ (hp i)

theorem gen_span (lf : LocallyFinite C) {n : ℕ} (b : Basis (Fin n) ℂ (core C)) :
    ⊤ ≤ Submodule.span K (Set.range fun i => (b i).val) := by
  let p := Submodule.span K (Set.range fun i => (b i).val)
  have hp : sections C ≤ p.restrictScalars ℂ :=
    generate C lf _ (core_span C b _ fun i => Submodule.subset_span ⟨i,rfl⟩)
      fun a _ _ hx => p.smul_mem a hx
  obtain ⟨m,g,hg,h⟩ := C.bundle
  rw [← hg]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply hp
  apply (h _).mpr
  refine ⟨fun j => if j = i then 1 else 0,fun j => ?_,by simp⟩
  dsimp only
  split
  · exact R.one_mem
  · exact R.zero_mem

def rationalBasis (lf : LocallyFinite C) {n : ℕ} (b : Basis (Fin n) ℂ (core C)) :=
  Basis.mk (basis_independent C b) (gen_span C lf b)

theorem rational_apply (lf : LocallyFinite C) {n : ℕ} (b : Basis (Fin n) ℂ (core C)) (i : Fin n) :
    rationalBasis C lf b i = (b i).val := Basis.mk_apply (basis_independent C b) (gen_span C lf b) i

set_option maxHeartbeats 600000 in
theorem basis_lattice (lf : LocallyFinite C) {n : ℕ} (b : Basis (Fin n) ℂ (core C))
    (v : C.V) : v ∈ C.sections ↔ ∀ i, (rationalBasis C lf b).repr v i ∈ LaurentRing := by
  let B := rationalBasis C lf b
  constructor
  · intro hv i
    let p := R.toSubmodule.comap ((B.coord i).restrictScalars ℂ)
    have hp : core C ≤ p := by
      apply core_span C b
      intro j
      have e : (b j).val = B j := (rational_apply C lf b j).symm
      rw [e]
      change B.repr (B j) i ∈ R
      rw [Basis.repr_self,Finsupp.single_apply]
      split
      · exact R.one_mem
      · exact R.zero_mem
    apply generate C lf p hp _ hv
    intro a ha x hx
    change B.coord i (a • x) ∈ R
    rw [map_smul,smul_eq_mul]
    exact R.mul_mem ha hx
  · intro hv
    change v ∈ sections C
    rw [← B.sum_repr v]
    apply (sections C).sum_mem
    intro i _
    apply sections_mul C _ (hv i)
    rw [show B i = (b i).val from rational_apply C lf b i]
    exact (b i).property.2

def residue : Module.End ℂ (core C) := (euler C).restrict (core_stable C)

def frame (lf : LocallyFinite C) {n : ℕ} (b : Basis (Fin n) ℂ (core C)) : Frame C where
  n := n
  b := rationalBasis C lf b
  lattice := basis_lattice C lf b
  A := LinearMap.toMatrix b b (residue C)
  residue j := by
    simp only [rationalBasis,Basis.mk_apply,LinearMap.toMatrix_apply]
    have e := congrArg (core C).subtype (b.sum_repr (residue C (b j)))
    rw [map_sum] at e
    simp only [map_smul] at e
    exact e.symm

theorem residue_band : band (residue C) 0 = ⊤ := by
  apply top_unique
  rw [← (residue C).iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro μ
  by_cases h : μ ∈ strip 0
  · exact le_iSup₂_of_le μ h le_rfl
  intro x hx
  have he := shift_gen (residue C) (euler C) (core C).subtype 0
    (fun v => by simp; rfl) μ x hx
  rw [Int.cast_zero,add_zero] at he
  have e := Submodule.disjoint_def.mp ((euler C).independent_maxGenEigenspace.disjoint_biSup h)
    _ he x.property.1
  rw [show x = 0 from Subtype.ext e]
  exact Submodule.zero_mem _

end Bands
end GeoVolumeTwo.RhOpen
noncomputable section
open CategoryTheory
namespace GeoVolumeTwo.RhOpen.Bands
open RH Module Logarithm
set_option backward.isDefEq.respectTransparency false

theorem matrix_nonresonant {C D : Conn} {n m : ℕ}
    (b : Basis (Fin n) ℂ (core C)) (c : Basis (Fin m) ℂ (core D)) :
    Nonresonant (LinearMap.toMatrix b b (residue C)) (LinearMap.toMatrix c c (residue D)) := by
  intro k U h
  by_cases hk : k = 0
  · subst k
    simpa [sub_eq_zero] using h
  let u := Matrix.toLin b c U
  have e : u.comp (residue C) - (residue D).comp u = (k : ℂ) • u := by
    apply (LinearMap.toMatrix b c).injective
    rw [map_sub, map_smul,LinearMap.toMatrix_comp b b c,LinearMap.toMatrix_comp b c c]
    simpa [u] using h
  have eq (v : core C) : residue D (u v) = u (residue C v) + ((-k : ℤ) : ℂ) • u v := by
    have he := DFunLike.congr_fun e v
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.smul_apply] at he
    rw [Int.cast_neg,neg_smul,← he]
    abel
  have hu : u = 0 := by
    apply LinearMap.ext
    intro v
    exact Submodule.disjoint_def.mp (disjoint (residue D) (-k) 0 (neg_ne_zero.mpr hk)) _
      (shift _ _ u _ eq v (by rw [residue_band]; trivial)) (by rw [residue_band]; trivial)
  have hz : U = 0 := by
    simpa [u] using congrArg (LinearMap.toMatrix b c) hu
  rw [hz,Matrix.zero_mul,Matrix.mul_zero]

theorem conclude (lf : ∀ C, LocallyFinite C) : Specs.GeoVolumeTwo.RhOpen.equivalence := by
  apply equivalence_of_nonresonant (fun C => frame C (lf C) (finBasis ℂ _))
  exact fun C D => matrix_nonresonant (finBasis ℂ (core C)) (finBasis ℂ (core D))
end GeoVolumeTwo.RhOpen.Bands
namespace GeoVolumeTwo.RhOpen.Poles
open RH Model Polynomial
open scoped nonZeroDivisors

variable (e : EndPoint)

theorem nonzero : parameter e ≠ 0 := by
  cases e
  · exact nz
  · exact inv_ne_zero nz

theorem trans : Transcendental ℂ (parameter e) := by
  cases e
  · exact RatFunc.transcendental_X
  · exact fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)

theorem mem (p : ℂ[X]) : aeval (parameter e) p ∈ dvr e := ⟨p,1,by simp,by simp⟩
theorem t_mem : parameter e ∈ dvr e := by simpa using mem e X

theorem clearLaurent {x : K} (hx : x ∈ R) :
    ∃ (n : ℕ) (p : ℂ[X]), parameter e ^ n * x = aeval (parameter e) p := by
  let t := parameter e
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    have h : x = t ∨ x = t⁻¹ := by
      change x = Z ∨ x ∈ ({Z⁻¹} : Set K) at hx
      cases e <;> simp_all [t,parameter,or_comm]
    rcases h with rfl | rfl
    · exact ⟨0,X,by simp [t]⟩
    · exact ⟨1,1,by simp [t,nonzero]⟩
  | algebraMap a => exact ⟨0,Polynomial.C a,by simp⟩
  | add x y _ _ i j =>
    obtain ⟨n,p,hp⟩ := i
    obtain ⟨m,q,hq⟩ := j
    refine ⟨n+m,X^m*p+X^n*q,?_⟩
    simp only [map_add,map_mul,map_pow,aeval_X,← hp,← hq,pow_add]
    ring
  | mul x y _ _ i j =>
    obtain ⟨n,p,hp⟩ := i
    obtain ⟨m,q,hq⟩ := j
    refine ⟨n+m,p*q,?_⟩
    rw [map_mul,← hp,← hq,pow_add]; ring

theorem factor (q : ℂ[X]) (hq : q ≠ 0) :
    ∃ (n : ℕ) (p : ℂ[X]), q = X^n * p ∧ p.eval 0 ≠ 0 := by
  by_cases h : q.eval 0 = 0
  · obtain ⟨r,rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero q).trans h)
    have hr : r ≠ 0 := right_ne_zero_of_mul hq
    have lt : r.natDegree < (X*r).natDegree := by rw [natDegree_X_mul hr]; omega
    obtain ⟨n,p,hp,he⟩ := factor r hr
    exact ⟨n+1,p,by rw [hp,pow_succ',mul_assoc],he⟩
  · exact ⟨0,q,by simp,h⟩
termination_by q.natDegree

theorem clear (x : K) : ∃ n : ℕ, parameter e ^ n * x ∈ dvr e := by
  induction x using RatFunc.induction_on with
  | _ p q hq =>
    obtain ⟨n,a,ha⟩ := clearLaurent e (Bands.poly_mem p)
    obtain ⟨m,b,hb⟩ := clearLaurent e (Bands.poly_mem q)
    have hq' := (IsFractionRing.injective ℂ[X] K).ne hq
    rw [map_zero] at hq'
    have h : b ≠ 0 := by
      intro h
      rw [h,map_zero] at hb
      exact mul_ne_zero (pow_ne_zero _ (nonzero e)) hq' hb
    obtain ⟨l,r,rfl,hr⟩ := factor b h
    rw [map_mul,map_pow,aeval_X] at hb
    refine ⟨n+l, X^m*a,r,hr,?_⟩
    have hr' : aeval (parameter e) r ≠ 0 := right_ne_zero_of_mul
      (hb ▸ mul_ne_zero (pow_ne_zero _ (nonzero e)) hq' :
        parameter e ^ l * aeval (parameter e) r ≠ 0)
    rw [map_mul,map_pow,aeval_X,← ha,pow_add,← mul_div_assoc,div_eq_div_iff hq' hr']
    linear_combination - (parameter e ^ n * algebraMap ℂ[X] K p) * hb

theorem regular_poly {x : K} (hr : x ∈ R) (hd : x ∈ dvr e) :
    ∃ p : ℂ[X], x = aeval (parameter e) p := by
  obtain ⟨n,p,hp⟩ := clearLaurent e hr
  induction n generalizing p with
  | zero => exact ⟨p,by simpa using hp⟩
  | succ n ih =>
    have hx := (dvr e).mul_mem ((dvr e).pow_mem (t_mem e) n) hd
    obtain ⟨a,b,hb,hab⟩ := hx
    have hn : aeval (parameter e) b ≠ 0 :=
      (transcendental_iff_injective.mp (trans e)).ne (show b ≠ 0 from by
        intro h; simp [h] at hb) |>.trans_eq (map_zero _)
    rw [pow_succ',mul_assoc,hab,← mul_div_assoc,div_eq_iff hn] at hp
    have eq : X*a = p*b := by
      apply transcendental_iff_injective.mp (trans e)
      rw [map_mul,map_mul,aeval_X,hp]
    have h0 := congrArg (Polynomial.eval (0 : ℂ)) eq
    simp [hb] at h0
    obtain ⟨q,rfl⟩ := (X_dvd_iff (f := p)).mpr (by rw [coeff_zero_eq_eval_zero]; exact h0)
    refine ih q ?_
    apply mul_left_cancel₀ (nonzero e)
    rw [hab,← mul_div_assoc,div_eq_iff hn,hp,map_mul,aeval_X]

def sign : EndPoint → ℤ
  | .zero => 1
  | .infinity => -1

theorem powers (n : ℕ) : parameter e ^ n = Laurent.power (sign e * n) := by
  cases e <;> simp [parameter,sign,Laurent.power]

theorem shift_coeff (k j : ℤ) {x : K} (hx : x ∈ R) :
    Laurent.coeff (j+k) (Laurent.power j * x) = Laurent.coeff k x := by
  replace hx := Laurent.mem_span hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [show Laurent.power j * Laurent.power i = Laurent.power (j+i)
      from (zpow_add₀ nz j i).symm,Laurent.coeff_power,Laurent.coeff_power]; simp
  | zero => simp
  | add _ _ _ _ i j => rw [mul_add,map_add,map_add,i,j]
  | smul a _ _ i => rw [mul_smul_comm,map_smul,map_smul,i]

theorem coeff_bound (x : K) (hx : x ∈ R) (n : ℕ)
    (h : parameter e ^ n * x ∈ dvr e) (k : ℤ) (hk : sign e * k < -(n : ℤ)) :
    Laurent.coeff k x = 0 := by
  have hr : parameter e ^ n * x ∈ R := by rw [powers]; exact R.mul_mem (Laurent.power_mem _) hx
  obtain ⟨p,hp⟩ := regular_poly e hr h
  rw [← shift_coeff k (sign e * n) hx,← powers,hp]
  clear hp
  induction p using Polynomial.induction_on' with
  | add _ _ i j => rw [map_add,map_add,i,j,add_zero]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,powers,
      Laurent.coeff_const_mul,Laurent.coeff_power,ite_eq_right,mul_zero]
    cases e <;> simp [sign] at hk ⊢ <;> omega

theorem common {ι : Type} [Fintype ι] (a : ι → K) :
    ∃ n : ℕ, ∀ i, parameter e ^ n * a i ∈ dvr e := by
  choose f hf using fun i => clear e (a i)
  refine ⟨Finset.univ.sup f,fun i => ?_⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := f) (Finset.mem_univ i))
  rw [hm,add_comm,pow_add,mul_assoc]
  exact (dvr e).mul_mem ((dvr e).pow_mem (t_mem e) _) (hf i)
end GeoVolumeTwo.RhOpen.Poles
namespace GeoVolumeTwo.RhOpen.Bands
open RH Model Poles
open scoped nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
attribute [local instance] complexMod tower

variable (C : Conn)

theorem shift_lattice {e : EndPoint} {L : Set C.V}
    (hl : LogLattice C.toGenericConnection e L) (v : C.V) :
    ∃ m : ℕ, ∀ n : ℕ, parameter e ^ m • ((euler C)^n) v ∈ L := by
  have sm := linear_sections C (dvr e) L hl.1
  have hE (x : C.V) (hx : x ∈ L) : euler C x ∈ L := by
    have h := hl.2 _ hx
    cases e with
    | zero => exact h
    | infinity =>
      change -(euler C x) ∈ L at h
      simpa using sm.2.2 _ ((dvr .infinity).neg_mem (dvr _).one_mem) _ h
  obtain ⟨r,b,hb,h⟩ := hl.1
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (show v ∈ Submodule.span K (Set.range b) by rw [hb]; trivial)
  obtain ⟨m,hm⟩ := common e a
  refine ⟨m,?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero,Module.End.one_apply,← ha,Finset.smul_sum]
    exact (h _).mpr ⟨_,hm,by simp [mul_smul]⟩
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    let k := sign e * (m : ℤ)
    have he := euler_translate C k ((euler C ^ n) v)
    have hk (w : C.V) : translate C k w = parameter e ^ m • w := by
      rw [powers]
      rfl
    rw [hk,hk] at he
    rw [eq_sub_iff_add_eq.mpr he.symm]
    rw [sub_eq_add_neg]
    apply sm.2.1 _ (hE _ ih)
    have hx := sm.2.2 _ ((dvr e).neg_mem ((dvr e).algebraMap_mem (k : ℂ))) _ ih
    rw [neg_smul] at hx
    exact hx

theorem endpoint_bound (v : C.V) (e : EndPoint) (f : C.V →ₗ[K] K) :
    ∃ m : ℕ, ∀ n : ℕ, parameter e ^ m * f ((euler C^n) v) ∈ dvr e := by
  obtain ⟨L,hL⟩ := C.regular e
  obtain ⟨m,hm⟩ := shift_lattice C hL v
  obtain ⟨r,b,_,hb⟩ := hL.1
  obtain ⟨l,hl⟩ := common e (fun i => f (b i))
  refine ⟨l+m,fun n => ?_⟩
  obtain ⟨a,ha,h⟩ := (hb _).mp (hm n)
  rw [pow_add,mul_assoc,← smul_eq_mul (parameter e ^ m),← map_smul,h,map_sum,Finset.mul_sum]
  apply (dvr e).sum_mem
  intro i _
  rw [map_smul,smul_eq_mul,mul_left_comm]
  exact (dvr e).mul_mem (ha i) (hl i)

theorem integral_coord (f : C.V →ₗ[K] K) :
    ∃ g : C.V →ₗ[K] K, (∀ v ∈ sections C, g v ∈ R) ∧ ∀ v, g v = 0 → f v = 0 := by
  obtain ⟨r,b,_,hb⟩ := C.bundle
  obtain ⟨q,hq⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial ℂ)) (fun i => f (b i))
  let a := algebraMap (Polynomial ℂ) K q.val
  have ha : a ≠ 0 := (IsLocalization.map_units K q).ne_zero
  refine ⟨a • f, ?_, ?_⟩
  · intro v hv
    obtain ⟨c,hc,rfl⟩ := (hb _).mp hv
    rw [LinearMap.smul_apply,map_sum,Finset.smul_sum]
    apply R.sum_mem
    intro i _
    rw [map_smul,smul_comm a,smul_eq_mul]
    apply R.mul_mem (hc i)
    obtain ⟨p,hp⟩ := hq i
    rw [Algebra.smul_def] at hp
    rw [smul_eq_mul]; unfold a; rw [← hp]; exact poly_mem p
  · intro v h
    exact (mul_eq_zero.mp h).resolve_left ha

def cyclic (v : C.V) := Submodule.span ℂ (Set.range fun n : ℕ => (euler C^n) v)

theorem cyclic_stable (v : C.V) : ∀ x ∈ cyclic C v, euler C x ∈ cyclic C v := by
  suffices cyclic C v ≤ (cyclic C v).comap (euler C) from fun _ h => this h
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  exact Submodule.subset_span ⟨n+1,by dsimp only; rw [pow_succ',Module.End.mul_apply]⟩

theorem cyclic_sections (v : C.V) (hv : v ∈ sections C) : cyclic C v ≤ sections C := by
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    dsimp only
    rw [pow_succ',Module.End.mul_apply]
    exact sections_mul C Z (Algebra.subset_adjoin (by simp)) _ (C.stable _ ih)

theorem cyclic_bound (v : C.V) (e : EndPoint) (f : C.V →ₗ[K] K) :
    ∃ m : ℕ, ∀ x ∈ cyclic C v, parameter e ^ m * f x ∈ dvr e := by
  obtain ⟨m,hm⟩ := endpoint_bound C v e f
  refine ⟨m,fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨n,rfl⟩ := hy; exact hm n
  | zero => simp
  | add _ _ _ _ i j => rw [map_add,mul_add]; exact (dvr e).add_mem i j
  | smul a y _ i =>
    rw [← IsScalarTower.algebraMap_smul K a y,map_smul,smul_eq_mul,mul_left_comm]
    exact (dvr e).mul_mem ((dvr e).algebraMap_mem a) i

theorem cyclic_finite (v : C.V) (hv : v ∈ sections C) : FiniteDimensional ℂ (cyclic C v) := by
  classical
  have := C.finite
  let b := Module.finBasis K C.V
  choose g hg hz using fun i => integral_coord C (b.coord i)
  choose l hl using fun i => cyclic_bound C v .zero (g i)
  choose r hr using fun i => cyclic_bound C v .infinity (g i)
  let I := fun i => Set.Icc (-(l i : ℤ)) (r i : ℤ)
  let f : cyclic C v →ₗ[ℂ] (∀ i, I i → ℂ) := LinearMap.pi fun i => LinearMap.pi fun k =>
    (Laurent.coeff k.val).comp (((g i).restrictScalars ℂ).comp (cyclic C v).subtype)
  apply FiniteDimensional.of_injective f
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have h0 (i) (k : ℤ) : Laurent.coeff k (g i x.val) = 0 := by
    have h := hg i _ (cyclic_sections C v hv x.property)
    by_cases hk : k ∈ I i
    · exact congrFun (congrFun hx i) ⟨k,hk⟩
    simp only [I,Set.mem_Icc] at hk
    by_cases hle : k < -(l i : ℤ)
    · exact coeff_bound .zero _ h _ (hl i _ x.property) _ (by simpa [sign])
    · exact coeff_bound .infinity _ h _ (hr i _ x.property) _ (by simp [sign]; omega)
  change x = 0
  apply Subtype.ext
  apply b.repr.injective
  ext i
  change b.coord i x.val = b.coord i 0
  rw [map_zero]
  apply hz
  rw [Laurent.recover (hg i _ (cyclic_sections C v hv x.property)) (fun k _ => h0 i k),
    h0,map_zero]

theorem locallyFinite : LocallyFinite C := by
  intro v hv
  have := cyclic_finite C v hv
  let f : Module.End ℂ (cyclic C v) := (euler C).restrict (cyclic_stable C v)
  have h : (⊤ : Submodule ℂ (cyclic C v)) ≤
      (⨆ μ : ℂ, (euler C).maxGenEigenspace μ ⊓ sections C).comap (cyclic C v).subtype := by
    rw [← f.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro μ x hx
    have he := shift_gen f (euler C) (cyclic C v).subtype 0 (fun y => by simp; rfl) μ x hx
    rw [Int.cast_zero,add_zero] at he
    exact (le_iSup (fun t => (euler C).maxGenEigenspace t ⊓ sections C) μ)
      ⟨he,cyclic_sections C v hv x.property⟩
  have hmem : v ∈ cyclic C v := Submodule.subset_span ⟨0,by simp⟩
  exact h (show (⟨v,hmem⟩ : cyclic C v) ∈ ⊤ from trivial)

end GeoVolumeTwo.RhOpen.Bands

theorem GeoVolumeTwo.RhOpen.equivalence : Specs.GeoVolumeTwo.RhOpen.equivalence :=
  GeoVolumeTwo.RhOpen.Bands.conclude GeoVolumeTwo.RhOpen.Bands.locallyFinite
