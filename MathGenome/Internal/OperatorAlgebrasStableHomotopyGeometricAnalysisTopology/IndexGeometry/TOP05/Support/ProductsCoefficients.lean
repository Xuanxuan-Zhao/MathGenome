import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.HomologyCrossProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Comparison.DeRhamRing
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductsCoefficients
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.ShuffleModel
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

noncomputable section
open CategoryTheory HomologicalComplex Opposite
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.AlexanderWhitney
open P202Specs.CupProduct (Cochain tensorPairing)
universe u w v
namespace IndexGeometry.TOP05.ProductsCoefficients
open ProductSpec ScalarSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem tensorCompatibility : ScalarSpec.tensorCompatibility.{u,w,v} := by
  intro R _ A B _ _ M N _ _ _ _ e f x y
  rfl

variable (R : Type u) [CommRing R] {X Y : TopCat.{w}} {p q n : ℕ}

theorem tensor_boundary (z : WithCoeff X (n+1) R) :
    tensorEquiv ℤ R X n (bd X R n z) =
      boundary R R X n (tensorEquiv ℤ R X (n+1) z) := by
  refine (P202.SingularChains.tensorEquiv_boundary ℤ R X n z).trans ?_
  generalize tensorEquiv ℤ R X (n+1) z = y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single s r => rw [P202.SingularChains.boundary_single, P202.SingularChains.boundary_single]

theorem tensor_map (f : X ⟶ Y) (z : WithCoeff X n R) :
    tensorEquiv ℤ R Y n (pushChain f R n z) =
      ((chainMap R R f).f n).hom (tensorEquiv ℤ R X n z) := by
  refine (P202.SingularChains.tensorEquiv_natural ℤ R f n z).trans ?_
  generalize tensorEquiv ℤ R X n z = y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single s r => rw [P202.SingularChains.chainMap_single, P202.SingularChains.chainMap_single]

def extendCo (a : Co X n R) : Cochain R X n :=
  (Finsupp.basisSingleOne : Module.Basis (Simplex X n) R (Chains R X n)).constr R
    (fun s => a (Finsupp.single s 1))

@[simp] lemma extend_single (a : Co X n R) (s : Simplex X n) :
    extendCo R a (Finsupp.single s 1) = a (Finsupp.single s 1) := by
  let b : Module.Basis (Simplex X n) R (Chains R X n) := Finsupp.basisSingleOne
  exact b.constr_basis R (fun t => a (Finsupp.single t 1)) s

def coEquiv (X : TopCat.{w}) (n : ℕ) : Co X n R ≃+ Cochain R X n where
  toFun := extendCo R
  invFun a := (Finsupp.basisSingleOne : Module.Basis (Simplex X n) ℤ
    (Chains ℤ X n)).constr ℤ (fun s => a (Finsupp.single s 1))
  left_inv a := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X n)).ext
    intro s
    rw [Module.Basis.constr_basis]
    simp only [Finsupp.coe_basisSingleOne, extend_single]
  right_inv a := by
    apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R X n)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne, extend_single]
    exact (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X n)).constr_basis ℤ
      (fun t => a (Finsupp.single t 1)) s
  map_add' a b := by
    apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R X n)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne, LinearMap.add_apply, extend_single]

lemma extend_cup (a : Co X p R) (b : Co X q R) :
    extendCo R (cup (times R) rfl a b) =
      JointGeometry.Homology.Specs.cochainCup R X p q (extendCo R a) (extendCo R b) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R X (p+q))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, extend_single,
    JointGeometry.Homology.Specs.cochainCup, P202.CupProduct.cup_single, one_mul]
  change TensorProduct.lift (times R) (TensorProduct.map a b
    (P202Specs.CupProduct.chainDiagonal ℤ X (p+q) (Finsupp.single s 1) ⟨(p,q),rfl⟩)) = _
  rw [P202.CupProduct.chainDiagonal_single, one_smul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul]
  rfl

lemma extend_cross (a : Co X p R) (b : Co Y q R) (z : Chains R (productSpace X Y) (p+q)) :
    extendCo R (cross (times R) rfl a b) z =
      tensorPairing R (extendCo R a) (extendCo R b)
        (aw R X Y (p+q) z ⟨(p,q),rfl⟩) := by
  suffices h : extendCo R (cross (times R) rfl a b) =
      (tensorPairing R (extendCo R a) (extendCo R b)).comp
        ((LinearMap.proj (⟨(p,q),rfl⟩ : Diagonal (p+q))).comp (aw R X Y (p+q))) from
    DFunLike.congr_fun h z
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R _ (p+q))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, extend_single, cross, LinearMap.comp_apply,
    LinearMap.proj_apply, P202.AlexanderWhitney.formula, one_smul, awComponent,
    TensorProduct.map_tmul, TensorProduct.lift.tmul, P202.CupProduct.tensorPairing_tmul]
  rfl

theorem inverse_single (s : Simplex X n) (r : R) :
    (tensorEquiv ℤ R X n).symm (Finsupp.single s r) =
      Finsupp.single s 1 ⊗ₜ[ℤ] r := by
  apply (tensorEquiv ℤ R X n).injective
  rw [LinearEquiv.apply_symm_apply, P202.SingularChains.tensorEquiv_single, one_smul]

theorem tensor_shuffle (x : WithCoeff X p R) (y : WithCoeff Y q R) :
    tensorEquiv ℤ R (productSpace X Y) (p+q) (shufflePair (times R) rfl x y) =
      JointGeometry.Homology.Specs.shuffle R X Y p q
        (tensorEquiv ℤ R X p x ⊗ₜ[R] tensorEquiv ℤ R Y q y) := by
  obtain ⟨u,rfl⟩ := (tensorEquiv ℤ R X p).symm.surjective x
  obtain ⟨v,rfl⟩ := (tensorEquiv ℤ R Y q).symm.surjective y
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb, TensorProduct.add_tmul, map_add]
  | single s r =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, map_add, ha, hb, TensorProduct.tmul_add, map_add]
    | single t l =>
      rw [inverse_single, inverse_single]
      change tensorEquiv ℤ R _ _ (P202.ShuffleModel.shuffleComponent ℤ X Y p q
        (Finsupp.single s 1 ⊗ₜ[ℤ] Finsupp.single t 1) ⊗ₜ[ℤ] (r*l)) =
        P202.ShuffleModel.shuffleComponent R X Y p q _
      rw [P202.ShuffleModel.component_basis, P202.ShuffleModel.component_formula]
      simp only [P202Specs.ShuffleModel.shuffleGenerator, TensorProduct.sum_tmul,
        map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_comm (r*l)]
      simp [P202.SingularChains.tensorEquiv_single, zsmul_eq_mul]

theorem extend_eval (a : Co X n R) (x : Chains ℤ X n) (r : R) :
    extendCo R a (tensorEquiv ℤ R X n (x ⊗ₜ[ℤ] r)) = a x * r := by
  suffices h : (extendCo R a |>.restrictScalars ℤ).comp
      ((tensorEquiv ℤ R X n).toLinearMap.comp (TensorProduct.mk ℤ _ R |>.flip r)) =
      ((times R).flip r).comp a from DFunLike.congr_fun h x
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X n)).ext
  intro s
  change extendCo R a (tensorEquiv ℤ R X n (Finsupp.single s 1 ⊗ₜ[ℤ] r)) =
    a (Finsupp.single s 1) * r
  rw [P202.SingularChains.tensorEquiv_single, one_smul,
    show Finsupp.single s r = r • Finsupp.single s (1 : R) by simp,
    map_smul, extend_single, smul_eq_mul, mul_comm]

theorem extend_pull (f : X ⟶ Y) (a : Co Y n R) :
    extendCo R (pull f a) = (extendCo R a).comp ((chainMap R R f).f n).hom := by
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R X n)).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, extend_single, pull, LinearMap.comp_apply]
  erw [P202.SingularChains.chainMap_single ℤ ℤ f n s 1, P202.SingularChains.chainMap_single R R f n s 1, extend_single]

theorem extend_d (a : Co X n R) :
    extendCo R (d a) = (extendCo R a).comp (boundary R R X n) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R X (n+1))).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, extend_single, ProductSpec.d, LinearMap.comp_apply]
  erw [P202.SingularChains.boundary_single ℤ ℤ X n s 1, P202.SingularChains.boundary_single R R X n s 1]
  simp only [map_sum, map_zsmul, extend_single]

/-- Additive descent along two quotient presentations with corresponding kernels. -/
theorem descend {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] (e : A ≃+ B)
    (f : A →+ C) (g : B →+ D) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a, f a = 0 ↔ g (e a) = 0) :
    ∃ E : C ≃+ D, ∀ a, E (f a) = g (e a) := by
  have eq (x y : A) : f x = f y ↔ g (e x) = g (e y) := by
    simpa only [map_sub, sub_eq_zero] using h (x-y)
  choose s hs using hf
  let F : C →+ D := {
    toFun := fun c => g (e (s c))
    map_zero' := (h _).mp (hs 0)
    map_add' := by
      intro c d
      rw [← map_add, ← map_add, ← eq, hs, map_add, hs, hs] }
  have hh (a : A) : F (f a) = g (e a) := (eq _ _).mp (hs (f a))
  have hb : Function.Bijective F := by
    constructor
    · intro c d he
      exact (hs c).symm.trans (((eq _ _).mpr he).trans (hs d))
    · intro d
      obtain ⟨b,rfl⟩ := hg d
      obtain ⟨a,rfl⟩ := e.surjective b
      exact ⟨f a, hh a⟩
  exact ⟨AddEquiv.ofBijective F hb,hh⟩

section
variable {c : ComplexShape ℤ} {K : HomologicalComplex (ModuleCat.{v} ℤ) c}
  {L : HomologicalComplex (ModuleCat.{w} R) c}

theorem homologyTransport (e : ∀ i, K.X i ≃+ L.X i)
    (hd : ∀ i j x, e j (K.d i j x) = L.d i j (e i x)) (i : ℤ) :
    ∃ E : K.homology i ≃+ L.homology i, ∀ x : K.cycles i,
      ∃ y : L.cycles i, L.iCycles i y = e i (K.iCycles i x) ∧
        E (K.homologyπ i x) = L.homologyπ i y := by
  let Z := (K.sc i).g.hom.ker
  let W := (L.sc i).g.hom.ker
  have hz (x : K.X i) : x ∈ Z ↔ e i x ∈ W := by
    change K.d i (c.next i) x = 0 ↔ L.d i (c.next i) (e i x) = 0
    rw [← hd, map_eq_zero_iff _ (e _).injective]
  let z : Z ≃+ W := {
    toFun := fun x => ⟨e i x.val, (hz _).mp x.property⟩
    invFun := fun y => ⟨(e i).symm y.val, (hz _).mpr (by rw [AddEquiv.apply_symm_apply]; exact y.property)⟩
    left_inv := fun x => Subtype.ext ((e i).symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext ((e i).apply_symm_apply y.val)
    map_add' := fun x y => Subtype.ext (map_add (e i) x.val y.val) }
  let a := (K.sc i).moduleCatCyclesIso.toLinearEquiv.toAddEquiv
  let b := (L.sc i).moduleCatCyclesIso.toLinearEquiv.toAddEquiv
  let t : K.cycles i ≃+ L.cycles i := (a.trans z).trans b.symm
  have ht (x : K.cycles i) : L.iCycles i (t x) = e i (K.iCycles i x) := by
    refine (congrArg (fun f => f (z (a x))) (L.sc i).moduleCatCyclesIso_inv_iCycles).trans ?_
    exact congrArg (e i) (congrArg (fun f => f x) (K.sc i).moduleCatCyclesIso_hom_i)
  have hk (x : K.cycles i) : K.homologyπ i x = 0 ↔ L.homologyπ i (t x) = 0 := by
    rw [show K.homologyπ i x = 0 ↔ ∃ y, K.d (c.prev i) i y = K.iCycles i x from
          P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (K.sc i) x,
        show L.homologyπ i (t x) = 0 ↔ ∃ y, L.d (c.prev i) i y = L.iCycles i (t x) from
          P202.CupProduct.shortComplex_homologyπ_eq_zero_iff R (L.sc i) (t x), ht]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨e _ y, (hd _ _ y).symm.trans (congrArg (e i) hy)⟩
    · rintro ⟨y, hy⟩
      obtain ⟨z,rfl⟩ := (e _).surjective y
      exact ⟨z, (e i).injective ((hd _ _ z).trans hy)⟩
  obtain ⟨E,hE⟩ := descend t (K.homologyπ i).hom.toAddMonoidHom
    (L.homologyπ i).hom.toAddMonoidHom
    ((ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance)
    ((ModuleCat.epi_iff_surjective (L.homologyπ i)).mp inferInstance) hk
  exact ⟨E, fun x => ⟨t x, ht x, hE x⟩⟩
end

section
variable {A : Type w} [AddCommGroup A] [Module ℤ A] {B : Type v} [AddCommGroup B] [Module R B]
    (e : (A ⊗[ℤ] R) ≃+ B)
    (hs : ∀ (x : A) (r : R), e (x ⊗ₜ[ℤ] r) = r • e (x ⊗ₜ[ℤ] 1))

include hs in
theorem dualTransport :
    ∃ E : (A →ₗ[ℤ] R) ≃+ (B →ₗ[R] R), ∀ a x r, E a (e (x ⊗ₜ[ℤ] r)) = a x * r := by
  let eval (a : A →ₗ[ℤ] R) := TensorProduct.lift ((times R).comp a)
  have sc (a : A →ₗ[ℤ] R) (r : R) (y : A ⊗[ℤ] R) :
      eval a (e.symm (r • e y)) = r • eval a y := by
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, smul_add, map_add, map_add, hx, hy, map_add, smul_add]
    | tmul x t =>
      rw [hs, ← mul_smul, ← hs, AddEquiv.symm_apply_apply]
      change a x * (r*t) = r * (a x * t)
      exact mul_left_comm _ _ _
  let F : (A →ₗ[ℤ] R) →+ (B →ₗ[R] R) := {
    toFun := fun a => {
      toFun := fun y => eval a (e.symm y)
      map_add' := by intros; rw [map_add,map_add]
      map_smul' := by
        intro r y
        obtain ⟨x,rfl⟩ := e.surjective y
        rw [AddEquiv.symm_apply_apply]
        exact sc a r x }
    map_zero' := by
      ext y
      change eval 0 (e.symm y) = 0
      generalize e.symm y = z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add,hx,hy,add_zero]
      | tmul x r => change (0 : R) * r = 0; exact zero_mul _
    map_add' := by
      intro a b
      ext y
      change eval (a+b) (e.symm y) = eval a (e.symm y) + eval b (e.symm y)
      generalize e.symm y = z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add,hx,hy,map_add,map_add,add_add_add_comm]
      | tmul x r => exact add_mul (a x) (b x) r }
  have hf (a : A →ₗ[ℤ] R) (x : A) (r : R) : F a (e (x ⊗ₜ[ℤ] r)) = a x * r := by
    change eval a (e.symm (e _)) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  have hb : Function.Bijective F := by
    constructor
    · intro a b h
      ext x
      simpa only [hf,mul_one] using DFunLike.congr_fun h (e (x ⊗ₜ[ℤ] 1))
    · intro b
      let a : A →ₗ[ℤ] R := {
        toFun := fun x => b (e (x ⊗ₜ[ℤ] 1))
        map_add' := by intros; rw [TensorProduct.add_tmul,map_add,map_add]
        map_smul' := by
          intro r x
          let g : A →+ R := {
            toFun := fun y => b (e (y ⊗ₜ[ℤ] 1))
            map_add' := by intros; rw [TensorProduct.add_tmul,map_add,map_add]
            map_zero' := by simp }
          have h := map_intCast_smul g ℤ ℤ r x
          rw [Int.cast_id] at h
          exact h }
      refine ⟨a, ?_⟩
      ext y
      obtain ⟨z,rfl⟩ := e.surjective y
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | tmul x t =>
        rw [hf, hs, map_smul, smul_eq_mul, mul_comm]
        rfl
  exact ⟨AddEquiv.ofBijective F hb, hf⟩
end

section
variable {K : OrdinarySpec.Ch.{w}} {L : Native.{u,w} R}

theorem makeModel
    (e : ∀ i, (K.X i ⊗[ℤ] R) ≃+ L.X i)
    (hs : ∀ i (x : K.X i) (r : R), e i (x ⊗ₜ[ℤ] r) = r • e i (x ⊗ₜ[ℤ] 1))
    (hd : ∀ i j x, e j ((K.d i j).hom.rTensor R x) = L.d i j (e i x)) :
    ∃ m : Model R K L, ∀ i x, m.chain i x = e i x := by
  choose E he using fun i => dualTransport R (A := K.X i) (B := L.X i) (e i) (hs i)
  have hd' (i j : ℤ) (a : K.X i →ₗ[ℤ] R) :
      E j (a.comp (K.d j i).hom) = (E i a).comp (L.d j i).hom := by
    ext y
    obtain ⟨z,rfl⟩ := (e j).surjective y
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul x r =>
      rw [he, LinearMap.comp_apply]
      change _ = E i a (L.d j i (e j (x ⊗ₜ[ℤ] r)))
      rw [← hd, LinearMap.rTensor_tmul, he]
  choose H hH using homologyTransport R (K := Chains.tensorChains K R) (L := L) e hd
  choose C hC using homologyTransport R (K := Chains.homCochains K R) (L := dual R L) E hd'
  refine ⟨⟨e, E, H, C, hd, hd', he, hH, hC, ?_⟩, fun i x => rfl⟩
  intro i a x
  obtain ⟨b,hb,hb'⟩ := hC i a
  obtain ⟨y,hy,hy'⟩ := hH i x
  rw [hb',hy',P202.DeRhamRing.evaluation_cycles, hb, hy]
  suffices h : ∀ (f : K.X i →ₗ[ℤ] R) (z : K.X i ⊗[ℤ] R),
      E i f (e i z) = TensorProduct.lift ((times R).comp f) z from h _ _
  intro f z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x r => exact he i f x r
end

abbrev O (X : TopCat.{w}) := ordinaryComplex R R X

attribute [local instance 2000] TensorProduct.instModule
private def additive {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B] (e : A ≃ₗ[ℤ] B) := e.toAddEquiv
def absolute (X : TopCat.{w}) : ∀ i : ℤ, ((O ℤ X).X i ⊗[ℤ] R) ≃+ (O R X).X i
  | .ofNat n =>
    (additive (LinearEquiv.rTensor R (ordinaryNonnegativeIso ℤ ℤ X n).toLinearEquiv)).trans
      ((additive (tensorEquiv ℤ R X n)).trans
        (ordinaryNonnegativeIso R R X n).symm.toLinearEquiv.toAddEquiv)
  | .negSucc n => by
    haveI : Subsingleton ((O ℤ X).X (.negSucc n)) :=
      ModuleCat.subsingleton_of_isZero (P202.SingularChains.ordinary_negative_chains ℤ ℤ X _ (by omega))
    haveI : Subsingleton ((O R X).X (.negSucc n)) :=
      ModuleCat.subsingleton_of_isZero (P202.SingularChains.ordinary_negative_chains R R X _ (by omega))
    letI : Unique ((O R X).X (.negSucc n)) := uniqueOfSubsingleton 0
    exact AddEquiv.ofUnique

lemma abs_tmul (x : Chains ℤ X n) (r : R) :
    absolute R X n ((ordinaryNonnegativeIso ℤ ℤ X n).inv x ⊗ₜ[ℤ] r) =
    (ordinaryNonnegativeIso R R X n).inv (tensorEquiv ℤ R X n (x ⊗ₜ[ℤ] r)) := by
  change (ordinaryNonnegativeIso R R X n).inv (tensorEquiv ℤ R X n
    ((ordinaryNonnegativeIso ℤ ℤ X n).hom ((ordinaryNonnegativeIso ℤ ℤ X n).inv x) ⊗ₜ[ℤ] r)) = _
  rw [Iso.inv_hom_id_apply]

lemma abs_scalar (X : TopCat.{w}) (i : ℤ) (x : (O ℤ X).X i) (r : R) :
    absolute R X i (x ⊗ₜ[ℤ] r) = r • absolute R X i (x ⊗ₜ[ℤ] 1) := by
  obtain hi | hi := lt_or_ge i 0
  · have := ModuleCat.subsingleton_of_isZero (P202.SingularChains.ordinary_negative_chains R R X i hi)
    exact Subsingleton.elim _ _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨y,rfl⟩ := (ordinaryNonnegativeIso ℤ ℤ X n).symm.toLinearEquiv.surjective x
  change absolute R X n ((ordinaryNonnegativeIso ℤ ℤ X n).inv y ⊗ₜ[ℤ] r) =
    r • absolute R X n ((ordinaryNonnegativeIso ℤ ℤ X n).inv y ⊗ₜ[ℤ] 1)
  rw [abs_tmul, abs_tmul, ← map_smul]
  apply congrArg
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add,
      smul_add, ha, hb]
  | single s t =>
    rw [P202.SingularChains.tensorEquiv_single, P202.SingularChains.tensorEquiv_single,
      Finsupp.smul_single, smul_comm r, smul_eq_mul, mul_one]

lemma ordinary_d_inv (x : Chains R X (n+1)) :
    (O R X).d ((n+1 : ℕ) : ℤ) n ((ordinaryNonnegativeIso R R X (n+1)).inv x) =
      (ordinaryNonnegativeIso R R X n).inv (boundary R R X n x) := by
  apply (ordinaryNonnegativeIso R R X n).toLinearEquiv.injective
  change (ordinaryNonnegativeIso R R X n).hom _ =
    (ordinaryNonnegativeIso R R X n).hom ((ordinaryNonnegativeIso R R X n).inv _)
  rw [Iso.inv_hom_id_apply]
  exact congrArg (fun f => f x) (P202.SingularChains.ordinary_boundary R R X n)

lemma abs_d (X : TopCat.{w}) (i j : ℤ) (z : (O ℤ X).X i ⊗[ℤ] R) :
    absolute R X j (((O ℤ X).d i j).hom.rTensor R z) =
      (O R X).d i j (absolute R X i z) := by
  by_cases h : (ComplexShape.down ℤ).Rel i j
  · obtain hj | hj := lt_or_ge j 0
    · have := ModuleCat.subsingleton_of_isZero (P202.SingularChains.ordinary_negative_chains R R X j hj)
      exact Subsingleton.elim _ _
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hi : i = ((n+1 : ℕ) : ℤ) := by simp at h; omega
    subst i
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul x r =>
      obtain ⟨y,rfl⟩ := (ordinaryNonnegativeIso ℤ ℤ X (n+1)).symm.toLinearEquiv.surjective x
      rw [LinearMap.rTensor_tmul]
      change absolute R X n ((O ℤ X).d _ _ ((ordinaryNonnegativeIso ℤ ℤ X (n+1)).inv y) ⊗ₜ[ℤ] r) =
        (O R X).d _ _ (absolute R X _ ((ordinaryNonnegativeIso ℤ ℤ X (n+1)).inv y ⊗ₜ[ℤ] r))
      rw [ordinary_d_inv, abs_tmul, abs_tmul, ordinary_d_inv]
      exact congrArg (ordinaryNonnegativeIso R R X n).inv (tensor_boundary R (X := X)
        (n := n) (y ⊗ₜ[ℤ] r))
  · rw [(O ℤ X).shape i j h, (O R X).shape i j h, ModuleCat.hom_zero, LinearMap.rTensor_zero,
      LinearMap.zero_apply, map_zero]
    rfl

lemma abs_inv_map (f : X ⟶ Y) (n : ℕ) (a : Chains R X n) :
        ((ordinaryFunctor R R).map f).f n ((ordinaryNonnegativeIso R R X n).inv a) =
          (ordinaryNonnegativeIso R R Y n).inv (((chainMap R R f).f n).hom a) :=
      congrArg (fun k => k a) (P202.ThomClass.ordinaryNonnegativeIso_inv_natural R f n)

lemma abs_map (f : X ⟶ Y) (i : ℤ) (z : (O ℤ X).X i ⊗[ℤ] R) :
    absolute R Y i ((((ordinaryFunctor ℤ ℤ).map f).f i).hom.rTensor R z) =
      ((ordinaryFunctor R R).map f).f i (absolute R X i z) := by
  obtain hi | hi := lt_or_ge i 0
  · have := ModuleCat.subsingleton_of_isZero (P202.SingularChains.ordinary_negative_chains R R Y i hi)
    exact Subsingleton.elim _ _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x r =>
    obtain ⟨y,rfl⟩ := (ordinaryNonnegativeIso ℤ ℤ X n).symm.toLinearEquiv.surjective x
    rw [LinearMap.rTensor_tmul]
    change absolute R Y n (((ordinaryFunctor ℤ ℤ).map f).f n
      ((ordinaryNonnegativeIso ℤ ℤ X n).inv y) ⊗ₜ[ℤ] r) =
      ((ordinaryFunctor R R).map f).f n (absolute R X n
        ((ordinaryNonnegativeIso ℤ ℤ X n).inv y ⊗ₜ[ℤ] r))
    rw [abs_inv_map ℤ f n y, abs_tmul R (X := Y) (n := n), abs_tmul R y, abs_inv_map R f n]
    exact congrArg (ordinaryNonnegativeIso R R Y n).inv (tensor_map R f (y ⊗ₜ[ℤ] r))

abbrev proj (P : Pair.{w}) (i : ℤ) := ((projection (ordinaryFunctor R R) P).f i).hom
abbrev incl (P : Pair.{w}) (i : ℤ) := ((inclusion (ordinaryFunctor R R) P).f i).hom
abbrev πt (P : Pair.{w}) (i : ℤ) := (proj ℤ P i).rTensor R

theorem proj_surj (P : Pair.{w}) (i : ℤ) : Function.Surjective (proj R P i) :=
  (ModuleCat.epi_iff_surjective ((projection (ordinaryFunctor R R) P).f i)).mp inferInstance

theorem proj_exact (P : Pair.{w}) (i : ℤ) : Function.Exact (incl R P i) (proj R P i) := by
  have hk : (incl R P i).range = (proj R P i).ker :=
    ((ShortComplex.cokernelSequence_exact (inclusion (ordinaryFunctor R R) P)).map
        (HomologicalComplex.eval _ _ i)).moduleCat_range_eq_ker
  intro x
  change proj R P i x = 0 ↔ x ∈ (incl R P i).range
  rw [hk, LinearMap.mem_ker]

theorem rel_equiv (P : Pair.{w}) (i : ℤ) :
    ∃ E : ((Chains.integralChains P).X i ⊗[ℤ] R) ≃+ (ordinary R R P).X i,
      ∀ x, E (πt R P i x) = proj R P i (absolute R P.space i x) := by
  refine descend (absolute R P.space i) (πt R P i).toAddMonoidHom
    (proj R P i).toAddMonoidHom (LinearMap.rTensor_surjective R (proj_surj ℤ P i))
    (proj_surj R P i) ?_
  intro x
  change πt R P i x = 0 ↔ proj R P i (absolute R P.space i x) = 0
  refine (rTensor_exact R (proj_exact ℤ P i) (proj_surj ℤ P i) x).trans
    (Iff.trans ?_ (proj_exact R P i _).symm)
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_, (abs_map R P.inclusion i z).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (absolute R _ i).surjective y
    exact ⟨z, (absolute R P.space i).injective ((abs_map R P.inclusion i z).trans hy)⟩

def relative (P : Pair.{w}) (i : ℤ) := (rel_equiv R P i).choose

lemma rel_tmul (P : Pair.{w}) (i : ℤ) (x : (O ℤ P.space).X i) (r : R) :
    relative R P i (proj ℤ P i x ⊗ₜ[ℤ] r) =
      proj R P i (absolute R P.space i (x ⊗ₜ[ℤ] r)) :=
  (rel_equiv R P i).choose_spec (x ⊗ₜ[ℤ] r)

lemma rel_scalar (P : Pair.{w}) (i : ℤ) (x : (Chains.integralChains P).X i) (r : R) :
    relative R P i (x ⊗ₜ[ℤ] r) = r • relative R P i (x ⊗ₜ[ℤ] 1) := by
  obtain ⟨y,rfl⟩ := proj_surj ℤ P i x
  rw [rel_tmul, rel_tmul, abs_scalar, map_smul]

lemma proj_d (P : Pair.{w}) (i j : ℤ) (x : (O R P.space).X i) :
    ((ordinary R R P).d i j).hom (proj R P i x) =
      proj R P j (((O R P.space).d i j).hom x) :=
  congrArg (fun f => f x) ((projection (ordinaryFunctor R R) P).comm i j)

lemma rel_d (P : Pair.{w}) (i j : ℤ) (z : (Chains.integralChains P).X i ⊗[ℤ] R) :
    relative R P j (((ordinary ℤ ℤ P).d i j).hom.rTensor R z) =
      (ordinary R R P).d i j (relative R P i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x r =>
    obtain ⟨y,rfl⟩ := proj_surj ℤ P i x
    erw [LinearMap.rTensor_tmul, proj_d, rel_tmul, rel_tmul]
    refine (congrArg (proj R P j) (abs_d R P.space i j (y ⊗ₜ[ℤ] r))).trans ?_
    exact (proj_d R P i j _).symm

lemma proj_map {P Q : Pair.{w}} (f : P ⟶ Q) (i : ℤ) (x : (O R P.space).X i) :
    ((relativeMap (ordinaryFunctor R R) f).f i).hom (proj R P i x) =
      proj R Q i ((((ordinaryFunctor R R).map f.map).f i).hom x) :=
  congrArg (fun g => g.f i x) (projection_map (ordinaryFunctor R R) f)

lemma rel_map {P Q : Pair.{w}} (f : P ⟶ Q) (i : ℤ) (z : (Chains.integralChains P).X i ⊗[ℤ] R) :
    relative R Q i (((relativeMap (ordinaryFunctor ℤ ℤ) f).f i).hom.rTensor R z) =
      (relativeMap (ordinaryFunctor R R) f).f i (relative R P i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x r =>
    obtain ⟨y,rfl⟩ := proj_surj ℤ P i x
    erw [LinearMap.rTensor_tmul, proj_map, rel_tmul, rel_tmul]
    refine (congrArg (proj R Q i) (abs_map R f.map i (y ⊗ₜ[ℤ] r))).trans ?_
    exact (proj_map R f i _).symm

theorem transport_natural {c : ComplexShape ℤ}
    {K K' : HomologicalComplex (ModuleCat.{v} ℤ) c}
    {L L' : HomologicalComplex (ModuleCat.{w} R) c}
    (f : K ⟶ K') (g : L ⟶ L') (i : ℤ) (e : K.X i ≃+ L.X i)
    (e' : K'.X i ≃+ L'.X i) (E : K.homology i ≃+ L.homology i)
    (E' : K'.homology i ≃+ L'.homology i)
    (he : ∀ x : K.cycles i, ∃ y : L.cycles i,
      L.iCycles i y = e (K.iCycles i x) ∧ E (K.homologyπ i x) = L.homologyπ i y)
    (he' : ∀ x : K'.cycles i, ∃ y : L'.cycles i,
      L'.iCycles i y = e' (K'.iCycles i x) ∧ E' (K'.homologyπ i x) = L'.homologyπ i y)
    (h : ∀ x, e' (f.f i x) = g.f i (e x)) (a) :
    E' (homologyMap f i a) = homologyMap g i (E a) := by
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance a
  obtain ⟨y,hy,ha⟩ := he x
  obtain ⟨z,hz,hb⟩ := he' (cyclesMap f i x)
  have hxy : z = cyclesMap g i y := by
    apply (ModuleCat.mono_iff_injective (L'.iCycles i)).mp inferInstance
    refine hz.trans ?_
    have hf : K'.iCycles i (cyclesMap f i x) = f.f i (K.iCycles i x) :=
      congrArg (fun k => k x) (cyclesMap_i f i)
    rw [hf,h,← hy]
    exact (congrArg (fun k => k y) (cyclesMap_i g i)).symm
  have hf : homologyMap f i (K.homologyπ i x) = K'.homologyπ i (cyclesMap f i x) :=
    congrArg (fun k => k x) (homologyπ_naturality f i)
  rw [hf,hb,hxy,ha]
  exact (congrArg (fun k => k y) (homologyπ_naturality g i)).symm

theorem natural_of_chain {K K' : OrdinarySpec.Ch.{w}} {L L' : Native.{u,w} R}
    (e : Model R K L) (e' : Model R K' L') (f : K ⟶ K') (g : L ⟶ L')
    (h : ∀ i x, e'.chain i ((push R f).f i x) = g.f i (e.chain i x)) :
    Natural R e e' f g := by
  intro i
  refine ⟨h i, transport_natural R (push R f) g i _ _ _ _ (e.cycles i) (e'.cycles i) (h i),
    transport_natural R ((OrdinarySpec.contra R).map f.op)
      ((P202Specs.CohomologyPairs.dualComplexFunctor R R (ComplexShape.down ℤ)).map g.op)
      i _ _ _ _ (e'.cocycles i) (e.cocycles i) ?_⟩
  intro a
  let b : K'.X i →ₗ[ℤ] R := a
  change (show L.X i →ₗ[R] R from e.cochain i (b.comp (f.f i).hom)) =
    (show L'.X i →ₗ[R] R from e'.cochain i a).comp (g.f i).hom
  ext y
  obtain ⟨z,rfl⟩ := (e.chain i).surjective y
  change K.X i ⊗[ℤ] R at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x r =>
    rw [e.pure, LinearMap.comp_apply]
    change _ = (show L'.X i →ₗ[R] R from e'.cochain i a) (g.f i (e.chain i (x ⊗ₜ[ℤ] r)))
    rw [← h]
    exact (e'.pure i a (f.f i x) r).symm

open P202Specs.RelativeCupProduct
open P202Specs.CohomologyPairs (relativeCochains)
open Top03.Products.Expected (productSubspaces fstPairMap sndPairMap)
abbrev sp (P : TwoSubspaces.{w}) (i : ℤ) := ((sumProjection R P).f i).hom
abbrev si (P : TwoSubspaces.{w}) (i : ℤ) := ((sumInclusion R P).f i).hom

lemma sp_surj (P : TwoSubspaces.{w}) (i : ℤ) : Function.Surjective (sp R P i) :=
  (ModuleCat.epi_iff_surjective ((sumProjection R P).f i)).mp inferInstance

lemma sp_exact (P : TwoSubspaces.{w}) (i : ℤ) : Function.Exact (si R P i) (sp R P i) := by
  have hk : (si R P i).range = (sp R P i).ker :=
    ((ShortComplex.cokernelSequence_exact (sumInclusion R P)).map
        (HomologicalComplex.eval _ _ i)).moduleCat_range_eq_ker
  intro x
  change sp R P i x = 0 ↔ x ∈ (si R P i).range
  rw [hk, LinearMap.mem_ker]

lemma sp_zero (P : TwoSubspaces.{w}) (i : ℤ) (x : (O R P.space).X i) :
    sp R P i x = 0 ↔ ∃ a b, incl R P.leftPair i a + incl R P.rightPair i b = x := by
  rw [sp_exact]
  change x ∈ (si R P i).range ↔ _
  erw [P202.RelativeCupProduct.range_biprod_desc_f, Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,h⟩
    exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,h⟩

abbrev spt (P : TwoSubspaces.{w}) (i : ℤ) := (sp ℤ P i).rTensor R

lemma spt_zero (P : TwoSubspaces.{w}) (i : ℤ) (x : (O ℤ P.space).X i ⊗[ℤ] R) :
    spt R P i x = 0 ↔ ∃ a b, (incl ℤ P.leftPair i).rTensor R a +
      (incl ℤ P.rightPair i).rTensor R b = x := by
  constructor
  · intro h
    obtain ⟨z,rfl⟩ := (rTensor_exact R (sp_exact ℤ P i) (sp_surj ℤ P i) x).mp h
    clear h
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨a,b,hx⟩ := hx
      obtain ⟨c,d,hy⟩ := hy
      exact ⟨a+c,b+d,by rw [map_add,map_add,map_add,add_add_add_comm, hx,hy]⟩
    | tmul y r =>
      obtain ⟨a,b,he⟩ := (sp_zero ℤ P i _).mp ((sp_exact ℤ P i _).mpr ⟨y,rfl⟩)
      exact ⟨a ⊗ₜ[ℤ] r,b ⊗ₜ[ℤ] r,by
        rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
          ← TensorProduct.add_tmul,he]⟩
  · rintro ⟨a,b,rfl⟩
    have l : (sp ℤ P i).comp (incl ℤ P.leftPair i) = 0 := by
      ext x
      exact (sp_zero ℤ P i _).mpr ⟨x,0,by rw [map_zero,add_zero]⟩
    have r : (sp ℤ P i).comp (incl ℤ P.rightPair i) = 0 := by
      ext x
      exact (sp_zero ℤ P i _).mpr ⟨0,x,by rw [map_zero,zero_add]⟩
    unfold spt
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, l,
      LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add,
      ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, r, LinearMap.rTensor_zero]
    rfl

lemma sum_equiv (P : TwoSubspaces.{w}) (i : ℤ) :
    ∃ E : ((sumQuotient ℤ P).X i ⊗[ℤ] R) ≃+ (sumQuotient R P).X i,
      ∀ x, E (spt R P i x) = sp R P i (absolute R P.space i x) := by
  refine descend (absolute R P.space i) (spt R P i).toAddMonoidHom
    (sp R P i).toAddMonoidHom (LinearMap.rTensor_surjective R (sp_surj ℤ P i))
    (sp_surj R P i) ?_
  intro x
  refine (spt_zero R P i x).trans (Iff.trans ?_ (sp_zero R P i _).symm)
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,_,(congrArg₂ (· + ·) (abs_map R P.leftPair.inclusion i a)
      (abs_map R P.rightPair.inclusion i b)).symm.trans (map_add _ _ _).symm⟩
  · rintro ⟨a,b,h⟩
    obtain ⟨u,rfl⟩ := (absolute R _ i).surjective a
    obtain ⟨v,rfl⟩ := (absolute R _ i).surjective b
    exact ⟨u,v,(absolute R P.space i).injective ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) (abs_map R P.leftPair.inclusion i u)
        (abs_map R P.rightPair.inclusion i v)).trans h))⟩
def sumScale (P : TwoSubspaces.{w}) (i : ℤ) := (sum_equiv R P i).choose

lemma sumScale_tmul (P : TwoSubspaces.{w}) (i : ℤ) (x : (O ℤ P.space).X i) (r : R) :
    sumScale R P i (sp ℤ P i x ⊗ₜ[ℤ] r) =
      sp R P i (absolute R P.space i (x ⊗ₜ[ℤ] r)) :=
  (sum_equiv R P i).choose_spec (x ⊗ₜ[ℤ] r)

lemma sumScale_scalar (P : TwoSubspaces.{w}) (i : ℤ) (x : (sumQuotient ℤ P).X i) (r : R) :
    sumScale R P i (x ⊗ₜ[ℤ] r) = r • sumScale R P i (x ⊗ₜ[ℤ] 1) := by
  obtain ⟨y,rfl⟩ := sp_surj ℤ P i x
  rw [sumScale_tmul, sumScale_tmul, abs_scalar, map_smul]

lemma sp_d (P : TwoSubspaces.{w}) (i j : ℤ) (x : (O R P.space).X i) :
    ((sumQuotient R P).d i j).hom (sp R P i x) =
      sp R P j (((O R P.space).d i j).hom x) :=
  congrArg (fun f => f x) ((sumProjection R P).comm i j)

lemma sumScale_d (P : TwoSubspaces.{w}) (i j : ℤ) (z : (sumQuotient ℤ P).X i ⊗[ℤ] R) :
    sumScale R P j (((sumQuotient ℤ P).d i j).hom.rTensor R z) =
      (sumQuotient R P).d i j (sumScale R P i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x r =>
    obtain ⟨y,rfl⟩ := sp_surj ℤ P i x
    erw [LinearMap.rTensor_tmul, sp_d, sumScale_tmul, sumScale_tmul]
    refine (congrArg (sp R P j) (abs_d R P.space i j (y ⊗ₜ[ℤ] r))).trans ?_
    exact (sp_d R P i j _).symm


abbrev RelModel (P : Pair.{w}) := Model R (Chains.integralChains P) (ordinary R R P)
abbrev SumModel (P : TwoSubspaces.{w}) := Model R (sumQuotient ℤ P) (sumQuotient R P)

lemma sumToUnion_proj (P : TwoSubspaces.{w}) (i : ℤ) (x : (O R P.space).X i) :
    ((sumToUnion R P).f i).hom (sp R P i x) = proj R P.unionPair i x :=
  congrArg (fun f => f.f i x)
    (show sumProjection R P ≫ sumToUnion R P = projection (ordinaryFunctor R R) P.unionPair
      from Limits.cokernel.π_desc _ _ _)

structure Extended extends Comparison.{u,w} R where
  sum (P : TwoSubspaces.{w}) : SumModel R P
  rel_formula (P : Pair.{w}) (i : ℤ) (x) : (rel P).chain i x = relative R P i x
  sum_formula (P : TwoSubspaces.{w}) (i : ℤ) (x) : (sum P).chain i x = sumScale R P i x

lemma extended_exists : Nonempty (Extended.{u,w} R) := by
  choose a ha using fun X : TopCat.{w} =>
    makeModel R (K := O ℤ X) (L := O R X) (absolute R X) (abs_scalar R X) (abs_d R X)
  choose b hb using fun P : Pair.{w} =>
    makeModel R (K := Chains.integralChains P) (L := ordinary R R P) (relative R P)
      (rel_scalar R P) (rel_d R P)
  choose c hc using fun P : TwoSubspaces.{w} =>
    makeModel R (K := sumQuotient ℤ P) (L := sumQuotient R P) (sumScale R P)
      (sumScale_scalar R P) (sumScale_d R P)
  refine ⟨⟨⟨a,b,?_,?_,?_,?_⟩,c,hb,hc⟩⟩
  · intro X n s r
    rw [ha, abs_tmul, P202.SingularChains.tensorEquiv_single, one_smul]
  · intro X Y f
    apply natural_of_chain
    intro i x
    rw [ha, ha]
    exact abs_map R f i x
  · intro P Q f
    apply natural_of_chain
    intro i x
    rw [hb, hb]
    exact rel_map R f i x
  · intro P
    apply natural_of_chain
    intro i x
    rw [hb, ha]
    exact (rel_equiv R P i).choose_spec x


variable (e : Extended.{u,w} R)
lemma union_natural (P : TwoSubspaces.{w}) :
    Natural R (e.sum P) (e.rel P.unionPair) (sumToUnion ℤ P) (sumToUnion R P) := by
  apply natural_of_chain
  intro i z
  rw [e.sum_formula, e.rel_formula]
  change relative R P.unionPair i (((sumToUnion ℤ P).f i).hom.rTensor R z) =
    ((sumToUnion R P).f i).hom (sumScale R P i z)
  change (sumQuotient ℤ P).X i ⊗[ℤ] R at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x r =>
    obtain ⟨y,rfl⟩ := sp_surj ℤ P i x
    erw [LinearMap.rTensor_tmul, sumToUnion_proj, rel_tmul, sumScale_tmul, sumToUnion_proj]

lemma rel_value (P : Pair.{w}) (n : ℕ) (a : (RC P R).cycles (n : ℤ)) :
    ∃ b : (relativeCochains R R P).cycles (n : ℤ),
      relativeCocycleValue R P n b = extendCo R (rVal P R n a) ∧
      (e.rel P).coh n (rClass P R n a) = (relativeCochains R R P).homologyπ (n : ℤ) b := by
  obtain ⟨b,hb,hc⟩ := (e.rel P).cocycles n a
  refine ⟨b,?_,hc⟩
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R P.space n)).ext
  intro s
  rw [Finsupp.coe_basisSingleOne, extend_single]
  let z := (ordinaryNonnegativeIso ℤ ℤ P.space n).inv (Finsupp.single s 1)
  have h := (e.rel P).pure n ((RC P R).iCycles (n : ℤ) a) (proj ℤ P n z) 1
  rw [mul_one, ← hb, e.rel_formula, rel_tmul] at h
  dsimp only [z] at h
  rw [abs_tmul, P202.SingularChains.tensorEquiv_single, one_smul] at h
  exact h


lemma sum_value (P : TwoSubspaces.{w}) (n : ℕ) (a : (SC P R).cycles (n : ℤ)) :
    ∃ b : (sumCochains R P).cycles (n : ℤ),
      sumCocycleValue R P n b = extendCo R (sVal P R n a) ∧
      (e.sum P).coh n (sClass P R n a) = (sumCochains R P).homologyπ (n : ℤ) b := by
  obtain ⟨b,hb,hc⟩ := (e.sum P).cocycles n a
  refine ⟨b,?_,hc⟩
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R P.space n)).ext
  intro s
  rw [Finsupp.coe_basisSingleOne, extend_single]
  let z := (ordinaryNonnegativeIso ℤ ℤ P.space n).inv (Finsupp.single s 1)
  have h := (e.sum P).pure n ((SC P R).iCycles (n : ℤ) a) (sp ℤ P n z) 1
  rw [mul_one, ← hb, e.sum_formula, sumScale_tmul] at h
  dsimp only [z] at h
  rw [abs_tmul, P202.SingularChains.tensorEquiv_single, one_smul] at h
  exact h

open JointGeometry.Homology.Specs (relativeCup)
lemma cup_eq (P : TwoSubspaces.{w}) (h : P.IsOpen) (p q : ℕ)
    (a : (relativeCochains R R P.leftPair).cycles (p : ℤ))
    (b : (relativeCochains R R P.rightPair).cycles (q : ℤ))
    (c : (SC P R).cycles ((p+q : ℕ) : ℤ))
    (x : Chains.relativeCohomology P.unionPair R ((p+q : ℕ) : ℤ))
    (hz : extendCo R (sVal P R (p+q) c) =
      P202Specs.CupProduct.cup R P.space p q (relativeCocycleValue R P.leftPair p a)
        (relativeCocycleValue R P.rightPair q b))
    (hx : toSum P R (p+q) x = sClass P R (p+q) c) :
    (e.rel P.unionPair).coh ((p+q : ℕ) : ℤ) x = relativeCup R P h p q
      ((relativeCochains R R P.leftPair).homologyπ (p : ℤ) a ⊗ₜ[R]
        (relativeCochains R R P.rightPair).homologyπ (q : ℤ) b) := by
  obtain ⟨w,hw,ew⟩ := (P202.RelativeCupProduct.cupProductOfComparison R
    P202.RelativeCupProduct.comparison).represents P h p q a b
  obtain ⟨z,hz',ez⟩ := sum_value R e P (p+q) c
  have he : z = w := P202.RelativeCupProduct.sumCocycleValue_injective R P (p+q)
    (hz'.trans (hz.trans hw.symm))
  let := P202.RelativeCupProduct.comparison R P h ((p+q : ℕ) : ℤ)
  apply (ModuleCat.mono_iff_injective
    (homologyMap (unionComparison R P) ((p+q : ℕ) : ℤ))).mp inferInstance
  refine ((union_natural R e P ((p+q : ℕ) : ℤ)).2.2 x).symm.trans ?_
  exact (congrArg ((e.sum P).coh ((p+q : ℕ) : ℤ)) hx).trans
    (ez.trans ((congrArg ((sumCochains R P).homologyπ ((p+q : ℕ) : ℤ)) he).trans ew.symm))

theorem cups : Cups R e.toComparison := by
  intro P h p q μ hm x y
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective ((RC P.leftPair R).homologyπ (p : ℤ))).mp
    inferInstance x
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective ((RC P.rightPair R).homologyπ (q : ℤ))).mp
    inferInstance y
  obtain ⟨c,hc,hx⟩ := hm a b
  obtain ⟨a',ha,ea⟩ := rel_value R e P.leftPair p a
  obtain ⟨b',hb,eb⟩ := rel_value R e P.rightPair q b
  have H := cup_eq R e P h p q a' b' c _ (by rw [hc,ha,hb,extend_cup]) hx
  rw [← ea, ← eb] at H
  refine ⟨H,?_⟩
  dsimp only
  erw [H]
  exact (P202.RelativeCupProduct.cupProductOfComparison R
    P202.RelativeCupProduct.comparison).absolute P h p q _ _
    ((P202.CupProduct.naturalCupRing R P202.EilenbergZilber.equivalence).ring P.space)

lemma cross_projection (a : Co X p R) (b : Co Y q R) :
    extendCo R (cross (times R) rfl a b) =
      P202Specs.CupProduct.cup R (productSpace X Y) p q
        (P202Specs.CupProduct.pullback R (firstProjection X Y) p (extendCo R a))
        (P202Specs.CupProduct.pullback R (secondProjection X Y) q (extendCo R b)) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R _ (p+q))).ext
  intro s
  have hp {Z W : TopCat.{w}} (f : Z ⟶ W) (n : ℕ) (c : Cochain R W n) (t : Simplex Z n) :
      P202Specs.CupProduct.pullback R f n c (Finsupp.single t 1) =
        c (Finsupp.single (postSimplex f n t) 1) := by
    change c (((chainMap R R f).f n).hom (Finsupp.single t 1)) = _
    rw [P202.SingularChains.chainMap_single]
    rfl
  simp only [Finsupp.coe_basisSingleOne, extend_cross, P202.CupProduct.cup_single, one_mul,
    hp, P202.AlexanderWhitney.post_interval, P202.AlexanderWhitney.formula, one_smul,
    awComponent, P202.CupProduct.tensorPairing_tmul]

open P202Specs.CohomologyPairs (relativeCochainFunctor)
theorem crosses (hc : ProductSpec.comparison.{u,w}) : Crosses R e.toComparison := by
  intro P Q h k p q μ hm x y
  let U := productSubspaces P Q
  have ho : U.IsOpen := ⟨h.preimage continuous_fst, k.preimage continuous_snd⟩
  have H : (e.rel U.unionPair).coh ((p+q : ℕ) : ℤ) (μ x y) =
      Top03Specs.CohomologyCrossProduct.product R P Q h k p q
        ((e.rel P).coh p x ⊗ₜ[R] (e.rel Q).coh q y) := by
    obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective ((RC P R).homologyπ (p : ℤ))).mp inferInstance x
    obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective ((RC Q R).homologyπ (q : ℤ))).mp inferInstance y
    obtain ⟨c,hz,hx⟩ := hm a b
    obtain ⟨a',ha,ea⟩ := rel_value R e P p a
    obtain ⟨b',hb,eb⟩ := rel_value R e Q q b
    have he := cup_eq R e U ho p q
      (cyclesMap ((relativeCochainFunctor R R).map (fstPairMap P Q).op) (p : ℤ) a')
      (cyclesMap ((relativeCochainFunctor R R).map (sndPairMap P Q).op) (q : ℤ) b') c _
      (by erw [hz, P202.RelativeCupProduct.relativeCocycleValue_pullback,
            P202.RelativeCupProduct.relativeCocycleValue_pullback, ha,hb]
          exact cross_projection R _ _) hx
    rw [Top03Specs.CohomologyCrossProduct.product, LinearMap.comp_apply, TensorProduct.map_tmul]
    refine he.trans (congrArg (relativeCup R U ho p q) ?_)
    exact congrArg₂ (fun x y => x ⊗ₜ[R] y)
      ((P202.RelativeCupProduct.relativePullback_class R (fstPairMap P Q) p a').symm.trans
        (congrArg (relativePullback R (fstPairMap P Q) p) ea.symm))
      ((P202.RelativeCupProduct.relativePullback_class R (sndPairMap P Q) q b').symm.trans
        (congrArg (relativePullback R (sndPairMap P Q) q) eb.symm))
  refine ⟨H,?_⟩
  dsimp only
  rw [H]
  exact (hc R P Q h k p q _ _).2

open P202.Homology.CoefficientExtension
open Top03Specs.HomologyCrossProduct
open private Top03.Products.shuffle_project Top03.Products.tensorMap_entry
  from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.HomologyCrossProduct

lemma shuffle_projection (P Q : Pair.{w}) (d : Top03Specs.QuotientEZ.Comparison.{u,w} R)
    (x : Chains R P.space p) (y : Chains R Q.space q) :
    (shuffleNonnegative R d P Q).f (p+q)
      (tensorEntry R p q ((projection (chainFunctor R R) P).f p x)
        ((projection (chainFunctor R R) Q).f q y)) =
    (projection (chainFunctor R R) (unionPair P Q)).f (p+q)
      (JointGeometry.Homology.Specs.shuffle R P.space Q.space p q (x ⊗ₜ[R] y)) := by
  have hs := CategoryTheory.congr_fun
    (congrArg (fun s => s.f (p+q)) (Top03.Products.shuffle_project R
      Top03.Products.relativeEZ d P Q))
    (tensorEntry R p q (K := complex R R P.space) (L := complex R R Q.space) x y)
  change (shuffleNonnegative R d P Q).f _
    ((Top03Specs.TensorQuotient.tensorProjection R P Q).f _ _) =
    (projection (chainFunctor R R) (unionPair P Q)).f _
      ((P202.EilenbergZilber.comparison R P.space Q.space).fromTensor.f _ _) at hs
  rw [Top03.Products.tensorMap_entry] at hs
  refine hs.trans (congrArg ((projection (chainFunctor R R) (unionPair P Q)).f (p+q)) ?_)
  exact P202.ShuffleBoundary.shuffle_single R P.space Q.space (p+q)
    ⟨(p,q), rfl⟩ (x ⊗ₜ[R] y)

lemma deg (n : ℕ) : (degreeEmbedding 0).f n = (n : ℤ) := by
  change (0 : ℤ) + n = n
  omega

def lower (P : Pair.{w}) (n : ℕ) (a : (ordinary R R P).cycles (n : ℤ)) :
    (nonnegative R R P).cycles n :=
  ((nonnegative R R P).extendCyclesIso (degreeEmbedding 0) (deg n)).hom
    (cyclesMap (ordinaryRelativeExtensionIso R R P).hom (n : ℤ) a)

lemma lower_class (P : Pair.{w}) (n : ℕ) (a : (ordinary R R P).cycles (n : ℤ)) :
    (ordinary R R P).homologyπ (n : ℤ) a =
    (Top03Specs.HomologyCrossProduct.homologyIso R P n).inv
      ((nonnegative R R P).homologyπ n (lower R P n a)) := by
  let t := (ordinaryRelativeExtensionIso R R P).hom
  let h := Top03Specs.HomologyCrossProduct.homologyIso R P n
  apply h.toLinearEquiv.injective
  change h.hom _ = h.hom (h.inv _)
  rw [Iso.inv_hom_id_apply]
  have ht := congrArg (fun k => k a) (homologyπ_naturality t (n : ℤ))
  refine (congrArg ((nonnegative R R P).extendHomologyIso (degreeEmbedding 0) (deg n)).hom ht).trans ?_
  exact congrArg (fun k => k (cyclesMap t (n : ℤ) a))
    ((nonnegative R R P).homologyπ_extendHomologyIso_hom (degreeEmbedding 0) (deg n))

lemma lower_proj (P : Pair.{w}) (n : ℕ) (a : (ordinary R R P).cycles (n : ℤ))
    (z : Chains R P.space n)
    (h : (ordinary R R P).iCycles (n : ℤ) a =
      proj R P n ((ordinaryNonnegativeIso R R P.space n).inv z)) :
    (nonnegative R R P).iCycles n (lower R P n a) =
      (projection (chainFunctor R R) P).f n z := by
  let K := nonnegative R R P
  let t := (ordinaryRelativeExtensionIso R R P).hom
  let j := K.extendXIso (degreeEmbedding 0) (deg n)
  let π := projection (chainFunctor R R) P
  have hc := congrArg (fun k => k (cyclesMap t (n : ℤ) a))
    (K.extendCyclesIso_hom_iCycles (degreeEmbedding 0) (deg n))
  refine hc.trans ?_
  have ht := congrArg (fun k => k a) (cyclesMap_i t (n : ℤ))
  change j.hom ((K.extend (degreeEmbedding 0)).iCycles (n : ℤ) (cyclesMap t (n : ℤ) a)) = _
  change (K.extend (degreeEmbedding 0)).iCycles (n : ℤ) (cyclesMap t (n : ℤ) a) =
    t.f (n : ℤ) ((ordinary R R P).iCycles (n : ℤ) a) at ht
  rw [ht, h]
  have hp : (ordinaryNonnegativeIso R R P.space n).inv ≫
      (projection (ordinaryFunctor R R) P).f (n : ℤ) ≫ t.f (n : ℤ) ≫ j.hom = π.f n := by
    have he := congrArg (fun k => k.f (n : ℤ)) (ordinaryRelativeExtensionIso_projection R R P)
    rw [comp_f, extendMap_f _ _ (deg n)] at he
    dsimp only [t,j,K,π]
    rw [← Category.assoc _ _ (extendXIso _ _ _).hom, he]
    simp [ordinaryNonnegativeIso]
  exact congrArg (fun k => k z) hp

lemma chain_project (P : Pair.{w}) (n : ℕ) (z : WithCoeff P.space n R) :
    (e.rel P).chain n (projectChains P R n z) =
      proj R P n ((ordinaryNonnegativeIso R R P.space n).inv (tensorEquiv ℤ R P.space n z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,map_add,hx,hy]
  | tmul x r =>
    rw [e.rel_formula]
    exact (rel_tmul R P n ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv x) r).trans
      (congrArg (proj R P n) (abs_tmul R x r))

lemma chain_lift (P : Pair.{w}) (n : ℕ) :
    Function.Surjective (projectChains P R n) := by
  have hs : Function.Surjective (relCoord P n) := by
    intro z
    obtain ⟨x,rfl⟩ := proj_surj ℤ P n z
    exact ⟨(ordinaryNonnegativeIso ℤ ℤ P.space n).hom x,
      congrArg (proj ℤ P n) ((ordinaryNonnegativeIso ℤ ℤ P.space n).hom_inv_id_apply x)⟩
  exact LinearMap.rTensor_surjective R hs

lemma lift_cycle (P : Pair.{w}) (n : ℕ) (a : (HC P R).cycles (n : ℤ))
    (x : WithCoeff P.space n R) (hx : projectChains P R n x = hVal P R n a) :
    ∃ b : (nonnegative R R P).cycles n,
      (nonnegative R R P).iCycles n b =
        (projection (chainFunctor R R) P).f n (tensorEquiv ℤ R P.space n x) ∧
      (e.rel P).hom n (hClass P R n a) =
        (Top03Specs.HomologyCrossProduct.homologyIso R P n).inv ((nonnegative R R P).homologyπ n b) := by
  obtain ⟨y,hy,hc⟩ := (e.rel P).cycles n a
  exact ⟨lower R P n y, lower_proj R P n y _ (hy.trans
    ((congrArg ((e.rel P).chain n) hx.symm).trans (chain_project R e P n x))),
    hc.trans (lower_class R P n y)⟩

lemma shuffle_eq (P Q : Pair.{w}) (p q : ℕ) (μ : HomologyOp P Q R R R p q)
    (hm : RepresentsShuffle P Q (times R) p q μ) (x y) :
    (e.rel (boxPair P Q)).hom ((p+q : ℕ) : ℤ) (μ x y) =
      homologyCrossProduct R P Q p q ((e.rel P).hom p x ⊗ₜ[R] (e.rel Q).hom q y) := by
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective ((HC P R).homologyπ (p : ℤ))).mp inferInstance x
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective ((HC Q R).homologyπ (q : ℤ))).mp inferInstance y
  obtain ⟨x,hx⟩ := chain_lift R P p (hVal P R p a)
  obtain ⟨y,hy⟩ := chain_lift R Q q (hVal Q R q b)
  obtain ⟨c,hc,ec⟩ := hm a b x y hx hy
  obtain ⟨a',ha,ea⟩ := lift_cycle R e P p a x hx
  obtain ⟨b',hb,eb⟩ := lift_cycle R e Q q b y hy
  obtain ⟨c',hz,ez⟩ := lift_cycle R e (boxPair P Q) (p+q) c _ hc.symm
  obtain ⟨d⟩ := (Top03.Products.relativeEZ R).1
  obtain ⟨w,hw,ew⟩ := Top03.Products.homologyCrossProduct_represents R d P Q p q a' b'
  have he : c' = w := by
    apply (ModuleCat.mono_iff_injective ((nonnegative R R (unionPair P Q)).iCycles (p+q))).mp
      inferInstance
    refine hz.trans (Eq.trans ?_ hw.symm)
    rw [ha,hb,tensor_shuffle]
    exact (shuffle_projection R P Q d _ _).symm
  refine (congrArg ((e.rel (boxPair P Q)).hom ((p+q : ℕ) : ℤ)) ec).trans (ez.trans ?_)
  subst w
  exact ew.symm.trans (congrArg (homologyCrossProduct R P Q p q)
    (congrArg₂ (fun x y => x ⊗ₜ[R] y) ea.symm eb.symm))

theorem shuffles : Shuffles R e.toComparison := by
  intro P Q p q μ hm
  refine ⟨shuffle_eq R e P Q p q μ hm, ?_⟩
  intro x y
  refine (shuffle_eq R e P Q p q μ hm _ _).trans ?_
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have h := DFunLike.congr_fun (Top03.Products.homologyCrossProduct_absolute R P Q p q)
    (x ⊗ₜ[R] y)
  exact h.symm

theorem scalarComparison : ScalarSpec.scalarComparison.{u,w} := by
  intro hc S _
  obtain ⟨t⟩ := extended_exists.{u,w} S
  exact ⟨t.toComparison, cups S t, crosses S t hc, shuffles S t⟩

end IndexGeometry.TOP05.ProductsCoefficients
