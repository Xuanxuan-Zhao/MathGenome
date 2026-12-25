import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FieldProducts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WhitneySum
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BO_BundleGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BO_OrderedFlagGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BO_Stabilization
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace JointGeometry.BO

open CategoryTheory Opposite
open scoped TensorProduct DirectSum Matrix
open JointGeometry.CohomologyRing.Specs (F₂ naturalRing)
open JointGeometry.RPInfinite.Specs (space)
open P202Specs.CupProduct (H hPullback)
open P202Specs.RealProjectiveRing (cupPower)
open P202.Cohomology.RealProjectiveRing (cupPower_one modTwoCommutative)
open JointGeometry.BO.Specs
open scoped JointGeometry.BO.Specs

local instance (X : TopCat.{0}) : CommRing (cohomology X) :=
  { (inferInstance : Ring (cohomology X)) with
    mul_comm := modTwoCommutative X (naturalRing.ring X) }

theorem projectiveFiniteHomology : projectiveFiniteHomologyType := by
  intro n
  obtain ⟨u, e, he, hu⟩ := RPInfinite.polynomialPresentation
  have hc : FiniteDimensional F₂ (H F₂ space n) :=
    FiniteDimensional.of_surjective _ (BundleGeometry.projectivePowerBasis u ⟨⟨e, he⟩, hu⟩ n).surjective
  let : FiniteDimensional F₂ (Homology.Specs.HC F₂ space (n : ℤ)) := hc
  let k := Homology.Specs.kronecker F₂ space (n : ℤ)
  have hd : FiniteDimensional F₂ (Module.Dual F₂ (Homology.Specs.H F₂ space n)) :=
    FiniteDimensional.of_surjective k
      ((CohomologyRing.evaluationDuality F₂).1 space n).surjective
  exact (Module.finite_dual_iff F₂).mp hd

theorem degreeOneNormalization : degreeOneNormalizationType :=
  BundleGeometry.degreeOneNormalization

theorem symmetricPresentation : symmetricPresentationType := by
  intro n X Y f Q w hf hsym hgen
  let S := MvPolynomial.symmetricSubalgebra (Fin n) F₂
  let φ : cohomology Y →ₐ[F₂] S :=
    (Q.symm.toAlgHom.comp (pullback f)).codRestrict S hsym
  let E := MvPolynomial.esymmAlgEquiv (Fin n) F₂ (Fintype.card_fin n)
  let ev : MvPolynomial (Fin n) F₂ →ₐ[F₂] cohomology Y :=
    MvPolynomial.aeval fun i : Fin n => homogeneous (i.val + 1) (w (i.val + 1))
  have hφev : φ.comp ev = E.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    apply Subtype.ext
    change Q.symm (pullback f (ev (MvPolynomial.X i))) = (E (MvPolynomial.X i)).val
    rw [show ev (MvPolynomial.X i) = homogeneous (i.val + 1) (w (i.val + 1)) from
      MvPolynomial.aeval_X _ _, hgen, Q.symm_apply_apply]
    simp [E, MvPolynomial.esymmAlgHom]
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b hab => hf (Q.symm.injective (congrArg Subtype.val hab)), ?_⟩
    intro a
    refine ⟨ev (E.symm a), ?_⟩
    change (φ.comp ev) (E.symm a) = a
    rw [hφev]
    exact E.apply_symm_apply a
  have hev : Function.Bijective ev := by
    have he (a) : φ (ev a) = E a :=
      DFunLike.congr_fun hφev a
    refine ⟨fun a b hab => E.injective ((he a).symm.trans ((congrArg φ hab).trans (he b))), ?_⟩
    intro a
    exact ⟨E.symm (φ a), hφ.injective ((he _).trans (E.apply_symm_apply _))⟩
  refine ⟨?_, ⟨AlgEquiv.ofBijective ev hev, fun i => MvPolynomial.aeval_X _ _⟩⟩
  intro a
  constructor
  · rintro ⟨b, rfl⟩
    exact hsym b
  · intro ha
    obtain ⟨b, hb⟩ := hφ.surjective ⟨Q.symm a, ha⟩
    exact ⟨b, Q.symm.injective (congrArg Subtype.val hb)⟩

section Products

open P202Specs.AlexanderWhitney (Diagonal productSpace firstProjection secondProjection)
open Top03Specs.AbsoluteProductAlgebra (Bidegree Grade crossGrade)
open private productCross_bijective from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FieldProducts

private def bidegreeIndex : (ℕ × ℕ) ≃ (Σ n, Diagonal n) where
  toFun i := ⟨i.1 + i.2, ⟨i, rfl⟩⟩
  invFun i := i.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨n, ⟨i, hi⟩⟩
    subst n
    rfl

private def cupProductHom (X Y : TopCat.{0}) :
    cohomology X ⊗[F₂] cohomology Y →ₐ[F₂] cohomology (productSpace X Y) :=
  Algebra.TensorProduct.productMap (pullback (firstProjection X Y))
    (pullback (secondProjection X Y))

set_option maxHeartbeats 800000 in
/-- Distribute the tensor product over homogeneous components and apply the
degreewise exterior-product Künneth equivalence. -/
private theorem cupProductHom_bijective (X Y : TopCat.{0})
    (h : FieldProducts.Specs.FiniteFactor F₂ X Y) :
    Function.Bijective (cupProductHom X Y) := by
  classical
  let r := TensorProduct.directSum F₂ F₂ (H F₂ X) (H F₂ Y)
  let s := DirectSum.lequivCongrLeft (M := Bidegree F₂ X Y) F₂ bidegreeIndex
  let t := DirectSum.sigmaLcurryEquiv F₂
    (δ := fun n (i : Diagonal n) => Bidegree F₂ X Y i.val)
  let e := DirectSum.congrLinearEquiv fun n =>
    LinearEquiv.ofBijective (crossGrade F₂ X Y n) (productCross_bijective F₂ X Y h n)
  let C := r.trans (s.trans (t.trans e))
  suffices he : (cupProductHom X Y).toLinearMap = C.toLinearMap by
    change Function.Bijective (cupProductHom X Y).toLinearMap
    rw [he]
    exact C.bijective
  apply TensorProduct.ext'
  intro a b
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => rw [TensorProduct.add_tmul, map_add, map_add, ha, ha']
  | of p a =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, map_add, hb, hb']
    | of q b =>
      change cupProductHom X Y (homogeneous p a ⊗ₜ[F₂] homogeneous q b) =
        C (homogeneous p a ⊗ₜ[F₂] homogeneous q b)
      rw [show C (homogeneous p a ⊗ₜ[F₂] homogeneous q b) =
        homogeneous (X := productSpace X Y) (p + q) (crossGrade F₂ X Y (p + q)
          (DirectSum.lof F₂ (Diagonal (p+q)) (fun i => Bidegree F₂ X Y i.val)
            ⟨(p,q), rfl⟩ (a ⊗ₜ[F₂] b))) from by
        change e (t (s (r (DirectSum.lof F₂ _ _ p a ⊗ₜ[F₂] DirectSum.lof F₂ _ _ q b)))) = _
        rw [show r (DirectSum.lof F₂ _ _ p a ⊗ₜ[F₂] DirectSum.lof F₂ _ _ q b) =
          DirectSum.lof F₂ _ _ (p,q) (a ⊗ₜ[F₂] b) from
          TensorProduct.directSum_lof_tmul_lof F₂ F₂ p a q b]
        rw [show s (DirectSum.lof F₂ _ _ (p,q) (a ⊗ₜ[F₂] b)) =
          DirectSum.lof F₂ (Σ n, Diagonal n) (fun i => Bidegree F₂ X Y i.2.val)
            ⟨p + q, ⟨(p,q), rfl⟩⟩ (a ⊗ₜ[F₂] b) from by
          exact DirectSum.lequivCongrLeft_lof (M := Bidegree F₂ X Y)
            (e := bidegreeIndex) (i := (p,q)) (k := bidegreeIndex (p,q))
            F₂ rfl (a ⊗ₜ[F₂] b) (a ⊗ₜ[F₂] b) rfl]
        rw [DirectSum.lof_eq_of]
        change e (DirectSum.sigmaCurry _ ) = _
        rw [DirectSum.sigmaCurry_of]
        change DirectSum.lmap (crossGrade F₂ X Y)
          (DirectSum.lof F₂ ℕ (Grade F₂ X Y) (p+q) _) = _
        rw [DirectSum.lmap_lof]
        rfl]
      rw [cupProductHom, Algebra.TensorProduct.productMap_apply_tmul]
      rw [naturalRing.pullback_homogeneous, naturalRing.pullback_homogeneous]
      rw [DirectSum.of_mul_of, (naturalRing.ring (productSpace X Y)).product_eq]
      congr 1
      unfold crossGrade
      rw [DirectSum.toModule_lof]
      exact (Top03.Products.absoluteCross_cup F₂ X Y p q a b).symm


private theorem hPullback_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (a : H F₂ Z n) :
    hPullback F₂ (f ≫ g) n a = hPullback F₂ f n (hPullback F₂ g n a) := by
  change ((Homology.Specs.cohomologyFunctor F₂ (n : ℤ)).map (f ≫ g).op).hom a = _
  rw [op_comp, Functor.map_comp]
  rfl

private theorem pullback_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback (f ≫ g) = (pullback f).comp (pullback g) := by
  apply DirectSum.algHom_ext
  intro n a
  change pullback (f ≫ g) (homogeneous n a) =
    pullback f (pullback g (homogeneous n a))
  simp only [naturalRing.pullback_homogeneous, hPullback_comp]

private theorem pullback_id (X : TopCat.{0}) : pullback (𝟙 X) = AlgHom.id F₂ _ := by
  apply DirectSum.algHom_ext
  intro n a
  rw [naturalRing.pullback_homogeneous, P202.Cohomology.RealProjectiveRing.hPullback_identity]
  rfl

private def homeomorphPullback {X Y : TopCat.{0}} (f : X ≃ₜ Y) :
    cohomology Y ≃ₐ[F₂] cohomology X := by
  let g : X ⟶ Y := TopCat.ofHom ⟨f, f.continuous⟩
  let h : Y ⟶ X := TopCat.ofHom ⟨f.symm, f.symm.continuous⟩
  have hg : g ≫ h = 𝟙 X := by ext x; exact f.symm_apply_apply x
  have hh : h ≫ g = 𝟙 Y := by ext y; exact f.apply_symm_apply y
  have hl : Function.LeftInverse (pullback h) (pullback g) := fun x => by
    change ((pullback h).comp (pullback g)) x = x
    rw [← pullback_comp, hh, pullback_id]
    rfl
  have hr : Function.RightInverse (pullback h) (pullback g) := fun x => by
    change ((pullback g).comp (pullback h)) x = x
    rw [← pullback_comp, hg, pullback_id]
    rfl
  exact AlgEquiv.ofBijective (pullback g) ⟨hl.injective, hr.surjective⟩

private def projectiveProductSucc (n : ℕ) :
    projectiveProduct (n + 1) ≃ₜ productSpace (projectiveProduct n) space where
  toFun p := (fun i => p i.succ, p 0)
  invFun q := Fin.cases q.2 q.1
  left_inv _ := funext (fun i => Fin.cases rfl (fun _ => rfl) i)
  right_inv _ := rfl
  continuous_toFun := (continuous_pi fun i => continuous_apply i.succ).prodMk (continuous_apply 0)
  continuous_invFun := continuous_pi fun i => Fin.cases continuous_snd
    (fun j => (continuous_apply j).comp continuous_fst) i

open private pointAlgebraEquiv from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing

theorem projectiveProductPresentation : projectiveProductPresentationType := by
  intro u hu n
  induction n with
  | zero =>
    let f₀ : projectiveProduct 0 ≃ₜ PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun _ => funext fun i => Fin.elim0 i
        right_inv := fun _ => Subsingleton.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    let f : projectiveProduct 0 ≃ₜ P202Specs.RealProjectiveHomology.projective 0 :=
      f₀.trans P202.Homology.RealProjectiveHomology.zeroHomeomorph.symm
    exact ⟨(MvPolynomial.isEmptyAlgEquiv F₂ (Fin 0)).trans
      ((pointAlgebraEquiv (naturalRing.ring _)).trans (homeomorphPullback f)), fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, hr⟩ := hu.1
    let r' := (MvPolynomial.uniqueAlgEquiv F₂ PUnit.{1}).trans r
    let varEquiv : Fin (n + 1) ≃ Fin n ⊕ PUnit.{1} :=
      (finSuccEquiv n).trans (Equiv.optionEquivSumPUnit (Fin n))
    let a := (MvPolynomial.renameEquiv F₂ varEquiv).trans
      (MvPolynomial.tensorEquivSum F₂ (Fin n) PUnit.{1} F₂).symm
    let b := Algebra.TensorProduct.congr q r'
    let c := AlgEquiv.ofBijective (cupProductHom (projectiveProduct n) space)
      (cupProductHom_bijective _ _ (Or.inr projectiveFiniteHomology))
    let d := homeomorphPullback (projectiveProductSucc n)
    refine ⟨a.trans (b.trans (c.trans d)), ?_⟩
    intro i
    have hr' : r' (MvPolynomial.X PUnit.unit) = homogeneous 1 u := by
      simpa [r', MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X, cupPower_one] using hr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · have ha : a (MvPolynomial.X 0) = (1 : MvPolynomial (Fin n) F₂) ⊗ₜ[F₂]
          MvPolynomial.X PUnit.unit := by
        apply (MvPolynomial.tensorEquivSum F₂ (Fin n) PUnit.{1} F₂).injective
        simp [a, varEquiv]
      change d (c (b (a (MvPolynomial.X 0)))) = _
      rw [ha]
      change d (cupProductHom _ _ (q 1 ⊗ₜ[F₂] r' (MvPolynomial.X PUnit.unit))) = _
      rw [map_one, hr', cupProductHom, Algebra.TensorProduct.productMap_right_apply]
      change pullback _ (pullback (secondProjection (projectiveProduct n) space) (homogeneous 1 u)) = _
      rw [← AlgHom.comp_apply, ← pullback_comp]
      exact naturalRing.pullback_homogeneous (coordinate (n + 1) 0) 1 u
    · have ha : a (MvPolynomial.X j.succ) = MvPolynomial.X j ⊗ₜ[F₂]
          (1 : MvPolynomial PUnit.{1} F₂) := by
        apply (MvPolynomial.tensorEquivSum F₂ (Fin n) PUnit.{1} F₂).injective
        simp [a, varEquiv]
      change d (c (b (a (MvPolynomial.X j.succ)))) = _
      rw [ha]
      change d (cupProductHom _ _ (q (MvPolynomial.X j) ⊗ₜ[F₂] r' 1)) = _
      rw [map_one, hq, cupProductHom, Algebra.TensorProduct.productMap_left_apply]
      change pullback _ (pullback (firstProjection (projectiveProduct n) space)
        (homogeneous 1 (hPullback F₂ (coordinate n j) 1 u))) = _
      rw [← AlgHom.comp_apply, ← pullback_comp, naturalRing.pullback_homogeneous,
        ← hPullback_comp]
      rfl

end Products


section Flags

open UniversalBundle (BO ofStage coordinateInclusion)
open UniversalClassifying (FiniteFrames OrderedFlags finiteSpan orderedLines includeFrame span)
open private frameFlag from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core

theorem exists_orderedFlagProjection (n : ℕ) :
    ∃ p : C(OrderedFlags n, BO n), IsFlagProjection p := by
  obtain ⟨p, hp⟩ := UniversalClassifying.exists_flagProjection n
  refine ⟨p, ?_⟩
  intro N A
  have h := hp (ofStage (includeFrame n) N A)
  exact h

private def permuteFrame {n N : ℕ} (σ : Equiv.Perm (Fin n)) (A : FiniteFrames n N) :
    FiniteFrames n N :=
  ⟨A.val.submatrix id σ.symm, by
    rw [Matrix.transpose_submatrix]
    have hh := Matrix.submatrix_mul_equiv A.valᵀ A.val σ.symm (Equiv.refl (Fin N)) σ.symm
    change A.valᵀ.submatrix σ.symm id * A.val.submatrix id σ.symm =
      (A.valᵀ * A.val).submatrix σ.symm σ.symm at hh
    rw [hh, A.property]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, σ.symm.injective.eq_iff]⟩

private theorem span_permuteFrame {n N : ℕ} (σ : Equiv.Perm (Fin n)) (A : FiniteFrames n N) :
    finiteSpan (permuteFrame σ A) = finiteSpan A := by
  apply Subtype.ext
  change A.val.submatrix id σ.symm * (A.val.submatrix id σ.symm)ᵀ = A.val * A.valᵀ
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ σ.symm,
    Matrix.submatrix_id_id]

private theorem lines_permuteFrame {n N : ℕ} (σ : Equiv.Perm (Fin n)) (A : FiniteFrames n N)
    (i : Fin n) :
    orderedLines (permuteFrame σ A) i = orderedLines A (σ.symm i) := rfl

def permuteFlag {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    C(OrderedFlags n, OrderedFlags n) where
  toFun L := ⟨fun i => L.val (σ.symm i), by
    obtain ⟨N, A, hA⟩ := L.property
    refine ⟨N, permuteFrame σ A, funext fun i => ?_⟩
    rw [lines_permuteFrame, hA]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i =>
      (continuous_apply (σ.symm i)).comp
        (continuous_subtype_val : Continuous (fun L : OrderedFlags n => L.val))

theorem permuteFlag_over {n : ℕ} {p : C(OrderedFlags n, BO n)} (hp : IsFlagProjection p)
    (σ : Equiv.Perm (Fin n)) (L : OrderedFlags n) : p (permuteFlag σ L) = p L := by
  obtain ⟨N, A, hA⟩ := L.property
  have hL : (⟨orderedLines A, ⟨N, A, rfl⟩⟩ : OrderedFlags n) = L := Subtype.ext hA
  have hr : (⟨orderedLines (permuteFrame σ A), ⟨N, permuteFrame σ A, rfl⟩⟩ :
      OrderedFlags n) = permuteFlag σ L :=
    Subtype.ext (funext fun i => (lines_permuteFrame σ A i).trans (congrFun hA (σ.symm i)))
  calc
    p (permuteFlag σ L) = p ⟨orderedLines (permuteFrame σ A), ⟨N, permuteFrame σ A, rfl⟩⟩ :=
      congrArg p hr.symm
    _ = ofStage (coordinateInclusion n) N (finiteSpan A) := by
      rw [hp, span_permuteFrame]
    _ = p L := (hp N A).symm.trans (congrArg p hL)


private theorem pullback_homotopic {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : TopCat.Homotopy f g) : pullback f = pullback g := by
  apply DirectSum.algHom_ext
  intro n a
  rw [naturalRing.pullback_homogeneous, naturalRing.pullback_homogeneous]
  exact congrArg (homogeneous n) (congrArg (fun f => f a)
    ((P202.CohomologyPairs.homotopy_invariant F₂ F₂).1 h n))

private def homotopyPullback {X Y : TopCat.{0}} (h : ContinuousMap.HomotopyEquiv X Y) :
    cohomology Y ≃ₐ[F₂] cohomology X := by
  let f : X ⟶ Y := TopCat.ofHom h.toFun
  let g : Y ⟶ X := TopCat.ofHom h.invFun
  let hl := Classical.choice h.left_inv
  let hr := Classical.choice h.right_inv
  have hl' : (pullback f).comp (pullback g) = AlgHom.id F₂ _ := by
    rw [← pullback_comp, pullback_homotopic (f := f ≫ g) (g := 𝟙 X) hl, pullback_id]
  have hr' : (pullback g).comp (pullback f) = AlgHom.id F₂ _ := by
    rw [← pullback_comp, pullback_homotopic (f := g ≫ f) (g := 𝟙 Y) hr, pullback_id]
  have hl'' : Function.LeftInverse (pullback g) (pullback f) :=
    fun x => DFunLike.congr_fun hr' x
  have hr'' : Function.RightInverse (pullback g) (pullback f) :=
    fun x => DFunLike.congr_fun hl' x
  exact AlgEquiv.ofBijective (pullback f) ⟨hl''.injective, hr''.surjective⟩

open JointGeometry.RPInfinite.Specs (Projective)

theorem lineCoordinate_class {n : ℕ} (e : Projective ≃ₜ BO 1)
    (h : ContinuousMap.HomotopyEquiv (OrderedFlags n) (Fin n → Projective))
    (hh : ∀ L i, h.toFun L i = e.symm (L.val i))
    (v : H F₂ (TopCat.of (BO 1)) 1) (i : Fin n) :
    hPullback F₂ (TopCat.ofHom (lineCoordinate n i)) 1 v =
      hPullback F₂ (TopCat.ofHom h.toFun) 1
        (productGenerator (hPullback F₂ (TopCat.ofHom ⟨e, e.continuous⟩) 1 v) i) := by
  let g : space ⟶ TopCat.of (BO 1) := TopCat.ofHom ⟨e, e.continuous⟩
  have hc : ((TopCat.ofHom h.toFun : flagSpace n ⟶ projectiveProduct n) ≫ coordinate n i) ≫ g =
      TopCat.ofHom (lineCoordinate n i) := by
    ext L
    change e (h.toFun L i) = L.val i
    rw [hh, e.apply_symm_apply]
  rw [← hc, hPullback_comp, hPullback_comp]
  rfl

/-- The product presentation transports along the specified projective flag equivalence. -/
theorem flagRing_transport {n : ℕ}
    (h : ContinuousMap.HomotopyEquiv (OrderedFlags n) (Fin n → Projective))
    (u : H F₂ space 1) (hu : IsProjectiveGenerator u) :
    ∃ (q : MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology (projectiveProduct n))
      (Q : MvPolynomial (Fin n) F₂ ≃ₐ[F₂] cohomology (flagSpace n)),
      (∀ i, q (MvPolynomial.X i) = homogeneous 1 (productGenerator u i)) ∧
      (∀ a, Q a = pullback (TopCat.ofHom h.toFun) (q a)) := by
  obtain ⟨q, hq⟩ := projectiveProductPresentation u hu n
  exact ⟨q, q.trans (homotopyPullback h), hq, fun _ => rfl⟩

open private pointAlgebraEquiv from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing

open private zero_projector_eq_zero from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private theorem rankZero_eq (P : BO 0) :
    P = ofStage (coordinateInclusion 0) 0 (UniversalBundle.zeroPlane (Fin 0)) := by
  induction P using Quot.ind with
  | mk P =>
    obtain ⟨N, P⟩ := P
    change ofStage (coordinateInclusion 0) N P = _
    have hz (k : ℕ) (A : UniversalBundle.Grassmannian 0 k) :
        A = UniversalBundle.zeroPlane (Fin k) :=
      Subtype.ext (zero_projector_eq_zero A)
    rw [hz N P]
    induction N with
    | zero => rfl
    | succ N ih =>
      have hs := Quot.sound
        (UniversalBundle.Next.step (f := coordinateInclusion 0) N
          (UniversalBundle.zeroPlane (Fin N)))
      change ofStage (coordinateInclusion 0) N _ =
        ofStage (coordinateInclusion 0) (N + 1) _ at hs
      rw [hz (N + 1) (coordinateInclusion 0 N _)] at hs
      exact hs.symm.trans (ih (UniversalBundle.zeroPlane (Fin N)))

theorem rankZeroPresentation :
    IsUniversalPresentation 0 (JointGeometry.Flags.Specs.whitneyZeroValue (TopCat.of (BO 0))) := by
  let f₀ : BO 0 ≃ₜ PUnit.{1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ofStage (coordinateInclusion 0) 0 (UniversalBundle.zeroPlane (Fin 0))
      left_inv := fun P => (rankZero_eq P).symm
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  let f : BO 0 ≃ₜ P202Specs.RealProjectiveHomology.projective 0 :=
    f₀.trans P202.Homology.RealProjectiveHomology.zeroHomeomorph.symm
  exact ⟨(MvPolynomial.isEmptyAlgEquiv F₂ (Fin 0)).trans
    ((pointAlgebraEquiv (naturalRing.ring _)).trans (homeomorphPullback f)), fun i => Fin.elim0 i⟩


/-- An injective flag pullback with the elementary class formula has precisely
the symmetric polynomials as its image. The permutation action here is on
the actual ordered-line model. -/
theorem flagRing_of_splitting {n : ℕ} (p : C(OrderedFlags n, BO n)) (hp : IsFlagProjection p)
    (e : Projective ≃ₜ BO 1)
    (h : ContinuousMap.HomotopyEquiv (OrderedFlags n) (Fin n → Projective))
    (hh : ∀ L i, h.toFun L i = e.symm (L.val i))
    (u : H F₂ space 1) (hu : IsProjectiveGenerator u)
    (w : ∀ i : ℕ, H F₂ (TopCat.of (BO n)) i)
    (hf : Function.Injective (pullback (TopCat.ofHom p)))
    (hgen : ∀ i : Fin n, pullback (TopCat.ofHom p) (homogeneous (i.val + 1) (w (i.val + 1))) =
      pullback (TopCat.ofHom h.toFun)
        (MvPolynomial.aeval (fun j : Fin n => homogeneous 1 (productGenerator u j))
          (MvPolynomial.esymm (Fin n) F₂ (i.val + 1)))) :
    HasFlagRing u e n p w ∧ IsUniversalPresentation n w := by
  obtain ⟨q, Q, hq, hQ⟩ := flagRing_transport h u hu
  have hq' : q.toAlgHom = MvPolynomial.aeval (fun j : Fin n => homogeneous 1 (productGenerator u j)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    exact hq i
  let f : flagSpace n ⟶ TopCat.of (BO n) := TopCat.ofHom p
  let g : flagSpace n ⟶ projectiveProduct n := TopCat.ofHom h.toFun
  have hsym (a : cohomology (TopCat.of (BO n))) :
      (Q.symm (pullback f a)).IsSymmetric := by
    intro σ
    let r : flagSpace n ⟶ flagSpace n := TopCat.ofHom (permuteFlag σ.symm)
    have hvar (i : Fin n) : (r ≫ g) ≫ coordinate n i = g ≫ coordinate n (σ i) := by
      ext L
      change h.toFun (permuteFlag σ.symm L) i = h.toFun L (σ i)
      simp only [hh]
      rfl
    have hperm : Q.toAlgHom.comp (MvPolynomial.rename σ) = (pullback r).comp Q.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      change Q (MvPolynomial.rename σ (MvPolynomial.X i)) =
        pullback r (Q (MvPolynomial.X i))
      rw [MvPolynomial.rename_X, hQ, hQ, hq, hq]
      change pullback g (homogeneous 1 (hPullback F₂ (coordinate n (σ i)) 1 u)) =
        pullback r (pullback g (homogeneous 1 (hPullback F₂ (coordinate n i) 1 u)))
      rw [← naturalRing.pullback_homogeneous, ← naturalRing.pullback_homogeneous,
        ← AlgHom.comp_apply, ← pullback_comp]
      have hcomp : r ≫ g ≫ coordinate n i = g ≫ coordinate n (σ i) := by
        rw [← Category.assoc, hvar]
      simp only [← AlgHom.comp_apply, ← pullback_comp, hcomp]
    have hpf : r ≫ f = f := by ext L; exact permuteFlag_over hp σ.symm L
    apply Q.injective
    change (Q.toAlgHom.comp (MvPolynomial.rename σ)) (Q.symm (pullback f a)) = _
    rw [hperm, AlgHom.comp_apply]
    change pullback r (Q (Q.symm (pullback f a))) = Q (Q.symm (pullback f a))
    rw [Q.apply_symm_apply, ← AlgHom.comp_apply, ← pullback_comp, hpf]
  have he (i : Fin n) : pullback f (homogeneous (i.val + 1) (w (i.val + 1))) =
      Q (MvPolynomial.esymm (Fin n) F₂ (i.val + 1)) := by
    rw [hQ]
    rw [show q _ = _ from DFunLike.congr_fun hq' (MvPolynomial.esymm (Fin n) F₂ (i.val + 1))]
    exact hgen i
  obtain ⟨him, hE⟩ := symmetricPresentation n (flagSpace n) (TopCat.of (BO n)) f Q w hf hsym he
  exact ⟨⟨h, q, Q, hh, hq, hQ, hf, fun σ =>
    ⟨permuteFlag σ, fun L i => congrArg L.val (σ.symm_apply_apply i),
      permuteFlag_over hp σ⟩, him, he⟩, hE⟩


open private constant_pullback_zero from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RPInfinite

theorem rankZeroStabilization (L : UniversalModel 0) (s : C(BO 0, BO 1)) :
    (∀ i ≤ 0, hPullback F₂ (TopCat.ofHom s) i (JointGeometry.Flags.Specs.whitneyValue L.bundle i) =
      JointGeometry.Flags.Specs.whitneyZeroValue (TopCat.of (BO 0)) i) ∧
    hPullback F₂ (TopCat.ofHom s) 1 (JointGeometry.Flags.Specs.whitneyValue L.bundle 1) = 0 := by
  constructor
  · intro i hi
    have hj : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    rw [JointGeometry.Flags.Specs.whitneyValue, dite_eq_left rfl,
      JointGeometry.Flags.Specs.whitneyZeroValue, dite_eq_left rfl]
    apply DirectSum.of_injective (β := H F₂ (TopCat.of (BO 0))) 0
    rw [← naturalRing.pullback_homogeneous]
    exact map_one (pullback (TopCat.ofHom s))
  · let p := ofStage (coordinateInclusion 0) 0 (UniversalBundle.zeroPlane (Fin 0))
    have hs : s = ContinuousMap.const _ (s p) := by
      ext q
      exact congrArg s (rankZero_eq q)
    rw [hs]
    exact constant_pullback_zero (X := TopCat.of (BO 0)) (Y := TopCat.of (BO 1))
      (s p) (JointGeometry.Flags.Specs.whitneyValue L.bundle 1)

theorem rankZeroFlagRing (p : C(OrderedFlags 0, BO 0)) (hp : IsFlagProjection p)
    (e : Projective ≃ₜ BO 1)
    (h : ContinuousMap.HomotopyEquiv (OrderedFlags 0) (Fin 0 → Projective))
    (hh : ∀ Q i, h.toFun Q i = e.symm (Q.val i))
    (u : H F₂ space 1) (hu : IsProjectiveGenerator u) :
    HasFlagRing u e 0 p (JointGeometry.Flags.Specs.whitneyZeroValue (TopCat.of (BO 0))) := by
  let A : FiniteFrames 0 0 := ⟨0, by ext i; exact Fin.elim0 i⟩
  let Q : OrderedFlags 0 := ⟨orderedLines A, ⟨0, A, rfl⟩⟩
  let l : OrderedFlags 0 ≃ₜ BO 0 :=
    { toFun := p
      invFun := fun _ => Q
      left_inv := fun R => Subtype.ext (funext fun i => Fin.elim0 i)
      right_inv := fun P => (rankZero_eq (p Q)).trans (rankZero_eq P).symm
      continuous_toFun := p.continuous
      continuous_invFun := continuous_const }
  have hl : Function.Injective (pullback (TopCat.ofHom p)) :=
    (homeomorphPullback (X := flagSpace 0) (Y := TopCat.of (BO 0)) l).injective
  exact (flagRing_of_splitting p hp e h hh u hu _ hl (fun i => Fin.elim0 i)).1

end Flags

open UniversalBundle (BO)
open JointGeometry.RPInfinite.Specs (Projective)

section MetricAssembly

open UniversalBundle (BO)
open UniversalClassifying (OrderedFlags)
open JointGeometry.Flags.Specs (FlagSpace flagProjection whitneyValue whitneyZeroValue)
open JointGeometry.WhitneySum.Specs (totalClass)

theorem flagRing_of_metricComparisons {m : ℕ} (B : UniversalModel m) (L : UniversalModel 0)
    (p : C(OrderedFlags (m + 1), BO (m + 1))) (hp : IsFlagProjection p)
    (e : Projective ≃ₜ BO 1)
    (h : ContinuousMap.HomotopyEquiv (OrderedFlags (m + 1)) (Fin (m + 1) → Projective))
    (hh : ∀ Q i, h.toFun Q i = e.symm (Q.val i))
    (u : H F₂ space 1) (hu : IsProjectiveGenerator u)
    (he : hPullback F₂ (TopCat.ofHom ⟨e, e.continuous⟩) 1 (whitneyValue L.bundle 1) = u)
    (hmetric : HasOrderedSplitting B L p
      (fun i => hPullback F₂ (TopCat.ofHom (lineCoordinate (m + 1) i)) 1
        (whitneyValue L.bundle 1))) :
    HasFlagRing u e (m + 1) p (whitneyValue B.bundle) ∧
      IsUniversalPresentation (m + 1) (whitneyValue B.bundle) := by
  obtain ⟨F, A, D, S, ⟨g, _⟩, _, hproj, _, _, hw⟩ := hmetric
  apply flagRing_of_splitting p hp e h hh u hu (whitneyValue B.bundle)
  · apply WhitneySum.totalPullback_injective
    intro k a b hab
    apply Flags.flagInjective B.bundle k
    have hcomp : (TopCat.ofHom ⟨F, F.continuous⟩ : TopCat.of (FlagSpace B.bundle) ⟶ flagSpace (m+1)) ≫
        TopCat.ofHom p = flagProjection B.bundle := by
      ext q
      exact hproj q
    rw [← hcomp, hPullback_comp, hPullback_comp, hab]
  · intro i
    have hsplit := WhitneySum.splitFormula A.bundle (fun j => (D j).bundle) ⟨S⟩
    have hi := congrArg (fun a : cohomology (flagSpace (m+1)) => a (i.val+1)) hsplit
    rw [WhitneySum.totalClass_component, Flags.whitneyNatural A.bundle B.bundle p g] at hi
    rw [naturalRing.pullback_homogeneous, hi, WhitneySum.homogeneous_elementarySymmetric]
    unfold MvPolynomial.esymm
    simp only [map_sum, map_prod, MvPolynomial.aeval_X, naturalRing.pullback_homogeneous]
    apply Finset.sum_congr rfl
    intro K _
    apply Finset.prod_congr rfl
    intro j _
    rw [hw j]
    change homogeneous 1 (hPullback F₂ (TopCat.ofHom (lineCoordinate (m+1) j)) 1
      (whitneyValue L.bundle 1)) = _
    rw [lineCoordinate_class e h hh, he]

/-- The real universal cup ring, with the normalized line generators on the
ordered flag bundle and the class identities for stabilization. -/
theorem universalRing : universalRingType := by
  classical
  let B (m : ℕ) : UniversalModel m :=
    BundleGeometry.tautologicalModel (ContinuousMap.id (BO (m + 1)))
  let w : ∀ n i : ℕ, H F₂ (TopCat.of (BO n)) i
    | 0, i => whitneyZeroValue (TopCat.of (BO 0)) i
    | m + 1, i => whitneyValue (B m).bundle i
  obtain ⟨e, he, hflag⟩ := UniversalClassifying.projectiveFlagComparison
  obtain ⟨u, polynomial, hpowers, hstages⟩ := RPInfinite.polynomialPresentation
  have hu : IsProjectiveGenerator u := ⟨⟨polynomial, hpowers⟩, hstages⟩
  choose p hp using exists_orderedFlagProjection
  have hline := BundleGeometry.universalLineNormalization (B 0) e he u hu
  have hgenerator :
      hPullback F₂ (TopCat.ofHom ⟨e, e.continuous⟩) 1 (w 1 1) = u := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hline
    exact h
  have hsplit (m : ℕ) := OrderedFlagGeometry.orderedSplitting (B m) (B 0) (p (m + 1)) (hp (m + 1))
  refine ⟨B, w, e, u, p, ⟨fun _ => rfl, fun _ _ => rfl⟩, he, hu, hline, ?_, hsplit, ?_, ?_⟩
  · intro n
    obtain ⟨h, hh⟩ := hflag n
    refine ⟨hp n, ?_⟩
    cases n with
    | zero =>
      exact ⟨rankZeroFlagRing (p 0) (hp 0) e h hh u hu, rankZeroPresentation⟩
    | succ m =>
      exact flagRing_of_metricComparisons (B m) (B 0) (p (m + 1)) (hp (m + 1))
        e h hh u hu hgenerator (hsplit m)
  · intro n i
    let f : flagSpace n ⟶ space := TopCat.ofHom
      ⟨fun L : OrderedFlags n => e.symm (L.val i),
        e.symm.continuous.comp (lineCoordinate n i).continuous⟩
    let g : space ⟶ TopCat.of (BO 1) := TopCat.ofHom ⟨e, e.continuous⟩
    have hfg : f ≫ g = TopCat.ofHom (lineCoordinate n i) := by
      ext L
      exact e.apply_symm_apply (L.val i)
    change hPullback F₂ (TopCat.ofHom (lineCoordinate n i)) 1 (w 1 1) =
      hPullback F₂ f 1 u
    rw [← hfg, hPullback_comp, hgenerator]
  · intro n
    cases n with
    | zero =>
      obtain ⟨s, hs, hstage⟩ := UniversalBundle.universalStabilization 0
      exact ⟨⟨s, hs⟩, hstage, rankZeroStabilization (B 0) ⟨s, hs⟩⟩
    | succ m =>
      exact Stabilization.stabilizationClasses m (B m) (B (m + 1))

end MetricAssembly
end JointGeometry.BO
