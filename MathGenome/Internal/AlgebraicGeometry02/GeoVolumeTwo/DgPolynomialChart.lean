import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgPolynomialChart
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgTargetLocalization
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.OrdinaryStalkComparison

open CategoryTheory DerivedFormalization DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DAG01 Specs.GeoVolumeTwo.DgCotangent
open Specs.GeoVolumeTwo.DgPolynomialChart
open private represented from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor
open private localized from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgTor
open private transportedSubsingleton from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.OrdinaryStalkComparison
open DerivedFormalization.Affine.Semifree
universe u v
namespace GeoVolumeTwo.DgPolynomialChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (k : Type u) [Field k] [CharZero k] (A : Type v) [CommRing A] [Algebra k A] (n : ℕ)
private abbrev V (n : ℕ) : Variables.{v} := ⟨ULift.{v} (Fin n), fun _ => 0, fun _ => le_rfl⟩
private abbrev St (A : Type v) [CommRing A] [Algebra k A] := OrdinaryStalkComparison.transported.{u,v,0} k A
private theorem wt (m : (V.{v} n).Exponent) : (V n).weight m = 0 := by
  simp [Variables.weight, Finsupp.weight_apply, V]
private theorem adm (m : (V.{v} n).Exponent) : (V n).Admissible m := by
  intro x hx
  simp at hx

private abbrev expEquiv : (V.{v} n).Exponent ≃+ (Fin n →₀ ℕ) :=
  Finsupp.domCongr Equiv.ulift

private abbrev mono (m : (V.{v} n).Monomial) :=
  homogeneousTerm (St k A) (V.{v} n) 0 m (r := 0) (by rw [wt]; rfl)

private def assemble (U : Variables.{v}) (f : ∀ m, Coefficient (St k A) U 0 m →ₗ[k] (St k (Poly A n)).complex.X 0) :
    Semifree.Polynomial (St k A) U 0 →ₗ[k] (St k (Poly A n)).complex.X 0 := by
  classical
  exact DirectSum.toModule k _ _ f

private lemma assemble_term (U : Variables.{v}) (f : ∀ m, Coefficient (St k A) U 0 m →ₗ[k] (St k (Poly A n)).complex.X 0)
    (m : U.Monomial) (a : Coefficient (St k A) U 0 m) :
    assemble k A n U f (Semifree.term (St k A) U 0 m a) = f m a := by
  classical
  exact DirectSum.toModule_lof k m a

private def readPoly : Semifree.Polynomial (St k A) (V.{v} n) 0 →ₗ[k] (St k (Poly A n)).complex.X 0 := by
  classical
  refine assemble k A n (V n) fun m => LinearMap.comp ?_
    (castDegree (St k A).complex.X (show 0 - (V.{v} n).weight m.val = 0 by rw [wt]; rfl))
  exact { toFun := fun a => ULift.up (MvPolynomial.monomial (expEquiv n m.val) a.down)
          map_add' := fun a b => congrArg ULift.up (map_add _ a.down b.down)
          map_smul' := fun r a => congrArg ULift.up
            ((MvPolynomial.monomial (expEquiv n m.val) (R := A)).restrictScalars k |>.map_smul r a.down) }

omit [CharZero k] in
private theorem cast_cancel (X : ℤ → ModuleCat.{v} k) {i j : ℤ} (h : i = j) (x : X i) :
    castDegree X h.symm (castDegree X h x) = x := by subst j; rfl

private theorem read_mono (m : (V.{v} n).Monomial) (a : (St k A).complex.X 0) :
    readPoly k A n (mono k A n m a) =
      ULift.up (MvPolynomial.monomial (R := A) (expEquiv n m.val) a.down) := by
  classical
  simp only [readPoly, mono, homogeneousTerm, LinearMap.comp_apply, assemble_term]
  rw [cast_cancel]
  rfl

open private polynomial_induction from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.SemifreeAlgebras
private theorem mono_induction (P : Semifree.Polynomial (St k A) (V.{v} n) 0 → Prop) (z : P 0)
    (single : ∀ m a, P (mono k A n m a)) (add : ∀ a b, P a → P b → P (a+b))
    (x : Semifree.Polynomial (St k A) (V.{v} n) 0) : P x := by
  classical
  refine polynomial_induction (St k A) (V n) P z ?_ add x
  intro m a
  have h : 0 - (V.{v} n).weight m.val = 0 := by rw [wt]; rfl
  have e := single m (castDegree (St k A).complex.X h a)
  unfold mono homogeneousTerm at e
  rw [LinearMap.comp_apply, cast_cancel] at e
  exact e

private theorem read_coeff (m : (V.{v} n).Monomial) (x : Semifree.Polynomial (St k A) (V.{v} n) 0) :
    ((readPoly k A n x).down : Poly A n).coeff (expEquiv n m.val) =
      (castDegree (St k A).complex.X (show 0 - (V.{v} n).weight m.val = 0 by rw [wt]; rfl) (x m)).down := by
  classical
  induction x using mono_induction k A n with
  | z => simp
  | add a b ha hb =>
    rw [map_add, DFinsupp.add_apply, map_add]
    exact congrArg₂ (· + ·) ha hb
  | single p a =>
    rw [read_mono, MvPolynomial.coeff_monomial]
    by_cases h : p = m
    · subst p
      simp [mono, homogeneousTerm, Semifree.term, DirectSum.lof_apply, cast_cancel]
    · have ne : p.val ≠ m.val := fun e => h (Subtype.ext e)
      rw [ite_eq_right (show expEquiv n p.val ≠ expEquiv n m.val from fun e => ne ((expEquiv n).injective e))]
      unfold mono homogeneousTerm
      let : DecidableEq (V.{v} n).Index := fun _ _ => Classical.propDecidable _
      rw [LinearMap.comp_apply, show (Semifree.term (St k A) (V n) 0 p _) m = 0 from DFinsupp.single_eq_of_ne (Ne.symm h), map_zero]
      rfl

private theorem read_bij : Function.Bijective (readPoly k A n) := by
  constructor
  · intro x y e
    apply DFinsupp.ext
    intro m
    have h := (read_coeff k A n m x).symm.trans (by rw [e, read_coeff])
    have he := ULift.ext h
    have q := congrArg (castDegree (St k A).complex.X (show 0 - (V.{v} n).weight m.val = 0 by rw [wt]; rfl).symm) he
    rwa [cast_cancel, cast_cancel] at q
  · rintro ⟨p⟩
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨x,hx⟩ := hp
      obtain ⟨y,hy⟩ := hq
      exact ⟨x+y, by rw [map_add,hx,hy]; rfl⟩
    | monomial d a =>
      obtain ⟨m,rfl⟩ := (expEquiv.{v} n).surjective d
      exact ⟨mono k A n ⟨m,adm n m⟩ (ULift.up a), read_mono k A n _ _⟩

private theorem read_mul (x y : Semifree.Polynomial (St k A) (V.{v} n) 0) :
    readPoly k A n (polynomialMul (St k A) (V.{v} n) 0 0 0 rfl x y) =
      (St k (Poly A n)).mul 0 0 0 rfl (readPoly k A n x) (readPoly k A n y) := by
  classical
  induction x using mono_induction k A n with
  | z => simp; exact congrArg ULift.up (zero_mul ((readPoly k A n y).down : Poly A n)).symm
  | add a b ha hb => simp [ha,hb]; exact congrArg ULift.up (add_mul (R := Poly A n) _ _ _).symm
  | single m a =>
    induction y using mono_induction k A n with
    | z => simp; exact congrArg ULift.up (mul_zero ((readPoly k A n (mono k A n m a)).down : Poly A n)).symm
    | add c d hc hd => simp [hc,hd]; exact congrArg ULift.up (mul_add (R := Poly A n) _ _ _).symm
    | single p b =>
      have hi : (V.{v} n).inversions m.val p.val = 0 := by
        simp [Variables.inversions,V]
      rw [polynomialMul_homogeneousTerm, dite_eq_left (adm n _), hi, mul_zero,
        show ((0:ℤ)+0).negOnePow = 1 from Int.negOnePow_zero, one_smul]
      rw [read_mono, read_mono]
      refine (read_mono k A n ⟨m.val+p.val,adm n _⟩ (ULift.up ((a.down : A) * (b.down : A)))).trans ?_
      change ULift.up (MvPolynomial.monomial (R := A) (expEquiv n (m.val+p.val)) ((a.down : A) * (b.down : A))) =
        ULift.up (MvPolynomial.monomial (R := A) (expEquiv n m.val) (a.down : A) * MvPolynomial.monomial (R := A) (expEquiv n p.val) b.down)
      rw [map_add, MvPolynomial.monomial_mul_monomial]

private theorem away (i : ℤ) (hi : i ≠ 0) : Subsingleton ((St k A).complex.X i) :=
  transportedSubsingleton.{u,v,0} (R := A) i hi

private theorem polyAway (i : ℤ) (hi : i ≠ 0) :
    Subsingleton (Semifree.Polynomial (St k A) (V.{v} n) i) := by
  refine ⟨fun x y => DFinsupp.ext fun m => ?_⟩
  exact (away k A _ (by rw [wt, sub_zero]; exact hi)).elim _ _

private def component (i : ℤ) :
    Semifree.Polynomial (St k A) (V.{v} n) i ≃ₗ[k] (St k (Poly A n)).complex.X i := by
  by_cases hi : i = 0
  · subst i
    exact LinearEquiv.ofBijective _ (read_bij k A n)
  · have := polyAway k A n i hi
    have := away k (Poly A n) i hi
    exact LinearEquiv.ofSubsingleton _ _

private theorem atZero (x : Semifree.Polynomial (St k A) (V.{v} n) 0) :
    component k A n 0 x = readPoly k A n x := by
  unfold component
  rw [dite_eq_left rfl]
  rfl

private theorem base (i : ℤ) (a : (St k A).complex.X i) :
    component k A n i (coefficient (St k A) (V n) i a) =
      (stalkMap k A (Poly A n)).chainMap.f i a := by
  by_cases hi : i = 0
  · subst i
    rw [atZero]
    refine (read_mono k A n (V n).constant a).trans ?_
    change ULift.up (MvPolynomial.monomial (R := A) (expEquiv n 0) a.down) =
      ULift.up (MvPolynomial.C (a.down : A) : Poly A n)
    rw [map_zero, MvPolynomial.C_apply]
  · exact (away k (Poly A n) i hi).elim _ _

private def presentation :
    StagedPresentation (St k A) (V.{v} n) (stalkMap k A (Poly A n)) where
  component := component k A n
  map_base := base k A n
  map_one := by rw [base]; rfl
  map_mul i j l h x y := by
    subst l
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        exact (by change component k A n 0 _ = _; rw [atZero, atZero, atZero]; exact read_mul k A n x y)
      exact (away k (Poly A n) _ (by omega)).elim _ _
    rw [(polyAway k A n i hi).elim x 0, map_zero, LinearMap.zero_apply, map_zero, map_zero]
    rw [map_zero, LinearMap.zero_apply]
  stages := ⟨PUnit, inferInstance, wellFounded_lt, fun _ => PUnit.unit⟩
  earlier x := by
    intro m hm
    exact (hm ((away k A _ (by rw [wt]; change (0:ℤ)+1-0 ≠ 0; decide)).elim _ _)).elim

private def resolution : SemifreeResolution (stalkMap k A (Poly A n)) :=
  ⟨_, _, 𝟙 _, Category.comp_id _, ⟨V n, ⟨presentation k A n⟩⟩,
    fun i x => ⟨x,rfl⟩, by unfold DerivedFormalization.Affine.NonpositiveCDGA.IsQuasiIso; infer_instance⟩

open DerivedFormalization.Affine.SemifreeDifferentials
open private freeGenerator multiples_freeGenerator freeModule multiples_act multiples_single single from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.SemifreeDifferentials
open Specs.DerivedFormalization.Affine.Tensor (term act)

private theorem coeffAway (i : ℤ) (hi : i ≠ 0) :
    Subsingleton (Coefficients (St k A).toCommDGAlgebra (V.{v} n) i) := by
  refine ⟨fun x y => DFinsupp.ext fun m => ?_⟩
  exact (away k A _ (by change i + -(0:ℤ) ≠ 0; omega)).elim _ _

private def fromBasis {M : (St k A).Module}
    (e : ∀ x, Tensor.term M ((V.{v} n).degree x)) (h : IsGradedBasis (V := V n) e) :
    freeModule (St k A).toCommDGAlgebra (V.{v} n) ≅ M :=
  DG.CoefficientLift.isoOfComponents
    (fun _ i => LinearEquiv.ofBijective _ (h i))
    (by
      rintro ⟨⟩ i x
      by_cases hi : i = 0
      · subst i
        have := coeffAway k A n 1 (by decide)
        exact (Function.Surjective.subsingleton (h 1).2).elim _ _
      change multiples e (i+1) _ = _
      have hx : x = 0 := (coeffAway k A n i hi).elim _ _
      rw [hx]
      simp)
    (by rintro ⟨⟩ ⟨⟩ i j l r x a; exact multiples_act e i j l r x a)

private lemma sumSingle {U : Variables.{v}} [Fintype U.Index]
    {D : DerivedFormalization.Affine.CommDGAlgebra.{u,v} k} (x : Coefficients D U 0) :
    ∑ i, single D U 0 i (x i) = x := by
  classical
  apply DFinsupp.ext
  intro j
  rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j]
  · exact DFinsupp.single_eq_same
  · intro i _ hi
    exact DFinsupp.single_eq_of_ne (Ne.symm hi)
  · simp

variable (M : Type v) [AddCommGroup M] [Module A M]
private abbrev X := (HomologicalComplex.single _ (.up ℤ) (0:ℤ)).obj (ModuleCat.of A M)

private theorem strictFree (E : OrdinaryStalkComparison.Comparison.{u,v,0} k A)
    (b : Module.Basis (V.{v} n).Index A M) :
    ∃ q : freeModule (St k A).toCommDGAlgebra (V.{v} n) ≅ E.strict.functor.obj (X A M),
      ∀ j, (q.hom.app ()).f 0 (freeGenerator (St k A).toCommDGAlgebra (V n) j) =
        ((E.terms.app (X A M)).hom.f 0) (b j) := by
  classical
  let Y := X A M
  let F := E.strict.functor.obj Y
  let T (i : ℤ) := (E.terms.app Y).hom.f i
  have ht (i : ℤ) : Function.Bijective (T i) := (ConcreteCategory.bijective_of_isIso (T i))
  let e : ∀ x, Tensor.term F ((V.{v} n).degree x) := fun x => T 0 (b x)
  refine ⟨fromBasis k A n e ?_, fun j => multiples_freeGenerator (V := V n) (M := F) e j⟩
  intro i
  by_cases hi : i = 0
  · subst i
    have : Fintype (V.{v} n).Index := inferInstanceAs (Fintype (ULift.{v} (Fin n)))
    let L := Coefficients (St k A).toCommDGAlgebra (V.{v} n) 0
    let c : L ≃ ((V.{v} n).Index → A) := (DFinsupp.equivFunOnFintype).trans
      (Equiv.piCongrRight fun _ => Equiv.ulift)
    have formula (x : L) : multiples (V := V n) e 0 x = T 0 (b.equivFun.symm (c x)) := by
      conv_lhs => arg 2; rw [← sumSingle k (U := V n) (D := (St k A).toCommDGAlgebra) x]
      rw [map_sum, Module.Basis.equivFun_symm_apply]
      change _ = T 0 (∑ j, c x j • b j)
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [multiples_single]
      have h := E.action Y 0 (c x j) (b j)
      rw [E.scalar_apply] at h
      exact h
    change Function.Bijective (fun x : L => multiples (V := V n) e 0 x)
    simp_rw [formula]
    exact (ht 0).comp (b.equivFun.symm.bijective.comp c.bijective)
  · have := coeffAway k A n i hi
    have h : Subsingleton (Y.X i) := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of A M) i hi)
    have : Subsingleton (((OrdinaryStalkComparison.restrictComplex.{u,v,0} k A).obj Y).X i) := h
    have h' : Subsingleton (Tensor.term F i) := (ht i).2.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, h'.elim _ _⟩⟩

/-- The strict comparison for the polynomial differentials after scalar extension.
It sends the universal symbols of the variables to their ordinary differentials. -/
theorem polynomialDifferentials (P : Type v) [CommRing P] [Algebra k P] [Algebra A P]
    [Algebra (Poly A n) P] [IsScalarTower A (Poly A n) P] [IsScalarTower k (Poly A n) P]
    (S : Submonoid (Poly A n)) [IsLocalization S P]
    (E : OrdinaryStalkComparison.Comparison.{u,v,0} k P) :
    let O := differentials (stalkMap k A (Poly A n))
    let g := stalkMap k (Poly A n) P
    let Y := X P (KaehlerDifferential A P)
    ∃ q : (Tensor.baseChange g).obj O.module ≅ E.strict.functor.obj Y,
      ∀ i : Fin n, (q.hom.app ()).f 0
        ((signedTensor k).tmul g 0 0 0 rfl
          (Kahler.value O.symbol 0 0 rfl (ULift.up (MvPolynomial.X i : Poly A n)))
          (St k P).one) =
        ((E.terms.app Y).hom.f 0) (KaehlerDifferential.D A P
          (algebraMap (Poly A n) P (MvPolynomial.X i))) := by
  intro O g Y
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := P) S
  let b := ((KaehlerDifferential.mvPolynomialBasis A (Fin n)).baseChange P).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (Poly A n) P)
  obtain ⟨q,hq⟩ := strictFree k P n (KaehlerDifferential A P) E (b.reindex Equiv.ulift.symm)
  obtain ⟨_, h, _⟩ := DgCotangent.basis.2 (signedTensor k) (presentation k A n) O g
    (Tensor.moduleTensor_formulas g _)
  let p := fromBasis k P n _ h
  refine ⟨p.symm ≪≫ q, fun i => ?_⟩
  let j : (V.{v} n).Index := ULift.up i
  let z := freeGenerator (St k P).toCommDGAlgebra (V n) j
  have var : (presentation k A n).component 0 (variableTerm (St k A) (V n) j) =
      ULift.up (MvPolynomial.X i : Poly A n) := by
    change component k A n 0 _ = _
    rw [atZero]
    refine (read_mono k A n ((V n).singleton j) (St k A).one).trans ?_
    have ex : expEquiv n ((V n).singleton j).val = Finsupp.single i 1 := by
      simp [Variables.singleton, expEquiv, j]
    rw [ex]
    rfl
  rw [← var]
  have hz := multiples_freeGenerator (V := V n) (B := (St k P).toCommDGAlgebra)
    (M := (Tensor.baseChange g).obj O.module)
    (fun x => (signedTensor k).tmul g 0 0 0 rfl (generator (presentation k A n) O x) (St k P).one) j
  change (p.hom.app ()).f 0 z = _ at hz
  have cancel := ((RightDGModuleModel.eval () ⋙ HomologicalComplex.eval _ _ (0:ℤ)).mapIso p).hom_inv_id
  change (q.hom.app ()).f 0 ((p.inv.app ()).f 0 ((signedTensor k).tmul g 0 0 0 rfl
    (generator (presentation k A n) O j) (St k P).one)) = _
  rw [← hz]
  have ez : (p.inv.app ()).f 0 ((p.hom.app ()).f 0 z) = z := ConcreteCategory.congr_hom cancel z
  rw [ez]
  refine (hq j).trans ?_
  congr 1
  rw [Module.Basis.reindex_apply]
  change b i = _
  simp only [b, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply]
  have hd := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap A (Poly A n) P
    (MvPolynomial.X i)
  rw [LinearEquiv.symm_apply_eq] at hd
  exact hd.symm

theorem localization : Specs.GeoVolumeTwo.DgPolynomialChart.localization.{u,v} := by
  intro k _ _ A P _ _ _ _ _ _ n chart R
  obtain ⟨a, t, S, loc⟩ := chart
  have tower : IsScalarTower k (Poly A n) P := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply k A P,
      IsScalarTower.algebraMap_apply k A (Poly A n),
      IsScalarTower.algebraMap_apply A (Poly A n) P]
  let Q := resolution k A n
  let g := stalkMap k (Poly A n) P
  obtain ⟨l⟩ := DgTargetLocalization.localization k A (Poly A n) P S Q R
  have flat := DerivedTensor.semiFree_kFlat ((DgCotangent.semifree Q.base Q.semifree).2 Q.augmentation)
  obtain ⟨E⟩ := OrdinaryStalkComparison.comparison.{u,v,0} k P
  obtain ⟨q,_⟩ := polynomialDifferentials k A n P S E
  let f := (Tensor.baseChange g).mapIso (Tensor.baseChangeId (differentials Q.base).module)
  exact ⟨E, ⟨l.symm ≪≫ DerivedTensor.extensionOnFlat g flat ≪≫ localized (f ≪≫ q)⟩⟩

end
end GeoVolumeTwo.DgPolynomialChart
