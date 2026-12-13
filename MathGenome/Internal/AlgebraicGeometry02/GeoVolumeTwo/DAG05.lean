import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgSquareZero
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DAG05

open CategoryTheory DerivedFormalization DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DgSquareZero Specs.GeoVolumeTwo.DAG05
open Specs.DerivedFormalization.Affine.CotangentComplex (Model)
open Specs.DerivedFormalization.Affine.SquareZeroMaps
open Specs.DerivedFormalization.Affine.SquareZeroHomotopy
open Specs.DerivedFormalization.Affine.Tensor (act term)
open CochainComplex.HomComplex (Cochain)
open DerivedFormalization.RightDGModule (strictMap)

universe u v

namespace GeoVolumeTwo.DAG05
noncomputable section
set_option maxHeartbeats 1000000

theorem general : Specs.GeoVolumeTwo.DAG05.general.{u,v} :=
  ⟨DgSquareZero.tangent, DgSquareZero.resolutionChange⟩

variable {k : Type u} [Field k] [CharZero k]
variable {A B : Type v} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

open private mapOfDerivation mapOfDerivation_coord from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.SquareZeroMaps
open private ordinary_eq_zero from
  MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.Affine.NonpositiveAlgebras

variable (R : Model (arrow k A B))

private theorem aug_base (a : A) :
    aug R (R.base.chainMap.f 0 a) = algebraMap A B a := by
  have h := congrArg (fun f : disc k A ⟶ disc k B => f.chainMap.f 0 a) R.triangle
  exact h

private theorem aug_mul (x y : R.algebra.complex.X 0) :
    aug R (R.algebra.mul 0 0 0 rfl x y) = aug R x * aug R y :=
  R.augmentation.map_mul 0 0 0 rfl x y

section
variable (k B) (M : Type v) [AddCommGroup M] [Module B M]

private abbrev stalk :=
  letI := Module.compHom M (algebraMap k B)
  (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℤ) (0 : ℤ)).obj (ModuleCat.of k M)

omit [CharZero k] in
private theorem off (i : ℤ) (hi : i ≠ 0) : Subsingleton ((stalk k B M).X i) := by
  let := Module.compHom M (algebraMap k B)
  exact
    ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of k M) i hi)

private def action (i j n : ℤ) (h : i+j=n) :
    (stalk k B M).X i →ₗ[k] (disc k B).complex.X j →ₗ[k] (stalk k B M).X n :=
  if e : i = 0 ∧ j = 0 then by
    obtain ⟨rfl,rfl⟩ := e
    subst n
    letI := Module.compHom M (algebraMap k B)
    change M →ₗ[k] B →ₗ[k] M
    exact LinearMap.mk₂ k (fun x b => b • x) (fun x y b => smul_add b x y)
      (fun c x b => show b • (algebraMap k B c • x) = algebraMap k B c • b • x from
        smul_comm b _ x) (fun x a b => add_smul a b x)
      (fun c x b => by rw [Algebra.smul_def, mul_smul]; rfl)
  else 0

private abbrev discrete : (disc k B).Module where
  complex _ := stalk k B M
  act := action k B M
  act_id := by
    rintro ⟨⟩ i x
    by_cases hi : i = 0
    · subst i; exact one_smul B (show M from x)
    · exact (off k B M i hi).elim _ _
  act_assoc := by
    rintro ⟨⟩ ⟨⟩ ⟨⟩ i j l x y z
    change action k B M _ _ _ _ (action k B M _ _ _ _ x y) z =
      action k B M _ _ _ _ x ((disc k B).mul j l _ rfl y z)
    by_cases hj : j = 0
    · subst j
      by_cases hl : l = 0
      · subst l
        by_cases hi : i = 0
        · subst i
          change (show B from z) • (show B from y) • (show M from x) = ((show B from y) * (show B from z)) • (show M from x)
          rw [← mul_smul, mul_comm]
        · exact (off k B M _ (by omega : i+0+0 ≠ 0)).elim _ _
      · rw [show z = (0 : (disc k B).complex.X l) from ordinary_eq_zero (CommAlgCat.of k B) l hl z]; simp
    · rw [show y = (0 : (disc k B).complex.X j) from ordinary_eq_zero (CommAlgCat.of k B) j hj y]; simp
  leibniz := by
    rintro ⟨⟩ ⟨⟩ i j n h x y
    change (stalk k B M).d n _ _ = action k B M _ _ _ _ ((stalk k B M).d i _ x) y +
      i.negOnePow • action k B M _ _ _ _ x ((NonpositiveCDGA.ordinaryComplex (CommAlgCat.of k B)).d j _ y)
    have hy : (NonpositiveCDGA.ordinaryComplex (CommAlgCat.of k B)).d j (j+1) y = (0 : (disc k B).complex.X (j+1)) := by rw [HomologicalComplex.single_obj_d]; rfl
    rw [hy]; simp [stalk, HomologicalComplex.single_obj_d]
end

section
variable {M : Type v} [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]

private def coeff (D : Derivation A B M) (i : ℤ) :
    (disc k B).complex.X i →ₗ[k] term (discrete k B M) i :=
  if h : i = 0 then by
    subst i
    letI := Module.compHom M (algebraMap k B)
    change B →ₗ[k] M
    refine ⟨D.toLinearMap.toAddHom, ?_⟩
    intro c x
    change D (c • x) = algebraMap k B c • D x
    rw [Algebra.smul_def, D.leibniz, IsScalarTower.algebraMap_apply k A B,
      D.map_algebraMap, smul_zero, add_zero]
  else 0

omit [IsScalarTower A B M] in
private theorem lift_exists (D : Derivation A B M) :
    ∃ f : Lifts R (discrete k B M), ∀ x,
      ((splitExtension (discrete k B M)).coord 0 (f.val.chainMap.f 0 x)).2 = D (aug R x) := by
  let N := discrete k B M
  let d : (disc k B).complex ⟶ N.complex () := Tensor.chainOfDegrees (coeff D) (by
    intro i x
    have h : (disc k B).complex.d i (i+1) x = 0 := by
      change (NonpositiveCDGA.ordinaryComplex (CommAlgCat.of k B)).d i (i+1) x = _
      rw [HomologicalComplex.single_obj_d]; rfl
    rw [h, map_zero]
    change (stalk k B M).d i (i+1) _ = _
    rw [HomologicalComplex.single_obj_d]; rfl)
  let F := R.augmentation.chainMap ≫ d
  have hd : Kahler.IsDerivation (underlying R.base)
      (M := Specs.DerivedFormalization.Affine.Tensor.restrict (underlying R.augmentation) N)
      (Cochain.ofHom F) := by
    constructor
    · intro i q e x
      have : q = i := by omega
      revert e; rw [this]; intro e; clear this
      rw [Cochain.ofHom_v]
      by_cases hi : i = 0
      · subst i
        change D (aug R (R.base.chainMap.f 0 x)) = 0
        exact (congrArg D (aug_base R x)).trans (D.map_algebraMap _)
      exact (off k B M i hi).elim _ _
    · intro i j n ir jr nr h hi hj hn x y
      have ei : ir = i := by omega
      have ej : jr = j := by omega
      have en : nr = n := by omega
      revert hi hj hn; rw [ei, ej, en]; intro hi hj hn; clear ei ej en
      rw [Cochain.ofHom_v, Cochain.ofHom_v, Cochain.ofHom_v]
      by_cases hn : n = 0
      · subst n
        by_cases ei : i = 0
        · subst i
          have : j = 0 := by omega
          subst j
          change D (aug R (R.algebra.mul 0 0 0 rfl x y)) =
            aug R y • D (aug R x) + ((0:ℤ)*0).negOnePow • (aug R x • D (aug R y))
          rw [aug_mul, D.leibniz, add_comm]; simp
        by_cases ep : 0 < i
        · rw [(R.algebra.nonpositive i ep).elim x 0]; simp
        · rw [(R.algebra.nonpositive j (by omega)).elim y 0]; simp
      exact (off k B M n hn).elim _ _
  refine ⟨mapOfDerivation R (splitExtension N) F hd, fun x => ?_⟩
  rw [mapOfDerivation_coord]
  rfl
end

open SemifreeDifferentials
open private multiples_single from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.SemifreeDifferentials

private theorem generate (n : ℤ) (hn : 0 ≤ n)
    (U : AddSubgroup (term (L R) n))
    (hs : ∀ (x : R.algebra.complex.X n) (b : B),
      act (L R) n 0 n (add_zero n) (symbol R (signedTensor k) n x) b ∈ U) :
    ∀ z, z ∈ U := by
  classical
  obtain ⟨V,⟨E⟩⟩ := R.semifree
  obtain ⟨_,hb,_⟩ := semifreeAfterBaseChange (signedTensor k) E R.differentials
    (underlying R.augmentation) (Tensor.moduleTensor_formulas _ _)
  intro z
  obtain ⟨c,rfl⟩ := (hb n).2 z
  induction c using DirectSum.induction_on with
  | zero => rw [map_zero]; exact U.zero_mem
  | add x y hx hy => rw [map_add]; exact U.add_mem hx hy
  | of i a =>
    erw [multiples_single]
    have hv := V.nonpositive i
    by_cases h : V.degree i = n
    · subst n
      have aux (m : ℤ) (y : R.algebra.complex.X m) (a : (disc k B).complex.X (m + -m))
          (W : AddSubgroup (term (L R) m))
          (hw : ∀ b : B, act (L R) m 0 m (add_zero m) (symbol R (signedTensor k) m y) b ∈ W) :
          act (L R) m (m + -m) m (by omega) (symbol R (signedTensor k) m y) a ∈ W := by
        have aux2 (j : ℤ) (hj : m+j=m) (b : (disc k B).complex.X j) :
            act (L R) m j m hj (symbol R (signedTensor k) m y) b ∈ W := by
          have : j = 0 := by omega
          subst j
          exact hw b
        exact aux2 _ _ a
      exact aux _ (E.component _ (Semifree.variableTerm _ _ i)) a U (hs _)
    · rw [((disc k B).nonpositive _ (by omega : 0 < n + -V.degree i)).elim a 0, map_zero]
      exact U.zero_mem

private theorem nonpos : IsNonpositive (L R) := by
  intro i hi
  have hz (x : term (L R) i) : x = 0 := by
    apply (show x ∈ (⊥ : AddSubgroup (term (L R) i)) → x = 0 from id)
    apply generate R i hi.le
    intro y b
    rw [(R.algebra.nonpositive i hi).elim y 0, map_zero, map_zero]
    exact AddSubgroup.zero_mem _
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

local instance modL : Module B (term (L R) 0) := termModule (L R)

private def bd : Submodule B (term (L R) 0) where
  carrier := Set.range ((L R).complex () |>.d (-1) 0)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y, map_add _ _ _⟩
  smul_mem' := by
    rintro b _ ⟨x,rfl⟩
    refine ⟨act (L R) (-1) 0 (-1) rfl x b, ?_⟩
    have h := (L R).leibniz (a := ()) (b := ()) (-1) 0 (-1) rfl x b
    erw [(disc k B).d_zero_apply, map_zero, smul_zero] at h
    exact h.trans (add_zero _)

open private baseChangedSymbol_d baseChangedSymbol_mul from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.RelativePathComparison

private abbrev symb := symbol R (signedTensor k) 0

private theorem symb_base (a : A) : symb R (R.base.chainMap.f 0 a) = 0 := by
  let T := signedTensor.{u,v} k
  let p := underlying R.augmentation
  let N := Specs.DerivedFormalization.Affine.Tensor.regular (disc k B).toCommDGAlgebra
  change T.tmul p (N := N) 0 0 0 rfl
    (Kahler.value R.differentials.symbol 0 0 rfl ((underlying R.base).chainMap.f 0 a))
    (disc k B).one = 0
  erw [R.differentials.symbol.property.relative 0 0 rfl a]
  change T.degree p R.differentials.module N 0
    (Tensor.pair p (N := N) 0 0 0 rfl 0 (disc k B).one) = 0
  rw [map_zero, LinearMap.zero_apply, map_zero]

private theorem symb_mul (x y : R.algebra.complex.X 0) :
    symb R (R.algebra.mul 0 0 0 rfl x y) =
      aug R y • symb R x + aug R x • symb R y := by
  have h := baseChangedSymbol_mul (signedTensor k) R.differentials
    (Tensor.moduleTensor_formulas (underlying R.augmentation) _) 0 0 0 rfl x y
  rw [zero_mul, Int.negOnePow_zero, one_smul] at h
  exact h

private theorem aug_surj : Function.Surjective (aug R) := R.surjective 0

private theorem descend {M : Type v} [AddCommGroup M] [Module B M] [Module A M]
    [IsScalarTower A B M] (p : term (L R) 0 →ₗ[B] M)
    (hp : ∀ y, p (((L R).complex ()).d (-1) 0 y) = 0) :
    ∃ D : Derivation A B M, ∀ x, D (aug R x) = p (symb R x) := by
  choose s hs using aug_surj R
  let d (b : B) := p (symb R (s b))
  have fac (x) : d (aug R x) = p (symb R x) := by
    let z := s (aug R x) - x
    have hz : aug R z = 0 := by simp [z, hs]
    have prim := NonpositiveCDGA.exists_kernel_primitive R.augmentation R.surjective R.quasiIso (-1)
    rw [show (-1:ℤ)+1 = 0 by decide] at prim
    obtain ⟨w,hw,_⟩ := prim z (R.algebra.d_zero_apply z) hz
    have h : ((L R).complex ()).d (-1) 0 (symbol R (signedTensor k) (-1) w) =
        symb R (R.algebra.complex.d (-1) 0 w) :=
      baseChangedSymbol_d (signedTensor k) R.differentials
        (Tensor.moduleTensor_formulas (underlying R.augmentation) _) (-1) w
    change R.algebra.complex.d (-1) 0 w = z at hw
    rw [hw] at h
    have he := hp (symbol R (signedTensor k) (-1) w)
    rw [h, show z = s (aug R x) - x from rfl, map_sub, map_sub, sub_eq_zero] at he
    exact he
  have mul (a b : B) : d (a*b) = a • d b + b • d a := by
    obtain ⟨x,rfl⟩ := aug_surj R a
    obtain ⟨y,rfl⟩ := aug_surj R b
    rw [← aug_mul, fac, symb_mul, map_add, map_smul, map_smul, fac, fac, add_comm]
  have base (a : A) : d (algebraMap A B a) = 0 := by
    rw [← aug_base R a, fac, symb_base, map_zero]
  let F : B →ₗ[A] M :=
    { toFun := d
      map_add' := by
        intro a b
        obtain ⟨x,rfl⟩ := aug_surj R a
        obtain ⟨y,rfl⟩ := aug_surj R b
        rw [← map_add, fac, map_add, map_add, fac, fac]
      map_smul' := by
        intro a b
        rw [Algebra.smul_def, mul, base, smul_zero, add_zero, IsScalarTower.algebraMap_smul]
        rfl }
  exact ⟨Derivation.mk' F mul, fac⟩

section
variable {M : Type v} [AddCommGroup M] [Module B M]

private theorem readLift (E : CycleComparison R (signedTensor k)
    (splitExtension (discrete k B M))) (f : Lifts R (discrete k B M)) :
    ∃ p : term (L R) 0 →ₗ[B] M,
      (∀ y, p (((L R).complex ()).d (-1) 0 y) = 0) ∧
      ∀ x, p (symb R x) =
        ((splitExtension (discrete k B M)).coord 0 (f.val.chainMap.f 0 x)).2 := by
  let g := strictMap (E.equiv f)
  let F := (g.app ()).f 0
  let p : term (L R) 0 →ₗ[B] M :=
    { toFun := fun x => F x
      map_add' := map_add F.hom
      map_smul' := fun b x => g.comm_act (a := ()) (b := ()) 0 0 0 rfl x b }
  refine ⟨p, ?_, E.read_equiv f 0⟩
  intro y
  have h := CategoryTheory.congr_fun ((g.app ()).comm (-1) 0).symm y
  simp only [ModuleCat.comp_apply] at h
  exact h.trans (by
    rw [(off k B M (-1) (by decide)).elim ((g.app ()).f (-1) y) 0]
    exact map_zero _)
end

theorem kahler : Specs.GeoVolumeTwo.DAG05.kahler.{u,v} := by
  intro k _ _ A B _ _ _ _ _ _ R
  obtain ⟨f,hf⟩ := lift_exists R (KaehlerDifferential.D A B)
  obtain ⟨E⟩ := SquareZeroMaps.mapsAreCycles R (signedTensor k)
    (Tensor.moduleTensor_formulas _ _) (splitExtension (discrete k B Ω[B⁄A]))
  obtain ⟨p,hp,hs⟩ := readLift R E f
  have he (x) : p (symb R x) = KaehlerDifferential.D A B (aug R x) := (hs x).trans (hf x)
  have surj : Function.Surjective p := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← KaehlerDifferential.span_range_derivation A B, Submodule.span_le]
    rintro _ ⟨b,rfl⟩
    obtain ⟨x,rfl⟩ := aug_surj R b
    exact ⟨_,he x⟩
  refine ⟨nonpos R,p,surj,?_,he,p.quotKerEquivOfSurjective surj,
    fun x => LinearMap.quotKerEquivOfSurjective_apply_mk p surj x⟩
  · let Q := term (L R) 0 ⧸ bd R
    let : Module A Q := Module.compHom Q (algebraMap A B)
    let : IsScalarTower A B Q := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    let q := (bd R).mkQ
    obtain ⟨D,hD⟩ := descend R q (fun y => (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩)
    let t := D.liftKaehlerDifferential.comp p
    have ht (x) : t (symb R x) = q (symb R x) := by
      rw [LinearMap.comp_apply, he, Derivation.liftKaehlerDifferential_comp_D, hD]
    have all (x) : t x = q x := by
      apply sub_eq_zero.mp
      change x ∈ (t-q).ker.toAddSubgroup
      apply generate R 0 le_rfl
      intro y b
      change t (b • symb R y) - q (b • symb R y) = 0
      rw [map_smul, map_smul, ht, sub_self]
    intro x
    constructor
    · intro hx
      apply (Submodule.Quotient.mk_eq_zero (bd R)).mp
      change q x = 0
      rw [← all, LinearMap.comp_apply, hx, map_zero]
    · rintro ⟨y,rfl⟩
      exact hp y

open Specs.DerivedFormalization.DG.HomComplex (gradedHom)

private theorem negative_zero {M : Type v} [AddCommGroup M] [Module B M]
    (h : gradedHom (L R) (discrete k B M) (-1)) : h = 0 := by
  apply Subtype.ext
  funext a
  cases a
  apply Cochain.ext
  intro i j e
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  by_cases hj : j = 0
  · rw [(nonpos R i (by omega)).elim x 0, map_zero, map_zero]
  · exact (off k B M j hj).elim _ _

theorem ordinary : Specs.GeoVolumeTwo.DAG05.ordinary.{u,v} := by
  intro k _ _ A B _ _ _ _ _ _ R M _ _
  let := Module.compHom M (algebraMap A B)
  let : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let N := discrete k B M
  let := termModule N
  let e : term N 0 ≃ₗ[B] M :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨P,E,hP⟩ := DgSquareZero.pathCriterion R N (fun i hi => off k B M i (ne_of_gt hi))
  have trivialPath {f g : Lifts R N} (h : PolynomiallyHomotopic P f g) : f = g := by
    obtain ⟨z,hz⟩ := (hP f g).mp h
    rw [negative_zero R z, map_zero] at hz
    exact E.equiv.injective (Subtype.ext (sub_eq_zero.mp hz.symm).symm)
  have existence (f : Lifts R N) :
      ∃ D : Derivation A B M, ∀ x, D (aug R x) =
        e (((splitExtension N).coord 0 (f.val.chainMap.f 0 x)).2) := by
    obtain ⟨p,hp,hs⟩ := readLift R E f
    obtain ⟨D,hD⟩ := descend R p hp
    exact ⟨D,fun x => (hD x).trans (hs x)⟩
  choose F hF using existence
  have inj : Function.Injective F := by
    intro f g h
    apply E.equiv.injective
    apply E.cycle_ext
    intro i x
    by_cases hi : i = 0
    · subst i
      rw [E.read_equiv, E.read_equiv]
      apply e.injective
      rw [← hF, ← hF, h]
    exact (off k B M i hi).elim _ _
  have surj : Function.Surjective F := by
    intro D
    obtain ⟨f,hf⟩ := lift_exists R D
    refine ⟨f, ?_⟩
    ext b
    obtain ⟨x,rfl⟩ := aug_surj R b
    exact (hF f x).trans (hf x)
  let q : Quot (PolynomiallyHomotopic (R := R) P) → Derivation A B M :=
    Quot.lift F (fun _ _ h => congrArg F (trivialPath h))
  have bij : Function.Bijective q := by
    constructor
    · intro a b
      induction a using Quot.inductionOn with
      | h f =>
        induction b using Quot.inductionOn with
        | h g => exact fun h => congrArg (Quot.mk _) (inj (a₁ := f) (a₂ := g) h)
    · intro d
      obtain ⟨f,rfl⟩ := surj d
      exact ⟨Quot.mk _ f,rfl⟩
  exact ⟨N,off k B M,e,P,Equiv.ofBijective q bij,hF⟩

end
end GeoVolumeTwo.DAG05
