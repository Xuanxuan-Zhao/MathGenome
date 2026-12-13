import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgRegularChart
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgPolynomialChart
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Koszul
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.KoszulZeroLocus
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.RegularSequence.AssociatedGraded

open CategoryTheory DerivedFormalization DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DAG01 Specs.GeoVolumeTwo.DgCotangent
open Specs.GeoVolumeTwo.DgRegularChart
open scoped TensorProduct
open private represented from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor
universe u v
namespace GeoVolumeTwo.DgRegularChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (A : Type v) [CommRing A] {P : Type v} [CommRing P] [Algebra A P]
def onIdeal (I : Ideal P) : I →ₗ[P] Diff A I where
  toFun x := 1 ⊗ₜ[P] KaehlerDifferential.D A P x.val
  map_add' x y := by simp [TensorProduct.tmul_add]
  map_smul' r x := by
    have hx : algebraMap P (P ⧸ I) x.val = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr x.property
    simp only [SetLike.val_smul, smul_eq_mul, Derivation.leibniz, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one,
      hx, TensorProduct.zero_tmul, add_zero, RingHom.id_apply]

theorem differential (I : Ideal P) : ∃ d : Specs.GeoVolumeTwo.DgRegularChart.Arrow A I, Formula A I d := by
  have h : ∀ x y : I, onIdeal A I (x * y) = 0 := by
    intro x y
    change onIdeal A I (x.val • y) = 0
    rw [map_smul, ← IsScalarTower.algebraMap_smul (P ⧸ I) x.val,
      show algebraMap P (P ⧸ I) x.val = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr x.property,
      zero_smul]
  exact ⟨LinearMap.extendScalarsOfSurjective (Ideal.Quotient.mk_surjective)
    (Ideal.Cotangent.lift (onIdeal A I) h), fun _ => rfl⟩

open Specs.DerivedFormalization.Affine.CotangentComplex
open Specs.DerivedFormalization.Affine.KoszulZeroLocus
open SemifreeDifferentials
open Specs.DerivedFormalization.Affine.ResolvedCotangentSequence (extendedSymbol)
variable (k : Type u) [Field k] [CharZero k] [Algebra k P]

abbrev W (r : ℕ) := liftVariables.{v,0} (exteriorVariables r)

abbrev symb {k : Type u} [Field k] [CharZero k] {C D : CDGA.{u,v} k} {f : C ⟶ D}
    (R : SemifreeResolution f) (i : ℤ) (x : R.obj.complex.X i) :=
  extendedSymbol (signedTensor k) (differentials R.base) R.augmentation i 0 i (add_zero _) x D.one

theorem relative (r : ℕ) (f : Fin r → P)
    (hf : RingTheory.Sequence.IsRegular P (List.ofFn f)) :
    ∃ (R : SemifreeResolution (stalkMap k P (P ⧸ Ideal.ofList (List.ofFn f))))
      (y : (W.{v} r).Index → R.obj.complex.X (-1)),
      (∀ i, R.obj.complex.d (-1) 0 (y i) = R.base.chainMap.f 0 (ULift.up (f i.down.down))) ∧
      IsGradedBasis (V := W r) (M := cotangent R) (fun i => symb R (-1) (y i)) := by
  let C := CommAlgCat.of k P
  obtain ⟨Q⟩ := KoszulZeroLocus.exists_koszulAlgebra C r f
  obtain ⟨hs,hq⟩ := KoszulZeroLocus.augmentation_isResolution Q hf
  let F := cdgaLift.{u,v,0} k
  obtain ⟨L⟩ := CotangentComplex.modelEnlargement.{u,v,0} (model (Q.resolution hs hq))
    (signedTensor k) (signedTensor k) Tensor.moduleTensor_formulas Tensor.moduleTensor_formulas
  let R : SemifreeResolution (F.map (quotientMap C f)) :=
    ⟨_, F.map Q.base, F.map Q.augmentation,
      by rw [← F.map_comp, Q.augmentation_base], L.semifree, L.surjective, L.quasiIso⟩
  obtain ⟨E,hE,_⟩ := CotangentComplex.presentationEnlargement.{u,v,0} Q.base _ Q.exterior
  obtain ⟨_,hb,_⟩ := DgCotangent.basis.2 (signedTensor k) E (differentials R.base) R.augmentation
    (Tensor.moduleTensor_formulas _ _)
  refine ⟨R, fun i => E.component (-1) (Semifree.variableTerm _ _ i), ?_, hb⟩
  rintro ⟨⟨i⟩⟩
  refine (congrArg (R.obj.complex.d (-1) 0) (hE (ULift.up i))).trans ?_
  exact congrArg ULift.up (Q.d_generator i)


open private unitTensor from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.CotangentComplex
open private transportedSubsingleton from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.OrdinaryStalkComparison
open Specs.DerivedFormalization.Affine.Tensor (term act)
section
variable {k : Type u} [Field k] [CharZero k] {C D : CDGA.{u,v} k} {g : C ⟶ D}
    (R : SemifreeResolution g)

theorem d_symb (i : ℤ) (x : R.obj.complex.X i) :
    ((cotangent R).complex ()).d i (i+1) (symb R i x) =
      symb R (i+1) (R.obj.complex.d i (i+1) x) := by
  let O := differentials R.base
  let a := unitTensor (T := signedTensor k) R.augmentation O.module
    (Tensor.moduleTensor_formulas _ _)
  let z := Kahler.value O.symbol i i (add_zero _) x
  have h := ConcreteCategory.congr_hom ((a.app ()).comm i (i+1)) z
  simp only [ModuleCat.comp_apply] at h
  unfold z at h
  rw [differential_symbol] at h
  exact h

theorem primitiveAt (i j : ℤ) (e : i+1=j) (x : R.obj.complex.X j)
    (hx : R.obj.complex.d j (j+1) x = 0) (h : R.augmentation.chainMap.f j x = 0) :
    ∃ y : R.obj.complex.X i, R.obj.complex.d i j y = x := by
  subst j
  obtain ⟨y,hy,_⟩ := NonpositiveCDGA.exists_kernel_primitive R.augmentation R.surjective
    R.quasiIso i x hx h
  exact ⟨y,hy⟩

theorem primitive (x : R.obj.complex.X 0) (h : R.augmentation.chainMap.f 0 x = 0) :
    ∃ y : R.obj.complex.X (-1), R.obj.complex.d (-1) 0 y = x := by
  exact primitiveAt R (-1) 0 (by decide) x ((R.obj.nonpositive 1 (by decide)).elim _ _) h

theorem symb_eq (hD : Subsingleton (D.complex.X (-1)))
    (hR : Subsingleton (term (cotangent R) (-2)))
    (y z : R.obj.complex.X (-1)) (h : R.obj.complex.d (-1) 0 y = R.obj.complex.d (-1) 0 z) :
    symb R (-1) y = symb R (-1) z := by
  obtain ⟨w,hw⟩ := primitiveAt R (-2) (-1) (by decide) (y-z)
    (by rw [map_sub]; exact sub_eq_zero.mpr h) (hD.elim _ _)
  have e := (d_symb R (-2) w).symm
  change symb R (-1) (R.obj.complex.d (-2) (-1) w) =
    ((cotangent R).complex ()).d (-2) (-1) (symb R (-2) w) at e
  rw [hw, hR.elim (symb R (-2) w) 0, map_zero] at e
  unfold symb extendedSymbol ResolvedCotangentSequence.symbol Tensor.ModuleTensor.tmul at e ⊢
  simp only [← Tensor.pair_apply, map_sub, LinearMap.sub_apply, sub_eq_zero] at e
  exact e
end

theorem concentrated {B : Type v} [CommRing B] [Algebra k B] {r : ℕ}
    {M : (OrdinaryStalkComparison.transported.{u,v,0} k B).Module}
    {e : ∀ i, term M ((W.{v} r).degree i)} (h : IsGradedBasis (V := W r) e)
    (n : ℤ) (hn : n ≠ -1) : Subsingleton (term M n) := by
  have : Subsingleton (Coefficients
      (OrdinaryStalkComparison.transported.{u,v,0} k B).toCommDGAlgebra (W.{v} r) n) := by
    refine ⟨fun x y => DFinsupp.ext fun i => ?_⟩
    exact (transportedSubsingleton.{u,v,0} (k := k) (R := B) (n + -(-1 : ℤ)) (by omega)).elim _ _
  exact (h n).2.subsingleton


open CategoryTheory.Limits
open private iso_inv_apply from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.CotangentBaseChange
open Specs.DerivedFormalization.Affine.CotangentBaseChange (OrdinaryFlat)
open private tensorIsPushout from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedAffineBaseChange

section
variable {k : Type u} [Field k] [CharZero k] {C D B : CDGA.{u,v} k}

/-- Flat epimorphism on the source, with an already localized target.
The strict isomorphism preserves the particular lifts of the equations. -/
theorem changeBase (a : C ⟶ D) (b : D ⟶ B) [Epi a] (ha : OrdinaryFlat a)
    (R : SemifreeResolution (a ≫ b)) :
    ∃ (S : SemifreeResolution b) (p : R.obj ⟶ S.obj) (e : cotangent R ≅ cotangent S),
      R.base ≫ p = a ≫ S.base ∧
      ∀ (i : ℤ) (x : R.obj.complex.X i),
        (e.hom.app ()).f i (symb R i x) = symb S i (p.chainMap.f i x) := by
  let X := Specs.GeoVolumeTwo.DgCotensor.square R.base a
  let Y : PushoutCocone (a ≫ b) a := PushoutCocone.mk (𝟙 B) b (Category.comp_id _)
  have hY : IsPushout (a ≫ b) a (𝟙 B) b := IsPushout.of_vert_isIso_epi ⟨Category.comp_id _⟩
  obtain ⟨F,_⟩ := DgCotensor.flat R a ha X Y
    ⟨(tensorIsPushout (coproduct k) R.base a).isColimit⟩ ⟨hY.isColimit⟩
  let S : SemifreeResolution b :=
    ⟨_, X.inr, F.augmentation, F.right, F.semifree, F.surjective, F.quasiIso⟩
  let j := Tensor.baseChangeId (cotangent R)
  refine ⟨S, X.inl, j.symm ≪≫ F.iso, X.condition, fun i x => ?_⟩
  let w := Tensor.pure (𝟙 B.toCommDGAlgebra) (N := Tensor.regular B.toCommDGAlgebra)
    i 0 i (add_zero i) (symb R i x) B.one
  have hw : (j.hom.app ()).f i w = symb R i x :=
    (Tensor.baseChangeId_pure (cotangent R) i 0 i (add_zero i) _ _).trans
      ((cotangent R).act_id () i _)
  have hc : (j.inv.app ()).f i (symb R i x) = w := by
    rw [← hw]
    exact iso_inv_apply (D := B) j i w
  change (F.iso.hom.app ()).f i ((j.inv.app ()).f i (symb R i x)) = _
  rw [hc]
  refine (F.onSymbols i 0 0 i i (add_zero i) (add_zero i) x B.one B.one).trans ?_
  have h : Y.pt.mul 0 0 0 rfl (Y.inl.chainMap.f 0 B.one) B.one = B.one :=
    B.toCommDGAlgebra.toDGAlgebra.id_comp 0 B.one
  exact congrArg (CotangentBaseChange.symbolTensor (signedTensor k) (differentials S.base)
    S.augmentation i 0 i (add_zero _) (X.inl.chainMap.f i x)) h


theorem quasi_of_class {M N : B.Module} (f : M ⟶ N)
    (h : IsIso ((RightDGModule.toHomotopyCategory (oneObject B)).map f)) :
    _root_.QuasiIso (f.app ()) := by
  let F := RightDGModule.toHomotopyCategory (oneObject B)
  obtain ⟨g,hg⟩ := RightDGModule.homotopyClass_surjective (inv (F.map f))
  have e₁ : F.map (f ≫ g) = F.map (𝟙 M) := by
    change F.map g = _ at hg
    rw [F.map_comp, hg, IsIso.hom_inv_id, F.map_id]
  have e₂ : F.map (g ≫ f) = F.map (𝟙 N) := by
    change F.map g = _ at hg
    rw [F.map_comp, hg, IsIso.inv_hom_id, F.map_id]; rfl
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨HomologicalComplex.homologyMap (g.app ()) i, ?_, ?_⟩
  · rw [← HomologicalComplex.homologyMap_comp]
    exact (RightDGModule.homologyMap_eq_of_homotopyClass_eq
      (f := f ≫ g) (g := 𝟙 M) e₁ () i).trans (HomologicalComplex.homologyMap_id _ _)
  · rw [← HomologicalComplex.homologyMap_comp]
    exact (RightDGModule.homologyMap_eq_of_homotopyClass_eq
      (f := g ≫ f) (g := 𝟙 N) e₂ () i).trans (HomologicalComplex.homologyMap_id _ _)

theorem relativeComparison (a : C ⟶ D) (b : D ⟶ B) [Epi a] (ha : OrdinaryFlat a)
    (R : SemifreeResolution (a ≫ b)) (K : SemifreeResolution b) :
    ∃ (p : R.obj ⟶ K.obj) (m : cotangent R ⟶ cotangent K),
      R.base ≫ p = a ≫ K.base ∧ _root_.QuasiIso (m.app ()) ∧
      ∀ (i : ℤ) (x : R.obj.complex.X i),
        (m.app ()).f i (symb R i x) = symb K i (p.chainMap.f i x) := by
  obtain ⟨S,p,e,hp,he⟩ := changeBase a b ha R
  obtain ⟨U⟩ := DgCotangent.comparison b
  let l := U.lift (model S) (model K)
  refine ⟨p ≫ l.hom, e.hom ≫ U.map l, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hp, Category.assoc]
    exact congrArg (fun t => a ≫ t) l.base_comm
  · apply quasi_of_class (B := B)
    rw [Functor.map_comp]
    have h : IsIso ((RightDGModule.toHomotopyCategory (oneObject B)).map (U.map l)) := U.iso l
    infer_instance
  · intro i x
    rw [RightDGModuleModel.comp_app, HomologicalComplex.comp_f, ModuleCat.comp_apply, he]
    exact U.induced l i 0 i (add_zero i) (p.chainMap.f i x) B.one


open Specs.DerivedFormalization.Affine.ResolvedCotangentSequence (extend underlying symbol)
open Specs.DerivedFormalization.Affine.Tensor (regular)
open Specs.DerivedFormalization.Affine.FlatFiltration (GradedSplit)
open private composeUnit transportPure from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.ResolvedCotangentSequence
variable {U : CDGA.{u,v} k} (f : U ⟶ C) (hf : SemifreeExtension f)
    {g : C ⟶ B} (R : SemifreeResolution g)

def absolute : SemifreeResolution (f ≫ g) :=
  ⟨R.obj, f ≫ R.base, R.augmentation, by rw [Category.assoc, R.commutes],
    ResolvedCotangentSequence.concatenation _ _ hf R.semifree, R.surjective, R.quasiIso⟩

theorem strictSequence :
    ∃ (L : B.Module) (j : L ≅ (extend (signedTensor k) (R.base ≫ R.augmentation)).obj (differentials f).module)
      (l : L ⟶ cotangent (absolute f hf R)) (p : cotangent (absolute f hf R) ⟶ cotangent R),
      Nonempty (GradedSplit l p) ∧
      (∀ i (x : R.obj.complex.X i), (p.app ()).f i (symb (absolute f hf R) i x) = symb R i x) ∧
      ∀ i (x : C.complex.X i), (l.app ()).f i ((j.inv.app ()).f i
          (extendedSymbol (signedTensor k) (differentials f) (R.base ≫ R.augmentation) i 0 i (add_zero _) x B.one)) =
        symb (absolute f hf R) i (R.base.chainMap.f i x) := by
  let T := signedTensor k
  let O := differentials f
  let H := differentials (f ≫ R.base)
  obtain ⟨D,hD⟩ := ResolvedCotangentSequence.exactDifferentialSequence T
    Tensor.moduleTensor_formulas f R.base O H (differentials R.base) hf R.semifree
  obtain ⟨e,he⟩ := composeUnit T (f := R.base) (g := R.augmentation)
    (M := O.module) Tensor.moduleTensor_comparisons
  let j := e
  refine ⟨_, j, (extend T R.augmentation).map D.incl, (extend T R.augmentation).map D.proj,
    hD R.augmentation, ?_, ?_⟩
  · intro i x
    refine (Tensor.map_first_pure (underlying R.augmentation) (N := regular B.toCommDGAlgebra)
      D.proj i 0 i (add_zero _) (symbol H i x) B.one).trans ?_
    rw [D.proj_symbol]
    rfl
  · intro i x
    let z := extendedSymbol T O R.base i 0 i (add_zero i) x R.obj.one
    let w := T.tmul (underlying R.augmentation) (N := regular B.toCommDGAlgebra)
      i 0 i (add_zero i) z B.one
    have hw := he i 0 i (add_zero i) (symbol O i x) B.one
    have hi : (j.inv.app ()).f i (extendedSymbol T O (R.base ≫ R.augmentation) i 0 i (add_zero i) x B.one) = w := by
      exact (congrArg ((j.inv.app ()).f i) hw.symm).trans (iso_inv_apply (D := B) j i w)
    rw [hi]
    refine (Tensor.map_first_pure (underlying R.augmentation) (N := regular B.toCommDGAlgebra)
      D.incl i 0 i (add_zero _) z B.one).trans ?_
    have hz : (D.incl.app ()).f i z = symbol H i (R.base.chainMap.f i x) :=
      (D.incl_symbol i 0 i (add_zero _) x R.obj.one).trans (H.module.act_id () i _)
    rw [hz]
    rfl

end

theorem clearEquations {D : Type v} [CommRing D] [Algebra D P]
    (S : Submonoid D) [IsLocalization S P] (I : Ideal P) (h : Regular I) :
    ∃ (r : ℕ) (f : Fin r → D),
      RingTheory.Sequence.IsRegular P (List.ofFn (fun i => algebraMap D P (f i))) ∧
      I = Ideal.ofList (List.ofFn (fun i => algebraMap D P (f i))) := by
  obtain ⟨x,hx,rfl⟩ := h
  choose g hg using IsLocalization.surj S (S := P)
  let a (z : P) := algebraMap D P (g z).1
  have unit (z : P) := IsLocalization.map_units P (g z).2
  have span (l : List P) : Ideal.ofList (l.map a) = Ideal.ofList l := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [List.map_cons, Ideal.ofList_cons, Ideal.ofList_cons, ih,
        show a z = _ from (hg z).symm, Ideal.span_singleton_mul_right_unit (unit z)]
  have ha : RingTheory.Sequence.IsRegular P (x.map a) := by
    refine ⟨⟨fun i hi => ?_⟩, by rw [span]; exact hx.top_ne_smul⟩
    have hi' : i < x.length := by simpa using hi
    rw [← List.map_take, span, List.getElem_map, show a x[i] = _ from (hg x[i]).symm]
    exact (hx.regular_mod_prev i hi').mul ((unit _).isSMulRegular _)
  refine ⟨x.length, fun i => (g (x.get i)).1, ?_⟩
  change RingTheory.Sequence.IsRegular P (List.ofFn (a ∘ x.get)) ∧
    Ideal.ofList x = Ideal.ofList (List.ofFn (a ∘ x.get))
  rw [← List.map_ofFn, List.ofFn_get]
  exact ⟨ha, (span x).symm⟩

open private stalkEpi from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgTargetLocalization
open private ordinaryFlat_of_flat from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.FlatCotangentAmitsurDiagram

/-- Over the polynomial source, primitives of denominator-cleared equations give
a basis after comparison with a complex concentrated in degree minus one. -/
theorem liftedEquations {D : Type v} [CommRing D] [Algebra k D] [Algebra D P]
    [IsScalarTower k D P] (S : Submonoid D) [IsLocalization S P]
    (r : ℕ) (f : Fin r → D)
    (hf : RingTheory.Sequence.IsRegular P (List.ofFn (fun i => algebraMap D P (f i)))) :
    let I := Ideal.ofList (List.ofFn (fun i => algebraMap D P (f i)))
    let B := P ⧸ I
    ∀ R : SemifreeResolution (stalkMap k D P ≫ stalkMap k P B),
      ∃ (y : (W.{v} r).Index → R.obj.complex.X (-1))
        (N : (OrdinaryStalkComparison.transported.{u,v,0} k B).Module) (m : cotangent R ⟶ N),
        (∀ i, R.obj.complex.d (-1) 0 (y i) = R.base.chainMap.f 0 (ULift.up (f i.down.down))) ∧
        _root_.QuasiIso (m.app ()) ∧
        IsGradedBasis (V := W r) (M := N) (fun i => (m.app ()).f (-1) (symb R (-1) (y i))) := by
  intro I B R
  let a := stalkMap k D P
  let b := stalkMap k P B
  have aux (i : Fin r) : R.augmentation.chainMap.f 0
      (R.base.chainMap.f 0 (ULift.up (f i))) = 0 := by
    refine (congrArg (fun t : OrdinaryStalkComparison.transported.{u,v,0} k D ⟶ OrdinaryStalkComparison.transported.{u,v,0} k B => t.chainMap.f 0 (ULift.up (f i))) R.commutes).trans ?_
    have hi : algebraMap D P (f i) ∈ I :=
      Ideal.subset_span (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact congrArg ULift.up (Ideal.Quotient.eq_zero_iff_mem.mpr hi)
  choose y hy using fun i => primitive R _ (aux i)
  obtain ⟨K,z,hz,hb⟩ := relative k r (fun i => algebraMap D P (f i)) hf
  have := stalkEpi k (C := P) S
  have := IsLocalization.flat P S
  have ha : OrdinaryFlat a := ordinaryFlat_of_flat.{u,v,0}
  obtain ⟨p,m,hp,hm,hs⟩ := relativeComparison a b ha R K
  refine ⟨fun i => y i.down.down, cotangent K, m, fun i => hy _, hm, ?_⟩
  have eq : (fun i : (W.{v} r).Index => (m.app ()).f (-1) (symb R (-1) (y i.down.down))) =
      (fun i => symb K (-1) (z i)) := by
    funext i
    rw [hs]
    apply symb_eq K (transportedSubsingleton.{u,v,0} (k := k) (R := B) _ (by decide))
      (concentrated k hb _ (by decide))
    refine (ConcreteCategory.congr_hom (p.chainMap.comm (-1) 0) (y i.down.down)).trans ?_
    rw [ModuleCat.comp_apply, hy, hz]
    exact congrArg (fun t : OrdinaryStalkComparison.transported.{u,v,0} k D ⟶ K.obj => t.chainMap.f 0 (ULift.up (f i.down.down))) hp
  rw [eq]
  exact hb
section
open HomologicalComplex HomologicalComplex.HomologySequence
open CategoryTheory.ComposableArrows CategoryTheory.Abelian

set_option backward.defeqAttrib.useBackward true in
theorem quasiIsoMiddle {C : Type*} [Category* C] [Abelian C]
    {X Y : ShortComplex (CochainComplex C ℤ)} (φ : X ⟶ Y)
    (hX : X.ShortExact) (hY : Y.ShortExact)
    (hl : _root_.QuasiIso φ.τ₁) (hr : _root_.QuasiIso φ.τ₃) :
    _root_.QuasiIso φ.τ₂ := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hi : (ComplexShape.up ℤ).Rel (i-1) i := by change i-1+1=i; omega
  have hj : (ComplexShape.up ℤ).Rel i (i+1) := rfl
  let seq {Z : ShortComplex (CochainComplex C ℤ)} (hZ : Z.ShortExact) :=
    mk₄ (hZ.δ (i-1) i hi) (homologyMap Z.f i) (homologyMap Z.g i) (hZ.δ i (i+1) hj)
  have ex {Z : ShortComplex (CochainComplex C ℤ)} (hZ : Z.ShortExact) : (seq hZ).Exact :=
    exact_of_δ₀ (hZ.homology_exact₁ _ _ hi).exact_toComposableArrows
      (exact_of_δ₀ (hZ.homology_exact₂ i).exact_toComposableArrows
        (hZ.homology_exact₃ _ _ hj).exact_toComposableArrows)
  let u : seq hX ⟶ seq hY := homMk₄ (homologyMap φ.τ₃ (i-1))
    (homologyMap φ.τ₁ i) (homologyMap φ.τ₂ i) (homologyMap φ.τ₃ i) (homologyMap φ.τ₁ (i+1))
    (δ_naturality φ hX hY _ _ hi) (naturality' (mapComposableArrows₂ φ i) 0 1)
    (naturality' (mapComposableArrows₂ φ i) 1 2) (δ_naturality φ hX hY _ _ hj)
  apply isIso_of_epi_of_isIso_of_isIso_of_mono (ex hX) (ex hY) u
  · exact inferInstanceAs (Epi (homologyMap φ.τ₃ (i-1)))
  · exact inferInstanceAs (IsIso (homologyMap φ.τ₁ i))
  · exact inferInstanceAs (IsIso (homologyMap φ.τ₃ i))
  · exact inferInstanceAs (Mono (homologyMap φ.τ₁ (i+1)))
end

section
open HomologicalComplex
variable {k : Type u} [Field k]
  {L X M R N : CochainComplex (ModuleCat.{v} k) ℤ}

/-- A comparison from a two-term complex can be tested on the left term
and on the relative complex after projecting to the Koszul model. -/
theorem detectDouble (l : L ⟶ M) (p : M ⟶ R) (z : l ≫ p = 0)
    (h : (ShortComplex.mk l p z).ShortExact)
    (q : R ⟶ N) (hq : _root_.QuasiIso q) (t : X ⟶ M)
    (hL : ∀ i, i ≠ 0 → Subsingleton (L.X i))
    (hX : ∀ i, i ≠ 0 → i ≠ -1 → Subsingleton (X.X i))
    (hN : ∀ i, i ≠ -1 → Subsingleton (N.X i))
    (a : L.X 0 ≅ X.X 0) (ha : a.hom ≫ t.f 0 = l.f 0)
    (hb : Function.Bijective ((t ≫ p ≫ q).f (-1))) : _root_.QuasiIso t := by
  let j : L ⟶ X := {
    f := fun i => if e : i = 0 then e.symm ▸ a.hom else 0
    comm' := by
      intro i m him
      change i + 1 = m at him
      by_cases hi : i = 0
      · subst i m
        ext x
        exact (hX 1 (by decide) (by decide)).elim _ _
      · ext x
        rw [(hL i hi).elim x 0, map_zero, map_zero] }
  have hj : j ≫ t = l := by
    ext i x
    by_cases hi : i = 0
    · subst i
      exact ConcreteCategory.congr_hom ha x
    · rw [(hL i hi).elim x 0, map_zero, map_zero]
  let b := t ≫ p ≫ q
  have zb : j ≫ b = 0 := by simp only [b, ← Category.assoc, hj, z, zero_comp]
  let S := ShortComplex.mk j b zb
  have hs : S.ShortExact := by
    apply shortExact_of_degreewise_shortExact
    intro i
    apply ModuleCat.shortComplex_shortExact
    · intro x
      change b.f i x = 0 ↔ ∃ y, j.f i y = x
      constructor
      · intro hx
        by_cases hi : i = 0
        · subst i
          exact (ConcreteCategory.bijective_of_isIso a.hom).2 x
        · have ex : x = 0 := by
            by_cases hm : i = -1
            · subst i
              exact hb.1 (hx.trans (map_zero (b.f (-1)).hom).symm)
            · exact (hX i hi hm).elim _ _
          exact ⟨0, (map_zero _).trans ex.symm⟩
      · rintro ⟨y,rfl⟩
        exact ConcreteCategory.congr_hom (congrArg (fun u => u.f i) zb) y
    · by_cases hi : i = 0
      · subst i
        exact (ConcreteCategory.bijective_of_isIso a.hom).1
      · exact fun _ _ _ => (hL i hi).elim _ _
    · by_cases hi : i = -1
      · subst i
        exact hb.2
      · exact fun _ => ⟨0, (hN i hi).elim _ _⟩
  have := hs.epi_g
  obtain ⟨u,hu⟩ := hs.exact.desc' (t ≫ p) (by change j ≫ _ = _; rw [← Category.assoc,hj,z])
  have huq : u ≫ q = 𝟙 N := by
    apply (cancel_epi S.g).mp
    rw [← Category.assoc, hu, Category.assoc, Category.comp_id]
  have hqu : _root_.QuasiIso u := (quasiIso_iff_comp_right u q).mp (by rw [huq]; infer_instance)
  exact quasiIsoMiddle (X := S) (Y := ShortComplex.mk l p z)
    (ShortComplex.homMk (𝟙 L) t u (by exact (Category.id_comp l).trans hj.symm) hu.symm)
    hs h (inferInstance : _root_.QuasiIso (𝟙 L)) hqu
end
open Specs.DerivedFormalization.Affine.FlatFiltration (GradedSplit)
open Specs.DerivedFormalization.DG.HomComplex (component)
open private quasiIsoIso from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor
section
variable {k : Type u} [Field k] [CharZero k] {B : CDGA.{u,v} k}
    {L M R N X : B.Module}

theorem detectDG (l : L ⟶ M) (p : M ⟶ R) (h : GradedSplit l p)
    (q : R ⟶ N) (hq : _root_.QuasiIso (q.app ())) (t : X ⟶ M)
    (hL : ∀ i, i ≠ 0 → Subsingleton (term L i))
    (hX : ∀ i, i ≠ 0 → i ≠ -1 → Subsingleton (term X i))
    (hN : ∀ i, i ≠ -1 → Subsingleton (term N i))
    (a : term L 0 ≅ term X 0) (ha : a.hom ≫ (t.app ()).f 0 = (l.app ()).f 0)
    (hb : Function.Bijective (((t ≫ p ≫ q).app ()).f (-1))) :
    Nonempty (represented M ≅ represented X) := by
  have z : l.app () ≫ p.app () = 0 := congrArg (fun g : L ⟶ R => g.app ()) h.zero
  refine ⟨(quasiIsoIso t ?_).symm⟩
  rintro ⟨⟩
  refine detectDouble _ _ z ?_ _ hq _ hL hX hN a ha hb
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change (p.app ()).f i x = 0 ↔ ∃ y, (l.app ()).f i y = x
    constructor
    · intro hx
      have e := h.decompose i x
      rw [hx,map_zero,add_zero] at e
      exact ⟨_,e⟩
    · rintro ⟨y,rfl⟩
      exact ConcreteCategory.congr_hom (congrArg (fun g => g.f i) z) y
  · exact (show Function.LeftInverse (component h.retraction () i i (add_zero i))
      ((l.app ()).f i) from h.retract i).injective
  · exact fun x => ⟨_, h.section_id i x⟩
end

section
variable {k : Type u} [Field k] [CharZero k] {B : Type v} [CommRing B] [Algebra k B]
    (E : OrdinaryStalkComparison.Comparison.{u,v,0} k B)
    (M : (OrdinaryStalkComparison.transported.{u,v,0} k B).Module)

abbrev ordinaryModel := E.strict.inverse.obj M

def modelIso : (OrdinaryStalkComparison.restrictComplex.{u,v,0} k B).obj (ordinaryModel E M) ≅
    M.complex () :=
  E.terms.app _ ≪≫ (RightDGModuleModel.eval (A := CotangentComplex.oneObject (OrdinaryStalkComparison.transported.{u,v,0} k B)) ()).mapIso (E.strict.counitIso.app M)

abbrev coord (i : ℤ) : (ordinaryModel E M).X i ≃+ term M i :=
  ((HomologicalComplex.eval _ _ i).mapIso (modelIso E M)).toLinearEquiv.toAddEquiv

theorem coord_smul (i : ℤ) (x : (ordinaryModel E M).X i) (b : B) :
    coord E M i (b • x) = act M i 0 i (add_zero _) (coord E M i x) (ULift.up b) := by
  let X := ordinaryModel E M
  let t := (E.terms.app X).hom.f i
  let c := (E.strict.counitIso.app M).hom
  have h := E.action X i b x
  rw [E.scalar_apply] at h
  change (c.app ()).f i (t (b • x)) = _
  exact (congrArg ((c.app ()).f i) h.symm).trans (c.comm_act i 0 i (add_zero _) (t x) (ULift.up b))

theorem coord_d (i j : ℤ) (x : (ordinaryModel E M).X i) :
    coord E M j ((ordinaryModel E M).d i j x) =
      (M.complex ()).d i j (coord E M i x) :=
  ConcreteCategory.congr_hom ((modelIso E M).hom.comm i j).symm x

variable {M} {N : (OrdinaryStalkComparison.transported.{u,v,0} k B).Module}
theorem coord_map (g : M ⟶ N) (i : ℤ) (x : (ordinaryModel E M).X i) :
    coord E N i ((E.strict.inverse.map g).f i x) = (g.app ()).f i (coord E M i x) := by
  let ev := RightDGModuleModel.eval (A := CotangentComplex.oneObject
    (OrdinaryStalkComparison.transported.{u,v,0} k B)) ()
  have h : (OrdinaryStalkComparison.restrictComplex.{u,v,0} k B).map (E.strict.inverse.map g) ≫
      (modelIso E N).hom = (modelIso E M).hom ≫ g.app () := by
    change _ ≫ (E.terms.hom.app _) ≫ ev.map (E.strict.counit.app N) =
      (E.terms.hom.app _ ≫ ev.map (E.strict.counit.app M)) ≫ ev.map g
    rw [← Category.assoc, E.terms.hom.naturality, Category.assoc, Category.assoc]
    exact congrArg (fun u => E.terms.hom.app _ ≫ u)
      ((ev.map_comp _ _).symm.trans ((congrArg ev.map (E.strict.counit.naturality g)).trans
        (ev.map_comp _ _)))
  have z := congrArg (fun f => f.f i) h
  exact ConcreteCategory.congr_hom z (show ((OrdinaryStalkComparison.restrictComplex.{u,v,0} k B).obj (ordinaryModel E M)).X i from x)

variable {X : CochainComplex (ModuleCat.{v} B) ℤ}
abbrev induce (t : X ⟶ ordinaryModel E M) : E.strict.functor.obj X ⟶ M :=
  E.strict.functor.map t ≫ E.strict.counit.app M

theorem induce_apply (t : X ⟶ ordinaryModel E M) (i : ℤ) (x : X.X i) :
    ((induce E t).app ()).f i ((E.terms.app X).hom.f i x) = coord E M i (t.f i x) := by
  let ev := RightDGModuleModel.eval (A := CotangentComplex.oneObject
    (OrdinaryStalkComparison.transported.{u,v,0} k B)) ()
  have h : (E.terms.app X).hom ≫ (induce E t).app () =
      (OrdinaryStalkComparison.restrictComplex.{u,v,0} k B).map t ≫ (modelIso E M).hom := by
    change E.terms.hom.app X ≫ ev.map (E.strict.functor.map t ≫ E.strict.counit.app M) =
      _ ≫ E.terms.hom.app _ ≫ ev.map (E.strict.counit.app M)
    rw [ev.map_comp, ← Category.assoc, ← Category.assoc, E.terms.hom.naturality]
    rfl
  have z := congrArg (fun f => f.f i) h
  exact ConcreteCategory.congr_hom z (show ((OrdinaryStalkComparison.restrictComplex.{u,v,0} k B).obj X).X i from x)

end

section
open HomologicalComplex
variable {k : Type u} [Field k] [CharZero k] {B : Type v} [CommRing B] [Algebra k B]
    (E : OrdinaryStalkComparison.Comparison.{u,v,0} k B)
    {L M R N : (OrdinaryStalkComparison.transported.{u,v,0} k B).Module}
    {U V : ModuleCat.{v} B}

theorem fromDouble (l : L ⟶ M) (p : M ⟶ R) (h : GradedSplit l p)
    (q : R ⟶ N) (hq : _root_.QuasiIso (q.app ()))
    (hL : ∀ i, i ≠ 0 → Subsingleton (term L i))
    (hN : ∀ i, i ≠ -1 → Subsingleton (term N i))
    (d : U ⟶ V) (a : V ≅ (ordinaryModel E L).X 0)
    (b : U ⟶ (ordinaryModel E M).X (-1))
    (hd : b ≫ (ordinaryModel E M).d (-1) 0 = d ≫ a.hom ≫ (E.strict.inverse.map l).f 0)
    (hb : Function.Bijective (fun x : U =>
      ((p ≫ q).app ()).f (-1) (coord E M (-1) (b x)))) :
    Nonempty (represented M ≅ represented (E.strict.functor.obj
      (double d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)))) := by
  have step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  have ne : (-1:ℤ) ≠ 0 := by decide
  let X := double d step
  let v := a.hom ≫ (E.strict.inverse.map l).f 0
  have hv (i : ℤ) (hi : (ComplexShape.up ℤ).Rel 0 i) : v ≫ (ordinaryModel E M).d 0 i = 0 := by
    have h0 : (ordinaryModel E L).d 0 i = 0 := by
      ext x
      apply (coord E L i).injective
      exact (hL i (by change 0+1 = i at hi; omega)).elim _ _
    dsimp [v]
    rw [Category.assoc, HomologicalComplex.Hom.comm, h0, zero_comp, comp_zero]
  let t : X ⟶ ordinaryModel E M := mkHomFromDouble step ne b v hd hv
  let c (i : ℤ) : X.X i ≃+ term (E.strict.functor.obj X) i :=
    ((HomologicalComplex.eval _ _ i).mapIso (E.terms.app X)).toLinearEquiv.toAddEquiv
  have hX (i : ℤ) (hi : i ≠ 0) (hj : i ≠ -1) :
      Subsingleton (term (E.strict.functor.obj X) i) := by
    have : Subsingleton (X.X i) := ModuleCat.subsingleton_of_isZero (isZero_double_X d step i hj hi)
    exact (c i).surjective.subsingleton
  let j := (doubleXIso₁ d step ne) ≪≫ a
  let T := OrdinaryStalkComparison.restrictComplex.{u,v,0} k B
  let e : term (E.strict.functor.obj X) 0 ≅ term L 0 :=
    ((HomologicalComplex.eval _ _ (0:ℤ)).mapIso (E.terms.app X)).symm ≪≫
      (ModuleCat.restrictScalars (algebraMap k B)).mapIso j ≪≫
        (HomologicalComplex.eval _ _ (0:ℤ)).mapIso (modelIso E L)
  refine detectDG l p h q hq (induce E t) hL hX hN e.symm ?_ ?_
  · rw [Iso.symm_hom, Iso.inv_comp_eq]
    ext x
    obtain ⟨y,rfl⟩ := (c 0).surjective x
    refine (induce_apply E t 0 y).trans ?_
    have he : e.hom (c 0 y) = coord E L 0 (j.hom y) := by
      change coord E L 0 (j.hom ((c 0).symm (c 0 y))) = _
      rw [AddEquiv.symm_apply_apply]
    rw [ModuleCat.comp_apply, he, ← coord_map]
    unfold t
    rw [mkHomFromDouble_f₁]
    rfl
  · let g : term (E.strict.functor.obj X) (-1) → term N (-1) :=
      ((induce E t ≫ p ≫ q).app ()).f (-1)
    have hg : g ∘ c (-1) = (fun x : U =>
        ((p ≫ q).app ()).f (-1) (coord E M (-1) (b x))) ∘ (doubleXIso₀ d step).hom := by
      funext x
      change ((p ≫ q).app ()).f (-1) (((induce E t).app ()).f (-1)
        ((E.terms.app X).hom.f (-1) x)) = _
      rw [induce_apply]
      unfold t
      rw [mkHomFromDouble_f₀]
      rfl
    change Function.Bijective g
    rw [← Function.Bijective.of_comp_iff _ (c (-1)).bijective, hg]
    exact hb.comp (ConcreteCategory.bijective_of_isIso _)
end

open SemifreeDifferentials
open private multiples_single single from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.SemifreeDifferentials
section
variable {k : Type u} [Field k] [CharZero k] {B : Type v} [CommRing B] [Algebra k B]
    (E : OrdinaryStalkComparison.Comparison.{u,v,0} k B)
    {M : (OrdinaryStalkComparison.transported.{u,v,0} k B).Module}
    {J : Type v} [Fintype J] {n : ℤ} {hn : n ≤ 0}
    {U : Type v} [AddCommGroup U] [Module B U]

abbrev uniform (J : Type v) (n : ℤ) (hn : n ≤ 0) : Semifree.Variables.{v} :=
  ⟨J, fun _ => n, fun _ => hn⟩

theorem bijectiveOfBasis (b : Module.Basis J B U) (g : U →ₗ[B] (ordinaryModel E M).X n)
    (h : IsGradedBasis (V := uniform J n hn) (M := M) (fun i => coord E M n (g (b i)))) :
    Function.Bijective g := by
  classical
  let C := (OrdinaryStalkComparison.transported.{u,v,0} k B).toCommDGAlgebra
  let V := uniform J n hn
  let e : ∀ i, term M (V.degree i) := fun i => coord E M n (g (b i))
  let s (m : ℤ) (hm : m = 0) : C.complex.X m ≃ B := by subst m; exact Equiv.ulift
  let t : Coefficients C V n ≃ (J → B) :=
    DFinsupp.equivFunOnFintype.trans (Equiv.piCongrRight fun _ => s (n + -n) (by omega))
  have eq (x : Coefficients C V n) : multiples (V := V) e n x =
      coord E M n (g (b.equivFun.symm (t x))) := by
    have hx : ∑ i : J, single C V n i (x i) = x := by
      apply DFinsupp.ext
      intro j
      rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j]
      · exact DFinsupp.single_eq_same
      · intro i _ hi
        exact DFinsupp.single_eq_of_ne (Ne.symm hi)
      · simp
    conv_lhs => arg 2; rw [← hx]
    rw [map_sum, Module.Basis.equivFun_symm_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [multiples_single, map_smul, coord_smul]
    have actEq (m : ℤ) (hm : m = 0) (a : C.complex.X m) :
        act M n m n (by omega) (e i) a =
        act M n 0 n (add_zero _) (e i) (ULift.up (s m hm a)) := by subst m; rfl
    exact actEq (n + -n) (by omega) (x i)
  have H : Function.Bijective (fun x : Coefficients C V n => multiples (V := V) e n x) := h n
  simp_rw [eq] at H
  exact (coord E M n).bijective.of_comp_iff' _ |>.mp
    ((Function.Bijective.of_comp_iff _ (b.equivFun.symm.bijective.comp t.bijective)).mp H)
end
open AdvCommAlg.RegularSequence.AssociatedGraded
section
variable {P : Type v} [CommRing P]
theorem conormal {r : ℕ} (f : Fin r → P) (hf : RingTheory.Sequence.IsRegular P (List.ofFn f)) :
    let I := Ideal.ofList (List.ofFn f)
    ∃ b : Module.Basis (W.{v} r).Index (P ⧸ I) I.Cotangent,
      ∀ i, b i = I.toCotangent ⟨f i.down.down, Ideal.subset_span (List.mem_ofFn.mpr ⟨_,rfl⟩)⟩ := by
  intro I
  obtain ⟨b,hb⟩ := conormalBasis _ hf
  let e : (W.{v} r).Index ≃ Fin (List.ofFn f).length :=
    Equiv.ulift.trans (Equiv.ulift.trans (finCongr List.length_ofFn.symm))
  refine ⟨b.reindex e.symm, fun i => ?_⟩
  rw [Module.Basis.reindex_apply, hb]
  apply congrArg I.toCotangent
  apply Subtype.ext
  change (List.ofFn f)[(e i).val] = _
  rw [List.getElem_ofFn]
  rfl
end
section
variable {k : Type u} [Field k] [CharZero k] {B : Type v} [CommRing B] [Algebra k B]
    (E : OrdinaryStalkComparison.Comparison.{u,v,0} k B)
    {L M R N : (OrdinaryStalkComparison.transported.{u,v,0} k B).Module}
    {U V : Type v} [AddCommGroup U] [Module B U] [AddCommGroup V] [Module B V]

theorem finishDouble (l : L ⟶ M) (p : M ⟶ R) (h : GradedSplit l p)
    (q : R ⟶ N) (hq : _root_.QuasiIso (q.app ()))
    (hL : ∀ i, i ≠ 0 → Subsingleton (term L i))
    (d : U →ₗ[B] V) (a : V ≃ₗ[B] (ordinaryModel E L).X 0)
    {r : ℕ} (c : Module.Basis (W.{v} r).Index B U)
    (y : (W.{v} r).Index → term M (-1))
    (hd : ∀ i, (M.complex ()).d (-1) 0 (y i) = (l.app ()).f 0 (coord E L 0 (a (d (c i)))))
    (hb : IsGradedBasis (V := W r) (M := N) (fun i => ((p ≫ q).app ()).f (-1) (y i))) :
    Nonempty (represented M ≅ represented (E.strict.functor.obj
      (HomologicalComplex.double (ModuleCat.ofHom d) (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)))) := by
  let b := c.constr B (fun i => (coord E M (-1)).symm (y i))
  have by' (i : (W.{v} r).Index) : coord E M (-1) (b (c i)) = y i := by
    simp only [b, Module.Basis.constr_basis, AddEquiv.apply_symm_apply]
  refine fromDouble E l p h q hq hL (concentrated k hb) _ a.toModuleIso (ModuleCat.ofHom b) ?_ ?_
  · apply ModuleCat.hom_ext
    apply c.ext
    intro i
    apply (coord E M 0).injective
    change coord E M 0 ((ordinaryModel E M).d (-1) 0 (b (c i))) =
      coord E M 0 ((E.strict.inverse.map l).f 0 (a (d (c i))))
    rw [coord_d, coord_map, by', hd]
  · let g := ((E.strict.inverse.map (p ≫ q)).f (-1)).hom.comp b
    have eg (x : U) : coord E N (-1) (g x) = ((p ≫ q).app ()).f (-1) (coord E M (-1) (b x)) :=
      coord_map E (p ≫ q) (-1) (b x)
    have : Fintype (W.{v} r).Index := inferInstanceAs (Fintype (ULift.{0} (ULift.{v} (Fin r))))
    have hg : Function.Bijective g := by
      apply bijectiveOfBasis E (hn := by decide) c g
      simp_rw [eg, by']
      exact hb
    change Function.Bijective (fun x : U => ((p ≫ q).app ()).f (-1) (coord E M (-1) (b x)))
    simp_rw [← eg]
    exact (coord E N (-1)).bijective.comp hg
end
end
end GeoVolumeTwo.DgRegularChart

namespace GeoVolumeTwo.DgRegularChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Specs.DerivedFormalization.Affine.Tensor (term act)
open SemifreeDifferentials
open private unitTensor from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.CotangentComplex
open Specs.GeoVolumeTwo.DgPolynomialChart (Poly)
open Specs.DerivedFormalization.Affine.ResolvedCotangentSequence (extend extendedSymbol)
open private presentation V St component atZero read_mono expEquiv resolution from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgPolynomialChart
section
variable (k : Type u) [Field k] [CharZero k] (A : Type v) [CommRing A] [Algebra k A]
    (n : ℕ) {B : Type v} [CommRing B] [Algebra k B]
    (g : OrdinaryStalkComparison.transported.{u,v,0} k (Poly A n) ⟶
      OrdinaryStalkComparison.transported.{u,v,0} k B)

abbrev polyModule := (extend (signedTensor k) g).obj (differentials (stalkMap k A (Poly A n))).module

abbrev ps (x : Poly A n) : term (polyModule k A n g) 0 :=
  extendedSymbol (signedTensor k) (differentials (stalkMap k A (Poly A n))) g 0 0 0 rfl
    (ULift.up x) (St k B).one

theorem ps_add (x y : Poly A n) :
    ps k A n g (x+y) = ps k A n g x + ps k A n g y := by
  let O := differentials (stalkMap k A (Poly A n))
  let t := unitTensor (T := signedTensor k) g O.module (Tensor.moduleTensor_formulas _ _)
  let D := Kahler.value O.symbol 0 0 rfl
  exact map_add (((t.app ()).f 0).hom.comp D.hom) (ULift.up x) (ULift.up y)

theorem ps_C (x : A) : ps k A n g (MvPolynomial.C x) = 0 := by
  let O := differentials (stalkMap k A (Poly A n))
  let t := unitTensor (T := signedTensor k) g O.module (Tensor.moduleTensor_formulas _ _)
  exact (congrArg ((t.app ()).f 0) (O.symbol.property.relative 0 0 rfl (ULift.up x))).trans
    (map_zero ((t.app ()).f 0).hom)

theorem ps_mul (x y : Poly A n) :
    ps k A n g (x*y) =
      act (polyModule k A n g) 0 0 0 rfl (ps k A n g x) (g.chainMap.f 0 (ULift.up y)) +
      act (polyModule k A n g) 0 0 0 rfl (ps k A n g y) (g.chainMap.f 0 (ULift.up x)) := by
  let O := differentials (stalkMap k A (Poly A n))
  let t := unitTensor (T := signedTensor k) g O.module (Tensor.moduleTensor_formulas _ _)
  let D := Kahler.value O.symbol 0 0 rfl
  have h := O.symbol.property.leibniz 0 0 0 0 0 0 rfl rfl rfl rfl (ULift.up x) (ULift.up y)
  simp only [Int.zero_mul, Int.negOnePow_zero, one_smul] at h
  refine (congrArg ((t.app ()).f 0) h).trans ?_
  rw [map_add]
  exact congrArg₂ (· + ·) (t.comm_act 0 0 0 rfl (D (ULift.up x)) (ULift.up y))
    (t.comm_act 0 0 0 rfl (D (ULift.up y)) (ULift.up x))

theorem ps_basis :
    IsGradedBasis (V := V.{v} n) (M := polyModule k A n g)
      (fun i => ps k A n g (MvPolynomial.X i.down)) := by
  let O := differentials (stalkMap k A (Poly A n))
  obtain ⟨_, h, _⟩ := DgCotangent.basis.2 (signedTensor k) (presentation k A n) O g
    (Tensor.moduleTensor_formulas g _)
  have v (j : (V.{v} n).Index) :
      (presentation k A n).component 0 (Semifree.variableTerm (St k A) (V n) j) =
        ULift.up (MvPolynomial.X j.down : Poly A n) := by
    change component k A n 0 _ = _
    rw [atZero]
    refine (read_mono k A n ((V n).singleton j) (St k A).one).trans ?_
    have ex : expEquiv n ((V n).singleton j).val = Finsupp.single j.down 1 := by
      simp [Semifree.Variables.singleton, expEquiv]
    rw [ex]
    rfl
  unfold ps
  simp_rw [← v]
  exact h
end

open private coeffAway from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgPolynomialChart
section
variable (k : Type u) [Field k] [CharZero k] (A : Type v) [CommRing A] [Algebra k A]
    {P : Type v} [CommRing P] [Algebra k P] [Algebra A P] (n : ℕ)
    [Algebra (Poly A n) P] [IsScalarTower A (Poly A n) P]
    (I : Ideal P)

abbrev dx (x : Poly A n) : Diff A I :=
  1 ⊗ₜ[P] KaehlerDifferential.D A P (algebraMap (Poly A n) P x)

omit [IsScalarTower A (Poly A n) P] in
theorem dx_mul (x y : Poly A n) :
    dx A n I (x*y) =
      Ideal.Quotient.mk I (algebraMap (Poly A n) P y) • dx A n I x +
      Ideal.Quotient.mk I (algebraMap (Poly A n) P x) • dx A n I y := by
  simp only [dx, map_mul, Derivation.leibniz, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one,
    smul_eq_mul, mul_one]
  exact add_comm _ _

theorem dx_C (x : A) : dx A n I (MvPolynomial.C x) = 0 := by
  have h : algebraMap (Poly A n) P (MvPolynomial.C x) = algebraMap A P x :=
    (IsScalarTower.algebraMap_apply A (Poly A n) P x).symm
  simp [dx, h]

theorem dxBasis (S : Submonoid (Poly A n)) [IsLocalization S P] :
    ∃ b : Module.Basis (ULift.{v} (Fin n)) (P ⧸ I) (Diff A I),
      ∀ i, b i = dx A n I (MvPolynomial.X i.down) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := P) S
  let b := ((KaehlerDifferential.mvPolynomialBasis A (Fin n)).baseChange P).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (Poly A n) P)
  refine ⟨(b.baseChange (P ⧸ I)).reindex Equiv.ulift.symm, fun i => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.baseChange_apply]
  have hd := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap A (Poly A n) P
    (MvPolynomial.X i.down)
  rw [LinearEquiv.symm_apply_eq] at hd
  change 1 ⊗ₜ[P] b i.down = _
  simp only [b, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, ← hd]

theorem leftTerm (S : Submonoid (Poly A n)) [IsLocalization S P]
    (E : OrdinaryStalkComparison.Comparison.{u,v,0} k (P ⧸ I))
    (g : St k (Poly A n) ⟶ St k (P ⧸ I))
    (hg : ∀ x : Poly A n, g.chainMap.f 0 (ULift.up x) =
      ULift.up (Ideal.Quotient.mk I (algebraMap (Poly A n) P x)))
    {L : (St k (P ⧸ I)).Module} (j : L ≅ polyModule k A n g) :
    (∀ i, i ≠ 0 → Subsingleton (term L i)) ∧
      ∃ a : Diff A I ≃ₗ[P ⧸ I] (ordinaryModel E L).X 0, ∀ x : Poly A n,
        coord E L 0 (a (dx A n I x)) = (j.inv.app ()).f 0 (ps k A n g x) := by
  let M := polyModule k A n g
  have h := ps_basis k A n g
  constructor
  · intro i hi
    have := coeffAway k (P ⧸ I) n i hi
    have hm : Subsingleton (term M i) := (h i).2.subsingleton
    let ev := RightDGModuleModel.eval (A := CotangentComplex.oneObject (St k (P ⧸ I))) ()
    let e := (ev ⋙ HomologicalComplex.eval _ _ i).mapIso j.symm
    have hs : Function.Surjective ((j.inv.app ()).f i) := (ConcreteCategory.bijective_of_isIso e.hom).2
    exact hs.subsingleton
  obtain ⟨b,hb⟩ := dxBasis A n I S
  let u := b.constr (P ⧸ I) (fun i => (coord E M 0).symm (ps k A n g (MvPolynomial.X i.down)))
  have hu (i : ULift.{v} (Fin n)) :
      coord E M 0 (u (b i)) = ps k A n g (MvPolynomial.X i.down) := by
    simp only [u, Module.Basis.constr_basis, AddEquiv.apply_symm_apply]
  have bij : Function.Bijective u := by
    apply bijectiveOfBasis E (hn := le_rfl) b u
    simp_rw [hu]
    exact h
  let e := (HomologicalComplex.eval _ _ (0:ℤ)).mapIso (E.strict.inverse.mapIso j.symm)
  refine ⟨(LinearEquiv.ofBijective u bij).trans e.toLinearEquiv, fun x => ?_⟩
  change coord E L 0 ((E.strict.inverse.map j.inv).f 0 (u (dx A n I x))) = _
  rw [coord_map]
  apply congrArg ((j.inv.app ()).f 0)
  have hx (i : Fin n) : coord E M 0 (u (dx A n I (MvPolynomial.X i))) =
      ps k A n g (MvPolynomial.X i) := by
    have hi := hu (ULift.up i)
    rw [hb] at hi
    exact hi
  induction x using MvPolynomial.induction_on with
  | C c => rw [dx_C, map_zero, map_zero, ps_C]
  | add x y h₁ h₂ =>
    have add : dx A n I (x+y) = dx A n I x + dx A n I y := by
      simp only [dx, map_add, TensorProduct.tmul_add]
    rw [add, map_add, map_add, h₁, h₂, ps_add]
  | mul_X x i ih =>
    rw [dx_mul, map_add, map_smul, map_smul, map_add, coord_smul, coord_smul, ih, hx,
      ps_mul, hg, hg]
end

open private concentratedHom_ext stalkConcentrated from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.FlatCotangentAmitsurDiagram

theorem compareResolution {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k}
    {f g : A ⟶ B} (e : f = g) (T : SemifreeResolution f) (R : SemifreeResolution g) :
    Nonempty (represented (cotangent T) ≅ represented (cotangent R)) := by
  subst g
  obtain ⟨C⟩ := DgCotangent.comparison f
  exact ⟨C.derivedIso (model T) (model R)⟩

set_option maxHeartbeats 1600000 in
theorem regularChart : RegularChart.{u,v} := by
  intro k _ _ A P _ _ _ _ _ _ n chart I reg
  obtain ⟨alg,tower,S,loc⟩ := chart
  have kt : IsScalarTower k (Poly A n) P := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply k A P, IsScalarTower.algebraMap_apply k A (Poly A n),
      IsScalarTower.algebraMap_apply A (Poly A n) P]
  obtain ⟨r,f,hf,rfl⟩ := clearEquations S I reg
  intro T
  let F := fun i => algebraMap (Poly A n) P (f i)
  let I := Ideal.ofList (List.ofFn F)
  let B := P ⧸ I
  let u := stalkMap k A (Poly A n)
  let g := stalkMap k (Poly A n) P ≫ stalkMap k P B
  have hu : SemifreeExtension u := (resolution k A n).semifree
  obtain ⟨R⟩ := DgResolution.resolutionExists g
  have e : stalkMap k A B = u ≫ g := by
    apply concentratedHom_ext (stalkConcentrated.{u,v,0} A)
    intro x
    have h := IsScalarTower.algebraMap_apply A (Poly A n) P x.down
    exact congrArg (fun z => ULift.up (Ideal.Quotient.mk I z)) h
  obtain ⟨cmp⟩ := compareResolution e T (absolute u hu R)
  obtain ⟨E⟩ := OrdinaryStalkComparison.comparison.{u,v,0} k B
  obtain ⟨d,hd⟩ := differential A I
  refine ⟨d,E,hd,?_⟩
  obtain ⟨L,j,l,p,⟨h⟩,hp,hl⟩ := strictSequence u hu R
  have hg : ∀ x : Poly A n, (R.base ≫ R.augmentation).chainMap.f 0 (ULift.up x) =
      ULift.up (Ideal.Quotient.mk I (algebraMap (Poly A n) P x)) := by
    rw [R.commutes]
    intro x
    rfl
  obtain ⟨hL,a,ha⟩ := leftTerm k A n I S E _ hg j
  obtain ⟨y,N,q,hy,hq,hb⟩ := liftedEquations k S r f hf R
  obtain ⟨c,hc⟩ := conormal F hf
  let Y := fun i => symb (absolute u hu R) (-1) (y i)
  have dy (i : (W.{v} r).Index) :
      ((cotangent (absolute u hu R)).complex ()).d (-1) 0 (Y i) =
        (l.app ()).f 0 (coord E L 0 (a (d (c i)))) := by
    rw [hc,hd]
    change _ = (l.app ()).f 0 (coord E L 0 (a (dx A n I (f i.down.down))))
    rw [ha]
    refine (d_symb (absolute u hu R) (-1) (y i)).trans ?_
    change symb (absolute u hu R) 0 (R.obj.complex.d (-1) 0 (y i)) = _
    rw [hy]
    exact (hl 0 (ULift.up (f i.down.down))).symm
  have basis : SemifreeDifferentials.IsGradedBasis (V := W r) (M := N)
      (fun i => ((p ≫ q).app ()).f (-1) (Y i)) := by
    change SemifreeDifferentials.IsGradedBasis (V := W r) (M := N)
      (fun i => (q.app ()).f (-1) ((p.app ()).f (-1) (symb (absolute u hu R) (-1) (y i))))
    simp_rw [hp]
    exact hb
  obtain ⟨iso⟩ := finishDouble E l p h q hq hL d a c Y dy basis
  exact ⟨cmp ≪≫ iso⟩
end
end GeoVolumeTwo.DgRegularChart
