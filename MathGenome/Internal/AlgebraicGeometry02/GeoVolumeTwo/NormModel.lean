import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.NormModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Blowup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModelDimension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SURA05

open AlgebraicGeometry CategoryTheory MvPolynomial
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.BlowupOfIdeal (chartAlgebra)
open scoped nonZeroDivisors
universe u
noncomputable section
namespace GeoVolumeTwo.NormModel

theorem coordinates : Specs.GeoVolumeTwo.NormModel.coordinates.{u} := by
  intro K L _ _ n f _
  constructor
  · obtain ⟨D⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts
      (Spec (CommRingCat.of K)) n
    obtain ⟨x⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of L)))
    have hx : f x ∈ ⨆ i, D.opens i := by rw [D.cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    have h : ⊤ ≤ f ⁻¹ᵁ D.opens i := by
      intro y _
      rw [Subsingleton.elim y x]
      exact hi
    let a : Fin (n+1) → L := fun j =>
      (Scheme.ΓSpecIso (CommRingCat.of L)).hom (f.appLE _ ⊤ h (D.coord i j))
    have hai : a i = 1 := by simp [a, D.self]
    refine ⟨D, a, ⟨i,h,by rw [hai]; exact one_ne_zero, fun j => ?_⟩, ?_⟩
    · rw [hai, div_one]
    · exact fun e => one_ne_zero (hai.symm.trans (congrFun e i))
  · intro x
    refine ⟨(f.residueFieldMap x).hom.injective, fun y => ?_⟩
    obtain ⟨z,rfl⟩ := Scheme.residue_surjective _ x y
    obtain ⟨w,rfl⟩ := f.stalkMap_surjective x z
    exact ⟨((projectiveSpace (Spec (CommRingCat.of K)) n).left).residue (f x) w, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap f x)) w⟩

variable {K L E : Type u} [Field K] [Field L] [Field E] {n : ℕ}

private lemma descend (K : Type u) [Field K] [Algebra K E] [IsGalois K E]
    (p : MvPolynomial (Fin (n+1)) E)
    (h : ∀ g : E ≃ₐ[K] E, MvPolynomial.map g.toRingEquiv.toRingHom p = p) :
    ∃ q, MvPolynomial.map (algebraMap K E) q = p := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro x hx
  obtain ⟨d,_,rfl⟩ := mem_coeffs_iff.mp hx
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro g
  exact (coeff_map g.toRingEquiv.toRingHom p d).symm.trans (congrArg (fun p => p.coeff d) (h g))

private lemma map_dvd_descend [Algebra L E] [IsGalois L E]
    (p q : MvPolynomial (Fin (n+1)) L) (hp : p ≠ 0)
    (h : MvPolynomial.map (algebraMap L E) p ∣ MvPolynomial.map (algebraMap L E) q) :
    p ∣ q := by
  obtain ⟨r, hr⟩ := h
  have inj := MvPolynomial.map_injective (σ := Fin (n+1)) (algebraMap L E)
    (algebraMap L E).injective
  have fix (g : E ≃ₐ[L] E) (z : MvPolynomial (Fin (n+1)) L) :
      MvPolynomial.map g.toRingEquiv.toRingHom (MvPolynomial.map (algebraMap L E) z) =
        MvPolynomial.map (algebraMap L E) z := by
    rw [map_map, show g.toRingEquiv.toRingHom.comp (algebraMap L E) = algebraMap L E from
      RingHom.ext g.commutes]
  obtain ⟨s,hs⟩ := descend L r (by
    intro g
    apply mul_left_cancel₀ ((map_ne_zero_iff _ inj).mpr hp)
    have hh := congrArg (MvPolynomial.map g.toRingEquiv.toRingHom) hr
    rw [fix, map_mul, fix, hr] at hh
    exact hh.symm)
  exact ⟨s, inj (by rw [map_mul, hs, hr])⟩

private lemma linear_ne {a : Fin (n+1) → L} (ha : a ≠ 0) : linear a ≠ 0 := by
  intro h
  apply ha
  funext i
  have e := congrArg (fun p => p.coeff (Finsupp.single i 1)) h
  simpa [linear, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero] using e

private lemma linear_hom (a : Fin (n+1) → L) : (linear a).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

variable [Algebra K L] [FiniteDimensional K L]

private lemma product_fixed (a : Fin (n+1) → L) (g : SeparableClosure K ≃ₐ[K] SeparableClosure K) :
    MvPolynomial.map g.toRingEquiv.toRingHom (product K a) = product K a := by
  unfold product
  rw [map_prod]
  refine Eq.trans ?_ (Equiv.prod_comp ((AlgEquiv.refl : L ≃ₐ[K] L).arrowCongr g)
    (fun σ : L →ₐ[K] SeparableClosure K => MvPolynomial.map σ.toRingHom (linear a)))
  apply Finset.prod_congr rfl
  intro σ _
  rw [map_map]
  rfl

private lemma scaling (a : Fin (n+1) → L) (t : L) (ht : t ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ C (algebraMap K (SeparableClosure K) s) * product K a =
      product K (t • a) := by
  let b := ∏ σ : L →ₐ[K] SeparableClosure K, σ t
  have hb : b ∈ Set.range (algebraMap K (SeparableClosure K)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    unfold b
    rw [map_prod]
    exact Equiv.prod_comp ((AlgEquiv.refl : L ≃ₐ[K] L).arrowCongr g)
      (fun σ : L →ₐ[K] SeparableClosure K => σ t)
  obtain ⟨s,hs⟩ := hb
  refine ⟨s, fun h => ?_, ?_⟩
  · rw [h, map_zero] at hs
    exact (Finset.prod_ne_zero_iff.mpr fun σ _ => (map_ne_zero_iff σ σ.injective).mpr ht) hs.symm
  · have e : linear (t • a) = C t * linear a := by
      simp [linear, Finset.mul_sum, mul_assoc]
    unfold product
    rw [hs, e]
    simp only [b, map_prod, map_mul, map_C, Finset.prod_mul_distrib]
    rfl


theorem norm : Specs.GeoVolumeTwo.NormModel.norm.{u} := by
  intro K L _ _ _ _ _ n a ha
  obtain ⟨F,hF⟩ := descend K (product K a) (product_fixed a)
  have hn : product K a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun σ _ =>
      (map_ne_zero_iff _ (MvPolynomial.map_injective σ.toRingHom σ.injective)).mpr (linear_ne ha)
  refine ⟨F, fun e => hn (by rw [← hF,e,map_zero]), ?_, hF, ?_, ?_⟩
  · have hp := IsHomogeneous.prod Finset.univ
        (fun σ : L →ₐ[K] SeparableClosure K => MvPolynomial.map σ.toRingHom (linear a))
        (fun _ => 1) (fun σ _ => (linear_hom a).map _)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      AlgHom.card_of_splits K L _ (fun x => IsSepClosed.splits_codomain _
        (Algebra.IsSeparable.isSeparable K x))] at hp
    intro d hd
    apply hp
    rw [show (∏ σ : L →ₐ[K] SeparableClosure K, MvPolynomial.map σ.toRingHom (linear a)) =
      _ from hF.symm, coeff_map]
    exact (map_ne_zero_iff _ (algebraMap K _).injective).mpr hd
  · let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
    let := σ.toRingHom.toAlgebra
    have : IsScalarTower K L (SeparableClosure K) :=
      IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
    have := IsGalois.tower_top_of_isGalois K L (SeparableClosure K)
    apply map_dvd_descend (E := SeparableClosure K) _ _ (linear_ne ha)
    rw [map_map, ← IsScalarTower.algebraMap_eq K L (SeparableClosure K), hF]
    exact Finset.dvd_prod_of_mem (fun τ : L →ₐ[K] SeparableClosure K =>
      MvPolynomial.map τ.toRingHom (linear a)) (Finset.mem_univ σ)
  · intro t ht
    obtain ⟨s,hs,e⟩ := scaling (K := K) a t ht
    exact ⟨s,hs,by rw [map_mul,map_C,hF,e]⟩


section Charts
variable {R : Type u} [CommRing R] [Algebra R K] [IsFractionRing R K]
  {ι : Type}

omit [IsFractionRing R K] in
private lemma generators (c : ι → R) (i : ι) :
    Algebra.adjoin R (Set.range fun b : Ideal.span (Set.range c) =>
      algebraMap R K b.val / algebraMap R K (c i)) =
    Algebra.adjoin R (Set.range fun j => algebraMap R K (c j) / algebraMap R K (c i)) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨⟨b,hb⟩,rfl⟩
    change algebraMap R K b / _ ∈ _
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact Algebra.subset_adjoin (Set.mem_range_self j)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_div]
      exact add_mem hx hy
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul, mul_div_assoc]
      exact mul_mem (Subalgebra.algebraMap_mem _ r) hx
  · apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact Algebra.subset_adjoin ⟨⟨c j, Ideal.subset_span (Set.mem_range_self j)⟩,rfl⟩

theorem comparison (a : ι → K) (c : ι → R) (hc : Clears a c) : ChartComparison a c := by
  obtain ⟨s,hs,hc⟩ := hc
  unfold ChartComparison
  intro I i
  have hz : a i = 0 ↔ c i = 0 := by
    rw [← IsFractionRing.to_map_eq_zero_iff (K := K) (x := c i),hc,mul_eq_zero]
    simp [hs]
  refine ⟨hz, fun h => ?_, fun h => ?_⟩
  · have : Subsingleton (Localization.Away (c i)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (c i))
        (by rw [hz.mp h]; exact Submonoid.mem_powers _)
    infer_instance
  · have hi : algebraMap R K (c i) ≠ 0 := by rw [hc]; exact mul_ne_zero hs h
    have hu (y : Submonoid.powers (c i)) : IsUnit (algebraMap R K y.val) := by
      obtain ⟨y,m,rfl⟩ := y
      rw [map_pow]
      exact (isUnit_iff_ne_zero.mpr hi).pow m
    let f : Localization.Away (c i) →ₐ[R] K :=
      { IsLocalization.lift hu with commutes' := IsLocalization.lift_eq hu }
    have inj : Function.Injective f := by
      apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers (c i)) _ f.toRingHom
      intro x hx
      change f _ = 0 at hx
      rw [f.commutes, IsFractionRing.to_map_eq_zero_iff] at hx
      rw [hx, map_zero]
    have hf (b : R) : f (IsLocalization.mk' (Localization.Away (c i)) b
        ⟨c i, Submonoid.mem_powers _⟩) = algebraMap R K b / algebraMap R K (c i) := by
      apply (IsLocalization.lift_mk'_spec hu _ _ _).mpr
      exact (mul_div_cancel₀ _ hi).symm
    let g := f.comp (chartAlgebra I (c i)).val
    have hg : g.range = imageChart R a i := by
      unfold g
      rw [AlgHom.range_comp, Subalgebra.range_val]
      unfold chartAlgebra imageChart
      rw [AlgHom.map_adjoin, ← Set.range_comp, ← Algebra.adjoin_range_eq_range_aeval]
      simp only [Function.comp_def,hf]
      rw [generators (K := K) c i]
      congr 2
      funext j
      rw [hc,hc,mul_div_mul_left _ _ hs]
    refine ⟨(AlgEquiv.ofInjective g (inj.comp Subtype.val_injective)).trans
      (Subalgebra.equivOfEq _ _ hg), fun b x hx => ?_⟩
    change f x.val = _
    rw [hx,hf]

end Charts

private lemma fraction {R : Type u} [CommRing R] [Algebra R K] [IsFractionRing R K]
    (A : Subalgebra R K) : IsFractionRing A K := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x,y,_,h⟩ := IsFractionRing.div_surjective R z
  exact ⟨algebraMap R A x, algebraMap R A y, h.symm⟩

theorem model : Specs.GeoVolumeTwo.NormModel.model.{u} := by
  unfold Specs.GeoVolumeTwo.NormModel.model
  intro k _ _ R K _ _ _ n r F hn hh a
  let : Fintype (Index n r) := (Finsupp.finite_of_degree_eq r).fintype
  refine ⟨?_, ?_, comparison a, ?_⟩
  · obtain ⟨d,hd⟩ := exists_coeff_ne_zero hn
    have e : d.degree = r := by_contra fun e => hd (hh.coeff_eq_zero e)
    exact fun h => hd (congrFun h ⟨d,e⟩)
  · let s := IsLocalization.commonDenom R⁰ Finset.univ a
    refine ⟨fun i => IsLocalization.integerMultiple R⁰ Finset.univ a ⟨i,Finset.mem_univ i⟩,
      algebraMap R K s.val, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property, ?_⟩
    intro i
    rw [IsLocalization.map_integerMultiple]
    exact Algebra.smul_def s.val (a i)
  · intro i _ A
    have hf : IsFractionRing A K := fraction A
    have ht : Algebra.FiniteType R A := by
      let f := aeval (R := R) fun j => a j / a i
      exact Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
    have hal : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K R⁰
    have ha : Algebra.IsAlgebraic R A := Algebra.IsAlgebraic.of_injective A.val Subtype.val_injective
    have : IsDomain R := (IsFractionRing.injective R K).isDomain _
    have hd := ModelDimension.chart R A (ModelDimension.powerSeries k)
    exact ⟨hf, hd, (SURA05.seriesBase.{u,u,u,u} k).2.1 A hd K K⟩

end GeoVolumeTwo.NormModel

namespace GeoVolumeTwo.NormModel
open Specs.SchemeFoundations.BlowupOfIdeal (blowup)
open TopologicalSpace
open private blowup_isProper from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
open private isIso_stalkMap_of_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private map_genericPoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

private theorem center_nonzero {R : Type u} [CommRing R] {ι : Type} (c : ι → R)
    (hc : c ≠ 0) : center c ≠ ⊥ := by
  intro h
  apply hc
  funext i
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  have he := congrArg Scheme.IdealSheafData.equivOfIsAffine h
  unfold center at he
  rw [OrderRingIso.apply_symm_apply, map_bot] at he
  have hi : e.inv (c i) ∈ (⊥ : Ideal Γ(Spec (CommRingCat.of R), ⊤)) :=
    he ▸ Ideal.subset_span (Set.mem_range_self i)
  apply (ConcreteCategory.bijective_of_isIso e.inv).1
  exact (Ideal.mem_bot.mp hi).trans (map_zero e.inv.hom).symm

theorem finiteNormalization : Specs.GeoVolumeTwo.NormModel.finiteNormalization.{u} := by
  unfold Specs.GeoVolumeTwo.NormModel.finiteNormalization
  intro k _ _ ι c hc B
  let R := MvPowerSeries (Fin 2) k
  have : IsDomain R := NoZeroDivisors.to_isDomain _
  let S := Spec (CommRingCat.of R)
  let I := center c
  have hI : I.support ≠ ⊤ := mt Scheme.IdealSheafData.support_eq_top_iff.mp (center_nonzero c hc)
  obtain ⟨hint, hdom⟩ := SchemeFoundations.SmoothSurfaceComponents.integralBlowup I hI
  have hp : IsProper B.hom := blowup_isProper S I
  have : IsIso (B.hom ∣_ I.support.compl) := Blowup.universal.2.1 S I
  have hg := map_genericPoint B.hom
  have hs : IsIso (B.hom.stalkMap (genericPoint B.left)) := by
    apply isIso_stalkMap_of_restrict B.hom I.support.compl
    rw [hg]
    intro h
    apply hI
    apply top_unique
    intro x _
    exact (genericPoint_specializes x).mem_closed I.support.isClosed h
  have hd := ModelDimension.birational B.hom
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).le.trans (ModelDimension.powerSeries k))
    hg (ConcreteCategory.bijective_of_isIso _)
  exact ⟨hint,hp,hd,(SURA05.seriesBase.{u,u,u,u} k).2.2 B.left B.hom hd B.left.functionField⟩

private lemma scale_injective {K : Type u} [Field K] (s : K) (hs : s ≠ 0) :
    Function.Injective (Polynomial.aeval (R := K) (Polynomial.C s * Polynomial.X)) := by
  let f := Polynomial.aeval (R := K) (Polynomial.C s * Polynomial.X)
  let g := Polynomial.aeval (R := K) (Polynomial.C s⁻¹ * Polynomial.X)
  have e : g.comp f = AlgHom.id K (Polynomial K) := by
    apply Polynomial.algHom_ext
    simp [f,g]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul]
  exact Function.LeftInverse.injective (g := g) fun p => DFunLike.congr_fun e p

theorem presentation : Specs.GeoVolumeTwo.NormModel.presentation.{u} := by
  unfold Specs.GeoVolumeTwo.NormModel.presentation
  intro R K _ _ _ _ ι a c hc I
  obtain ⟨s, hs, hc⟩ := hc
  let b (i : ι) : I := ⟨c i, Ideal.subset_span (Set.mem_range_self i)⟩
  let t (i : ι) : reesAlgebra I :=
    ⟨Polynomial.monomial 1 (c i), reesAlgebra.monomial_mem.mpr (by
      rw [pow_one]; exact (b i).property)⟩
  let f := aeval (R := R) t
  have hX (i : ι) : (f (X i)).val = Polynomial.monomial 1 (c i) := by
    unfold f
    rw [aeval_X]
  refine ⟨f, SchemeFoundations.ReesProjectiveEmbedding.reesEvaluation_surjective I b rfl,
    hX, ?_, RingHom.ker_isPrime _⟩
  let g := (Polynomial.mapAlg R K).comp (reesAlgebra I).val
  let h := (Polynomial.aeval (R := K) (Polynomial.C s * Polynomial.X)).restrictScalars R
  let q := aeval (R := R) (fun i => Polynomial.C (a i) * Polynomial.X)
  have eq : g.comp f = h.comp q := by
    ext i : 1
    change Polynomial.map (algebraMap R K) (f (X i)).val =
      Polynomial.aeval (R := K) (Polynomial.C s * Polynomial.X) (q (X i))
    rw [hX, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, hc, map_mul]
    unfold q
    rw [aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_apply]
    rw [Algebra.algebraMap_self_apply, mul_assoc, mul_left_comm]
  have hg : Function.Injective g :=
    (Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)).comp
      Subtype.val_injective
  have hh : Function.Injective h := scale_injective s hs
  ext p
  change f p = 0 ↔ q p = 0
  rw [← hg.eq_iff, map_zero, show g (f p) = h (q p) from
    DFunLike.congr_fun eq p, map_eq_zero_iff _ hh]

end GeoVolumeTwo.NormModel

namespace GeoVolumeTwo.NormModel
open CategoryTheory.Limits

/-- Specialize the coordinate calculation to an embedded model whose
fibre square identifies the entire fibre with Spec L. -/
theorem fibreCoordinates {S Y : Scheme.{u}} {K L : Type u} [Field K] [Field L]
    {n : ℕ} (i : Y ⟶ (projectiveSpace S n).left) [IsClosedImmersion i]
    (p : Spec (CommRingCat.of L) ⟶ Y)
    (q : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (g : Spec (CommRingCat.of K) ⟶ S)
    (sq : IsPullback p q (i ≫ (projectiveSpace S n).hom) g) :
    let T := Spec (CommRingCat.of K)
    ∃ (k : (projectiveSpace T n).left ⟶ (projectiveSpace S n).left)
      (j : Spec (CommRingCat.of L) ⟶ (projectiveSpace T n).left),
      IsPullback k (projectiveSpace T n).hom (projectiveSpace S n).hom g ∧
      IsPullback p j i k ∧ j ≫ (projectiveSpace T n).hom = q ∧ IsClosedImmersion j ∧
      (∃ D : StandardCharts T n, ∃ a, Represents D j a ∧ a ≠ 0) ∧
      ∀ x, Function.Bijective (j.residueFieldMap x) := by
  intro T
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts S n
  obtain ⟨D⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts T n
  obtain ⟨_,k,_,_,_,_,hk,_⟩ := SchemeFoundations.RelativeProjectiveSpace.baseChange g n C D
  obtain ⟨j,hjk,hjq⟩ := hk.exists_lift (p ≫ i) q (by rw [Category.assoc,sq.w])
  have outer : IsPullback p (j ≫ (projectiveSpace T n).hom)
      (i ≫ (projectiveSpace S n).hom) g := by rw [hjq]; exact sq
  have square : IsPullback p j i k := outer.of_bot hjk.symm hk
  have hj : IsClosedImmersion j :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) square inferInstance
  exact ⟨k,j,hk,square,hjq,hj,coordinates K L n j⟩

theorem Represents.proportional {K L : Type u} [Field K] [Field L] {n : ℕ}
    {D : StandardCharts (Spec (CommRingCat.of K)) n}
    {f : Spec (CommRingCat.of L) ⟶ (projectiveSpace (Spec (CommRingCat.of K)) n).left}
    {a b : Fin (n+1) → L} (ha : Represents D f a) (hb : Represents D f b) :
    ∃ t : L, t ≠ 0 ∧ a = t • b := by
  obtain ⟨i,hi,hai,ea⟩ := ha
  obtain ⟨j,hj,hbj,eb⟩ := hb
  have h : ⊤ ≤ f ⁻¹ᵁ (D.opens i ⊓ D.opens j) := fun x hx => ⟨hi hx,hj hx⟩
  have rel (k) : b k / b j * (a j / a i) = a k / a i := by
    rw [← eb, ← ea, ← ea]
    have e := congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (f.appLE _ ⊤ h z)) (D.overlap i j k)
    simp only [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE] at e
    exact e
  have haj : a j ≠ 0 := by
    intro h0
    simpa [h0,hai] using rel i
  refine ⟨a j / b j,div_ne_zero haj hbj,?_⟩
  funext k
  change a k = a j / b j * b k
  have e := rel k
  field_simp at e ⊢
  exact e.symm

end GeoVolumeTwo.NormModel
