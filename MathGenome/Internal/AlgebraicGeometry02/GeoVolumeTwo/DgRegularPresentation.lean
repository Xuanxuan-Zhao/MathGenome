import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgTargetLocalization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgPolynomialChart
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgRegularChart
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Algebra
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgRegularPresentation
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.RegularSequence.AssociatedGraded

open Specs.GeoVolumeTwo.DgRegularPresentation
open scoped TensorProduct
universe u v
namespace GeoVolumeTwo.DgRegularPresentation
noncomputable section

variable (A : Type v) [CommRing A] {P : Type v} [CommRing P] [Algebra A P]

theorem conormalFree (I : Ideal P) (h : Regular I) : FiniteFree (P ⧸ I) I.Cotangent := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨b, _⟩ := AdvCommAlg.RegularSequence.AssociatedGraded.conormalBasis x hx
  exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b⟩

theorem awayChart {n : ℕ} (h : Chart A P n) (s : P) :
    Chart A (Localization.Away s) n := by
  obtain ⟨alg, tower, S, loc⟩ := h
  refine ⟨inferInstance, ?_, _, IsLocalization.localization_localization_isLocalization
    S (.powers s) (Localization.Away s)⟩
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rw [IsScalarTower.algebraMap_apply A P (Localization.Away s),
    IsScalarTower.algebraMap_apply A (Poly A n) P,
    ← IsScalarTower.algebraMap_apply (Poly A n) P (Localization.Away s)]

theorem diffFree {n : ℕ} (h : Chart A P n) (I : Ideal P) :
    FiniteFree (P ⧸ I) (Diff A I) := by
  obtain ⟨alg, tower, S, loc⟩ := h
  obtain ⟨b, _⟩ := DgRegularChart.dxBasis A n I S
  exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b⟩

theorem terms : Specs.GeoVolumeTwo.DgRegularPresentation.terms.{v} := by
  intro A P _ _ _ n h I s hs
  exact ⟨conormalFree _ hs, diffFree A (awayChart A h s) _, DgRegularChart.differential A _⟩

section Localization

open TensorProduct

variable (Q : Type v) [CommRing Q] [Algebra P Q] (S : Submonoid P) [IsLocalization S Q]

/-- Localizing the conormal quotient commutes with quotienting by the square. -/
theorem localizedConormal (I : Ideal P) :
    IsLocalizedModule S (Ideal.mapCotangent I (I.map (algebraMap P Q))
      (Algebra.ofId P Q) (fun _ h => Ideal.mem_map_of_mem (algebraMap P Q) h)) := by
  let L := I.map (algebraMap P Q)
  refine ⟨(isLocalizedModule_id S L.Cotangent Q).1, ?_, ?_⟩
  · intro y
    obtain ⟨y, rfl⟩ := L.toCotangent_surjective y
    obtain ⟨⟨x, t⟩, h⟩ := IsLocalizedModule.surj S (Algebra.idealMap Q I) y
    refine ⟨(I.toCotangent x, t), ?_⟩
    change (t : P) • L.toCotangent y = L.toCotangent (Algebra.idealMap Q I x)
    exact (map_smul (L.toCotangent.restrictScalars P) (t : P) y).symm.trans
      (congrArg L.toCotangent h)
  · intro x y h
    obtain ⟨a, rfl⟩ := I.toCotangent_surjective x
    obtain ⟨b, rfl⟩ := I.toCotangent_surjective y
    change L.toCotangent (Algebra.idealMap Q I a) = L.toCotangent (Algebra.idealMap Q I b) at h
    rw [Ideal.toCotangent_eq] at h
    change algebraMap P Q a.val - algebraMap P Q b.val ∈ (I.map (algebraMap P Q)) ^ 2 at h
    rw [← map_sub, ← Ideal.map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff S] at h
    obtain ⟨t, ht, h⟩ := h
    refine ⟨⟨t, ht⟩, ?_⟩
    simp only [Submonoid.smul_def, ← map_smul, Ideal.toCotangent_eq, SetLike.val_smul,
      smul_eq_mul, ← mul_sub]
    exact h

include S in
theorem conormalBaseChange (I : Ideal P) :
    let L := I.map (algebraMap P Q)
    ∃ e : (Q ⧸ L) ⊗[P ⧸ I] I.Cotangent ≃ₗ[Q ⧸ L] L.Cotangent,
      ∀ f : I, e (1 ⊗ₜ[P ⧸ I] I.toCotangent f) = L.toCotangent (Algebra.idealMap Q I f) := by
  let L := I.map (algebraMap P Q)
  let B := P ⧸ I
  let C := Q ⧸ L
  let : Module B L.Cotangent := Module.compHom _ (algebraMap B C)
  have : IsScalarTower B C L.Cotangent := IsScalarTower.of_compHom B C _
  have : IsScalarTower P B L.Cotangent := by
    apply IsScalarTower.of_algebraMap_smul
    intro x y
    change algebraMap Q C (algebraMap P Q x) • y = x • y
    rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
  let m : I.Cotangent →ₗ[B] L.Cotangent :=
    LinearMap.extendScalarsOfSurjective (Ideal.Quotient.mk_surjective)
      (Ideal.mapCotangent I L (Algebra.ofId P Q) (fun _ h => Ideal.mem_map_of_mem (algebraMap P Q) h))
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid B S) m :=
    (IsLocalizedModule.restrictScalars_iff S m).mpr (localizedConormal Q S I)
  refine ⟨(IsLocalizedModule.isBaseChange (Algebra.algebraMapSubmonoid B S) C m).equiv, ?_⟩
  intro f
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

include S in
theorem localizes [Algebra A Q] [IsScalarTower A P Q] (I : Ideal P)
    (d : Arrow A I) (d' : Arrow A (I.map (algebraMap P Q)))
    (hd : Formula A I d) (hd' : Formula A _ d') : Localizes A I Q d d' := by
  let B := P ⧸ I
  let L := I.map (algebraMap P Q)
  let C := Q ⧸ L
  have : IsScalarTower P B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := Q) S
  obtain ⟨l, hl⟩ := conormalBaseChange Q S I
  let r : C ⊗[B] Diff A I ≃ₗ[C] Diff A L :=
    AlgebraTensorModule.cancelBaseChange P B C C (KaehlerDifferential A P) ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange P Q C C (KaehlerDifferential A P)).symm ≪≫ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A P Q).baseChange Q C _ _
  have hr (f : P) : r (1 ⊗ₜ[B] (1 ⊗ₜ[P] KaehlerDifferential.D A P f)) =
      1 ⊗ₜ[Q] KaehlerDifferential.D A Q (algebraMap P Q f) := by
    have h := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap A P Q f
    rw [LinearEquiv.symm_apply_eq] at h
    simp only [r, LinearEquiv.trans_apply, AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul, ← h]
  refine ⟨l, r, hl, hr, ?_⟩
  apply AlgebraTensorModule.ext
  intro c x
  obtain ⟨f, rfl⟩ := I.toCotangent_surjective x
  rw [tmul_eq_smul_one_tmul, map_smul, map_smul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul, hl]
  rw [hd' (Algebra.idealMap Q I f), hd f, hr]
  rfl

end Localization

open CategoryTheory DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DAG01 Specs.GeoVolumeTwo.DgCotangent
open private represented from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor

theorem localization : Specs.GeoVolumeTwo.DgRegularPresentation.localization.{u,v} :=
  DgPolynomialChart.localization

open CategoryTheory.Limits

section Amplitude

variable {k : Type u} [Field k] [CharZero k] {C : Type v} [CommRing C] [Algebra k C]

/-- Transport vanishing of a term to the strict dg module over the degree-zero algebra. -/
private theorem strictZero (E : OrdinaryStalkComparison.Comparison.{u,v,0} k C)
    (X : CochainComplex (ModuleCat.{v} C) ℤ) (i : ℤ) (h : IsZero (X.X i)) :
    IsZero (((E.strict.functor.obj X).complex ()).X i) := by
  let e := (HomologicalComplex.eval _ _ i).mapIso (E.terms.app X)
  exact IsZero.of_iso ((ModuleCat.restrictScalars (algebraMap k C)).map_isZero h) e.symm

/-- Only summands with second degree zero can contribute to the tensor. -/
private theorem tensorZero {B : CommDGAlgebra.{u,v} k} (M N : B.Module) (n : ℤ)
    (hM : IsZero ((M.complex ()).X n))
    (hN : ∀ j : ℤ, j ≠ 0 → IsZero ((N.complex ()).X j)) :
    IsZero (((Tensor.over M N).complex ()).X n) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ModuleCat.hom_ext
  apply Tensor.pure_ext (f := 𝟙 B) (M := M) (N := N) (n := n)
  intro i j h x y
  change Tensor.pair (𝟙 B) (M := M) (N := N) i j n h x y = 0
  by_cases hj : j = 0
  · subst j
    rw [add_zero] at h
    subst i
    have := ModuleCat.subsingleton_of_isZero hM
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have := ModuleCat.subsingleton_of_isZero (hN j hj)
    rw [Subsingleton.elim y 0, map_zero]

/-- The bounded finite free representative is K-projective. Its strict dg image
is therefore K-flat, so it computes the tensor with a module in degree zero. -/
theorem perfectAndTor (E : OrdinaryStalkComparison.Comparison.{u,v,0} k C)
    {L : DerivedModules (OrdinaryDGTensorComparison.transported.{u,v,0} k C)}
    {U V : Type v} [AddCommGroup U] [Module C U] [AddCommGroup V] [Module C V]
    (d : U →ₗ[C] V) (hu : FiniteFree C U) (hv : FiniteFree C V)
    (e : L ≅ represented (E.strict.functor.obj
      (HomologicalComplex.double (ModuleCat.ofHom d) (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)))) :
    Specs.DerivedFormalization.PerfectComplex.isBoundedFiniteProjectiveValue
      (HomologicalComplex.double (ModuleCat.ofHom d) (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)) ∧
    TorBound E L := by
  let X : CochainComplex (ModuleCat.{v} C) ℤ :=
    HomologicalComplex.double (ModuleCat.ofHom d) (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
  have hz (i : ℤ) (h : i < -1 ∨ 0 < i) : IsZero (X.X i) :=
    HomologicalComplex.isZero_double_X _ _ i (by omega) (by omega)
  let fp (M : ModuleCat.{v} C) := Module.Finite C M ∧ Module.Projective C M
  have hp (i : ℤ) : fp (X.X i) := by
    obtain ⟨fu, pu⟩ := hu
    obtain ⟨fv, pv⟩ := hv
    by_cases hi : i = -1
    · dsimp only [X, HomologicalComplex.double]
      rw [ite_eq_left hi]
      exact ⟨fu, inferInstanceAs (Module.Projective C U)⟩
    by_cases hj : i = 0
    · dsimp only [X, HomologicalComplex.double]
      rw [ite_eq_right hi, ite_eq_left hj]
      exact ⟨fv, inferInstanceAs (Module.Projective C V)⟩
    have := ModuleCat.subsingleton_of_isZero (hz i (by omega))
    exact ⟨Module.Finite.of_basis (Module.Basis.empty _ : Module.Basis PEmpty.{1} C (X.X i)),
      inferInstance⟩
  refine ⟨⟨hp, -1, 0, by decide, hz⟩, ?_⟩
  have : X.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff X 0).mpr fun i hi => hz i (.inr hi)
  have (i : ℤ) : Projective (X.X i) := by
    have := (hp i).2
    exact ModuleCat.projective_of_categoryTheory_projective _
  have hflat := DerivedTensor.kProjective_kFlat
    ((E.projective X).mp (CochainComplex.isKProjective_of_projective X 0))
  intro N
  let Y := (HomologicalComplex.single _ (.up ℤ) (0 : ℤ)).obj N
  let M := E.strict.functor.obj Y
  refine ⟨Tensor.over (E.strict.functor.obj X) M,
    ⟨(DerivedTensor.derivedTensor _).mapIso (e.prod (Iso.refl (represented M))) ≪≫
      DerivedTensor.onFlatLeft hflat M⟩, ?_⟩
  intro i hi
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  apply HomologicalComplex.ExactAt.of_isZero
  exact tensorZero _ _ _ (strictZero E X i (hz i hi)) fun j hj =>
    strictZero E Y j (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj)

end Amplitude

theorem presentation : Specs.GeoVolumeTwo.DgRegularPresentation.presentation.{u,v} := by
  intro k _ _ A P _ _ _ _ _ _ n h I hr R
  obtain ⟨d₀, hd₀⟩ := DgRegularChart.differential A I
  refine ⟨d₀, hd₀, ?_⟩
  intro p hp
  obtain ⟨s, hs, hreg⟩ := hr p hp
  obtain ⟨a, b, _⟩ := terms A P n h I s hreg
  refine ⟨s, hs, hreg, a, b, ?_⟩
  let Q := Localization.Away s
  let C := Q ⧸ J I s
  obtain ⟨T⟩ := DgResolution.resolutionExists (stalkMap k A C)
  obtain ⟨d, E, hd, ⟨e⟩⟩ :=
    DgRegularChart.regularChart k A Q n (awayChart A h s) (J I s) hreg T
  have t : IsScalarTower k (P ⧸ I) C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have t' : IsScalarTower A (P ⧸ I) C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- The quotient of the chart is the localization at the image of the powers of s.
  obtain ⟨i⟩ := DgTargetLocalization.localization k A (P ⧸ I) C
    (Algebra.algebraMapSubmonoid (P ⧸ I) (.powers s)) R T
  exact ⟨d, E, hd, localizes A Q (.powers s) I d₀ d hd₀ hd,
    ⟨i ≪≫ e⟩, perfectAndTor E d a b (i ≪≫ e)⟩

end
end GeoVolumeTwo.DgRegularPresentation
