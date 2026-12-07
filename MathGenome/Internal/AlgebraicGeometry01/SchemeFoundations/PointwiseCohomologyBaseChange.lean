/- The pointwise cohomology and base-change criterion, conditional on the
normalized affine unit-roof results. -/
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointwiseCohomologyBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPerfectCohomologyModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LocalMinimalFreeComplex
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HigherImageBaseChangeMap
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointwiseAffineUnitRoof
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointwiseCechScalarUnitRoof
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Free

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointwiseAffineUnitRoof
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ChangeOfRings TensorProduct

universe u

namespace SchemeFoundations.PointwiseCohomologyBaseChange

open _root_.Specs.SchemeFoundations.PointwiseCohomologyBaseChange
open _root_.Specs.SchemeFoundations.HigherImageBaseChangeMap

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open LocalMinimalFreeComplex
open _root_.Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue)
open _root_.Specs.SchemeFoundations.ProperPerfectCohomologyModel (BaseExtension extension restriction)

section Tensor

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

open private mapHomologyIso_π from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointwiseCechScalarUnitRoof

private abbrev oneTensor (f : A →+* B) (M : ModuleCat.{u} A) (x : M) :
    (ModuleCat.extendScalars f).obj M := (1 : B) ⊗ₜ[A,f] x

private def tensorCycle (f : A →+* B) (K : LocalMinimalFreeComplex.Complex.{u,u} A) (j : ℤ)
    (z : K.cycles j) : ((tensorFunctor f).obj K).cycles j :=
  let adj := ModuleCat.extendRestrictScalarsAdj f
  let T := ((tensorFunctor f).obj K).sc j
  let v := (K.sc j).mapNatTrans (F := 𝟭 _) (G := ModuleCat.extendScalars f ⋙
      ModuleCat.restrictScalars f) adj.unit
  (ShortComplex.cyclesMap v ≫ (T.mapCyclesIso (ModuleCat.restrictScalars f)).hom) z

private lemma iCycles_tensorCycle (f : A →+* B) (K : LocalMinimalFreeComplex.Complex.{u,u} A) (j : ℤ)
    (z : K.cycles j) :
    ((tensorFunctor f).obj K).iCycles j (tensorCycle f K j z) =
      oneTensor f _ (K.iCycles j z) := by
  let adj := ModuleCat.extendRestrictScalarsAdj f
  let T := ((tensorFunctor f).obj K).sc j
  let R := ModuleCat.restrictScalars f
  let v : K.sc j ⟶ T.map R :=
    (K.sc j).mapNatTrans (F := 𝟭 _) (G := ModuleCat.extendScalars f ⋙ R) adj.unit
  have h : (ShortComplex.cyclesMap v ≫ (T.mapCyclesIso R).hom) ≫
      R.map T.iCycles = (K.sc j).iCycles ≫ v.τ₂ := by
    rw [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles, ShortComplex.cyclesMap_i]
  exact congrArg (fun (k : K.cycles j ⟶ R.obj T.X₂) => k z) h

private lemma comparison_on_tensor (f : A →+* B) (K : LocalMinimalFreeComplex.Complex.{u,u} A) (j : ℤ)
    (z : K.cycles j) :
    comparison f K j (oneTensor f _ (K.homologyπ j z)) =
      ((tensorFunctor f).obj K).homologyπ j (tensorCycle f K j z) := by
  let adj := ModuleCat.extendRestrictScalarsAdj f
  let T := ((tensorFunctor f).obj K).sc j
  let R := ModuleCat.restrictScalars f
  let v : K.sc j ⟶ T.map R :=
    (K.sc j).mapNatTrans (F := 𝟭 _) (G := ModuleCat.extendScalars f ⋙ R) adj.unit
  have hh : adj.homEquiv (K.sc j).homology T.homology (comparison f K j) =
    ShortComplex.homologyMap v ≫ (T.mapHomologyIso R).hom := Equiv.apply_symm_apply _ _
  have h : (K.sc j).homologyπ ≫ adj.homEquiv (K.sc j).homology T.homology (comparison f K j) =
      (ShortComplex.cyclesMap v ≫ (T.mapCyclesIso R).hom) ≫ R.map T.homologyπ := by
    rw [hh, ShortComplex.homologyπ_naturality_assoc, mapHomologyIso_π, Category.assoc]
  exact congrArg (fun (k : K.cycles j ⟶ R.obj T.homology) => k z) h

private def tensorCompIso (f : A →+* B) (g : B →+* C) (K : LocalMinimalFreeComplex.Complex.{u,u} A) :
    (tensorFunctor (g.comp f)).obj K ≅ (tensorFunctor g).obj ((tensorFunctor f).obj K) :=
  (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm (.up ℤ)).symm.app K

private lemma comparison_comp (f : A →+* B) (g : B →+* C) (K : LocalMinimalFreeComplex.Complex.{u,u} A) (j : ℤ) :
    comparison (g.comp f) K j ≫ homologyMap (tensorCompIso f g K).hom j =
      (ModuleCat.extendScalarsComp f g).hom.app (K.homology j) ≫
        (ModuleCat.extendScalars g).map (comparison f K j) ≫
          comparison g ((tensorFunctor f).obj K) j := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ j)).mp inferInstance x
  let T := ((tensorFunctor g).obj ((tensorFunctor f).obj K))
  let P := (tensorFunctor (g.comp f)).obj K
  let v : P.sc j ⟶ T.sc j := (shortComplexFunctor _ _ j).map (tensorCompIso f g K).hom
  have hz : ShortComplex.cyclesMap v (tensorCycle (g.comp f) K j z) =
      tensorCycle g ((tensorFunctor f).obj K) j (tensorCycle f K j z) := by
    apply (ModuleCat.mono_iff_injective (T.iCycles j)).mp inferInstance
    change ((ShortComplex.cyclesMap v ≫ (T.sc j).iCycles) _) = _
    rw [ShortComplex.cyclesMap_i]
    change (tensorCompIso f g K).hom.f j
      (((tensorFunctor (g.comp f)).obj K).iCycles j (tensorCycle (g.comp f) K j z)) = _
    rw [iCycles_tensorCycle, iCycles_tensorCycle, iCycles_tensorCycle]
    exact ModuleCat.extendScalarsComp_hom_app_one_tmul f g _ _
  change homologyMap (tensorCompIso f g K).hom j
      (comparison (g.comp f) K j (oneTensor (g.comp f) _ (K.homologyπ j z))) = _
  rw [comparison_on_tensor]
  change (((P.sc j).homologyπ ≫ ShortComplex.homologyMap v)
    (tensorCycle (g.comp f) K j z)) = _
  rw [ShortComplex.homologyπ_naturality]
  change T.homologyπ j (ShortComplex.cyclesMap v (tensorCycle (g.comp f) K j z)) =
    comparison g ((tensorFunctor f).obj K) j
      ((ModuleCat.extendScalars g).map (comparison f K j)
        ((ModuleCat.extendScalarsComp f g).hom.app _
          (oneTensor (g.comp f) _ (K.homologyπ j z))))
  rw [hz, ModuleCat.extendScalarsComp_hom_app_one_tmul]
  change _ = comparison g ((tensorFunctor f).obj K) j
    (oneTensor g _ (comparison f K j (oneTensor f _ (K.homologyπ j z))))
  rw [comparison_on_tensor, comparison_on_tensor]

private lemma comparison_eq_inv (f : A →+* B) (K : LocalMinimalFreeComplex.Complex.{u,u} A) (j : ℤ)
    [(ModuleCat.extendScalars f).PreservesLeftHomologyOf (K.sc j)] :
    comparison f K j = ((K.sc j).mapHomologyIso (ModuleCat.extendScalars f)).inv := by
  let S := K.sc j
  let E := ModuleCat.extendScalars f
  let e := S.mapHomologyIso E
  have h : comparison f K j ≫ e.hom = 𝟙 _ := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ j)).mp inferInstance x
    change e.hom (comparison f K j (oneTensor f _ (K.homologyπ j z))) =
      oneTensor f _ (K.homologyπ j z)
    rw [comparison_on_tensor]
    let T := (tensorFunctor f).obj K
    have hc : (S.mapCyclesIso E).hom (tensorCycle f K j z) = oneTensor f S.cycles z := by
      have hi : Mono (E.map S.iCycles) := by
        have he : (S.mapCyclesIso E).inv ≫ (S.map E).iCycles = E.map S.iCycles := by
          rw [← ShortComplex.mapCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]
        rw [← he]
        infer_instance
      apply (ModuleCat.mono_iff_injective (E.map S.iCycles)).mp hi
      change ((S.mapCyclesIso E).hom ≫ E.map S.iCycles) (tensorCycle f K j z) = _
      rw [ShortComplex.mapCyclesIso_hom_iCycles]
      exact iCycles_tensorCycle f K j z
    change (((S.map E).homologyπ ≫ e.hom) (tensorCycle f K j z)) = _
    rw [mapHomologyIso_π]
    change E.map S.homologyπ ((S.mapCyclesIso E).hom (tensorCycle f K j z)) = _
    rw [hc]
    rfl
  apply (cancel_mono e.hom).mp
  exact h.trans e.inv_hom_id.symm

private lemma comparison_isIso_of_zero (f : A →+* B) (K : LocalMinimalFreeComplex.Complex.{u,u} A) (j : ℤ)
    (hz : K.d j (j + 1) = 0) : IsIso (comparison f K j) := by
  let E := ModuleCat.extendScalars f
  have hSc : (K.sc j).g = 0 := by
    change K.d j ((ComplexShape.up ℤ).next j) = 0
    rw [show (ComplexShape.up ℤ).next j = j + 1 from (ComplexShape.up ℤ).next_eq' rfl, hz]
  letI : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
  letI : E.PreservesLeftHomologyOf (K.sc j) := E.preservesLeftHomology_of_zero_g _ hSc
  rw [comparison_eq_inv]
  exact ( (K.sc j).mapHomologyIso E).isIso_inv

private lemma oneTensor_eq_zero_iff {R : Type u} [CommRing R]
    (P : Submonoid A) [Algebra A R] [IsLocalization P R] (N : ModuleCat.{u} A) (x : N) :
    oneTensor (algebraMap A R) N x = 0 ↔ ∃ a : P, (a : A) • x = 0 := by
  have hm : Module.compHom R (algebraMap A R) = (Algebra.toModule : Module A R) :=
    Module.ext' _ _ fun r y => (Algebra.smul_def r y).symm
  change ((@TensorProduct.tmul A _ R N _ _ (Module.compHom R (algebraMap A R)) _
    1 x) = 0) ↔ _
  rw [hm]
  exact IsLocalizedModule.eq_zero_iff P
    (@TensorProduct.mk A _ R N _ _ (Algebra.toModule : Module A R) _ 1)

private lemma exists_denominator_of_tensor_eq_zero {R : Type u} [CommRing R]
    (P : Submonoid A) [Algebra A R] [IsLocalization P R]
    {M N : ModuleCat.{u} A} [Module.Finite A M] (d : M ⟶ N)
    (h : (ModuleCat.extendScalars (algebraMap A R)).map d = 0) :
    ∃ a : P, ∀ x : M, (a : A) • d x = 0 := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := A) (M := M)
  have hk (x : M) : ∃ a : P, (a : A) • d x = 0 := by
    apply (oneTensor_eq_zero_iff (R := R) P N (d x)).mp
    have hv := congrArg (fun m => (m : (ModuleCat.extendScalars (algebraMap A R)).obj M ⟶
      (ModuleCat.extendScalars (algebraMap A R)).obj N) (oneTensor _ _ x)) h
    simpa only [oneTensor, ModuleCat.ExtendScalars.map_tmul,
      ModuleCat.hom_zero, LinearMap.zero_apply] using hv
  choose a ha using hk
  let b : P := ∏ x ∈ t, a x
  refine ⟨b, fun x => ?_⟩
  have hx : x ∈ Submodule.span A (↑t : Set M) := ht ▸ Submodule.mem_top
  refine Submodule.span_induction (fun y hy => ?_) (by simp)
    (fun y z _ _ hy hz => by simp only [map_add, smul_add, hy, hz, add_zero])
    (fun c y _ hy => by rw [map_smul, smul_comm, hy, smul_zero]) hx
  have he : b = a y * ∏ z ∈ t.erase y, a z := (Finset.mul_prod_erase t a hy).symm
  rw [he, Submonoid.coe_mul, mul_comm, mul_smul, ha, smul_zero]

private lemma tensor_eq_zero_away {M N : ModuleCat.{u} A} (d : M ⟶ N) (a : A)
    (h : ∀ x : M, a • d x = 0) :
    (ModuleCat.extendScalars (algebraMap A (Localization.Away a))).map d = 0 := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  simp only [ModuleCat.ExtendScalars.map_tmul, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact (oneTensor_eq_zero_iff (.powers a) N (d x)
    (R := Localization.Away a)).mpr ⟨⟨a, Submonoid.mem_powers a⟩, h x⟩

private lemma flat_comparison_isIso (f : A →+* B) (hf : f.Flat) (K : LocalMinimalFreeComplex.Complex.{u,u} A)
    (j : ℤ) : IsIso (comparison f K j) := by
  let E := ModuleCat.extendScalars f
  letI : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  letI : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
  rw [comparison_eq_inv]
  exact ((K.sc j).mapHomologyIso E).isIso_inv

private lemma tensor_homology_isZero {K : LocalMinimalFreeComplex.Complex.{u,u} A} (f : A →+* B)
    (j : ℤ) (h : IsZero (K.X j)) : IsZero (((tensorFunctor f).obj K).homology j) := by
  let E := ModuleCat.extendScalars f
  have hz : 𝟙 (E.obj (K.X j)) = 0 := by
    rw [← E.map_id, h.eq_of_src (𝟙 _) 0, E.map_zero]
  let T := ((tensorFunctor f).obj K).sc j
  exact T.isZero_homology_of_isZero_X₂ ((IsZero.iff_id_eq_zero _).mpr hz)

private lemma comparison_comp_surjective (f : A →+* B) (g : B →+* C)
    (hf : f.Flat) (K : LocalMinimalFreeComplex.Complex.{u,u} A) (j : ℤ) :
    Function.Surjective (comparison (g.comp f) K j) ↔
      Function.Surjective (comparison g ((tensorFunctor f).obj K) j) := by
  letI : IsIso (comparison f K j) := flat_comparison_isIso f hf K j
  let E := ModuleCat.extendScalars g
  let e := (ModuleCat.extendScalarsComp f g).hom.app (K.homology j) ≫ E.map (comparison f K j)
  let v := (homologyFunctor (ModuleCat C) (.up ℤ) j).mapIso (tensorCompIso f g K)
  have h : comparison (g.comp f) K j ≫ v.hom =
    e ≫ comparison g ((tensorFunctor f).obj K) j :=
    (comparison_comp f g K j).trans (Category.assoc _ _ _).symm
  letI : IsIso e := by dsimp [e]; infer_instance
  simp only [← ModuleCat.epi_iff_surjective]
  exact (epi_comp_iff_of_isIso _ v.hom).symm.trans
    ((congrArg Epi h).to_iff.trans (epi_comp_iff_of_epi e _))

private lemma comparison_homotopy_surjective {K L : LocalMinimalFreeComplex.Complex.{u,u} A}
    (e : HomotopyEquiv K L) (f : A →+* B) (j : ℤ) :
    Function.Surjective (comparison f K j) ↔ Function.Surjective (comparison f L j) := by
  let E := ModuleCat.extendScalars f
  let a := E.map (e.toHomologyIso j).hom
  let b := (E.mapHomotopyEquiv e).toHomologyIso j
  have h : comparison f K j ≫ b.hom = a ≫ comparison f L j :=
    (comparisonRetained f e j).symm
  letI : IsIso a := by dsimp [a]; infer_instance
  simp only [← ModuleCat.epi_iff_surjective]
  exact (epi_comp_iff_of_isIso _ b.hom).symm.trans
    ((congrArg Epi h).to_iff.trans (epi_comp_iff_of_epi a _))

private lemma comparison_homotopy_isIso {K L : LocalMinimalFreeComplex.Complex.{u,u} A}
    (e : HomotopyEquiv K L) (f : A →+* B) (j : ℤ)
    [IsIso (comparison f L j)] : IsIso (comparison f K j) := by
  let E := ModuleCat.extendScalars f
  let a := E.map (e.toHomologyIso j).hom
  let b := (E.mapHomotopyEquiv e).toHomologyIso j
  have h : a ≫ comparison f L j = comparison f K j ≫ b.hom := comparisonRetained f e j
  letI : IsIso a := by dsimp [a]; infer_instance
  haveI : IsIso (comparison f K j ≫ b.hom) :=
    h ▸ inferInstanceAs (IsIso (a ≫ comparison f L j))
  exact IsIso.of_isIso_comp_right _ b.hom

end Tensor

section MinimalModel

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] [IsLocalRing R]
    {P : Submonoid A} [IsLocalization P R]

private abbrev residueExtension : A →+* IsLocalRing.ResidueField R :=
  (IsLocalRing.residue R).comp (algebraMap A R)

omit [IsLocalRing R] in
include P in
private lemma localization_flat : (algebraMap A R).Flat :=
  RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat R P)

include P in
private lemma local_minimal_differential (K : LocalMinimalFreeComplex.Complex.{u,u} A)
    (hK : FiniteFree K) (hmin : Minimal (residueExtension (A := A) (R := R)) K) (j : ℤ) :
    Function.Surjective (comparison (residueExtension (A := A) (R := R)) K j) ↔
      ((tensorFunctor (algebraMap A R)).obj K).d j (j + 1) = 0 := by
  exact (comparison_comp_surjective _ _ (localization_flat (R := R) (P := P)) K j).trans
    (surjectivityCriterion R _ (tensorFiniteFree _ hK) ((minimalTensorComp _ _ _).mp hmin) j)

include P in
private lemma local_minimal_freeness (K : LocalMinimalFreeComplex.Complex.{u,u} A)
    (hK : FiniteFree K) (hmin : Minimal (residueExtension (A := A) (R := R)) K) (j : ℤ)
    (hj : Function.Surjective (comparison (residueExtension (A := A) (R := R)) K j)) :
    Module.Free R ((ModuleCat.extendScalars (algebraMap A R)).obj (K.homology j)) ↔
      ((tensorFunctor (algebraMap A R)).obj K).d (j - 1) j = 0 := by
  let L := (tensorFunctor (algebraMap A R)).obj K
  letI := flat_comparison_isIso _ (localization_flat (R := R) (P := P)) K j
  let e : (ModuleCat.extendScalars (algebraMap A R)).obj (K.homology j) ≅ L.homology j :=
    asIso (comparison (algebraMap A R) K j)
  have hfree : Module.Free R ((ModuleCat.extendScalars (algebraMap A R)).obj (K.homology j)) ↔
      Module.Free R (L.homology j) :=
    ⟨fun h => Module.Free.of_equiv e.toLinearEquiv,
      fun h => Module.Free.of_equiv e.symm.toLinearEquiv⟩
  exact hfree.trans (freenessCriterion R _ (tensorFiniteFree _ hK)
    ((minimalTensorComp _ _ _).mp hmin) j
    ((comparison_comp_surjective _ _ (localization_flat (R := R) (P := P)) K j).mp hj))

private lemma local_minimal_negative (K : LocalMinimalFreeComplex.Complex.{u,u} A)
    (hK : FiniteFree K) (hmin : Minimal (residueExtension (A := A) (R := R)) K)
    (hneg : ∀ j : ℤ, j < 0 → IsZero
      (((tensorFunctor (residueExtension (A := A) (R := R))).obj K).homology j)) :
    ((tensorFunctor (algebraMap A R)).obj K).d (-1 : ℤ) 0 = 0 := by
  let f := algebraMap A R
  let g := IsLocalRing.residue R
  have h (j : ℤ) (hj : j < 0) :
      IsZero (((tensorFunctor g).obj ((tensorFunctor f).obj K)).homology j) :=
    (hneg j hj).of_iso ((homologyFunctor _ _ j).mapIso (tensorCompIso f g K)).symm
  exact (negativeVanishing R _ (tensorFiniteFree _ hK)
    ((minimalTensorComp _ _ _).mp hmin) h (-1) (by omega)).eq_of_src _ _

omit [IsLocalRing R] in
private lemma exists_zero_differential_on_principal_open (K : LocalMinimalFreeComplex.Complex.{u,u} A)
    (hK : FiniteFree K) (j k : ℤ)
    (h : ((tensorFunctor (algebraMap A R)).obj K).d j k = 0) :
    ∃ a : P, ((tensorFunctor (algebraMap A (Localization.Away (a : A)))).obj K).d j k = 0 := by
  letI := (hK j).1
  obtain ⟨a, ha⟩ := exists_denominator_of_tensor_eq_zero P (K.d j k) h
  exact ⟨a, tensor_eq_zero_away (K.d j k) a ha⟩

private lemma minimal_model_shrink (K : LocalMinimalFreeComplex.Complex.{u,u} A)
    (hK : FiniteFree K) (hmin : Minimal (residueExtension (A := A) (R := R)) K) (j : ℤ)
    (hj : Function.Surjective (comparison (residueExtension (A := A) (R := R)) K j)) :
    ∃ a : P, ∀ {B : Type u} [CommRing B] (f : Localization.Away (a : A) →+* B),
      IsIso (comparison f
        ((tensorFunctor (algebraMap A (Localization.Away (a : A)))).obj K) j) := by
  obtain ⟨a, ha⟩ := exists_zero_differential_on_principal_open (P := P) K hK j (j + 1)
    ((local_minimal_differential (P := P) K hK hmin j).mp hj)
  exact ⟨a, fun {_} _ f => comparison_isIso_of_zero f _ j ha⟩

end MinimalModel

section PerfectComplex

variable {A : Type u} [CommRing A]

private lemma localization_of_away_atPrime (p : Ideal A) [p.IsPrime]
    {B : Type u} [CommRing B] [Algebra A B] {a : A} (ha : a ∉ p)
    [IsLocalization.Away a B] [Algebra B (Localization.AtPrime p)]
    [IsScalarTower A B (Localization.AtPrime p)] :
    IsLocalization (Algebra.algebraMapSubmonoid B p.primeCompl) (Localization.AtPrime p) := by
  let R := Localization.AtPrime p
  letI : IsLocalization (Algebra.algebraMapSubmonoid R (.powers a)) R :=
    IsLocalization.of_le_isUnit (by
      rintro _ ⟨x, ⟨n, rfl⟩, rfl⟩
      rw [map_pow]
      exact (IsLocalization.map_units R (⟨a, ha⟩ : p.primeCompl)).pow n)
  exact IsLocalization.commutes B R R (.powers a) p.primeCompl

private lemma comparison_comp_isIso_forward {B C : Type u} [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (hf : f.Flat) (K : LocalMinimalFreeComplex.Complex.{u,u} A) (j : ℤ)
    [IsIso (comparison g ((tensorFunctor f).obj K) j)] :
    IsIso (comparison (g.comp f) K j) := by
  letI := flat_comparison_isIso f hf K j
  let e := (ModuleCat.extendScalarsComp f g).hom.app (K.homology j) ≫
    (ModuleCat.extendScalars g).map (comparison f K j)
  let v := (homologyFunctor (ModuleCat C) (.up ℤ) j).mapIso (tensorCompIso f g K)
  have h : comparison (g.comp f) K j ≫ v.hom =
    e ≫ comparison g ((tensorFunctor f).obj K) j :=
    (comparison_comp f g K j).trans (Category.assoc _ _ _).symm
  letI : IsIso e := by dsimp [e]; infer_instance
  haveI : IsIso (comparison (g.comp f) K j ≫ v.hom) :=
    h ▸ inferInstanceAs (IsIso (e ≫ comparison g ((tensorFunctor f).obj K) j))
  exact IsIso.of_isIso_comp_right _ v.hom

/-- For a perfect complex with surjective residue comparison, the canonical
comparison is invertible along every ring map on one principal neighbourhood. -/
private theorem perfect_complex_near [IsNoetherianRing A] (p : Ideal A) [p.IsPrime]
    (K : LocalMinimalFreeComplex.Complex.{u,u} A) (hK : Bounded K) (hproj : FiniteProjective K) (i : ℕ)
    (hneg : ∀ n : ℤ, n < 0 → IsZero (K.X n))
    (hj : Function.Surjective
      (comparison (residueExtension (A := A) (R := Localization.AtPrime p)) K (i : ℤ))) :
    (∃ a : A, a ∉ p ∧ ∀ {C : Type u} [CommRing C] (f : A →+* C),
      IsUnit (f a) → IsIso (comparison f K (i : ℤ))) ∧
    (Module.Free (Localization.AtPrime p)
      ((ModuleCat.extendScalars (algebraMap A (Localization.AtPrime p))).obj (K.homology (i : ℤ))) ↔
      i = 0 ∨ Function.Surjective
        (comparison (residueExtension (A := A) (R := Localization.AtPrime p)) K ((i : ℤ) - 1))) := by
  let j : ℤ := i
  change (∃ a : A, a ∉ p ∧ ∀ {C : Type u} [CommRing C] (f : A →+* C),
    IsUnit (f a) → IsIso (comparison f K j)) ∧
    (Module.Free (Localization.AtPrime p)
      ((ModuleCat.extendScalars (algebraMap A (Localization.AtPrime p))).obj (K.homology j)) ↔
      i = 0 ∨ Function.Surjective
        (comparison (residueExtension (A := A) (R := Localization.AtPrime p)) K (j - 1)))
  let R := Localization.AtPrime p
  obtain ⟨a, ha, B, hB, hAB, haway, ρ, hρ, L, _, hfree, hmin, ⟨e⟩⟩ :=
    existsMinimalModel p K hK hproj
  letI : CommRing B := hB
  letI : Algebra A B := hAB
  letI : IsLocalization.Away a B := haway
  letI : Algebra B R := ρ.toAlgebra
  letI : IsScalarTower A B R := IsScalarTower.of_algebraMap_eq' hρ.symm
  let P := Algebra.algebraMapSubmonoid B p.primeCompl
  letI : IsLocalization P R := localization_of_away_atPrime p ha
  have hf : (algebraMap A B).Flat := localization_flat (P := Submonoid.powers a)
  let ψ : B →+* IsLocalRing.ResidueField R := (IsLocalRing.residue R).comp ρ
  have hψ : ψ.comp (algebraMap A B) = residueExtension (A := A) (R := R) := by
    dsimp only [ψ, residueExtension]
    rw [RingHom.comp_assoc, hρ]
  have hm (n : ℤ) : Function.Surjective
      (comparison (residueExtension (A := A) (R := R)) K n) ↔
      Function.Surjective (comparison ψ L n) := by
    rw [← hψ]
    exact (comparison_comp_surjective _ _ hf K n).trans (comparison_homotopy_surjective e ψ n)
  have hs := (hm j).mp hj
  constructor
  · obtain ⟨b, hb⟩ := minimal_model_shrink (R := R) (P := P) L hfree hmin j hs
    obtain ⟨c, hc, hc'⟩ := b.property
    refine ⟨a * c, p.primeCompl.mul_mem ha hc, ?_⟩
    intro C _ f hu
    rw [map_mul, IsUnit.mul_iff] at hu
    let g : B →+* C := IsLocalization.Away.lift a (g := f) hu.1
    have hg : g.comp (algebraMap A B) = f := IsLocalization.Away.lift_comp _ _
    have hub : IsUnit (g (b : B)) := by
      rw [← hc']
      exact (show IsUnit ((g.comp (algebraMap A B)) c) from hg.symm ▸ hu.2)
    let D := Localization.Away (b : B)
    let t : D →+* C := IsLocalization.Away.lift (b : B) (g := g) hub
    have ht : t.comp (algebraMap B D) = g := IsLocalization.Away.lift_comp _ _
    letI : IsIso (comparison t ((tensorFunctor (algebraMap B D)).obj L) j) := hb t
    haveI : IsIso (comparison (t.comp (algebraMap B D)) L j) :=
      comparison_comp_isIso_forward _ _
        (localization_flat (R := D) (P := Submonoid.powers (b : B))) L j
    haveI : IsIso (comparison g L j) :=
      ht ▸ inferInstanceAs (IsIso (comparison (t.comp (algebraMap B D)) L j))
    letI := comparison_homotopy_isIso e g j
    exact hg ▸ comparison_comp_isIso_forward _ _ hf K j
  · let E := ModuleCat.extendScalars ρ
    letI := flat_comparison_isIso (algebraMap A B) hf K j
    have v : (ModuleCat.extendScalars (algebraMap A R)).obj (K.homology j) ≅
        E.obj (L.homology j) := by
      rw [← hρ]
      exact (ModuleCat.extendScalarsComp (algebraMap A B) ρ).app _ ≪≫
        E.mapIso (asIso (comparison (algebraMap A B) K j) ≪≫ e.toHomologyIso j)
    have hv : Module.Free R ((ModuleCat.extendScalars (algebraMap A R)).obj (K.homology j)) ↔
        Module.Free R (E.obj (L.homology j)) :=
      ⟨fun h => Module.Free.of_equiv v.toLinearEquiv,
        fun h => Module.Free.of_equiv v.symm.toLinearEquiv⟩
    dsimp only [E] at hv
    rw [hv]
    change Module.Free R ((ModuleCat.extendScalars (algebraMap B R)).obj (L.homology j)) ↔ _
    rw [local_minimal_freeness (R := R) (P := P) L hfree hmin j hs]
    by_cases hi : i = 0
    · simp only [hi, true_or, iff_true]
      have hh (n : ℤ) (hn : n < 0) :
          IsZero (((tensorFunctor ψ).obj L).homology n) := by
        have hz : IsZero (((tensorFunctor (ψ.comp (algebraMap A B))).obj K).homology n) := by
          rw [hψ]
          exact tensor_homology_isZero _ n (hneg n hn)
        exact hz.of_iso (((homologyFunctor _ _ n).mapIso
          (tensorCompIso (algebraMap A B) ψ K)) ≪≫
          ((ModuleCat.extendScalars ψ).mapHomotopyEquiv e).toHomologyIso n).symm
      rw [show j = 0 by simp [j, hi]]
      change ((tensorFunctor (algebraMap B R)).obj L).d (-1 : ℤ) 0 = 0
      exact local_minimal_negative (R := R) L hfree hmin hh
    · simp only [hi, false_or]
      have hstep : (j - 1) + 1 = j := sub_add_cancel _ _
      have hp := local_minimal_differential (R := R) (P := P) L hfree hmin (j - 1)
      rw [hstep] at hp
      exact ((hm (j - 1)).trans hp).symm

end PerfectComplex

section Pasting

open AlgebraicGeometry.Scheme.Modules hiding pullback
open TopologicalSpace
open _root_.Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue)
open private isIso_of_affineRestrictions from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

private lemma comparison_paste {X X' S T X₂ T₂ : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    {a₂ : X₂ ⟶ X'} {b₂ : X₂ ⟶ T₂} {g₂ : T₂ ⟶ T}
    (h : IsPullback a b f g) (h₂ : IsPullback a₂ b₂ b g₂) (q : ℕ) (M : X.Modules) :
    comparisonValueOnSquare (h₂.paste_horiz h) q M =
      (pullbackComp g₂ g).inv.app _ ≫
        (Scheme.Modules.pullback g₂).map (comparisonValueOnSquare h q M) ≫
        comparisonValueOnSquare h₂ q ((Scheme.Modules.pullback a).obj M) ≫
        (higherDirectImageValue b₂ q).map ((pullbackComp a₂ a).hom.app M) := by
  let G := pushforward g
  let G₂ := pushforward g₂
  let G₀ := pushforward (g₂ ≫ g)
  let N := (Scheme.Modules.pullback a).obj M
  let A := (higherDirectImageValue f q).obj M
  let ad := pullbackPushforwardAdjunction g
  let ad₂ := pullbackPushforwardAdjunction g₂
  let ad₀ := pullbackPushforwardAdjunction (g₂ ≫ g)
  let d := comparisonValueOnSquare h q M
  let d₂ := comparisonValueOnSquare h₂ q N
  let r := (higherDirectImageValue b₂ q).map ((pullbackComp a₂ a).hom.app M)
  have hu := unit_conjugateEquiv (ad.comp ad₂) ad₀ (pullbackComp g₂ g).inv A
  rw [conjugateEquiv_pullbackComp_inv] at hu
  have h₁ : ad.homEquiv _ _ d = unadjointed h.w q M := Equiv.apply_symm_apply _ _
  have h₂' : ad₂.homEquiv _ _ d₂ = unadjointed h₂.w q N := Equiv.apply_symm_apply _ _
  let w := (Scheme.Modules.pullback g₂).map d ≫ d₂ ≫ r
  have hw : ad₀.homEquiv _ _ ((pullbackComp g₂ g).inv.app A ≫ w) =
      (ad.comp ad₂).homEquiv _ _ w ≫ (pushforwardComp g₂ g).hom.app _ := by
    rw [ad₀.homEquiv_unit, (ad.comp ad₂).homEquiv_unit, G₀.map_comp, ← Category.assoc, ← hu,
      Category.assoc, ← (pushforwardComp g₂ g).hom.naturality]
    exact (Category.assoc _ _ _).symm
  apply (ad₀.homEquiv _ _).injective
  change ad₀.homEquiv _ _ ((ad₀.homEquiv _ _).symm
    (unadjointed (h₂.paste_horiz h).w q M)) =
    ad₀.homEquiv _ _ ((pullbackComp g₂ g).inv.app A ≫ w)
  rw [Equiv.apply_symm_apply, hw, Adjunction.comp_homEquiv]
  change _ = ad.homEquiv _ _ (ad₂.homEquiv _ _ ((Scheme.Modules.pullback g₂).map d ≫ (d₂ ≫ r))) ≫ _
  rw [ad₂.homEquiv_naturality_left, ad₂.homEquiv_naturality_right, h₂',
    ad.homEquiv_naturality_right, h₁, G.map_comp]
  simp only [Category.assoc]
  have hnat := (pushforwardComp g₂ g).hom.naturality r
  change G.map (G₂.map r) ≫ (pushforwardComp g₂ g).hom.app _ =
    (pushforwardComp g₂ g).hom.app _ ≫ G₀.map r at hnat
  rw [hnat]
  exact (SchemeFoundations.HigherImageBaseChangeMap.transitivity h h₂ q M).symm

/-- The comparison on a general target is checked on affine charts of that target. -/
private lemma comparison_isIso_of_affine_target {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) (q : ℕ)
    (H : ∀ {B : CommRingCat.{u}} {Y : Scheme.{u}}
      {g : Spec B ⟶ S} {a : Y ⟶ X} {b : Y ⟶ Spec B}, (h : IsPullback a b f g) →
      IsIso (comparisonValueOnSquare h q F))
    {T Y : Scheme.{u}} {g : T ⟶ S} {a : Y ⟶ X} {b : Y ⟶ T}
    (h : IsPullback a b f g) : IsIso (comparisonValueOnSquare h q F) := by
  let V : T.affineOpens → T.Opens := Subtype.val
  have hV : Opens.IsBasis (Set.range V) := by
    convert T.isBasis_affineOpens using 1
    ext W
    simp [V]
  apply isIso_of_affineRestrictions (U := V) hV
  intro W
  let j := W.property.fromSpec
  let h₂ := IsPullback.of_hasPullback b j
  let d := comparisonValueOnSquare h q F
  let N := (Scheme.Modules.pullback a).obj F
  let e := comparisonValueOnSquare h₂ q N
  let x := (Scheme.Modules.pullbackComp j g).inv.app ((higherDirectImageValue f q).obj F)
  let y := (higherDirectImageValue (pullback.snd b j) q).map
    ((Scheme.Modules.pullbackComp (pullback.fst b j) a).hom.app F)
  letI : IsIso e := SchemeFoundations.HigherImageBaseChangeMap.openRestriction h₂ q N
  haveI : IsIso (x ≫ (Scheme.Modules.pullback j).map d ≫ e ≫ y) :=
    comparison_paste h h₂ q F ▸ H (h₂.paste_horiz h)
  haveI : IsIso ((Scheme.Modules.pullback j).map d ≫ e ≫ y) := IsIso.of_isIso_comp_left x _
  haveI : IsIso ((Scheme.Modules.pullback j).map d) := IsIso.of_isIso_comp_right _ (e ≫ y)
  exact ⟨_, j, inferInstance, W.property.opensRange_fromSpec, inferInstance⟩

end Pasting

section PrincipalOpen

open AlgebraicGeometry.Scheme.Modules (pullbackComp)

open _root_.Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue)

private lemma comparison_isIso_after_open {X X' S T X₂ T₂ : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    {a₂ : X₂ ⟶ X'} {b₂ : X₂ ⟶ T₂} {g₂ : T₂ ⟶ T}
    (h : IsPullback a b f g) (h₂ : IsPullback a₂ b₂ b g₂) [IsOpenImmersion g]
    (q : ℕ) (M : X.Modules) (H : IsIso (comparisonValueOnSquare (h₂.paste_horiz h) q M)) :
    IsIso (comparisonValueOnSquare h₂ q ((Scheme.Modules.pullback a).obj M)) := by
  letI : IsIso (comparisonValueOnSquare h q M) :=
    SchemeFoundations.HigherImageBaseChangeMap.openRestriction h q M
  rw [comparison_paste h h₂ q M] at H
  letI := H
  let e := (pullbackComp g₂ g).inv.app ((higherDirectImageValue f q).obj M)
  let d := (Scheme.Modules.pullback g₂).map (comparisonValueOnSquare h q M)
  let y := (higherDirectImageValue b₂ q).map ((pullbackComp a₂ a).hom.app M)
  let c := comparisonValueOnSquare h₂ q ((Scheme.Modules.pullback a).obj M)
  haveI : IsIso (d ≫ c ≫ y) := IsIso.of_isIso_comp_left e _
  haveI : IsIso (c ≫ y) := IsIso.of_isIso_comp_left d _
  exact IsIso.of_isIso_comp_right c y

/-- A uniform affine comparison criterion yields the comparison on the
principal open for every base scheme. -/
private lemma baseChangeOn_basicOpen_of_unit {A : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec A) (F : X.Modules) (q : ℕ) (r : A)
    (H : ∀ {B : CommRingCat.{u}} {Y : Scheme.{u}} (φ : A ⟶ B)
      {a : Y ⟶ X} {b : Y ⟶ Spec B}, (h : IsPullback a b f (Spec.map φ)) →
        IsUnit (φ.hom r) → IsIso (comparisonValueOnSquare h q F)) :
    BaseChangeOn f F q (PrimeSpectrum.basicOpen r) := by
  dsimp only [BaseChangeOn]
  let V : (Spec A).Opens := PrimeSpectrum.basicOpen r
  let x := Limits.pullback.fst f V.ι
  let p := Limits.pullback.snd f V.ι
  let G := (Scheme.Modules.pullback x).obj F
  let h := IsPullback.of_hasPullback f V.ι
  apply comparison_isIso_of_affine_target p G q
  intro B Y g a b h₂
  let D := CommRingCat.of (Localization.Away r)
  let α : A ⟶ D := CommRingCat.ofHom (algebraMap A D)
  let j := Spec.map α
  have hr : j.opensRange = V := Scheme.Hom.opensRange_localizationAway r
  let e := j.isoOpensRange ≪≫ eqToIso (congrArg Scheme.Opens.toScheme hr)
  have he : e.inv ≫ j = V.ι := by
    have ht (W : (Spec A).Opens) (hh : j.opensRange = W) :
        (eqToIso (congrArg Scheme.Opens.toScheme hh)).inv ≫ j.opensRange.ι = W.ι := by
      subst W
      simp
    change ((eqToIso (congrArg Scheme.Opens.toScheme hr)).inv ≫ j.isoOpensRange.inv) ≫ j = _
    rw [Category.assoc, j.isoOpensRange_inv_comp, ht V hr]
  let β : D ⟶ B := Spec.preimage (g ≫ e.inv)
  let φ := α ≫ β
  have hφ : Spec.map φ = g ≫ V.ι := by
    rw [Spec.map_comp, Spec.map_preimage, Category.assoc, he]
  have hunit : IsUnit (φ.hom r) :=
    IsUnit.map β.hom (IsLocalization.Away.algebraMap_isUnit r)
  have houter {γ : Spec B ⟶ Spec A} (hφ : Spec.map φ = γ)
      {c : Y ⟶ X} (hh : IsPullback c b f γ) : IsIso (comparisonValueOnSquare hh q F) := by
    subst γ
    exact H φ hh hunit
  exact comparison_isIso_after_open h h₂ q F (houter hφ (h₂.paste_horiz h))

end PrincipalOpen

section FreeNear

open AlgebraicGeometry.Scheme.Modules hiding pullback
open TopologicalSpace

private def pullbackFree {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Type u) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.free (R := Y.ringCatSheaf) I) ≅
      SheafOfModules.free (R := X.ringCatSheaf) I :=
  SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I

private lemma freeNear_iff_open_immersion {S : Scheme.{u}} (M : S.Modules) (s : S) :
    FreeNear M s ↔ ∃ (T : Scheme.{u}) (j : T ⟶ S) (_ : IsOpenImmersion j) (t : T) (_ : j t = s)
      (n : ℕ), Nonempty ((Scheme.Modules.pullback j).obj M ≅ SheafOfModules.free
        (R := T.ringCatSheaf) (ULift.{u} (Fin n))) := by
  constructor
  · rintro ⟨U, hs, n, ⟨e⟩⟩
    exact ⟨_, U.ι, inferInstance, ⟨s, hs⟩, rfl, n,
      ⟨((restrictFunctorIsoPullback U.ι).app M).symm ≪≫ e⟩⟩
  · rintro ⟨T, j, hj, t, rfl, n, ⟨e⟩⟩
    let U := j.opensRange
    let d := j.isoOpensRange
    have h : d.inv ≫ j = U.ι := j.isoOpensRange_inv_comp
    refine ⟨U, ⟨t, rfl⟩, n, ⟨(restrictFunctorIsoPullback U.ι).app M ≪≫ ?_⟩⟩
    exact (pullbackCongr h.symm).app M ≪≫ ((pullbackComp d.inv j).app M).symm ≪≫
      (Scheme.Modules.pullback d.inv).mapIso e ≪≫ pullbackFree d.inv _

private lemma freeNear_pullback_open {S T : Scheme.{u}} (j : T ⟶ S) [IsOpenImmersion j]
    (M : S.Modules) (t : T) : FreeNear ((Scheme.Modules.pullback j).obj M) t ↔ FreeNear M (j t) := by
  rw [freeNear_iff_open_immersion, freeNear_iff_open_immersion]
  constructor
  · rintro ⟨W, k, hk, w, rfl, n, ⟨e⟩⟩
    exact ⟨W, k ≫ j, inferInstance, w, rfl, n, ⟨((pullbackComp k j).app M).symm ≪≫ e⟩⟩
  · rintro ⟨W, k, hk, w, hw, n, ⟨e⟩⟩
    let a := Limits.pullback.fst j k
    let b := Limits.pullback.snd j k
    let h : IsPullback a b j k := IsPullback.of_hasPullback j k
    have hsurj := Scheme.Pullback.exists_preimage_pullback (f := j) (g := k) t w hw.symm
    obtain ⟨x, hx, _⟩ := hsurj
    refine ⟨_, a, inferInstance, x, hx, n, ⟨?_⟩⟩
    exact (pullbackComp a j).app M ≪≫ (pullbackCongr h.w).app M ≪≫
      ((pullbackComp b k).app M).symm ≪≫ (Scheme.Modules.pullback b).mapIso e ≪≫ pullbackFree b _

private lemma freeNear_iso {S : Scheme.{u}} {M N : S.Modules} (e : M ≅ N) (s : S) :
    FreeNear M s ↔ FreeNear N s := by
  constructor
  · rintro ⟨U, hs, n, ⟨v⟩⟩
    exact ⟨U, hs, n, ⟨(restrictFunctor U.ι).mapIso e.symm ≪≫ v⟩⟩
  · rintro ⟨U, hs, n, ⟨v⟩⟩
    exact ⟨U, hs, n, ⟨(restrictFunctor U.ι).mapIso e ≪≫ v⟩⟩

open SchemeFoundations.HigherImageBaseChangeMap (affineAssociatedPullback)
open private tensorFreeProp tensorFree_of_tensor tensorFinite tensorFree from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LocalMinimalFreeComplex

private lemma extension_free_iff_tensor {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (M : ModuleCat.{u} A) :
    Module.Free B ((ModuleCat.extendScalars (algebraMap A B)).obj M) ↔
    Module.Free B (B ⊗[A] M) := by
  have ht : tensorFreeProp M (algebraMap A B).toAlgebra ↔ Module.Free B (B ⊗[A] M) := by
    rw [toAlgebra_algebraMap]
    rfl
  refine ⟨fun h => ht.mp ?_, fun h => tensorFree_of_tensor _ _ (ht.mpr h)⟩
  letI : Algebra A B := (algebraMap A B).toAlgebra
  exact h

private lemma moduleFree_of_tilde_free {B : CommRingCat.{u}} (V : ModuleCat.{u} B)
    {I : Type u} (e : tilde V ≅ SheafOfModules.free (R := (Spec B).ringCatSheaf) I) :
    Module.Free B V := by
  let v := (tilde.fullyFaithfulFunctor (R := B)).preimageIso (e ≪≫ (tildeFinsupp I).symm)
  exact Module.Free.of_equiv v.symm.toLinearEquiv

private lemma freeNear_tilde {A : CommRingCat.{u}} [IsNoetherianRing A] (M : ModuleCat.{u} A)
    [Module.Finite A M] (p : Spec A) :
    FreeNear (tilde M) p ↔
      Module.Free (Localization.AtPrime p.asIdeal)
        ((ModuleCat.extendScalars (algebraMap A (Localization.AtPrime p.asIdeal))).obj M) := by
  let R := Localization.AtPrime p.asIdeal
  rw [freeNear_iff_open_immersion]
  constructor
  · rintro ⟨T, j, hj, t, rfl, n, ⟨e⟩⟩
    obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ := Opens.isBasis_iff_nbhd.mp
      (PrimeSpectrum.isBasis_basic_opens (R := A)) (show j t ∈ j.opensRange from ⟨t, rfl⟩)
    let B := CommRingCat.of (Localization.Away a)
    let φ : A ⟶ B := CommRingCat.ofHom (algebraMap A B)
    let g := Spec.map φ
    have hr : g.opensRange = PrimeSpectrum.basicOpen a := Scheme.Hom.opensRange_localizationAway a
    have hsub' : Set.range g ⊆ Set.range j := by
      change g.opensRange ≤ j.opensRange
      rw [hr]
      exact hsub
    let k := IsOpenImmersion.lift j g hsub' 
    have hk : k ≫ j = g := IsOpenImmersion.lift_fac _ _ _
    have hfree : Module.Free B ((ModuleCat.extendScalars φ.hom).obj M) :=
      moduleFree_of_tilde_free _ (((affineAssociatedPullback φ).app M) ≪≫
        (pullbackCongr hk.symm).app _ ≪≫ ((pullbackComp k j).app _).symm ≪≫
        (Scheme.Modules.pullback k).mapIso e ≪≫ pullbackFree k _)
    have hua := IsLocalization.map_units R (⟨a, ha⟩ : (j t : PrimeSpectrum A).asIdeal.primeCompl)
    let ψ : B →+* R := IsLocalization.Away.lift a (g := algebraMap A R) hua
    have hψ : ψ.comp φ.hom = algebraMap A R := IsLocalization.Away.lift_comp _ _
    rw [← hψ]
    letI := hfree
    letI : Module.Free R ((ModuleCat.extendScalars φ.hom ⋙ ModuleCat.extendScalars ψ).obj M) :=
      tensorFree ψ ((ModuleCat.extendScalars φ.hom).obj M)
    exact Module.Free.of_equiv
      ((ModuleCat.extendScalarsComp φ.hom ψ).app M).symm.toLinearEquiv
  · intro h
    let r : A →+* R := algebraMap A R
    letI : Module.Free R (R ⊗[A] M) := (extension_free_iff_tensor M).mp h
    let l : M →ₗ[A] R ⊗[A] M := TensorProduct.mk A R M 1
    letI : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
    obtain ⟨a, ha, hf, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
      p.asIdeal.primeCompl l R
    let B := CommRingCat.of (Localization.Away a)
    let φ : A ⟶ B := CommRingCat.ofHom (algebraMap A B)
    let g := Spec.map φ
    have hpg : p ∈ g.opensRange := by
      rw [Scheme.Hom.opensRange_localizationAway]
      exact ha
    obtain ⟨t, ht⟩ := hpg
    let N := (ModuleCat.extendScalars φ.hom).obj M
    letI : Module.Free B (LocalizedModule.Away a M) := hf
    letI : Module.Free B N := (extension_free_iff_tensor M).mpr
      (Module.Free.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers a) M))
    letI : Module.Finite B N := tensorFinite φ.hom M
    letI : Nontrivial B :=
      (IsLocalization.Away.lift a (g := r) (IsLocalization.map_units R
        (⟨a, ha⟩ : p.asIdeal.primeCompl)) : B →+* R).domain_nontrivial
    let ι := Module.Free.ChooseBasisIndex B N
    letI : Finite ι := inferInstance
    let d := (Finite.equivFin ι).trans Equiv.ulift.symm
    let e := (Module.Free.chooseBasis B N).reindex d
    exact ⟨Spec B, g, inferInstance, t, ht, Nat.card ι,
      ⟨((affineAssociatedPullback φ).app M).symm ≪≫
        (tilde.functor B).mapIso e.repr.toModuleIso ≪≫ tildeFinsupp _⟩⟩

end FreeNear

section OpenFiber

open AlgebraicGeometry.Scheme.Modules hiding pullback
open _root_.Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue)
open private spectrumSectionsEquivalence from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ResiduePointModuleComparison
open private pullbackEquivalence from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OpenDirectImageMate

private lemma fiberComparison_epi_iff {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    (s : S) (q : ℕ) :
    Function.Surjective (fiberComparison f F s q) ↔
      Epi (comparisonValueOnSquare (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) q F) := by
  let E := moduleSpecΓFunctor (R := S.residueField s)
  let d := comparisonValueOnSquare (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) q F
  letI : E.IsEquivalence := spectrumSectionsEquivalence _
  change Function.Surjective (E.map d) ↔ Epi d
  rw [← ModuleCat.epi_iff_surjective, E.epi_map_iff_epi]

private lemma comparison_epi_paste_open_left {X X' S T X₂ T₂ : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    {a₂ : X₂ ⟶ X'} {b₂ : X₂ ⟶ T₂} {g₂ : T₂ ⟶ T}
    (h : IsPullback a b f g) (h₂ : IsPullback a₂ b₂ b g₂) [IsOpenImmersion g]
    (q : ℕ) (M : X.Modules) :
    Epi (comparisonValueOnSquare (h₂.paste_horiz h) q M) ↔
      Epi (comparisonValueOnSquare h₂ q ((Scheme.Modules.pullback a).obj M)) := by
  letI : IsIso (comparisonValueOnSquare h q M) :=
    SchemeFoundations.HigherImageBaseChangeMap.openRestriction h q M
  rw [comparison_paste h h₂ q M]
  simp only [epi_comp_iff_of_epi, epi_comp_iff_of_isIso]

private lemma comparison_epi_paste_iso_right {X X' S T X₂ T₂ : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    {a₂ : X₂ ⟶ X'} {b₂ : X₂ ⟶ T₂} {g₂ : T₂ ⟶ T}
    (h : IsPullback a b f g) (h₂ : IsPullback a₂ b₂ b g₂) [IsIso g₂]
    (q : ℕ) (M : X.Modules) :
    Epi (comparisonValueOnSquare (h₂.paste_horiz h) q M) ↔
      Epi (comparisonValueOnSquare h q M) := by
  letI : IsIso (comparisonValueOnSquare h₂ q ((Scheme.Modules.pullback a).obj M)) :=
    SchemeFoundations.HigherImageBaseChangeMap.openRestriction h₂ q _
  letI : (Scheme.Modules.pullback g₂).IsEquivalence :=
    (pullbackEquivalence (asIso g₂)).isEquivalence_functor
  rw [comparison_paste h h₂ q M, epi_comp_iff_of_epi, ← Category.assoc,
    epi_comp_iff_of_isIso, epi_comp_iff_of_isIso, (Scheme.Modules.pullback g₂).epi_map_iff_epi]

private lemma comparison_epi_congr {X X' S T : Scheme.{u}}
    {a a' : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g g' : T ⟶ S}
    (h : IsPullback a b f g) (h' : IsPullback a' b f g')
    (ha : a = a') (hg : g = g') (q : ℕ) (M : X.Modules) :
    Epi (comparisonValueOnSquare h q M) ↔ Epi (comparisonValueOnSquare h' q M) := by
  subst a'; subst g'
  rfl

private lemma fiberComparison_surjective_open {X X' S T : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (h : IsPullback a b f g) [IsOpenImmersion g] (F : X.Modules) (t : T) (q : ℕ) :
    Function.Surjective (fiberComparison b ((Scheme.Modules.pullback a).obj F) t q) ↔
      Function.Surjective (fiberComparison f F (g t) q) := by
  rw [fiberComparison_epi_iff, fiberComparison_epi_iff]
  let h₁ := IsPullback.of_hasPullback b (T.fromSpecResidueField t)
  let h₂ := IsPullback.of_hasPullback f (S.fromSpecResidueField (g t))
  let h₃ := isPullback_fiberToSpecResidueField_of_isPullback h t
  refine (comparison_epi_paste_open_left h h₁ q F).symm.trans ?_
  refine (comparison_epi_congr (h₁.paste_horiz h) (h₃.paste_horiz h₂) ?_ ?_ q F).trans
    (comparison_epi_paste_iso_right h₂ h₃ q F)
  · simp
  · exact (g.SpecMap_residueFieldMap_fromSpecResidueField t).symm

end OpenFiber
section FlatRestriction

open private moduleStalk pullbackStalk from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
open private stalkModelIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPerfectCohomologyModel

private lemma flat_over_ring_iso {A B : CommRingCat.{u}} (g : A ⟶ B) [IsIso g]
    (M : ModuleCat.{u} B) (h : Module.Flat A ((ModuleCat.restrictScalars g.hom).obj M)) :
    Module.Flat B M := by
  let d := ModuleCat.extendRestrictScalarsAdj g.hom
  letI : (ModuleCat.restrictScalars g.hom).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv
      ((asIso g).commRingCatIsoToRingEquiv)
  letI : (ModuleCat.extendScalars g.hom).IsEquivalence :=
    d.isEquivalence_left_of_isEquivalence_right
  let N := (ModuleCat.restrictScalars g.hom).obj M
  letI : Module.Flat A N := h
  haveI : Module.Flat B
      ((ModuleCat.restrictScalars g.hom ⋙ ModuleCat.extendScalars g.hom).obj M) := by
    letI : Algebra A B := g.hom.toAlgebra
    change Module.Flat B (B ⊗[A] N)
    infer_instance
  exact Module.Flat.of_linearEquiv (asIso (d.counit.app M)).symm.toLinearEquiv

set_option maxHeartbeats 750000 in
/-- Relative flatness is preserved when the family is restricted to an open of the base. -/
private lemma flatOver_open {X X' S T : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S}
    {b : X' ⟶ T} {g : T ⟶ S} (h : IsPullback a b f g) [IsOpenImmersion g]
    (F : X.Modules) (hF : FlatOver f F) :
    FlatOver b ((Scheme.Modules.pullback a).obj F) := by
  intro x
  letI : IsOpenImmersion a := MorphismProperty.of_isPullback h.flip inferInstance
  let a₀ := a.stalkMap x
  let b₀ := b.stalkMap x
  let f₀ := f.stalkMap (a x)
  let g₀ := g.stalkMap (b x)
  let e := S.presheaf.stalkCongr (.of_eq (show f (a x) = g (b x) from
    congrArg (fun j : X' ⟶ S => j x) h.w))
  let N := moduleAtPoint (a x) F
  let M := moduleAtPoint x ((Scheme.Modules.pullback a).obj F)
  let ad := ModuleCat.extendRestrictScalarsAdj a₀.hom
  letI : (ModuleCat.restrictScalars a₀.hom).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv
      ((asIso a₀).commRingCatIsoToRingEquiv)
  letI : (ModuleCat.extendScalars a₀.hom).IsEquivalence :=
    ad.isEquivalence_left_of_isEquivalence_right
  let v : M ≅ (ModuleCat.extendScalars a₀.hom).obj N :=
    stalkModelIso x _ ≪≫ (pullbackStalk a x).app F ≪≫
      (ModuleCat.extendScalars a₀.hom).mapIso (stalkModelIso (a x) F).symm
  let v' : (ModuleCat.restrictScalars a₀.hom).obj M ≅ N :=
    (ModuleCat.restrictScalars a₀.hom).mapIso v ≪≫ (asIso (ad.unit.app N)).symm
  have hw : f₀ ≫ a₀ = e.hom ≫ g₀ ≫ b₀ := by
    have hh := Scheme.Hom.stalkMap_congr_hom (a ≫ f) (b ≫ g) h.w x
    simpa only [Scheme.Hom.stalkMap_comp] using hh
  let t₁ := ModuleCat.restrictScalarsComp (e.hom ≫ g₀).hom b₀.hom
  let t₂ := ModuleCat.restrictScalarsComp f₀.hom a₀.hom
  have he : b₀.hom.comp (g₀.hom.comp (CommRingCat.Hom.hom e.hom)) = a₀.hom.comp f₀.hom :=
    congrArg CommRingCat.Hom.hom hw.symm
  let u₀ : (ModuleCat.restrictScalars (e.hom ≫ g₀).hom).obj
      ((ModuleCat.restrictScalars b₀.hom).obj M) ≅ (ModuleCat.restrictScalars f₀.hom).obj N :=
    (t₁.app M).symm ≪≫ eqToIso (congrArg (fun t => (ModuleCat.restrictScalars t).obj M) he) ≪≫
      t₂.app M ≪≫ (ModuleCat.restrictScalars f₀.hom).mapIso v'
  letI : Module.Flat _ ((ModuleCat.restrictScalars f₀.hom).obj N) := hF (a x)
  exact flat_over_ring_iso (e.hom ≫ g₀) _ (Module.Flat.of_linearEquiv u₀.toLinearEquiv)

end FlatRestriction

section AffineReduction

open CategoryTheory.Category
open AlgebraicGeometry.Scheme.Modules (pullbackComp restrictFunctorIsoPullback)
open _root_.Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue)
open private coherent_restrict coherent_of_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

private lemma comparison_isIso_paste_open_left {X X' S T X₂ T₂ : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    {a₂ : X₂ ⟶ X'} {b₂ : X₂ ⟶ T₂} {g₂ : T₂ ⟶ T}
    (h : IsPullback a b f g) (h₂ : IsPullback a₂ b₂ b g₂) [IsOpenImmersion g]
    (q : ℕ) (F : X.Modules)
    (H : IsIso (comparisonValueOnSquare h₂ q ((Scheme.Modules.pullback a).obj F))) :
    IsIso (comparisonValueOnSquare (h₂.paste_horiz h) q F) := by
  letI : IsIso (comparisonValueOnSquare h q F) :=
    SchemeFoundations.HigherImageBaseChangeMap.openRestriction h q F
  letI := H
  rw [comparison_paste h h₂ q F]
  infer_instance

private lemma comparison_isIso_congr {X X' S T : Scheme.{u}}
    {a a' : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g g' : T ⟶ S}
    (h : IsPullback a b f g) (h' : IsPullback a' b f g')
    (ha : a = a') (hg : g = g') (q : ℕ) (F : X.Modules) :
    IsIso (comparisonValueOnSquare h q F) ↔ IsIso (comparisonValueOnSquare h' q F) := by
  subst a'; subst g'
  rfl

private lemma baseChangeOn_open_chart {X X' S S' : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {p : X' ⟶ S'} {j : S' ⟶ S}
    (h : IsPullback a p f j) [IsOpenImmersion j]
    (F : X.Modules) (q : ℕ) (U : S'.Opens)
    (H : BaseChangeOn p ((Scheme.Modules.pullback a).obj F) q U) :
    BaseChangeOn f F q (U.ι ≫ j).opensRange := by
  let k := U.ι ≫ j
  let V := k.opensRange
  let e := k.isoOpensRange
  let hU := IsPullback.of_hasPullback p U.ι
  let hV := IsPullback.of_hasPullback f V.ι
  let h' := hU.paste_horiz h
  intro T Y g c b h₂
  let l := g ≫ e.inv
  have hl : l ≫ k = g ≫ V.ι := by
    rw [Category.assoc, k.isoOpensRange_inv_comp]
  let h₀ := h₂.paste_horiz hV
  have h₁ : IsPullback (c ≫ Limits.pullback.fst f V.ι) b f (l ≫ k) :=
    hl.symm ▸ h₀
  let h₃ := h₁.of_right' h'
  letI : IsIso (comparisonValueOnSquare h₃ q
      ((Scheme.Modules.pullback (Limits.pullback.fst p U.ι)).obj
        ((Scheme.Modules.pullback a).obj F))) := H h₃
  letI : IsIso (comparisonValueOnSquare (h₃.paste_horiz hU) q
      ((Scheme.Modules.pullback a).obj F)) :=
    comparison_isIso_paste_open_left hU h₃ q _ inferInstance
  have hh := comparison_isIso_paste_open_left h (h₃.paste_horiz hU) q F inferInstance
  have hh' : IsIso (comparisonValueOnSquare h₀ q F) := by
    apply (comparison_isIso_congr ((h₃.paste_horiz hU).paste_horiz h) h₀ ?_ ?_ q F).mp hh
    · change (h'.lift _ _ _) ≫ Limits.pullback.fst p U.ι ≫ a =
        c ≫ Limits.pullback.fst f V.ι
      exact h'.lift_fst _ _ _
    · change l ≫ U.ι ≫ j = g ≫ V.ι
      exact hl
  exact comparison_isIso_after_open hV h₂ q F hh'

private lemma freeNear_higherDirectImage_open {X X' S T : Scheme.{u}}
    {a : X' ⟶ X} {p : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (h : IsPullback a b p g) [IsOpenImmersion g] (F : X.Modules) (q : ℕ) (t : T) :
    FreeNear ((higherDirectImageValue b q).obj ((Scheme.Modules.pullback a).obj F)) t ↔
      FreeNear ((higherDirectImageValue p q).obj F) (g t) := by
  letI : IsIso (comparisonValueOnSquare h q F) :=
    SchemeFoundations.HigherImageBaseChangeMap.openRestriction h q F
  exact (freeNear_iso (asIso (comparisonValueOnSquare h q F)).symm t).trans
    (freeNear_pullback_open g _ t)

set_option maxHeartbeats 800000 in
/-- A criterion with the two COH10 conclusions on affine bases suffices
for the criterion on an arbitrary locally Noetherian base. -/
private theorem criterion_of_affine
    (H : ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
      (f : X ⟶ Spec A) [IsProper f] (F : X.Modules),
      _root_.Specs.SchemeFoundations.CoherentModules.IsCoherent F → FlatOver f F →
      ∀ (s : Spec A) (i : ℕ), Function.Surjective (fiberComparison f F s i) →
        (∃ U : (Spec A).Opens, s ∈ U ∧ BaseChangeOn f F i U) ∧
        (FreeNear ((higherDirectImageValue f i).obj F) s ↔
          previousComparisonSurjective f F s i)) : criterionType.{u} := by
  intro X S f _ _ F hF hflat s i hs
  obtain ⟨_, ⟨W, hW, rfl⟩, hsW, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ s) isOpen_univ
  let j := hW.fromSpec
  have hj : s ∈ j.opensRange := hW.opensRange_fromSpec.symm ▸ hsW
  obtain ⟨t, ht⟩ := hj
  let A := Γ(S, W)
  let a := Limits.pullback.fst f j
  let p := Limits.pullback.snd f j
  let h := IsPullback.of_hasPullback f j
  let G := (Scheme.Modules.pullback a).obj F
  letI : IsOpenImmersion a := MorphismProperty.of_isPullback h.flip inferInstance
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : IsLocallyNoetherian (Limits.pullback f j) := isLocallyNoetherian_of_isOpenImmersion a
  letI : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have hG : _root_.Specs.SchemeFoundations.CoherentModules.IsCoherent G :=
    coherent_of_iso ((restrictFunctorIsoPullback a).app F) (coherent_restrict a hF)
  have ht' : Function.Surjective (fiberComparison p G t i) :=
    (fiberComparison_surjective_open h F t i).mpr (ht.symm ▸ hs)
  obtain ⟨⟨U, hUt, hU⟩, hfree⟩ := H p G hG (flatOver_open h F hflat) t i ht'
  constructor
  · exact ⟨(U.ι ≫ j).opensRange, ⟨⟨t, hUt⟩, ht⟩, baseChangeOn_open_chart h F i U hU⟩
  · rw [← ht, ← freeNear_higherDirectImage_open h F i t, hfree]
    cases i with
    | zero => rfl
    | succ i => exact fiberComparison_surjective_open h F t i

end AffineReduction

section AffineAssembly

open _root_.Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue)
open _root_.Specs.SchemeFoundations.ProperPerfectCohomologyModel (BaseExtension)

private lemma comparison_surjective_after_ring_iso {A B C : CommRingCat.{u}}
    (φ : A ⟶ B) (ψ : B ⟶ C) [IsIso ψ]
    (K : LocalMinimalFreeComplex.Complex.{u,u} A) (j : ℤ) :
    Function.Surjective (comparison (φ ≫ ψ).hom K j) ↔
      Function.Surjective (comparison φ.hom K j) := by
  let E := ModuleCat.extendScalars ψ.hom
  let ad := ModuleCat.extendRestrictScalarsAdj ψ.hom
  letI : (ModuleCat.restrictScalars ψ.hom).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv ((asIso ψ).commRingCatIsoToRingEquiv)
  letI : E.IsEquivalence := ad.isEquivalence_left_of_isEquivalence_right
  let e := (ModuleCat.extendScalarsComp φ.hom ψ.hom).hom.app (K.homology j)
  let v := (homologyFunctor (ModuleCat C) (.up ℤ) j).mapIso (tensorCompIso φ.hom ψ.hom K)
  let d := comparison ψ.hom ((tensorFunctor φ.hom).obj K) j
  have hψ : ψ.hom.Flat := RingHom.Flat.of_bijective ((asIso ψ).commRingCatIsoToRingEquiv.bijective)
  letI : IsIso d := flat_comparison_isIso ψ.hom hψ _ j
  have h : comparison (φ ≫ ψ).hom K j ≫ v.hom = e ≫ E.map (comparison φ.hom K j) ≫ d :=
    comparison_comp φ.hom ψ.hom K j
  simp only [← ModuleCat.epi_iff_surjective]
  exact (epi_comp_iff_of_isIso _ v.hom).symm.trans
    ((congrArg Epi h).to_iff.trans ((epi_comp_iff_of_epi e _).trans
      ((epi_comp_iff_of_isIso _ d).trans (E.epi_map_iff_epi _))))

set_option maxHeartbeats 750000 in
/-- On an affine base, the calculation for a perfect complex gives COH10
as soon as its comparisons have been identified with the canonical sheaf maps. -/
private theorem affine_criterion_of_comparison {A : CommRingCat.{u}} [IsNoetherianRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec A) (F : X.Modules)
    (K : LocalMinimalFreeComplex.Complex.{u,u} A)
    (hK : Bounded K) (hproj : FiniteProjective K)
    (hneg : ∀ n : ℤ, n < 0 → IsZero (K.X n))
    (hM : ∀ i : ℕ, Module.Finite A (K.homology (i : ℤ)) ∧
      Nonempty (tilde (K.homology (i : ℤ)) ≅ (higherDirectImageValue f i).obj F))
    (hcmp : ∀ {B : CommRingCat.{u}} (φ : A ⟶ B) (T : BaseExtension f φ) (i : ℕ),
      (Epi (comparison φ.hom K (i : ℤ)) ↔ Epi (comparisonValueOnSquare T.cartesian i F)) ∧
      (IsIso (comparison φ.hom K (i : ℤ)) ↔ IsIso (comparisonValueOnSquare T.cartesian i F)))
    (s : Spec A) (i : ℕ) (hi : Function.Surjective (fiberComparison f F s i)) :
    (∃ U : (Spec A).Opens, s ∈ U ∧ BaseChangeOn f F i U) ∧
    (FreeNear ((higherDirectImageValue f i).obj F) s ↔
      previousComparisonSurjective f F s i) := by
  let R := Localization.AtPrime s.asIdeal
  let k := CommRingCat.of (IsLocalRing.ResidueField R)
  let α : A ⟶ k := CommRingCat.ofHom (residueExtension (A := A) (R := R))
  let β : k ⟶ (Spec A).residueField s := (Scheme.Spec.residueFieldIso A s).inv
  have hφ : Spec.map (α ≫ β) = (Spec A).fromSpecResidueField s := by
    rw [Spec.map_comp]
    exact Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField A s
  let T : BaseExtension f (α ≫ β) := ⟨f.fiber s, f.fiberι s, f.fiberToSpecResidueField s,
    hφ.symm ▸ IsPullback.of_hasPullback f ((Spec A).fromSpecResidueField s)⟩
  have hres (q : ℕ) : Function.Surjective (comparison α.hom K (q : ℤ)) ↔
      Function.Surjective (fiberComparison f F s q) := by
    refine (comparison_surjective_after_ring_iso α β K (q : ℤ)).symm.trans ?_
    rw [← ModuleCat.epi_iff_surjective, fiberComparison_epi_iff]
    exact (hcmp _ T q).1.trans (comparison_epi_congr T.cartesian
      (IsPullback.of_hasPullback f ((Spec A).fromSpecResidueField s)) rfl hφ q F)
  obtain ⟨⟨r, hr, hcomparison⟩, hfree⟩ :=
    perfect_complex_near s.asIdeal K hK hproj i hneg ((hres i).mpr hi)
  refine ⟨⟨PrimeSpectrum.basicOpen r, hr, ?_⟩, ?_⟩
  · apply baseChangeOn_basicOpen_of_unit f F i r
    intro B Y φ a b h hu
    exact (hcmp φ ⟨Y, a, b, h⟩ i).2.mp (hcomparison φ.hom hu)
  · obtain ⟨hfinite, ⟨u⟩⟩ := hM i
    letI := hfinite
    rw [← freeNear_iso u s, freeNear_tilde, hfree]
    cases i with
    | zero => simp [previousComparisonSurjective]
    | succ i =>
      simp only [Nat.succ_ne_zero, false_or, previousComparisonSurjective]
      rw [show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) by omega]
      exact hres i

end AffineAssembly

private lemma finite_homology {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : LocalMinimalFreeComplex.Complex.{u,u} A) (j : ℤ)
    [Module.Finite A (K.X j)] : Module.Finite A (K.homology j) := by
  letI : IsNoetherian A (K.cycles j) :=
    isNoetherian_of_injective (K.iCycles j).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact Module.Finite.of_surjective (K.homologyπ j).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

section CechComparison

open CategoryTheory.Category
open _root_.Specs.SchemeFoundations.ProperPerfectCohomologyModel
open _root_.Specs.SchemeFoundations.PointwiseAffineUnitRoof
open _root_.Specs.SchemeFoundations.PointwiseCechScalarUnitRoof (homologyOnModels)
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionsFunctor pushforwardSectionsIso)
open _root_.SchemeFoundations.HigherImageBaseChangeMap
  (modelExists unitModelExists derivedModelIso spectrumPushforwardSections)
open _root_.SchemeFoundations.LocalMinimalFreeComplex (comparison comparisonNatural)


private def cohomologyOnModelIso {C : Type*} [Category* C] [Abelian C]
    {I J : CochainComplex.Plus C} (e : DerivedCategory.Plus.Q.obj I ≅
      DerivedCategory.Plus.Q.obj J) (n : ℤ) :
    I.obj.homology n ≅ J.obj.homology n :=
  (localizedHomology C n).symm.app I ≪≫
    (DerivedCategory.Plus.homologyFunctor C n).mapIso e ≪≫ (localizedHomology C n).app J

private lemma cohomologyOnModelIso_hom {C : Type*} [Category* C] [Abelian C]
    [EnoughInjectives C] {I J : CochainComplex.Plus C} (e : DerivedCategory.Plus.Q.obj I ≅
      DerivedCategory.Plus.Q.obj J) (n : ℤ) :
    (cohomologyOnModelIso e n).hom = homologyOnModels e.hom n := by
  simp only [cohomologyOnModelIso, homologyOnModels, Iso.trans_hom,
    Iso.app_hom, Functor.mapIso_hom]
  rfl

/-- Cancel the common resolution arrow and the two change-of-coordinates isomorphisms. -/
private lemma cancelComparisonRoof {C : Type*} [Category* C]
    {A A' B C₀ D E E' F : C} (x : A ⟶ D) (y : A ⟶ A') (l : A' ⟶ B)
    (r : C₀ ⟶ B) [IsIso r] (e : C₀ ≅ E) (m : E ≅ D)
    (s : A' ⟶ E') (t : D ⟶ F)
    (w : E' ⟶ F) (hx : x ≫ m.inv ≫ e.inv ≫ r = y ≫ l)
    (hy : s ≫ w = l ≫ inv r ≫ e.hom ≫ m.hom ≫ t) :
    x ≫ t = y ≫ s ≫ w := by
  rw [hy, ← assoc y l, ← hx]
  simp only [assoc, IsIso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 800000 in
/-- The scalar mate of the Čech tensor comparison computes the canonical affine restriction map. -/
private theorem cechAffineComparison (hRoof : affineUnitRoofType.{u})
    {A B : CommRingCat.{u}} {X : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) [IsProper p] {J₀ : Type u} [LinearOrder J₀]
    (U : J₀ → X.Opens) (F : X.Modules) (T : BaseExtension p φ) [IsProper T.structureMap]
    (hF : F.IsQuasicoherent) (hG : (T.coefficient F).IsQuasicoherent)
    (r : CechModelIso p U F)
    (s : CechModelIso T.structureMap (T.cover U) (T.coefficient F))
    (c : (extendComplex φ).obj (groundCech p U F).obj ≅
      (groundCech T.structureMap (T.cover U) (T.coefficient F)).obj)
    (hc : HasBaseComparison p F U φ T r s c) (i : ℕ) :
    ∃ eA : (groundCech p U F).obj.homology (i : ℤ) ≅
        (spectrumSections A).obj ((higherDirectImageValue p i).obj F),
    ∃ eB : ((extendComplex φ).obj (groundCech p U F).obj).homology (i : ℤ) ≅
        (spectrumSections B).obj ((higherDirectImageValue T.structureMap i).obj (T.coefficient F)),
      (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _
          (comparison φ.hom (groundCech p U F).obj (i : ℤ)) ≫ (restriction φ).map eB.hom =
        eA.hom ≫ (spectrumSections A).map (unadjointed T.cartesian.w i F) ≫
          (spectrumPushforwardSections φ).hom.app _ := by
  obtain ⟨I⟩ := modelExists F
  obtain ⟨J⟩ := modelExists (T.coefficient F)
  obtain ⟨W⟩ := unitModelExists T.projection F I J
  let E := sectionsFunctor (Over.mk p)
  let H := sectionsFunctor (Over.mk T.structureMap)
  let R := restriction φ
  let V := modelCohomology E i
  let D := (H.mapHomologicalComplex (.up ℤ)).obj J.complex.obj
  let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk T.structureMap)
    φ.hom T.projection T.cartesian.w
  let eJ := (homologyFunctor _ (.up ℤ) (i : ℤ)).mapIso
    ((NatIso.mapHomologicalComplex e (.up ℤ)).app J.complex.obj)
  let m := (D.sc (i : ℤ)).mapHomologyIso R
  let jA := cohomologyOnModelIso (r ≪≫ derivedModelIso E I) (i : ℤ)
  let jB := cohomologyOnModelIso (s ≪≫ derivedModelIso H J) (i : ℤ)
  let v := (spectrumSections A).map (unadjointed T.cartesian.w i F)
    ≫ (spectrumPushforwardSections φ).hom.app _
  obtain ⟨hr, sI, sJ, _, _, hw⟩ := hRoof φ T.cartesian F hF hG I J W i
  let : IsIso (V.map W.resolution.hom) := hr
  have hw' : sI.hom ≫ v =
      V.map W.lift.hom ≫ inv (V.map W.resolution.hom) ≫ eJ.hom ≫ m.hom ≫ R.map sJ.hom := hw
  obtain ⟨ht, hn⟩ := hc
  have hx := PointwiseCechScalarUnitRoof.cech_homology_on_injective_roof
    φ p U F T r s hn ht I J W (i : ℤ)
  let β := (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _
    (comparison φ.hom (groundCech p U F).obj (i : ℤ) ≫ homologyMap c.hom (i : ℤ))
  have hx' : β ≫ R.map jB.hom ≫ m.inv ≫ eJ.inv ≫ V.map W.resolution.hom =
      jA.hom ≫ V.map W.lift.hom := by
    simp only [jA, jB, cohomologyOnModelIso_hom]
    exact hx
  have hy : (β ≫ R.map jB.hom) ≫ R.map sJ.hom = jA.hom ≫ sI.hom ≫ v := by
    apply cancelComparisonRoof (r := V.map W.resolution.hom) (e := eJ) (m := m)
    · simpa only [assoc] using hx'
    · exact hw'
  let eA := jA ≪≫ sI
  let eB := (homologyFunctor _ (.up ℤ) (i : ℤ)).mapIso c ≪≫ jB ≪≫ sJ
  refine ⟨eA, eB, ?_⟩
  change _ ≫ R.map (homologyMap c.hom (i : ℤ) ≫ jB.hom ≫ sJ.hom) =
    (jA.hom ≫ sI.hom) ≫ v
  rw [R.map_comp, R.map_comp, ← assoc, ←
    (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv_naturality_right]
  simpa only [assoc, β] using hy

set_option maxHeartbeats 800000 in
/-- Transport the canonical affine restriction map across the two quasi-isomorphisms. -/
private theorem perfectAffineComparison (hRoof : affineUnitRoofType.{u})
    {A B : CommRingCat.{u}} {X : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) [IsProper p] {J₀ : Type u} [LinearOrder J₀]
    (U : J₀ → X.Opens) (F : X.Modules) (T : BaseExtension p φ) [IsProper T.structureMap]
    (hF : F.IsQuasicoherent) (hG : (T.coefficient F).IsQuasicoherent)
    (r : CechModelIso p U F)
    (s : CechModelIso T.structureMap (T.cover U) (T.coefficient F))
    (c : (extendComplex φ).obj (groundCech p U F).obj ≅
      (groundCech T.structureMap (T.cover U) (T.coefficient F)).obj)
    (hc : HasBaseComparison p F U φ T r s c)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (f : K ⟶ (groundCech p U F).obj)
    [QuasiIso f] [QuasiIso ((extendComplex φ).map f)] (i : ℕ) :
    ∃ eA : K.homology (i : ℤ) ≅
        (spectrumSections A).obj ((higherDirectImageValue p i).obj F),
    ∃ eB : ((extendComplex φ).obj K).homology (i : ℤ) ≅
        (spectrumSections B).obj ((higherDirectImageValue T.structureMap i).obj (T.coefficient F)),
      (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _
          (comparison φ.hom K (i : ℤ)) ≫ (restriction φ).map eB.hom =
        eA.hom ≫ (spectrumSections A).map (unadjointed T.cartesian.w i F) ≫
          (spectrumPushforwardSections φ).hom.app _ := by
  obtain ⟨eA, eB, h⟩ := cechAffineComparison hRoof φ p U F T hF hG r s c hc i
  let A₀ := ModuleCat.extendRestrictScalarsAdj φ.hom
  let R := restriction φ
  let g := (extendComplex φ).map f
  let fA := asIso (homologyMap f (i : ℤ))
  let fB := asIso (homologyMap g (i : ℤ))
  refine ⟨fA ≪≫ eA, fB ≪≫ eB, ?_⟩
  change A₀.homEquiv _ _ (comparison φ.hom K (i : ℤ)) ≫ R.map (fB.hom ≫ eB.hom) =
    (fA.hom ≫ eA.hom) ≫ _
  have hf := comparisonNatural φ.hom f (i : ℤ)
  rw [R.map_comp, ← assoc, ← A₀.homEquiv_naturality_right, ← show
    (extension φ).map fA.hom ≫ comparison φ.hom (groundCech p U F).obj (i : ℤ) =
      comparison φ.hom K (i : ℤ) ≫ fB.hom from hf,
    A₀.homEquiv_naturality_left, assoc, h, assoc]

set_option maxHeartbeats 400000 in
private def homologySectionsIso (hSections : normalizedSectionMapIsIsoType.{u})
    {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) [IsProper p]
    {J₀ : Type u} [LinearOrder J₀] (U : J₀ → X.Opens) (F : X.Modules)
    (hF : F.IsQuasicoherent) (r : CechModelIso p U F)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (f : K ⟶ (groundCech p U F).obj)
    [QuasiIso f] (i : ℕ) :
    K.homology (i : ℤ) ≅ (spectrumSections A).obj ((higherDirectImageValue p i).obj F) := by
  let I := Classical.choice (modelExists F)
  letI := hSections p F hF I i
  exact asIso (homologyMap f (i : ℤ)) ≪≫
    cohomologyOnModelIso (r ≪≫ derivedModelIso (sectionsFunctor (Over.mk p)) I) (i : ℤ) ≪≫
    asIso (normalizedSectionMap p I i)

end CechComparison

section AffineMates

open _root_.SchemeFoundations.HigherImageBaseChangeMap
  (affineAssociatedPullback affineAssociatedAdjunction spectrumPushforwardSections)

/-- The affine adjunction turns the section comparison into a comparison of
associated sheaves, with the counit giving the quasi-coherent identification. -/
private def associatedSectionsIso {A : CommRingCat.{u}} {M : (Spec A).Modules}
    [M.IsQuasicoherent] {V : ModuleCat.{u} A}
    (e : V ≅ (spectrumSections A).obj M) : tilde V ≅ M :=
  (tilde.functor A).mapIso e ≪≫ asIso M.fromTildeΓ

private lemma associatedSectionsIso_adjoint {A : CommRingCat.{u}} {M : (Spec A).Modules}
    [M.IsQuasicoherent] {V : ModuleCat.{u} A}
    (e : V ≅ (spectrumSections A).obj M) :
    (tilde.adjunction (R := A)).homEquiv V M (associatedSectionsIso e).hom = e.hom := by
  let adj := tilde.adjunction (R := A)
  let f : V ⟶ moduleSpecΓFunctor.obj M := e.hom
  change adj.homEquiv V M ((tilde.functor A).map f ≫ adj.counit.app M) = f
  rw [adj.homEquiv_naturality_left, ← adj.homEquiv_symm_id M,
    Equiv.apply_symm_apply, Category.comp_id]

set_option maxHeartbeats 700000 in
private theorem affine_comparison_of_mate
    {A B : CommRingCat.{u}} {X : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) (T : BaseExtension p φ)
    (F : X.Modules) (i : ℕ)
    [((higherDirectImageValue p i).obj F).IsQuasicoherent]
    [((higherDirectImageValue T.structureMap i).obj (T.coefficient F)).IsQuasicoherent]
    {V : ModuleCat.{u} A} {W : ModuleCat.{u} B} (v : (extension φ).obj V ⟶ W)
    (eA : V ≅ (spectrumSections A).obj ((higherDirectImageValue p i).obj F))
    (eB : W ≅ (spectrumSections B).obj
      ((higherDirectImageValue T.structureMap i).obj (T.coefficient F)))
    (hv : (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _ v ≫
        (restriction φ).map eB.hom =
      eA.hom ≫ (spectrumSections A).map (unadjointed T.cartesian.w i F) ≫
        (spectrumPushforwardSections φ).hom.app _) :
    (Epi v ↔ Epi (comparisonValueOnSquare T.cartesian i F)) ∧
    (IsIso v ↔ IsIso (comparisonValueOnSquare T.cartesian i F)) := by
  let L := Scheme.Modules.pullback (Spec.map φ)
  let e := associatedSectionsIso eA
  let d := associatedSectionsIso eB
  let a := (affineAssociatedPullback φ).hom.app V
  let w := comparisonValueOnSquare T.cartesian i F
  let u := unadjointed T.cartesian.w i F
  let adjA := tilde.adjunction (R := A)
  let adjB := tilde.adjunction (R := B)
  let adj := ModuleCat.extendRestrictScalarsAdj φ.hom
  have hw : a ≫ L.map e.hom ≫ w = (tilde.functor B).map v ≫ d.hom := by
    apply (adjB.homEquiv _ _).injective
    apply (adj.homEquiv _ _).injective
    have h := affineAssociatedAdjunction φ T.cartesian i F V e
    change adj.homEquiv _ _ (adjB.homEquiv _ _ (a ≫ L.map e.hom ≫ w)) =
      adjA.homEquiv _ _ (e.hom ≫ u) ≫ (spectrumPushforwardSections φ).hom.app _ at h
    rw [h, adjA.homEquiv_naturality_right, associatedSectionsIso_adjoint eA,
      adjB.homEquiv_naturality_left, associatedSectionsIso_adjoint eB,
      adj.homEquiv_naturality_right]
    exact hv.symm
  have hE := congrArg (fun k => Epi k) hw
  have hI := congrArg (fun k => IsIso k) hw
  haveI : IsIso a := inferInstanceAs (IsIso ((affineAssociatedPullback φ).hom.app V))
  constructor
  · rw [epi_comp_iff_of_epi, epi_comp_iff_of_epi, epi_comp_iff_of_isIso,
      Functor.epi_map_iff_epi] at hE
    exact hE.symm.to_iff
  · rw [isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff,
      isIso_iff_of_reflects_iso] at hI
    exact hI.symm.to_iff

end AffineMates

section PointwiseCriterion

open _root_.Specs.SchemeFoundations.PointwiseAffineUnitRoof
  (affineUnitRoofType normalizedSectionMapIsIsoType)
open _root_.Specs.SchemeFoundations.ProperPerfectCohomologyModel
open _root_.SchemeFoundations.ProperPerfectCohomologyModel
  (perfectCohomologyModel base_coefficient_quasicoherent)
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

private lemma higherDirectImage_quasicoherent_of_proper {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) [IsProper p] (F : X.Modules) (hF : F.IsQuasicoherent) (i : ℕ) :
    ((higherDirectImageValue p i).obj F).IsQuasicoherent := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨e⟩ := SchemeFoundations.SeparatedCohomologyLocalization.associatedHigherDirectImage
    p F hF i
  exact (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).prop_of_iso e inferInstance

set_option maxHeartbeats 900000 in
private theorem affine_criterion (hRoof : affineUnitRoofType.{u})
    (hSections : normalizedSectionMapIsIsoType.{u}) {A : CommRingCat.{u}} [IsNoetherianRing A]
    {X : Scheme.{u}} (p : X ⟶ Spec A) [IsProper p] (F : X.Modules)
    (hF : _root_.Specs.SchemeFoundations.CoherentModules.IsCoherent F) (hFlat : FlatOver p F)
    (s : Spec A) (i : ℕ) (hs : Function.Surjective (fiberComparison p F s i)) :
    (∃ U : (Spec A).Opens, s ∈ U ∧ BaseChangeOn p F i U) ∧
      (FreeNear ((higherDirectImageValue p i).obj F) s ↔
        previousComparisonSurjective p F s i) := by
  classical
  have hFqc := coherent_isQuasicoherent hF
  obtain ⟨k, U, hU, hAff, K, f, hBound, hProj, hf, ht, r, rBase, c, hc, _⟩ :=
    perfectCohomologyModel p F hF hFlat
  letI : QuasiIso f := hf
  have hK : Bounded K := ⟨0, (k : ℤ), hBound⟩
  have hneg (j : ℤ) (hj : j < 0) : IsZero (K.X j) := hBound j (Or.inl hj)
  apply affine_criterion_of_comparison p F K hK hProj hneg ?_ ?_ s i hs
  · intro q
    letI : Module.Finite A (K.X (q : ℤ)) := (hProj (q : ℤ)).1
    letI := higherDirectImage_quasicoherent_of_proper p F hFqc q
    exact ⟨finite_homology K (q : ℤ),
      ⟨associatedSectionsIso (homologySectionsIso hSections p U F hFqc r K f q)⟩⟩
  · intro B φ T q
    letI : IsProper T.structureMap :=
      MorphismProperty.of_isPullback (P := @IsProper) T.cartesian inferInstance
    letI : QuasiIso ((extendComplex φ).map f) := ht φ
    have hGqc := base_coefficient_quasicoherent T F hFqc U hU hAff
    letI := higherDirectImage_quasicoherent_of_proper p F hFqc q
    letI := higherDirectImage_quasicoherent_of_proper T.structureMap _ hGqc q
    obtain ⟨eA, eB, he⟩ := perfectAffineComparison hRoof φ p U F T hFqc hGqc r
      (rBase T) (c T) (hc T) K f q
    exact affine_comparison_of_mate φ p T F q (comparison φ.hom K (q : ℤ)) eA eB he

/-- Conditional derivation of the pointwise criterion from the normalized affine unit roof. -/
theorem criterion_conditional
    (hRoof : affineUnitRoofType.{u}) (hSections : normalizedSectionMapIsIsoType.{u}) :
    criterionType.{u} :=
  criterion_of_affine (affine_criterion hRoof hSections)

/-- In degree zero the preceding comparison is the map between zero modules. -/
theorem degreeZero_conditional
    (hRoof : affineUnitRoofType.{u}) (hSections : normalizedSectionMapIsIsoType.{u}) :
    degreeZeroType.{u} := by
  intro X S f _ _ F hF hFlat s hs
  exact ((criterion_conditional hRoof hSections f F hF hFlat s 0 hs).2).mpr trivial

end PointwiseCriterion

end SchemeFoundations.PointwiseCohomologyBaseChange

universe v8_closure_534df8d030eb5209_u0
theorem _root_.«SchemeFoundations».«PointwiseCohomologyBaseChange».«criterion» : _root_.«Specs».«SchemeFoundations».«PointwiseCohomologyBaseChange».«criterionType».{v8_closure_534df8d030eb5209_u0} :=
  @_root_.«SchemeFoundations».«PointwiseCohomologyBaseChange».«criterion_conditional».{v8_closure_534df8d030eb5209_u0} (@_root_.«SchemeFoundations».«PointwiseAffineUnitRoof».«affineUnitRoof».{v8_closure_534df8d030eb5209_u0}) (@_root_.«SchemeFoundations».«PointwiseAffineUnitRoof».«normalizedSectionMapIsIso».{v8_closure_534df8d030eb5209_u0})
theorem _root_.«SchemeFoundations».«PointwiseCohomologyBaseChange».«degreeZero» : _root_.«Specs».«SchemeFoundations».«PointwiseCohomologyBaseChange».«degreeZeroType».{v8_closure_534df8d030eb5209_u0} :=
  @_root_.«SchemeFoundations».«PointwiseCohomologyBaseChange».«degreeZero_conditional».{v8_closure_534df8d030eb5209_u0} (@_root_.«SchemeFoundations».«PointwiseAffineUnitRoof».«affineUnitRoof».{v8_closure_534df8d030eb5209_u0}) (@_root_.«SchemeFoundations».«PointwiseAffineUnitRoof».«normalizedSectionMapIsIso».{v8_closure_534df8d030eb5209_u0})
