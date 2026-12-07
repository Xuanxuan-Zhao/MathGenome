import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointModificationsOfRegularSurfaces
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CommonProjectiveSurfaceModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ResolvingAnOrdinaryNode
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.TerminationOfSurfaceContractions
namespace SchemeFoundations.PointModificationsOfRegularSurfaces

universe u

set_option linter.style.haveILetI false

open Specs.SchemeFoundations.PointModificationsOfRegularSurfaces

open AlgebraicGeometry CategoryTheory KaehlerDifferential IsLocalRing
open scoped TensorProduct AlgebraicGeometry
open Specs.SchemeFoundations.PointBlowupIntersectionFormulas (PureSurface)
open Specs.SchemeFoundations.ResolvingAnOrdinaryNode (TangentCoordinates sectionsAlgebra)
open Specs.SchemeFoundations.SmoothSurfaceComponents (pointIdeal)

open private formallyEtale_of_differential_basis basis_of_quotient_basis
  fieldSectionsMap_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts

set_option backward.isDefEq.respectTransparency false in
private theorem formallyEtale_of_residueParameters {k R : Type u} [Field k]
    [CommRing R] [IsLocalRing R] [Algebra k R] [Algebra.FormallySmooth k R]
    [Algebra.FormallyEtale k (ResidueField R)] [Module.Finite R Ω[R⁄k]]
    (a : Fin 2 → (residueExtension k R).ker)
    (b : Module.Basis (Fin 2) (ResidueField R) (residueExtension k R).Cotangent)
    (hb : ∀ j, b j = Algebra.Extension.Cotangent.mk (a j)) :
    (MvPolynomial.aeval (R := k) (fun j ↦ (a j).val)).toRingHom.FormallyEtale := by
  let K := ResidueField R
  let P := residueExtension k R
  haveI : IsLocalRing P.Ring := ‹IsLocalRing R›
  haveI : Algebra.FormallySmooth k P.Ring := ‹Algebra.FormallySmooth k R›
  obtain ⟨l, hl⟩ := P.formallySmooth_iff_split_injection.mp
    (inferInstance : Algebra.FormallySmooth k K)
  have hinj : Function.Injective P.cotangentComplex :=
    Function.HasLeftInverse.injective ⟨l, DFunLike.congr_fun hl⟩
  have hsurj : Function.Surjective P.cotangentComplex := by
    intro z
    exact P.exact_cotangentComplex_toKaehler z |>.mp (Subsingleton.elim _ _)
  let e := LinearEquiv.ofBijective P.cotangentComplex ⟨hinj, hsurj⟩
  let bK := b.map e
  have hbK (i : Fin 2) : bK i = 1 ⊗ₜ[R] D k R (a i).val := by
    rw [Module.Basis.map_apply]
    change P.cotangentComplex (b i) = _
    rw [hb, Algebra.Extension.cotangentComplex_mk]
  haveI : Module.Free R Ω[R⁄k] := Module.free_of_flat_of_isLocalRing
  let bR := Module.finBasis R Ω[R⁄k]
  have hrank : Module.finrank R Ω[R⁄k] = 2 := by
    calc
      Module.finrank R Ω[R⁄k] = Module.finrank K P.CotangentSpace := by
        rw [Module.finrank_eq_card_basis (bR.baseChange K), Fintype.card_fin]
      _ = 2 := by rw [Module.finrank_eq_card_basis bK, Fintype.card_fin]
  let b₀ : Module.Basis (Fin 2) P.Ring Ω[P.Ring⁄k] := Module.finBasisOfFinrankEq R _ hrank
  have hK (i : Fin 2) : bK i = 1 ⊗ₜ[P.Ring] D k P.Ring (a i).val := hbK i
  obtain ⟨B, hB⟩ := basis_of_quotient_basis (k := k) (T := ResidueField R) P
    (M := Ω[P.Ring⁄k]) (n := 2) b₀ (fun i ↦ D k P.Ring (a i).val) bK hK
  exact formallyEtale_of_differential_basis _ B hB

set_option backward.isDefEq.respectTransparency false in
private theorem nodeTangentCoordinates {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [Smooth s]
    (p : X) (hp : IsClosed ({p} : Set X)) (I : X.IdealSheafData)
    (h : HasOrdinaryNodeAt s p I) : Nonempty (TangentCoordinates s p I) := by
  obtain ⟨U, hpU, x, g, hcenter, hcurve, hinit, a, b, ha, hb⟩ := h
  let A := Γ(X, U.1)
  let q := U.2.primeIdealOf ⟨p, hpU⟩
  let R := Localization.AtPrime q.asIdeal
  letI : Algebra k A := sectionsAlgebra s U
  haveI : Algebra.Smooth k A := by
    rw [← RingHom.smooth_algebraMap]
    let i := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
    exact (RingHom.Smooth.of_bijective (f := i.toRingHom) i.bijective).comp
      (s.smooth_appLE (isAffineOpen_top _) U.2 (by simp))
  haveI : q.asIdeal.IsMaximal := U.2.primeIdealOf_isMaximal_of_isClosed ⟨p, hpU⟩ hp
  let K := ResidueField R
  let e : (A ⧸ q.asIdeal) ≃ₐ[k] K := AlgEquiv.ofBijective
    (IsScalarTower.toAlgHom k (A ⧸ q.asIdeal) q.asIdeal.ResidueField)
    (q.asIdeal.bijective_algebraMap_quotient_residueField)
  let c : k ≃ₐ[k] (A ⧸ q.asIdeal) := AlgEquiv.ofBijective
    (Algebra.ofId k _)
    (SchemeFoundations.WeakNullstellensatz.maximal_quotient_algebraMap_bijective k A
      q.asIdeal inferInstance)
  haveI : Algebra.FormallyEtale k K := Algebra.FormallyEtale.of_equiv (c.trans e)
  haveI : Algebra.FormallyEtale A R := Algebra.FormallyEtale.of_isLocalization q.asIdeal.primeCompl
  haveI : Algebra.FormallySmooth k R := Algebra.FormallySmooth.comp k A R
  haveI : Module.Finite R Ω[R⁄k] :=
    Module.Finite.of_surjective _ (tensorKaehlerEquivOfFormallyEtale k A R).surjective
  let P := MvPolynomial (Fin 2) k
  let φ : P →ₐ[k] A := MvPolynomial.aeval x
  letI : Algebra P A := φ.toRingHom.toAlgebra
  letI : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  haveI : Algebra.IsEtaleAt P q.asIdeal := by
    change Algebra.FormallyEtale P R
    rw [← RingHom.formallyEtale_algebraMap]
    have hφ : algebraMap P R = (MvPolynomial.aeval (R := k) (fun j ↦ (a j).val)).toRingHom := by
      rw [IsScalarTower.algebraMap_eq P A R]
      exact congrArg AlgHom.toRingHom (show (IsScalarTower.toAlgHom k A R).comp φ = _ by
        apply MvPolynomial.algHom_ext
        intro j
        simp only [AlgHom.comp_apply, φ, MvPolynomial.aeval_X]
        exact (ha j).symm.trans (MvPolynomial.aeval_X (R := k) (fun l ↦ (a l).val) j).symm)
    rw [hφ]
    exact formallyEtale_of_residueParameters a b hb
  haveI : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType k P A
  haveI : Algebra.FinitePresentation P A := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨r, hr, hEtale⟩ := Algebra.exists_etale_of_isEtaleAt (R := P) q.asIdeal
  let V := X.affineBasicOpen r
  let B := Γ(X, V.1)
  let hVU : V.1 ≤ U.1 := X.basicOpen_le r
  let ψ : A →+* B := (X.presheaf.map (homOfLE hVU).op).hom
  have hpV : p ∈ V.1 := by
    have hpre := U.2.fromSpec_preimage_basicOpen r
    have hq : U.2.fromSpec q ∈ X.basicOpen r := by
      change q ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen r
      rw [hpre]
      exact hr
    rwa [U.2.fromSpec_primeIdealOf] at hq
  letI : Algebra k B := sectionsAlgebra s V
  letI : Algebra A B := ψ.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' (fieldSectionsMap_restrict s hVU)
  letI : IsLocalization.Away r B := U.2.isLocalization_basicOpen r
  let eB := IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) B
  have hψ : eB.toRingEquiv.toRingHom.comp (algebraMap A (Localization.Away r)) = ψ :=
    RingHom.ext eB.commutes
  refine ⟨⟨V, hpV, fun j ↦ ψ (x j), ψ g, ?_, ?_, ?_, ?_⟩⟩
  · have hEtale' : ((algebraMap A (Localization.Away r)).comp φ.toRingHom).Etale :=
      RingHom.etale_algebraMap.mpr hEtale
    have hφ := RingHom.Etale.respectsIso.1 _ eB.toRingEquiv hEtale'
    rw [← RingHom.comp_assoc, hψ] at hφ
    exact (congrArg AlgHom.toRingHom (MvPolynomial.comp_aeval
      (f := x) (IsScalarTower.toAlgHom k A B))) ▸ hφ
  · rw [← (pointIdeal p).map_ideal hVU, hcenter, Ideal.map_span, ← Set.range_comp]
    rfl
  · rw [← I.map_ideal hVU, hcurve, Ideal.map_span, Set.image_singleton]
    rfl
  · rw [← map_mul, ← map_sub, ← (pointIdeal p).map_ideal hVU, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem ψ hinit

theorem resolvesNode_conditional
    (resolve : Specs.SchemeFoundations.ResolvingAnOrdinaryNode.resolvesOrdinaryNodeType.{u}) :
    nodeType.{u} := by
  intro k _ _ X s _ hX p hp I h
  exact resolve s hX p hp I (nodeTangentCoordinates s p hp I h)

theorem factorization_conditional : factorizationType.{u} :=
  SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps.factorsAsPointBlowups

theorem commonModel_conditional : commonModelType.{u} :=
  SchemeFoundations.CommonProjectiveSurfaceModel.commonModel

theorem contraction_conditional
    (contract : Specs.SchemeFoundations.TerminationOfSurfaceContractions.contractionExistsType.{u}) :
    contractionType.{u} :=
  contract

theorem lengthBound_conditional
    (bound : Specs.SchemeFoundations.TerminationOfSurfaceContractions.lengthBoundType.{u}) :
    lengthBoundType.{u} :=
  bound

open Specs.SchemeFoundations.TerminationOfSurfaceContractions
  (Surface IsMinusOneCurve ContractionSequence contractionExistsType)
open Specs.SchemeFoundations.DifferentialChernClasses (HOne)

theorem termination_conditional
    (contract : contractionExistsType.{u})
    (bound : Specs.SchemeFoundations.TerminationOfSurfaceContractions.lengthBoundType.{u}) :
    terminationType.{u} := by
  classical
  intro k _ _ X
  have finish (n : ℕ) :
      ∀ S : Surface k,
        (∀ {r T}, ContractionSequence r S T → r ≤ n) →
        ∃ (r : ℕ) (T : Surface k), ContractionSequence r S T ∧
          ∀ {E : Scheme.{u}} (i : E ⟶ T.scheme), ¬ IsMinusOneCurve T i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hBound
      by_cases h : ∀ {E : Scheme.{u}} (i : E ⟶ S.scheme), ¬ IsMinusOneCurve S i
      · exact ⟨0, S, .nil S, h⟩
      · push Not at h
        obtain ⟨E, i, hi⟩ := h
        obtain ⟨Y, f, step⟩ := contract S i hi
        have hpos := hBound (ContractionSequence.cons i f step (.nil Y))
        have hn : n - 1 < n := by omega
        have hTail {r T} (tail : ContractionSequence r Y T) : r ≤ n - 1 := by
          have h := hBound (ContractionSequence.cons i f step tail)
          omega
        obtain ⟨r, T, tail, hT⟩ := ih (n - 1) hn Y hTail
        exact ⟨r + 1, T, .cons i f step tail, hT⟩
  obtain ⟨r, Y, seq, hY⟩ := finish (Module.finrank k (HOne X.map)) X bound
  exact ⟨r, Y, seq, bound seq, hY⟩

end SchemeFoundations.PointModificationsOfRegularSurfaces

universe v8_closure_32f8d939289005f3_u0
theorem _root_.«SchemeFoundations».«PointModificationsOfRegularSurfaces».«commonModel» : _root_.«Specs».«SchemeFoundations».«PointModificationsOfRegularSurfaces».«commonModelType».{v8_closure_32f8d939289005f3_u0} :=
  @_root_.«SchemeFoundations».«PointModificationsOfRegularSurfaces».«commonModel_conditional».{v8_closure_32f8d939289005f3_u0}
theorem _root_.«SchemeFoundations».«PointModificationsOfRegularSurfaces».«contraction» : _root_.«Specs».«SchemeFoundations».«PointModificationsOfRegularSurfaces».«contractionType».{v8_closure_32f8d939289005f3_u0} :=
  @_root_.«SchemeFoundations».«PointModificationsOfRegularSurfaces».«contraction_conditional».{v8_closure_32f8d939289005f3_u0} (@_root_.«SchemeFoundations».«TerminationOfSurfaceContractions».«contractionExists».{v8_closure_32f8d939289005f3_u0})
theorem _root_.«SchemeFoundations».«PointModificationsOfRegularSurfaces».«factorization» : _root_.«Specs».«SchemeFoundations».«PointModificationsOfRegularSurfaces».«factorizationType».{v8_closure_32f8d939289005f3_u0} :=
  @_root_.«SchemeFoundations».«PointModificationsOfRegularSurfaces».«factorization_conditional».{v8_closure_32f8d939289005f3_u0}
theorem _root_.«SchemeFoundations».«PointModificationsOfRegularSurfaces».«lengthBound» : _root_.«Specs».«SchemeFoundations».«PointModificationsOfRegularSurfaces».«lengthBoundType».{v8_closure_32f8d939289005f3_u0} :=
  @_root_.«SchemeFoundations».«PointModificationsOfRegularSurfaces».«lengthBound_conditional».{v8_closure_32f8d939289005f3_u0} (@_root_.«SchemeFoundations».«TerminationOfSurfaceContractions».«lengthBound».{v8_closure_32f8d939289005f3_u0})
theorem _root_.«SchemeFoundations».«PointModificationsOfRegularSurfaces».«resolvesNode» : _root_.«Specs».«SchemeFoundations».«PointModificationsOfRegularSurfaces».«nodeType».{v8_closure_32f8d939289005f3_u0} :=
  @_root_.«SchemeFoundations».«PointModificationsOfRegularSurfaces».«resolvesNode_conditional».{v8_closure_32f8d939289005f3_u0} (@_root_.«SchemeFoundations».«ResolvingAnOrdinaryNode».«resolvesOrdinaryNode».{v8_closure_32f8d939289005f3_u0})
theorem _root_.«SchemeFoundations».«PointModificationsOfRegularSurfaces».«termination» : _root_.«Specs».«SchemeFoundations».«PointModificationsOfRegularSurfaces».«terminationType».{v8_closure_32f8d939289005f3_u0} :=
  @_root_.«SchemeFoundations».«PointModificationsOfRegularSurfaces».«termination_conditional».{v8_closure_32f8d939289005f3_u0} (@_root_.«SchemeFoundations».«TerminationOfSurfaceContractions».«contractionExists».{v8_closure_32f8d939289005f3_u0}) (@_root_.«SchemeFoundations».«TerminationOfSurfaceContractions».«lengthBound».{v8_closure_32f8d939289005f3_u0})
