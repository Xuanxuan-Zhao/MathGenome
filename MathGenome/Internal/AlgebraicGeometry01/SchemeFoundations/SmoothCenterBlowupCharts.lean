import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCharts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.LinearAlgebra.Determinant

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
open SchemeFoundations.DivisorSpecs (IsEffectiveCartier)
open Specs.SchemeFoundations.ConormalDifferentialSequence
open Specs.SchemeFoundations.RelativeDifferentialSheaf

namespace SchemeFoundations.SmoothCenterBlowupCharts

universe u

def coordinateIdeal (k : Type*) [Field k] {σ : Type*} (S : Finset σ) :
    Ideal (MvPolynomial σ k) :=
  Ideal.span (MvPolynomial.X '' (S : Set σ))
abbrev chartSubstitution := @Specs.SchemeFoundations.SmoothCenterBlowupCharts.chartSubstitution

open private blowup_isIso_of_cartier from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty

theorem exceptionalPullback : ExceptionalPullbackStatement.{u} := by
  intro X I
  refine ⟨BlowupUniversalProperty.exceptionalCartier X I, ?_⟩
  exact isPullback_of_isClosedImmersion (e I) (i I) (p I) (π I)
    ((exceptionalIdeal I).subschemeMap_subschemeι I (π I) (I.le_map_comap (π I))).symm
    (by rw [Scheme.IdealSheafData.ker_subschemeι]
        exact (exceptionalIdeal I).ker_subschemeι.symm)

/-- Any blowup of an effective Cartier center is an isomorphism, including
on the whole scheme-theoretic inverse image of the center. -/
theorem isIso_of_effectiveCartier {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : IsEffectiveCartier I) : IsIso (π I) ∧ IsIso (p I) := by
  let : IsIso (π I) := blowup_isIso_of_cartier I hI
  exact ⟨inferInstance, (exceptionalPullback I).2.isIso_snd_of_isIso⟩

private lemma ideal_eq_top_off_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (hU : U.1 ≤ I.support.compl) :
    I.ideal U = ⊤ := by
  rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, ← U.2.fromSpec_preimage_zeroLocus]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hqU : U.2.fromSpec q ∈ U.1 :=
    U.2.range_fromSpec.le (Set.mem_range_self _)
  exact (hU hqU) ((Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) hqU).mpr hq)

/-- The codimension-one case follows once the adapted coordinates are available. -/
theorem divisorCenter_of_adaptedCoordinates
    (coordinates : AdaptedCoordinatesStatement.{u}) : DivisorCenterStatement.{u} := by
  intro k _ _ X s I d h
  have hI : IsEffectiveCartier I := by
    intro x
    by_cases hx : x ∈ I.support
    · have hmem : x ∈ Set.range (i I) := by
        rwa [Scheme.IdealSheafData.range_subschemeι]
      obtain ⟨z, rfl⟩ := hmem
      obtain ⟨U, hz, a, he, hgen⟩ := coordinates s I d 1 h z
      let j : Fin d := Fin.castLE h.le_dim (0 : Fin 1)
      let : Algebra k Γ(X, U.1) :=
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra
      let f : MvPolynomial (Fin d) k →+* Γ(X, U.1) := (MvPolynomial.aeval a).toRingHom
      let : Algebra (MvPolynomial (Fin d) k) Γ(X, U.1) := f.toAlgebra
      have : Algebra.Etale (MvPolynomial (Fin d) k) Γ(X, U.1) := he
      have : Module.Flat (MvPolynomial (Fin d) k) Γ(X, U.1) := inferInstance
      have hregular := Module.Flat.isSMulRegular_of_nonZeroDivisors
        (M := Γ(X, U.1)) (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero (R := k) j))
      refine ⟨U, hz, a j, mem_nonZeroDivisors_iff_left.mpr ?_, ?_⟩
      · intro b hb
        apply hregular
        change f (MvPolynomial.X j) * b = f (MvPolynomial.X j) * 0
        simpa only [f, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.aeval_X, mul_zero, mul_comm b] using hb
      · rw [hgen]
        congr 1
        rw [Set.range_unique]
        rfl
    · obtain ⟨U, hU, hxU, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (show x ∈ I.support.compl from hx)
      exact ⟨⟨U, hU⟩, hxU, 1, one_mem _,
        (ideal_eq_top_off_support I ⟨U, hU⟩ hle).trans
          (Ideal.span_singleton_eq_top.mpr isUnit_one).symm⟩
  exact ⟨hI, isIso_of_effectiveCartier I hI⟩

section Coordinates

open KaehlerDifferential
open scoped TensorProduct BigOperators

/-- A tuple of functions whose differentials form a basis gives an étale
map to affine space, by the two exact pieces of the cotangent sequence. -/
private lemma formallyEtale_of_differential_basis {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FormallySmooth k A] {n : ℕ} (x : Fin n → A)
    (b : Module.Basis (Fin n) A Ω[A⁄k]) (hb : ∀ j, b j = D k A (x j)) :
    (MvPolynomial.aeval (R := k) x).toRingHom.FormallyEtale := by
  let P := MvPolynomial (Fin n) k
  let f : P →ₐ[k] A := MvPolynomial.aeval x
  let : Algebra P A := f.toRingHom.toAlgebra
  let : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let bP := (mvPolynomialBasis k (Fin n)).baseChange A
  have hg : mapBaseChange k P A = b.repr.symm.toLinearMap ∘ₗ bP.repr.toLinearMap := by
    apply bP.ext
    intro j
    change mapBaseChange k P A (bP j) = b.repr.symm (bP.repr (bP j))
    rw [bP.repr_self, b.repr_symm_single_one, hb]
    rw [show bP j = 1 ⊗ₜ[P] D k P (MvPolynomial.X j) from
      (Module.Basis.baseChange_apply A (mvPolynomialBasis k (Fin n)) j).trans
        (congrArg (fun w ↦ 1 ⊗ₜ[P] w) (mvPolynomialBasis_apply k (Fin n) j))]
    rw [mapBaseChange_tmul, one_smul, map_D]
    congr 1
    exact MvPolynomial.aeval_X x j
  have hbĝ : Function.Bijective (mapBaseChange k P A) := by
    rw [hg]
    exact b.repr.symm.bijective.comp bP.repr.bijective
  have hdiff : Subsingleton Ω[A⁄P] := by
    rw [subsingleton_iff_forall_eq (0 : Ω[A⁄P])]
    intro a
    obtain ⟨v, rfl⟩ := map_surjective k P A a
    obtain ⟨w, rfl⟩ := hbĝ.surjective v
    exact (exact_mapBaseChange_map k P A).apply_apply_eq_zero w
  have hh1 : Subsingleton (Algebra.H1Cotangent P A) := by
    rw [subsingleton_iff_forall_eq (0 : Algebra.H1Cotangent P A)]
    intro z
    have hz : Algebra.H1Cotangent.δ k P A z = 0 :=
      hbĝ.injective ((Algebra.H1Cotangent.exact_δ_mapBaseChange k P A).apply_apply_eq_zero z
        |>.trans (map_zero _).symm)
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ k P A z).mp hz
    rw [Subsingleton.elim w 0, map_zero]
  exact ⟨hdiff, hh1⟩

/-- A smooth quotient of a formally smooth algebra has split conormal
sequence. At a local center the conormal has the difference of the two
differential ranks. -/
private theorem localConormalBasis {k T : Type*} [CommRing k] [CommRing T] [Algebra k T]
    [IsLocalRing T] [Algebra.FormallySmooth k T] (P : Algebra.Extension k T)
    [Algebra.FormallySmooth k P.Ring] {d m : ℕ}
    (bX : Module.Basis (Fin d) P.Ring Ω[P.Ring⁄k])
    (bZ : Module.Basis (Fin m) T Ω[T⁄k]) :
    Nonempty (Module.Basis (Fin (d - m)) T P.Cotangent) := by
  obtain ⟨l, hl⟩ := P.formallySmooth_iff_split_injection.mp ‹Algebra.FormallySmooth k T›
  let b := bX.baseChange T
  have : Module.Finite T P.CotangentSpace := Module.Finite.of_basis b
  have : Module.Free T Ω[T⁄k] := Module.Free.of_basis bZ
  have : Module.Finite T Ω[T⁄k] := Module.Finite.of_basis bZ
  have : Module.Finite T P.Cotangent := Module.Finite.of_surjective l
    (Function.HasRightInverse.surjective ⟨_, DFunLike.congr_fun hl⟩)
  have : Module.Projective T P.Cotangent := Module.Projective.of_split P.cotangentComplex l hl
  have : Module.Free T P.Cotangent := Module.free_of_flat_of_isLocalRing
  let z := (P.exact_cotangentComplex_toKaehler.splitInjectiveEquiv P.toKaehler_surjective) ⟨l, hl⟩
  have hdim : d = Module.finrank T P.Cotangent + m := by
    calc
      d = Module.finrank T P.CotangentSpace := by
        rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
      _ = Module.finrank T (P.Cotangent × Ω[T⁄k]) := z.1.finrank_eq
      _ = _ := by rw [Module.finrank_prod, Module.finrank_eq_card_basis bZ, Fintype.card_fin]
  exact ⟨Module.finBasisOfFinrankEq T P.Cotangent (by omega)⟩

/-- In a local ambient ring, representatives of a conormal basis generate
the defining ideal itself by Nakayama's lemma. -/
private theorem span_of_conormal_basis {k T : Type*} [CommRing k] [CommRing T] [Algebra k T]
    [Nontrivial T] (P : Algebra.Extension k T) [IsLocalRing P.Ring] [IsNoetherianRing P.Ring]
    {n : ℕ} (b : Module.Basis (Fin n) T P.Cotangent) (a : Fin n → P.ker)
    (ha : ∀ j, Algebra.Extension.Cotangent.mk (a j) = b j) :
    Ideal.span (Set.range fun j ↦ (a j : P.Ring)) = P.ker := by
  let J := Ideal.span (Set.range fun j ↦ (a j : P.Ring))
  have hJ : J ≤ P.ker := Ideal.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ (a j).2
  apply le_antisymm hJ
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian P.ker)
  · exact (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (algebraMap P.Ring T))).trans
      (IsLocalRing.maximalIdeal_le_jacobson _)
  · intro r hr
    let r' : P.ker := ⟨r, hr⟩
    let v : P.ker := ∑ j, P.σ (b.repr (Algebra.Extension.Cotangent.mk r') j) • a j
    have hv : Algebra.Extension.Cotangent.mk v = Algebra.Extension.Cotangent.mk r' := by
      dsimp only [v]
      rw [map_sum]
      simp only [map_smul, ha]
      calc
        _ = ∑ j, b.repr (Algebra.Extension.Cotangent.mk r') j • b j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← algebraMap_smul T, P.algebraMap_σ]
        _ = _ := b.sum_repr (Algebra.Extension.Cotangent.mk r')
    have hvJ : (v : P.Ring) ∈ J := by
      change ((∑ j, P.σ (b.repr (Algebra.Extension.Cotangent.mk r') j) • a j : P.ker) : P.Ring) ∈ J
      rw [Submodule.coe_sum]
      exact J.sum_mem fun j _ ↦ J.smul_mem _ (Ideal.mem_span_range_self (x := j))
    have hd : r - (v : P.Ring) ∈ P.ker * P.ker := by
      rw [← pow_two]
      exact (Algebra.Extension.Cotangent.mk_eq_mk_iff_sub_mem r' v).mp hv.symm
    exact Submodule.mem_sup.mpr ⟨(v : P.Ring), hvJ, r - (v : P.Ring),
      by simpa only [smul_eq_mul] using hd, by abel⟩

/-- A basis modulo a proper quotient of a local ring lifts to a basis
of a finite free module of the same rank. -/
private theorem basis_of_quotient_basis {k T : Type*} [CommRing k] [CommRing T]
    [Algebra k T] [Nontrivial T] (P : Algebra.Extension k T) [IsLocalRing P.Ring]
    {M : Type*} [AddCommGroup M] [Module P.Ring M] {n : ℕ}
    (b₀ : Module.Basis (Fin n) P.Ring M) (v : Fin n → M)
    (b : Module.Basis (Fin n) T (T ⊗[P.Ring] M))
    (hb : ∀ j, b j = 1 ⊗ₜ[P.Ring] v j) :
    ∃ b' : Module.Basis (Fin n) P.Ring M, ∀ j, b' j = v j := by
  let Q := P.Ring ⧸ P.ker
  let q : Q ≃ₐ[P.Ring] T :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId P.Ring T) P.algebraMap_surjective
  let α : M →ₗ[P.Ring] T ⊗[P.Ring] M := TensorProduct.mk P.Ring T M 1
  have hα : LinearMap.ker α = P.ker • ⊤ := by
    let β : Q ⊗[P.Ring] M ≃ₗ[P.Ring] T ⊗[P.Ring] M :=
      TensorProduct.congr q.toLinearEquiv (LinearEquiv.refl _ _)
    rw [show α = β.toLinearMap ∘ₗ TensorProduct.mk P.Ring Q M 1 from by
      ext w
      change (1 : T) ⊗ₜ[P.Ring] w = β (1 ⊗ₜ[P.Ring] w)
      simp [β]]
    rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr β.injective,
      Submodule.comap_bot, LinearMap.ker_tensorProductMk]
  have : Module.Free P.Ring M := Module.Free.of_basis b₀
  have hfin : Module.Finite P.Ring M := Module.Finite.of_basis b₀
  let V := Submodule.span P.Ring (Set.range v)
  have htop : V = ⊤ := by
    apply eq_top_iff.mpr
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    · exact (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (algebraMap P.Ring T))).trans
        (IsLocalRing.maximalIdeal_le_jacobson _)
    · intro w _
      let a (j : Fin n) := b.repr (α w) j
      let x := ∑ j, P.σ (a j) • v j
      have hx : x ∈ V := V.sum_mem fun j _ ↦ V.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
      have hxα : α x = α w := by
        dsimp only [x]
        rw [map_sum]
        simp only [map_smul]
        calc
          _ = ∑ j, a j • b j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← algebraMap_smul T, P.algebraMap_σ, hb]
            rfl
          _ = α w := b.sum_repr (α w)
      have hwα : w - x ∈ P.ker • (⊤ : Submodule P.Ring M) := by
        rw [← hα, LinearMap.mem_ker, map_sub, hxα, sub_self]
      exact Submodule.mem_sup.mpr ⟨x, hx, w - x, hwα, by abel⟩
  let L := Finsupp.linearCombination P.Ring v
  have hsur : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact htop
  have hbij := OrzechProperty.bijective_of_surjective_of_finrank_le L hsur
    (by rw [Module.finrank_finsupp_self, Module.finrank_eq_card_basis b₀])
  exact ⟨Module.Basis.ofRepr (LinearEquiv.ofBijective L hbij).symm, fun j ↦ by simp [L]⟩

private lemma basis_from_generators {R M α : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} (b₀ : Module.Basis (Fin n) R M)
    (v : α → M) (hv : Submodule.span R (Set.range v) = ⊤) :
    ∃ (a : Fin n → α) (b : Module.Basis (Fin n) R M), ∀ j, b j = v (a j) := by
  classical
  have : Module.Free R M := Module.Free.of_basis b₀
  have : Module.Finite R M := Module.Finite.of_basis b₀
  have : Module.FinitePresentation R M := Module.finitePresentation_of_projective _ _
  obtain ⟨ι, a, b, hb⟩ := Module.exists_basis_of_span_of_flat v hv
  have := Module.Finite.finite_basis b
  let : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = n :=
    (Module.finrank_eq_card_basis b).symm.trans
      ((Module.finrank_eq_card_basis b₀).trans (Fintype.card_fin n))
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨a ∘ e.symm, b.reindex e, fun j ↦ by simpa only [Module.Basis.reindex_apply, Function.comp_apply] using hb (e.symm j)⟩

/-- Local parameters for a smooth pair. The first c functions are chosen
from the prescribed kernel generators, and the last m are lifts of a
differential basis on the center. -/
private theorem localParameters {k T : Type*} [Field k] [CommRing T] [Algebra k T]
    [IsLocalRing T] [Algebra.FormallySmooth k T] (P : Algebra.Extension k T)
    [IsLocalRing P.Ring] [IsNoetherianRing P.Ring] [Algebra.FormallySmooth k P.Ring]
    {c m : ℕ} (bX : Module.Basis (Fin (c + m)) P.Ring Ω[P.Ring⁄k])
    (z : Fin m → P.Ring) (bZ : Module.Basis (Fin m) T Ω[T⁄k])
    (hz : ∀ j, bZ j = D k T (algebraMap P.Ring T (z j)))
    {α : Type*} (v : α → P.ker)
    (hv : Ideal.span (Set.range fun j ↦ (v j : P.Ring)) = P.ker) :
    ∃ a : Fin c → α,
      let x : Fin (c + m) → P.Ring := Sum.elim (fun j ↦ (v (a j)).1) z ∘ finSumFinEquiv.symm
      (MvPolynomial.aeval (R := k) x).toRingHom.FormallyEtale ∧
      Ideal.span (Set.range fun j : Fin c ↦ (v (a j)).1) = P.ker := by
  classical
  obtain ⟨b₀⟩ : Nonempty (Module.Basis (Fin c) T P.Cotangent) := by
    simpa only [Nat.add_sub_cancel] using localConormalBasis P bX bZ
  obtain ⟨a, bC, ha⟩ := basis_from_generators b₀ (Algebra.Extension.Cotangent.mk ∘ v)
    (Algebra.Extension.Cotangent.span_eq_top_of_span_eq_ker _ hv)
  let φ : Ω[T⁄k] →ₗ[T] P.CotangentSpace :=
    bZ.constr T (fun j ↦ 1 ⊗ₜ[P.Ring] D k P.Ring (z j))
  have hφ : P.toKaehler ∘ₗ φ = LinearMap.id := by
    apply bZ.ext
    intro j
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.id_apply, hz]
    change mapBaseChange k P.Ring T (1 ⊗ₜ[P.Ring] D k P.Ring (z j)) = _
    rw [mapBaseChange_tmul, one_smul, map_D]
  obtain ⟨l, hl⟩ := P.formallySmooth_iff_split_injection.mp ‹Algebra.FormallySmooth k T›
  have hι : Function.Injective P.cotangentComplex :=
    (Function.HasLeftInverse.injective ⟨l, DFunLike.congr_fun hl⟩)
  let q := (P.exact_cotangentComplex_toKaehler.splitSurjectiveEquiv hι) ⟨φ, hφ⟩
  let μ : P.Cotangent × Ω[T⁄k] →ₗ[T] P.CotangentSpace :=
    P.cotangentComplex ∘ₗ LinearMap.fst T _ _ + φ ∘ₗ LinearMap.snd T _ _
  have hq (w) : q.1.symm w = μ w := rfl
  let b := ((bC.prod bZ).map q.1.symm).reindex finSumFinEquiv
  let y : Fin c ⊕ Fin m → P.Ring := Sum.elim (fun j ↦ (v (a j)).1) z
  let x : Fin (c + m) → P.Ring := y ∘ finSumFinEquiv.symm
  have hb₁ (j : Fin c) : bC j = Algebra.Extension.Cotangent.mk (v (a j)) := ha j
  have hb (j : Fin (c + m)) : b j = 1 ⊗ₜ[P.Ring] D k P.Ring (x j) := by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
      hq, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, μ]
    change _ = 1 ⊗ₜ[P.Ring] D k P.Ring (y (finSumFinEquiv.symm (finSumFinEquiv j)))
    rw [Equiv.symm_apply_apply]
    cases j with
    | inl j =>
      simp only [Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd, map_zero,
        add_zero, y, Sum.elim_inl, hb₁, Algebra.Extension.cotangentComplex_mk]
    | inr j =>
      simp only [Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd, map_zero,
        zero_add, y, Sum.elim_inr, φ, Module.Basis.constr_basis]
  obtain ⟨b', hb'⟩ := basis_of_quotient_basis P bX (fun j ↦ D k P.Ring (x j)) b hb
  exact ⟨a, formallyEtale_of_differential_basis x b' hb',
    span_of_conormal_basis P bC (v ∘ a) (fun j ↦ (hb₁ j).symm)⟩

/-- A finite ideal and an étale coordinate map can be checked on a
principal neighborhood when the conditions hold at a prime localization. -/
private theorem exists_principal_open_of_local_coordinates {k A : Type u}
    [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (q : PrimeSpectrum A) (I K : Ideal A) (hKI : K ≤ I)
    (hIK : I.map (algebraMap A (Localization.AtPrime q.asIdeal)) =
      K.map (algebraMap A (Localization.AtPrime q.asIdeal)))
    {n : ℕ} (x : Fin n → A)
    (he : let : Algebra (MvPolynomial (Fin n) k) A :=
        (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
      Algebra.IsEtaleAt (MvPolynomial (Fin n) k) q.asIdeal) :
    ∃ r : A, r ∉ q.asIdeal ∧
      ((algebraMap A (Localization.Away r)).comp (MvPolynomial.aeval (R := k) x).toRingHom).Etale ∧
      I.map (algebraMap A (Localization.Away r)) = K.map (algebraMap A (Localization.Away r)) := by
  classical
  let P := MvPolynomial (Fin n) k
  let f : P →ₐ[k] A := MvPolynomial.aeval x
  let : Algebra P A := f.toRingHom.toAlgebra
  let : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.IsEtaleAt P q.asIdeal := he
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType k P A
  have : Algebra.FinitePresentation P A := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨t, ht, hte⟩ := Algebra.exists_etale_of_isEtaleAt (R := P) q.asIdeal
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  have hgen (a : s) : ∃ b ∉ q.asIdeal, b * a.1 ∈ K := by
    have ha : algebraMap A (Localization.AtPrime q.asIdeal) a.1 ∈
        K.map (algebraMap A (Localization.AtPrime q.asIdeal)) := by
      rw [← hIK]
      exact Ideal.mem_map_of_mem _ (hs ▸ Ideal.subset_span a.2)
    obtain ⟨b, hb, hab⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal) K a.1).mp ha
    exact ⟨b, hb, hab⟩
  choose b hb hba using hgen
  let r := t * ∏ j : s, b j
  have hr : r ∉ q.asIdeal := q.isPrime.mul_notMem ht <| by
    exact q.asIdeal.primeCompl.prod_mem (fun i _ ↦ hb i)
  have hbasic : (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) ⊆ PrimeSpectrum.basicOpen t := by
    dsimp only [r]
    rw [PrimeSpectrum.basicOpen_mul]
    exact Set.inter_subset_left
  have hre : Algebra.Etale P (Localization.Away r) :=
    Algebra.basicOpen_subset_etaleLocus_iff_etale.mp
      (hbasic.trans (Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr hte))
  have hre' : ((algebraMap A (Localization.Away r)).comp f.toRingHom).Etale := by
    rw [show (algebraMap A (Localization.Away r)).comp f.toRingHom =
      algebraMap P (Localization.Away r) from rfl, RingHom.etale_algebraMap]
    exact hre
  refine ⟨r, hr, hre', le_antisymm ?_ (Ideal.map_mono hKI)⟩
  apply Ideal.map_le_iff_le_comap.mpr
  rw [← hs, Ideal.span_le]
  intro a ha
  let j : s := ⟨a, ha⟩
  obtain ⟨v, hv⟩ : b j ∣ r :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem b (Finset.mem_univ j)) _
  change algebraMap A (Localization.Away r) a ∈ K.map _
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers r)
    (Localization.Away r) K a).mpr
  refine ⟨r, Submonoid.mem_powers r, ?_⟩
  rw [hv, mul_assoc, mul_comm v a, ← mul_assoc, mul_comm (b j * a) v]
  exact K.mul_mem_left v (hba j)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- On an affine smooth pair with differential frames the adapted functions
can be chosen from the section rings and become étale on a principal open. -/
private theorem affineAdaptedCoordinates {k A T : Type u}
    [Field k] [CommRing A] [CommRing T] [Algebra k A] [Algebra k T]
    [Algebra.Smooth k A] [Algebra.Smooth k T]
    (f : A →ₐ[k] T) (hf : Function.Surjective f) (q : PrimeSpectrum T)
    {c m : ℕ} (bX : Module.Basis (Fin (c + m)) A Ω[A⁄k])
    (bZ : Module.Basis (Fin m) T Ω[T⁄k]) (z : Fin m → T)
    (hz : ∀ j, bZ j = D k T (z j)) :
    ∃ (r : A) (x : Fin (c + m) → A), r ∉ (PrimeSpectrum.comap f.toRingHom q).asIdeal ∧
      ((algebraMap A (Localization.Away r)).comp (MvPolynomial.aeval (R := k) x).toRingHom).Etale ∧
      (RingHom.ker f.toRingHom).map (algebraMap A (Localization.Away r)) =
        (Ideal.span (Set.range fun j : Fin c ↦ x (Fin.castAdd m j))).map
          (algebraMap A (Localization.Away r)) := by
  classical
  let p := PrimeSpectrum.comap f.toRingHom q
  let R := Localization.AtPrime p.asIdeal
  let S := Localization.AtPrime q.asIdeal
  let J := RingHom.ker f.toRingHom
  have hm : p.asIdeal.primeCompl.map f.toRingHom = q.asIdeal.primeCompl := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro ha
      obtain ⟨x, rfl⟩ := hf a
      exact ⟨x, ha, rfl⟩
  let g : R →+* S := IsLocalization.map S f.toRingHom (hm.symm ▸ p.asIdeal.primeCompl.le_comap_map)
  have hg (a : A) : g (algebraMap A R a) = algebraMap T S (f a) :=
    IsLocalization.map_eq _ a
  let F : R →ₐ[k] S :=
    { __ := g
      commutes' a := by
        change g (algebraMap k R a) = algebraMap k S a
        rw [IsScalarTower.algebraMap_apply k A R, IsScalarTower.algebraMap_apply k T S, hg, f.commutes] }
  have hF : Function.Surjective F := by
    let : IsLocalization (p.asIdeal.primeCompl.map f.toRingHom) S := hm.symm ▸ inferInstance
    exact IsLocalization.map_surjective_of_surjective _ _ _ hf
  let P := Algebra.Extension.ofSurjective F hF
  have hker : P.ker = J.map (algebraMap A R) := by
    change RingHom.ker g = J.map (algebraMap A R)
    exact IsLocalization.ker_map S f.toRingHom hm
  have : Algebra.FormallyEtale A R := Algebra.FormallyEtale.of_isLocalization p.asIdeal.primeCompl
  have : Algebra.FormallyEtale T S := Algebra.FormallyEtale.of_isLocalization q.asIdeal.primeCompl
  have : Algebra.FormallySmooth k R := Algebra.FormallySmooth.comp k A R
  have : Algebra.FormallySmooth k S := Algebra.FormallySmooth.comp k T S
  let bX' := (bX.baseChange R).map (tensorKaehlerEquivOfFormallyEtale k A R)
  let bZ' := (bZ.baseChange S).map (tensorKaehlerEquivOfFormallyEtale k T S)
  choose z' hz' using fun j : Fin m ↦ hf (z j)
  have hZ (j : Fin m) : bZ' j = D k S (algebraMap P.Ring S (algebraMap A R (z' j))) := by
    change bZ' j = D k S (g (algebraMap A R (z' j)))
    simp only [bZ', Module.Basis.map_apply, Module.Basis.baseChange_apply, hg, hz', hz,
      tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]
  let v (a : J) : P.ker := ⟨algebraMap A R a.1, hker.symm ▸ Ideal.mem_map_of_mem _ a.2⟩
  have hv : Ideal.span (Set.range fun j ↦ (v j : P.Ring)) = P.ker := by
    change Ideal.span (Set.range fun j : J ↦ algebraMap A R j.1) = P.ker
    rw [hker, Ideal.map, show (J : Set A) = Set.range (Subtype.val : J → A) from
      Subtype.range_coe.symm, ← Set.range_comp]
    rfl
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing p.asIdeal.primeCompl R inferInstance
  have : IsNoetherianRing P.Ring := ‹IsNoetherianRing R›
  have : IsLocalRing P.Ring := inferInstanceAs (IsLocalRing (Localization.AtPrime p.asIdeal))
  have : IsLocalRing S := inferInstanceAs (IsLocalRing (Localization.AtPrime q.asIdeal))
  have : Algebra.FormallySmooth k P.Ring := ‹Algebra.FormallySmooth k R›
  obtain ⟨a, ha, hspan⟩ := localParameters (c := c) (m := m) P bX'
    (fun j ↦ algebraMap A R (z' j)) bZ' hZ v hv
  let x : Fin (c + m) → A := Sum.elim (fun j ↦ (a j).1) z' ∘ finSumFinEquiv.symm
  have hnormal (j : Fin c) : x (Fin.castAdd m j) = (a j).1 := by
    change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  let K := Ideal.span (Set.range fun j : Fin c ↦ x (Fin.castAdd m j))
  have hKI : K ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change x (Fin.castAdd m j) ∈ J
    rw [hnormal]
    exact (a j).2
  have hIK : J.map (algebraMap A R) = K.map (algebraMap A R) := by
    have hspan' : Ideal.span (Set.range fun j : Fin c ↦ algebraMap A R (a j).1) =
        J.map (algebraMap A R) := hspan.trans hker
    change _ = (Ideal.span (Set.range fun j : Fin c ↦ x (Fin.castAdd m j))).map (algebraMap A R)
    rw [Ideal.map_span, ← Set.range_comp, ← hspan']
    congr 1
    exact congrArg Set.range (funext fun j ↦ congrArg (algebraMap A R) (hnormal j).symm)
  have he : let : Algebra (MvPolynomial (Fin (c + m)) k) A :=
        (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
      Algebra.IsEtaleAt (MvPolynomial (Fin (c + m)) k) p.asIdeal := by
    let L := MvPolynomial (Fin (c + m)) k
    let u : L →ₐ[k] A := MvPolynomial.aeval x
    let : Algebra L A := u.toRingHom.toAlgebra
    let w : Fin (c + m) → R := Sum.elim (fun j ↦ (v (a j)).1) (fun j ↦ algebraMap A R (z' j)) ∘
      finSumFinEquiv.symm
    have hw : (IsScalarTower.toAlgHom k A R).comp u = MvPolynomial.aeval w := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      cases j <;> simp [x, w, v]
    have hh : algebraMap L R = (MvPolynomial.aeval (R := k) w).toRingHom :=
      by
        rw [IsScalarTower.algebraMap_eq L A R]
        exact congrArg AlgHom.toRingHom hw
    change Algebra.FormallyEtale L R
    rw [← RingHom.formallyEtale_algebraMap, hh]
    exact ha
  obtain ⟨r, hr, he, hI⟩ := exists_principal_open_of_local_coordinates p J K hKI hIK x he
  exact ⟨r, x, hr, he, hI⟩

private theorem differentialFrame {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n k A] :
    ∃ (b : Module.Basis (Fin n) A Ω[A⁄k]) (z : Fin n → A), ∀ j, b j = D k A (z j) := by
  classical
  obtain ⟨ι, σ, hσ, hι, P, hP⟩ := ‹Algebra.IsStandardSmoothOfRelativeDimension n k A›.out
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  let J := ((Set.range P.map)ᶜ : Set ι)
  have hcard : Fintype.card J = n := by
    rw [← hP]
    simp only [J, Fintype.card_compl_set, Algebra.Presentation.dimension, Nat.card_eq_fintype_card,
      Set.card_range_of_injective P.map_inj]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨P.basisKaehler.reindex e, fun j ↦ P.val (e.symm j), ?_⟩
  intro j
  rw [Module.Basis.reindex_apply, P.basisKaehler_apply]

private abbrev fieldSectionsMap {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ U le_top).hom

set_option backward.isDefEq.respectTransparency false in
private lemma fieldSectionsMap_restrict {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} (h : V ≤ U) :
    fieldSectionsMap s V =
      (X.presheaf.map (homOfLE h).op).hom.comp (fieldSectionsMap s U) := by
  rw [← CommRingCat.hom_comp, Category.assoc, Scheme.Hom.appLE_map]

set_option backward.isDefEq.respectTransparency false in
private lemma fieldSectionsMap_comp {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) (U : X.Opens) :
    fieldSectionsMap (f ≫ s) (f ⁻¹ᵁ U) = (f.app U).hom.comp (fieldSectionsMap s U) := by
  rw [← CommRingCat.hom_comp, Category.assoc, Scheme.Hom.app_eq_appLE f,
    Scheme.Hom.appLE_comp_appLE]

private theorem standardNeighborhood {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) {d : ℕ} (h : SmoothOfRelativeDimension d s) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ (fieldSectionsMap s U.1).IsStandardSmoothOfRelativeDimension d := by
  obtain ⟨V, _, U, hU, hx, e, he⟩ := h.exists_isStandardSmoothOfRelativeDimension x
  have hV : V = ⊤ := eq_top_iff.mpr fun y _ ↦ (Subsingleton.elim (s x) y) ▸ e hx
  subst V
  exact ⟨⟨U, hU⟩, hx, RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv he⟩

set_option backward.isDefEq.respectTransparency false in
private lemma basicOpen_standard_of_localization {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (U : X.affineOpens) (r : Γ(X, U.1)) (d : ℕ)
    (h : ((algebraMap Γ(X, U.1) (Localization.Away r)).comp
      (fieldSectionsMap s U.1)).IsStandardSmoothOfRelativeDimension d) :
    (fieldSectionsMap s (X.basicOpen r)).IsStandardSmoothOfRelativeDimension d := by
  have := U.2.isLocalization_basicOpen r
  let e := IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) Γ(X, X.basicOpen r)
  have he := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ e.toRingEquiv h
  rwa [← RingHom.comp_assoc, show e.toRingEquiv.toRingHom.comp (algebraMap Γ(X, U.1) (Localization.Away r)) =
    (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom from RingHom.ext e.commutes,
    ← fieldSectionsMap_restrict] at he

/-- A standard smooth affine chart can be further shrunk by a section. -/
private theorem standardOfBasicOpen {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (U : X.affineOpens) (r : Γ(X, U.1)) (d : ℕ)
    (h : (fieldSectionsMap s U.1).IsStandardSmoothOfRelativeDimension d) :
    (fieldSectionsMap s (X.basicOpen r)).IsStandardSmoothOfRelativeDimension d := by
  have hloc : (algebraMap Γ(X, U.1) (Localization.Away r)).IsStandardSmoothOfRelativeDimension 0 :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 0).mpr
      (Algebra.IsStandardSmoothOfRelativeDimension.localization_away r)
  exact basicOpen_standard_of_localization s U r d (by simpa only [zero_add] using hloc.comp h)

set_option backward.isDefEq.respectTransparency false in
/-- A smooth morphism of pure dimension has standard smooth principal
neighborhoods inside any fixed affine open. -/
private theorem exists_standard_basicOpen {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) {d : ℕ} (h : SmoothOfRelativeDimension d s)
    (U : X.affineOpens) {x : X} (hx : x ∈ U.1) :
    ∃ r : Γ(X, U.1), x ∈ X.basicOpen r ∧
      (fieldSectionsMap s (X.basicOpen r)).IsStandardSmoothOfRelativeDimension d := by
  have hloc := HasRingHomProperty.appLE (@SmoothOfRelativeDimension d) s h
    ⟨⊤, isAffineOpen_top _⟩ U le_top
  have hloc' : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
        (fieldSectionsMap s U.1) :=
    (RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso).2 _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv hloc
  obtain ⟨t, ht, h⟩ := hloc'
  have hU := U.2.iSup_basicOpen_eq_self_iff.mpr ht
  obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.mp (hU.symm ▸ hx)
  exact ⟨r, hr, basicOpen_standard_of_localization s U r d (h r r.2)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
theorem adaptedCoordinates : AdaptedCoordinatesStatement.{u} := by
  intro k _ _ X s I d c h z
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h.le_dim
  obtain ⟨U, hzU, hU⟩ := standardNeighborhood s h.ambient (i I z)
  let V : (Z I).affineOpens := ⟨i I ⁻¹ᵁ U.1, U.2.preimage (i I)⟩
  have hV : SmoothOfRelativeDimension m (i I ≫ s) := by
    simpa only [Nat.add_sub_cancel_left] using h.center
  obtain ⟨t, hzt, ht⟩ := exists_standard_basicOpen (i I ≫ s) hV V (x := z) hzU
  obtain ⟨r, hr⟩ := I.subschemeι_app_surjective U t
  let W := X.affineBasicOpen r
  let V' : (Z I).affineOpens := ⟨i I ⁻¹ᵁ W.1, W.2.preimage (i I)⟩
  have hV' : V'.1 = (Z I).basicOpen t := by
    change i I ⁻¹ᵁ X.basicOpen r = _
    rw [Scheme.Hom.preimage_basicOpen, hr]
  have hzV' : z ∈ V'.1 := hV'.symm ▸ hzt
  have hWstd : (fieldSectionsMap s W.1).IsStandardSmoothOfRelativeDimension (c + m) :=
    standardOfBasicOpen s U r (c + m) hU
  have hVstd : (fieldSectionsMap (i I ≫ s) V'.1).IsStandardSmoothOfRelativeDimension m :=
    hV'.symm ▸ ht
  let A := Γ(X, W.1)
  let T := Γ(Z I, V'.1)
  let : Algebra k A := (fieldSectionsMap s W.1).toAlgebra
  let : Algebra k T := (fieldSectionsMap (i I ≫ s) V'.1).toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension (c + m) k A := hWstd
  have : Algebra.IsStandardSmoothOfRelativeDimension m k T := hVstd
  have : Algebra.IsStandardSmooth k A := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (c + m)
  have : Algebra.IsStandardSmooth k T := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth m
  obtain ⟨bX, _, _⟩ := differentialFrame (k := k) (A := A) (c + m)
  obtain ⟨bZ, b, hb⟩ := differentialFrame (k := k) (A := T) m
  let f : A →ₐ[k] T :=
    { __ := ((i I).app W.1).hom
      commutes' a := by
        change (i I).app W.1 (fieldSectionsMap s W.1 a) =
          fieldSectionsMap (i I ≫ s) V'.1 a
        rw [fieldSectionsMap_comp]
        rfl }
  have hf : Function.Surjective f := I.subschemeι_app_surjective W
  let q : PrimeSpectrum T := V'.2.isoSpec.hom ⟨z, hzV'⟩
  obtain ⟨a, x, hqa, he, hJ⟩ := affineAdaptedCoordinates f hf q bX bZ b hb
  let W' := X.affineBasicOpen a
  let A' := Γ(X, W'.1)
  let eWA : W'.1 ≤ W.1 := X.basicOpen_le a
  let ψ : A →+* A' := (X.presheaf.map (homOfLE eWA).op).hom
  have hqa' : z ∈ (Z I).basicOpen (f a) := by
    have hq : q ∈ PrimeSpectrum.basicOpen (f a) := hqa
    have hpre := V'.2.fromSpec_preimage_basicOpen (f a)
    have : V'.2.fromSpec q ∈ (Z I).basicOpen (f a) := by
      change q ∈ V'.2.fromSpec ⁻¹ᵁ (Z I).basicOpen (f a)
      rwa [hpre]
    have hqz : V'.2.fromSpec q = z := by
      let w : V'.1 := ⟨z, hzV'⟩
      let iso := V'.2.isoSpec
      have hpoint : iso.inv (iso.hom w) = w :=
        congrArg (fun g : V'.1.toScheme ⟶ V'.1.toScheme ↦ g w) iso.hom_inv_id
      exact congrArg V'.1.ι hpoint
    rwa [hqz] at this
  refine ⟨W', ?_, fun j ↦ ψ (x j), ?_, ?_⟩
  · change z ∈ i I ⁻¹ᵁ X.basicOpen a
    rw [Scheme.Hom.preimage_basicOpen]
    exact hqa'
  · let : Algebra k A' := (fieldSectionsMap s W'.1).toAlgebra
    let : Algebra A A' := ψ.toAlgebra
    let : IsScalarTower k A A' := IsScalarTower.of_algebraMap_eq' (fieldSectionsMap_restrict s eWA)
    have : IsLocalization.Away a A' := W.2.isLocalization_basicOpen a
    let e := IsLocalization.algEquiv (Submonoid.powers a) (Localization.Away a) A'
    have hcomp : e.toRingEquiv.toRingHom.comp (algebraMap A (Localization.Away a)) = ψ :=
      RingHom.ext e.commutes
    have he' := RingHom.Etale.respectsIso.1 _ e.toRingEquiv he
    rw [← RingHom.comp_assoc, hcomp] at he'
    have hmap : (MvPolynomial.aeval (R := k) (fun j ↦ ψ (x j))).toRingHom =
        ψ.comp (MvPolynomial.aeval (R := k) x).toRingHom := by
      exact (congrArg AlgHom.toRingHom (MvPolynomial.comp_aeval
        (f := x) (IsScalarTower.toAlgHom k A A'))).symm
    change (MvPolynomial.aeval (R := k) (fun j ↦ ψ (x j))).toRingHom.Etale
    rwa [hmap]
  · let : Algebra A A' := ψ.toAlgebra
    have : IsLocalization.Away a A' := W.2.isLocalization_basicOpen a
    let e := IsLocalization.algEquiv (Submonoid.powers a) (Localization.Away a) A'
    have hcomp : e.toRingEquiv.toRingHom.comp (algebraMap A (Localization.Away a)) = ψ :=
      RingHom.ext e.commutes
    have hJ' := congrArg (Ideal.map e.toRingEquiv.toRingHom) hJ
    rw [Ideal.map_map, Ideal.map_map, hcomp, Ideal.map_span, ← Set.range_comp] at hJ'
    have hk : RingHom.ker f.toRingHom = I.ideal W := I.ker_subschemeι_app W
    rw [hk] at hJ'
    have hmap : (I.ideal W).map ψ = I.ideal W' := I.map_ideal eWA
    rw [hmap] at hJ'
    exact hJ'

end Coordinates

section PolynomialCharts

open MvPolynomial
open Specs.SchemeFoundations.BlowupOfIdeal (chartAlgebra)

/-- An isomorphism of the base rings carries the chart fractions to the
corresponding fractions for the transported ideal. -/
private def chartAlgebraEquiv {R T : Type*} [CommRing R] [CommRing T]
    (f : R ≃+* T) (J : Ideal R) (x : R) :
    chartAlgebra J x ≃+* chartAlgebra (J.map f.toRingHom) (f x) := by
  let L := Localization.Away x
  let L' := Localization.Away (f x)
  have hpow : (Submonoid.powers x).map f.toMonoidHom = Submonoid.powers (f x) :=
    Submonoid.map_powers f.toMonoidHom x
  let g := IsLocalization.ringEquivOfRingEquiv L L' f hpow
  have hg (r : R) : g (algebraMap R L r) = algebraMap T L' (f r) :=
    IsLocalization.ringEquivOfRingEquiv_eq hpow r
  have hden (r : R) :
      g (IsLocalization.mk' L r ⟨x, Submonoid.mem_powers x⟩) =
        IsLocalization.mk' L' (f r) ⟨f x, Submonoid.mem_powers (f x)⟩ :=
    IsLocalization.ringEquivOfRingEquiv_mk' hpow r _
  let C := chartAlgebra J x
  let C' := chartAlgebra (J.map f.toRingHom) (f x)
  have hforward (r : L) (hr : r ∈ C) : g r ∈ C' := by
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      obtain ⟨b, rfl⟩ := hr
      change g (IsLocalization.mk' L b.val ⟨x, Submonoid.mem_powers x⟩) ∈ C'
      rw [hden]
      exact Algebra.subset_adjoin ⟨⟨f b, Ideal.mem_map_of_mem f.toRingHom b.2⟩, rfl⟩
    | algebraMap r => rw [hg]; exact C'.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact C'.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact C'.mul_mem ha hb
  have hback (r : L') (hr : r ∈ C') : g.symm r ∈ C := by
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      obtain ⟨b, rfl⟩ := hr
      have hb : f.symm b ∈ J := (Ideal.mem_map_iff_of_surjective f.toRingHom f.surjective).mp b.2
        |>.elim fun a ⟨ha, eq⟩ => by
          rw [← eq]
          change f.symm (f a) ∈ J
          rwa [f.symm_apply_apply]
      change g.symm (IsLocalization.mk' L' b.val ⟨f x, Submonoid.mem_powers (f x)⟩) ∈ C
      have hw := hden (f.symm b)
      rw [f.apply_symm_apply] at hw
      rw [← hw, g.symm_apply_apply]
      exact Algebra.subset_adjoin ⟨⟨f.symm b, hb⟩, rfl⟩
    | algebraMap r =>
      rw [← f.apply_symm_apply r, ← hg, g.symm_apply_apply]
      exact C.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact C.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact C.mul_mem ha hb
  exact
    { toFun := fun r ↦ ⟨g r, hforward r r.2⟩
      invFun := fun r ↦ ⟨g.symm r, hback r r.2⟩
      left_inv := fun r ↦ Subtype.ext (g.symm_apply_apply r)
      right_inv := fun r ↦ Subtype.ext (g.apply_symm_apply r)
      map_mul' := fun a b ↦ Subtype.ext (g.map_mul a b)
      map_add' := fun a b ↦ Subtype.ext (g.map_add a b) }

private lemma chartAlgebraEquiv_algebraMap {R T : Type*} [CommRing R] [CommRing T]
    (f : R ≃+* T) (J : Ideal R) (x r : R) :
    chartAlgebraEquiv f J x (algebraMap R (chartAlgebra J x) r) =
      algebraMap T (chartAlgebra (J.map f.toRingHom) (f x)) (f r) := by
  apply Subtype.ext
  have hpow : (Submonoid.powers x).map f.toMonoidHom = Submonoid.powers (f x) :=
    Submonoid.map_powers f.toMonoidHom x
  exact IsLocalization.ringEquivOfRingEquiv_eq hpow r

private lemma chartAlgebraEquiv_algebraMap_of_eq {R T : Type*} [CommRing R] [CommRing T]
    (f : R ≃+* T) (J : Ideal R) (K : Ideal T) (h : J.map f.toRingHom = K) (x r : R) :
    (h ▸ chartAlgebraEquiv f J x : chartAlgebra J x ≃+* chartAlgebra K (f x))
        (algebraMap R (chartAlgebra J x) r) =
      algebraMap T (chartAlgebra K (f x)) (f r) := by
  subst K
  exact chartAlgebraEquiv_algebraMap f J x r

variable (k : Type*) [Field k] {σ : Type*} [DecidableEq σ]

/-- The chart at a coordinate generator of a coordinate ideal is polynomial.
The displayed equality records the morphism back to the original affine space. -/
theorem polynomialChart (S : Finset σ) (i : σ) :
    ∃ ψ : MvPolynomial σ k ≃ₐ[k] chartAlgebra (coordinateIdeal k S) (X i),
      ∀ r, ψ (chartSubstitution k S i r) =
        algebraMap (MvPolynomial σ k) (chartAlgebra (coordinateIdeal k S) (X i)) r := by
  let R := MvPolynomial σ k
  let x : R := X i
  let L := Localization.Away x
  let den : Submonoid.powers x := ⟨x, Submonoid.mem_powers x⟩
  let J := coordinateIdeal k S
  let C := chartAlgebra J x
  let v : σ → L := fun j ↦ if j ∈ S.erase i then IsLocalization.mk' L (X j) den
    else algebraMap R L (X j)
  let f : R →ₐ[k] L := aeval v
  let g : R →ₐ[k] R := chartSubstitution k S i
  let α : R →ₐ[k] L := IsScalarTower.toAlgHom k R L
  have hfX (j : σ) : f (X j) = v j := aeval_X v j
  have hgX (j : σ) : g (X j) = if j ∈ S.erase i then X i * X j else X j :=
    aeval_X (fun j ↦ if j ∈ S.erase i then X i * X j else X j) j
  have hgi : g x = x := (hgX i).trans (ite_eq_right (Finset.notMem_erase i S))
  have hvi : v i = algebraMap R L x := ite_eq_right (Finset.notMem_erase i S)
  have hg : f.comp g = α := by
    apply MvPolynomial.algHom_ext
    intro j
    change f (g (X j)) = algebraMap R L (X j)
    rw [hgX j]
    by_cases hj : j ∈ S.erase i
    · rw [ite_eq_left hj, map_mul, hfX, hvi, hfX]
      rw [show v j = IsLocalization.mk' L (X j) den from ite_eq_left hj]
      exact IsLocalization.mk'_spec' L (X j) den
    · rw [ite_eq_right hj, hfX]
      exact ite_eq_right hj
  have hunit : IsUnit ((α.comp g) x) := by
    change IsUnit (algebraMap R L (g x))
    rw [hgi]
    exact IsLocalization.Away.algebraMap_isUnit x
  let h : L →ₐ[k] L := IsLocalization.Away.liftAlgHom x hunit
  have hl : h.comp f = α := by
    apply MvPolynomial.algHom_ext
    intro j
    change h (f (X j)) = algebraMap R L (X j)
    rw [hfX]
    have hh (r : R) : h (algebraMap R L r) = algebraMap R L (g r) :=
      IsLocalization.Away.lift_eq x hunit r
    by_cases hj : j ∈ S.erase i
    · rw [show v j = IsLocalization.mk' L (X j) den from ite_eq_left hj]
      have hc := congrArg h (IsLocalization.mk'_spec' L (X j) den)
      rw [map_mul, hh, hh] at hc
      change algebraMap R L (g x) * h (IsLocalization.mk' L (X j) den) =
        algebraMap R L (g (X j)) at hc
      rw [hgi, hgX j, ite_eq_left hj, map_mul] at hc
      exact (IsLocalization.Away.algebraMap_isUnit x).mul_left_cancel hc
    · rw [show v j = algebraMap R L (X j) from ite_eq_right hj, hh, hgX, ite_eq_right hj]
  have hα : Function.Injective α :=
    IsLocalization.injective L (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero i)))
  have hf : Function.Injective f := fun r s hrs ↦ hα (by
    rw [← hl]
    exact congrArg h hrs)
  have hmem : ∀ r, f r ∈ C := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a =>
      have ha : f (MvPolynomial.C a) = α (MvPolynomial.C a) := by
        exact (f.commutes a).trans (α.commutes a).symm
      exact ha ▸ C.algebraMap_mem (MvPolynomial.C a)
    | add p q hp hq => simpa only [map_add] using C.add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, hfX]
      apply C.mul_mem hp
      by_cases hj : j ∈ S.erase i
      · rw [show v j = IsLocalization.mk' L (X j) den from ite_eq_left hj]
        exact Algebra.subset_adjoin ⟨⟨X j,
          Ideal.subset_span ⟨j, (Finset.mem_erase.mp hj).2, rfl⟩⟩, rfl⟩
      · rw [show v j = algebraMap R L (X j) from ite_eq_right hj]
        exact C.algebraMap_mem (X j)
  have hscalar (r : R) : algebraMap R L r ∈ f.range :=
    ⟨g r, DFunLike.congr_fun hg r⟩
  have hsur : ∀ r : L, r ∈ C → r ∈ f.range := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      obtain ⟨⟨b, hb⟩, rfl⟩ := hr
      change IsLocalization.mk' L b den ∈ f.range
      change b ∈ Ideal.span (X '' (S : Set σ)) at hb
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨j, hj, rfl⟩ := hb
        by_cases hij : j = i
        · subst j
          have hd : IsLocalization.mk' L x den = 1 := IsLocalization.mk'_self L den.property
          rw [hd]
          exact f.range.one_mem
        · exact ⟨X j, (hfX j).trans (ite_eq_left (Finset.mem_erase.mpr ⟨hij, hj⟩))⟩
      | zero => simpa only [IsLocalization.mk'_zero] using f.range.zero_mem
      | add b b' _ _ hb hb' =>
        rw [← Localization.mk_eq_mk', ← Localization.add_mk_self]
        simpa only [Localization.mk_eq_mk'] using f.range.add_mem hb hb'
      | smul a b _ hb =>
        change IsLocalization.mk' L (a * b) den ∈ f.range
        rw [← IsLocalization.smul_mk', Algebra.smul_def]
        exact f.range.mul_mem (hscalar a) hb
    | algebraMap r => exact hscalar r
    | add p q _ _ hp hq => exact f.range.add_mem hp hq
    | mul p q _ _ hp hq => exact f.range.mul_mem hp hq
  let F : R →ₐ[k] C.restrictScalars k := f.codRestrict (C.restrictScalars k) hmem
  have hF : Function.Bijective F := ⟨fun r r' eq ↦ hf (congrArg Subtype.val eq), fun r ↦ by
    obtain ⟨a, ha⟩ := hsur r.1 r.2
    exact ⟨a, Subtype.ext ha⟩⟩
  exact ⟨AlgEquiv.ofBijective F hF, fun r ↦ Subtype.ext (DFunLike.congr_fun hg r)⟩

end PolynomialCharts

section ChartCover

open Specs.SchemeFoundations.BlowupOfIdeal
  (blowup ReesModel powerSections_affine ChartRingEquiv chartImmersion chartAlgebra imageIdeal)
open Specs.SchemeFoundations.RelativeProj (Gluing)
open TopologicalSpace
open private irrelevant_le_generatorSpan range_chartImmersion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal

/-- The Rees charts indexed by any generating family cover the preimage of
its affine base open. -/
theorem generatingChartsCover {X : Scheme.{u}} {I : X.IdealSheafData}
    (M : ReesModel I) (G : Gluing M.algebra (blowup X I)) (U : X.affineOpens)
    {ι : Type*} (a : ι → I.ideal U)
    (ha : Ideal.span (Set.range fun j ↦ (a j : Γ(X, U.1))) = I.ideal U)
    (f : ∀ j, ChartRingEquiv M U (a j))
    (x : B I) (hx : π I x ∈ U.1) :
    ∃ j, x ∈ Set.range (chartImmersion M U (a j) (f j) ≫ G.ι.app U) := by
  classical
  let R := Γ(X, U.1)
  let A := M.algebra.ring U.1
  let g : I.ideal U →ₗ[R] A := (M.algebra.grading U.1 1).subtype.comp
    ((M.term U.1 1).toLinearMap.comp (Submodule.inclusion (by
      rw [powerSections_affine, pow_one])))
  have hg (b : I.ideal U) : g b = (M.generator U b : A) := rfl
  let J : Ideal A := Ideal.span (Set.range fun j ↦ (M.generator U (a j) : A))
  have hgen : (HomogeneousIdeal.irrelevant (M.algebra.grading U.1)).toIdeal ≤ J := by
    apply (irrelevant_le_generatorSpan M U).trans
    rw [Ideal.span_le, Set.range_subset_iff]
    intro b
    have hspan : Submodule.span R (Set.range a) = ⊤ :=
      (Submodule.span_range_subtype_eq_top_iff (I.ideal U) (fun j ↦ (a j).2)).mpr ha
    have hmem : b ∈ Submodule.span R (Set.range a) := hspan.symm ▸ Submodule.mem_top
    rw [← hg]
    induction hmem using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨j, rfl⟩ := hb
      rw [hg]
      exact Ideal.mem_span_range_self
    | zero => rw [map_zero]; exact J.zero_mem
    | add p q _ _ hp hq => rw [map_add]; exact J.add_mem hp hq
    | smul r b _ hb =>
      rw [map_smul, Algebra.smul_def]
      exact J.mul_mem_left _ hb
  obtain ⟨y, hy⟩ : x ∈ Set.range (pullback.snd U.1.ι (π I)) := by
    rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
    exact hx
  let v := (G.isPullback U).isoPullback.inv y
  have hv : G.ι.app U v = x := by
    change ((G.isPullback U).isoPullback.inv ≫ G.ι.app U) y = x
    rw [(G.isPullback U).isoPullback_inv_snd]
    exact hy
  have hcov := Proj.iSup_basicOpen_eq_top (M.algebra.grading U.1) _ hgen
  have hmem : v ∈ ⨆ j, Proj.basicOpen (M.algebra.grading U.1) (M.generator U (a j) : A) := by
    rw [hcov]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hmem
  change v ∈ (Proj.basicOpen (M.algebra.grading U.1) (M.generator U (a j) : A) : Set _) at hj
  rw [← range_chartImmersion M U (a j) (f j)] at hj
  obtain ⟨w, hw⟩ := hj
  exact ⟨j, w, (congrArg (G.ι.app U) hw).trans hv⟩

private theorem coordinateIdeal_map_substitution (k : Type u) [Field k] {d : ℕ}
    (S : Finset (Fin d)) (j : S) :
    (coordinateIdeal k S).map (chartSubstitution k S j).toRingHom =
      Ideal.span {MvPolynomial.X (R := k) j.1} := by
  rw [coordinateIdeal, Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    change chartSubstitution k S j (MvPolynomial.X l) ∈ _
    rw [show chartSubstitution k S j (MvPolynomial.X l) =
      (if l ∈ S.erase j.1 then MvPolynomial.X j.1 * MvPolynomial.X l
        else MvPolynomial.X l) from MvPolynomial.aeval_X _ _]
    split_ifs with h
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · have hlj : l = j.1 := by
        by_contra hne
        exact h (Finset.mem_erase.mpr ⟨hne, hl⟩)
      exact hlj.symm ▸ Ideal.mem_span_singleton_self _
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply Ideal.subset_span
    refine ⟨MvPolynomial.X j.1, ⟨j.1, j.2, rfl⟩, ?_⟩
    change chartSubstitution k S j (MvPolynomial.X j.1) = _
    simp [chartSubstitution, Specs.SchemeFoundations.SmoothCenterBlowupCharts.chartSubstitution]

set_option backward.isDefEq.respectTransparency false in
private theorem coordinateChart_exceptional (k : Type u) [Field k] {d : ℕ}
    (S : Finset (Fin d)) (j : S) :
    imageIdeal (coordinateIdealSheaf k S) (coordinateChartMap k S j) =
      Specs.SchemeFoundations.ClosedSubschemes.affineIdeal
        (CommRingCat.of (MvPolynomial (Fin d) k)) (Ideal.span {MvPolynomial.X (R := k) j.1}) := by
  let P := CommRingCat.of (MvPolynomial (Fin d) k)
  let U : (Spec P).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let m := CommRingCat.ofHom (chartSubstitution k S j).toRingHom
  apply Scheme.IdealSheafData.ext_of_isAffine
  change (imageIdeal (coordinateIdealSheaf k S) (Spec.map m)).ideal U = _
  rw [SchemeFoundations.BlowupOfIdeal.imageIdealSections _ _ U U (by simp [U])]
  change ((coordinateIdealSheaf k S).ideal U).map (Spec.map m).appTop.hom = _
  have h₀ : (coordinateIdealSheaf k S).ideal U =
      (coordinateIdeal k S).map (Scheme.ΓSpecIso P).inv.hom := by
    simp [coordinateIdealSheaf, Specs.SchemeFoundations.ClosedSubschemes.affineIdeal, U, P]
    rfl
  have h₁ :
      (Specs.SchemeFoundations.ClosedSubschemes.affineIdeal P
        (Ideal.span {MvPolynomial.X (R := k) j.1})).ideal U =
      (Ideal.span {MvPolynomial.X (R := k) j.1}).map (Scheme.ΓSpecIso P).inv.hom := by
    simp [Specs.SchemeFoundations.ClosedSubschemes.affineIdeal, U]
    rfl
  rw [h₀, h₁]
  rw [Ideal.map_map, ← CommRingCat.hom_comp, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.hom_comp, ← Ideal.map_map]
  exact congrArg (fun J : Ideal P ↦ J.map (Scheme.ΓSpecIso P).inv.hom)
    (coordinateIdeal_map_substitution k S j)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem coordinateBlowupCharts : CoordinateBlowupChartsStatement.{u} := by
  intro k _ d S
  classical
  let R := CommRingCat.of (MvPolynomial (Fin d) k)
  let X := Spec R
  let I := coordinateIdealSheaf k S
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let E₀ := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have hI : (coordinateIdeal k S).map E₀.toRingHom = I.ideal U := by
    simp [I, U, E₀, coordinateIdealSheaf, Specs.SchemeFoundations.ClosedSubschemes.affineIdeal,
      Scheme.IdealSheafData.ofIdealTop_ideal]
    rfl
  let a (j : S) : I.ideal U :=
    ⟨E₀ (MvPolynomial.X j.1), hI ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, j.2, rfl⟩)⟩
  have ha : Ideal.span (Set.range fun j : S ↦ (a j : Γ(X, U.1))) = I.ideal U := by
    change Ideal.span (Set.range fun j : S ↦ E₀ (MvPolynomial.X j.1)) = I.ideal U
    rw [← hI, coordinateIdeal, Ideal.map_span]
    congr 1
    ext r
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨MvPolynomial.X j.1, ⟨j.1, j.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  obtain ⟨M, G, f, _, hchart, _⟩ := SchemeFoundations.BlowupOfIdeal.charts X I
  let C (j : S) := chartAlgebra (I.ideal U) (a j).val
  let l (j : S) : Spec (CommRingCat.of (C j)) ⟶ B I :=
    chartImmersion M U (a j) (f U (a j)) ≫ G.ι.app U
  have hU : U.2.fromSpec = Spec.map (Scheme.ΓSpecIso R).inv := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have hpoly (j : S) : ∃ e : MvPolynomial (Fin d) k ≃+* C j,
      ∀ r, e (chartSubstitution k S j r) = algebraMap Γ(X, U.1) (C j) (E₀ r) := by
    obtain ⟨ψ, hψ⟩ := polynomialChart k S j.1
    let ψ' : chartAlgebra (coordinateIdeal k S) (MvPolynomial.X j.1) ≃+* C j :=
      (hI ▸ chartAlgebraEquiv E₀ (coordinateIdeal k S) (MvPolynomial.X j.1) :
        chartAlgebra (coordinateIdeal k S) (MvPolynomial.X j.1) ≃+*
          chartAlgebra (I.ideal U) (E₀ (MvPolynomial.X j.1)))
    refine ⟨ψ.toRingEquiv.trans ψ', fun r ↦ ?_⟩
    change ψ' (ψ (chartSubstitution k S j r)) = _
    rw [hψ]
    exact chartAlgebraEquiv_algebraMap_of_eq E₀ (coordinateIdeal k S) (I.ideal U) hI
      (MvPolynomial.X j.1) r
  choose E hE using hpoly
  let q (j : S) : Spec R ⟶ Spec (CommRingCat.of (C j)) :=
    Spec.map (CommRingCat.ofHom (E j).symm.toRingHom)
  have hq (j : S) : IsIso (q j) := by
    let m := CommRingCat.ofHom (E j).symm.toRingHom
    let : IsIso m := (ConcreteCategory.isIso_iff_bijective _).mpr (E j).symm.bijective
    exact inferInstanceAs (IsIso (Spec.map m))
  refine ⟨fun j ↦ q j ≫ l j, ?_, ?_⟩
  · intro j
    have := hq j
    have : IsOpenImmersion (l j) := (hchart U (a j)).1
    have hw : (q j ≫ l j) ≫ π I = coordinateChartMap k S j := by
      have hl := (hchart U (a j)).2
      change l j ≫ π I =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (C j))) ≫ U.2.fromSpec at hl
      rw [Category.assoc, hl, hU]
      dsimp only [coordinateChartMap, q]
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      change (E j).symm (algebraMap Γ(X, U.1) (C j) (E₀ r)) = _
      rw [← hE j r, RingEquiv.symm_apply_apply]
      rfl
    refine ⟨inferInstance, hw, ?_⟩
    change (I.comap (π I)).comap (q j ≫ l j) = _
    rw [← Scheme.IdealSheafData.comap_comp, hw]
    exact coordinateChart_exceptional k S j
  · intro x
    obtain ⟨j, y, hy⟩ := generatingChartsCover M G U a ha (fun j ↦ f U (a j)) x trivial
    have := hq j
    obtain ⟨z, hz⟩ := (q j).homeomorph.surjective y
    change q j z = y at hz
    exact ⟨j, z, by change l j (q j z) = x; rw [hz]; exact hy⟩

set_option backward.isDefEq.respectTransparency false in
private theorem smoothCoordinateBlowup (k : Type u) [Field k] {d : ℕ} (S : Finset (Fin d)) :
    SmoothOfRelativeDimension d
      (π (coordinateIdealSheaf k S) ≫ affineSpaceStructure k d) := by
  obtain ⟨l, hl, hcover⟩ := coordinateBlowupCharts k S
  let cov : (B (coordinateIdealSheaf k S)).OpenCover :=
    Scheme.Cover.mkOfCovers S (fun _ ↦ affineSpace k d) l hcover (fun j ↦ (hl j).1)
  apply IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension d) cov
  intro j
  change ↥S at j
  change SmoothOfRelativeDimension d (l j ≫ π _ ≫ affineSpaceStructure k d)
  rw [← Category.assoc, (hl j).2.1, coordinateChartMap, affineSpaceStructure, ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin d) k)) ≫
      CommRingCat.ofHom (chartSubstitution k S (j : S)).toRingHom =
      CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin d) k)) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a ↦ (chartSubstitution k S j).commutes a
  rw [h, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mpr inferInstance

private lemma fromSpec_appLE_top {X : Scheme.{u}} (U : X.affineOpens)
    (h : (⊤ : (Spec Γ(X, U.1)).Opens) ≤ U.2.fromSpec ⁻¹ᵁ U.1) :
    U.2.fromSpec.appLE U.1 ⊤ h = (Scheme.ΓSpecIso Γ(X, U.1)).inv := by
  rw [Scheme.Hom.appLE, U.2.fromSpec_app_self, Category.assoc, ← Functor.map_comp,
    ← op_comp]
  simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
theorem smoothOverAdaptedOpen : SmoothOverAdaptedOpenStatement.{u} := by
  intro k _ X s I d U x S hI he
  classical
  let K := CommRingCat.of k
  let A := Γ(X, U.1)
  let R := CommRingCat.of (MvPolynomial (Fin d) k)
  let : Algebra k A := ((Scheme.ΓSpecIso K).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra
  let r : R ⟶ A := CommRingCat.ofHom (MvPolynomial.aeval (R := k) x).toRingHom
  let f : Spec A ⟶ X := U.2.fromSpec
  let g : Spec A ⟶ Spec R := Spec.map r
  have hg : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr he
  have : Etale g := hg
  have hfg : f ≫ s = g ≫ affineSpaceStructure k d := by
    apply (cancel_mono (Spec K).toSpecΓ).mp
    rw [Category.assoc, Scheme.toSpecΓ_naturality, ← Category.assoc,
      U.2.fromSpec_toSpecΓ, ← Spec.map_comp]
    change _ = g ≫ affineSpaceStructure k d ≫ (Spec K).isoSpec.hom
    rw [affineSpaceStructure, Scheme.isoSpec_Spec_hom, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    have hcom : CommRingCat.ofHom (algebraMap k R) ≫ r =
        (Scheme.ΓSpecIso K).inv ≫ s.appLE ⊤ U.1 le_top := by
      apply CommRingCat.hom_ext
      exact RingHom.ext fun a ↦ (MvPolynomial.aeval x).commutes a
    rw [Category.assoc, hcom, Iso.hom_inv_id_assoc]
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  let J₀ := coordinateIdealSheaf k S
  have hJ : I.comap f = J₀.comap g := by
    let W : (Spec A).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    let V : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    have hfU : W.1 ≤ f ⁻¹ᵁ U.1 := U.2.fromSpec_preimage_self.ge
    apply Scheme.IdealSheafData.ext_of_isAffine
    change (Specs.SchemeFoundations.BlowupOfIdeal.imageIdeal I f).ideal W =
      (Specs.SchemeFoundations.BlowupOfIdeal.imageIdeal J₀ g).ideal W
    rw [SchemeFoundations.BlowupOfIdeal.imageIdealSections I f U W hfU,
      SchemeFoundations.BlowupOfIdeal.imageIdealSections J₀ g V W le_top,
      fromSpec_appLE_top]
    change (I.ideal U).map (Scheme.ΓSpecIso A).inv.hom =
      (J₀.ideal V).map g.appTop.hom
    have hJ₀ : J₀.ideal V = (coordinateIdeal k S).map (Scheme.ΓSpecIso R).inv.hom := by
      simp [J₀, coordinateIdealSheaf, Specs.SchemeFoundations.ClosedSubschemes.affineIdeal, V, R]
      rfl
    rw [hJ₀, Ideal.map_map, ← CommRingCat.hom_comp, ← Scheme.ΓSpecIso_inv_naturality]
    rw [CommRingCat.hom_comp, ← Ideal.map_map]
    congr 1
    rw [hI, coordinateIdeal, Ideal.map_span, Set.image_image]
    congr 1
    apply Set.image_congr
    intro j hj
    exact (MvPolynomial.aeval_X x j).symm
  obtain ⟨_, _, _, _, _, _, _, b, ⟨_, hb⟩, _⟩ := BlowupUniversalProperty.flatBaseChange I f
  obtain ⟨_, _, _, _, _, _, _, a, ⟨_, ha⟩, _⟩ := BlowupUniversalProperty.flatBaseChange J₀ g
  let J := I.comap f
  have ha' : ∃ a' : B J ⟶ B J₀, IsPullback a' (π J) (π J₀) g := by
    change ∃ a' : B (I.comap f) ⟶ B J₀, IsPullback a' (π (I.comap f)) (π J₀) g
    rw [hJ]
    exact ⟨a, ha⟩
  obtain ⟨a', ha'⟩ := ha'
  have : Etale a' := MorphismProperty.of_isPullback ha'.flip hg
  have : SmoothOfRelativeDimension 0 a' := inferInstance
  have : SmoothOfRelativeDimension d (π J₀ ≫ affineSpaceStructure k d) :=
    smoothCoordinateBlowup k S
  have hs : SmoothOfRelativeDimension d (a' ≫ π J₀ ≫ affineSpaceStructure k d) := by
    simpa only [zero_add] using smoothOfRelativeDimension_comp a'
      (π J₀ ≫ affineSpaceStructure k d) (n := 0) (m := d)
  change IsPullback b (π J) (π I) f at hb
  refine ⟨hfg, hJ, b, a', hb, ha',
    MorphismProperty.of_isPullback hb.flip (show IsOpenImmersion f from inferInstance),
    ?_, inferInstance, ?_⟩
  · rw [← hb.isoPullback_hom_fst, ← Scheme.Hom.coe_opensRange,
      Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.coe_opensRange,
      Scheme.Pullback.range_fst, U.2.range_fromSpec]
  · rw [← Category.assoc, hb.w, Category.assoc, hfg, ← Category.assoc, ← ha'.w,
      Category.assoc]
    exact hs

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness follows from the adapted coordinate neighborhoods, flat base
change, and the isomorphism over the complement of the center. -/
theorem smoothBlowup_of_adaptedCoordinates (coordinates : AdaptedCoordinatesStatement.{u}) :
    SmoothBlowupStatement.{u} := by
  intro k _ _ X s I d c h
  classical
  have hlocal (v : B I) :
      ∃ (Y : Scheme.{u}) (j : Y ⟶ B I), v ∈ Set.range j ∧ IsOpenImmersion j ∧
        SmoothOfRelativeDimension d (j ≫ π I ≫ s) := by
    by_cases hv : π I v ∈ I.support
    · have hmem : π I v ∈ Set.range (i I) := by
        rwa [Scheme.IdealSheafData.range_subschemeι]
      obtain ⟨z, hz⟩ := hmem
      obtain ⟨U, hu, x, he, hi⟩ := coordinates s I d c h z
      let S : Finset (Fin d) := Finset.univ.map (Fin.castLEEmb h.le_dim)
      have hi' : I.ideal U = Ideal.span (x '' (S : Set (Fin d))) := by
        rw [hi]
        congr 1
        simp [S, Set.range_comp']
      obtain ⟨_, _, j, _, _, _, ho, hr, _, hs⟩ := smoothOverAdaptedOpen s I U x S hi' he
      refine ⟨_, j, ?_, ho, hs⟩
      rw [hr]
      change π I v ∈ U.1
      rwa [← hz]
    · let U : X.Opens := I.support.compl
      have : IsIso (π I ∣_ U) := BlowupUniversalProperty.offCenter X I
      have : SmoothOfRelativeDimension d s := h.ambient
      refine ⟨(π I ⁻¹ᵁ U).toScheme, (π I ⁻¹ᵁ U).ι, ⟨⟨v, hv⟩, rfl⟩, inferInstance, ?_⟩
      rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
      have : SmoothOfRelativeDimension 0 (π I ∣_ U) := inferInstance
      have hUs : SmoothOfRelativeDimension d (U.ι ≫ s) :=
        IsZariskiLocalAtSource.comp h.ambient U.ι
      simpa only [zero_add] using smoothOfRelativeDimension_comp (π I ∣_ U)
        (U.ι ≫ s) (n := 0) (m := d)
  choose Y j hmem ho hs using hlocal
  let 𝒰 : (B I).OpenCover :=
    Scheme.Cover.mkOfCovers (B I) Y j (fun v ↦ ⟨v, hmem v⟩) ho
  exact IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension d) 𝒰 hs

end ChartCover

theorem divisorCenter : DivisorCenterStatement.{u} :=
  divisorCenter_of_adaptedCoordinates adaptedCoordinates

theorem smoothBlowup : SmoothBlowupStatement.{u} :=
  smoothBlowup_of_adaptedCoordinates adaptedCoordinates

section IdealModules

private def squareInclusion {X Y : Scheme.{u}} (j : Y ⟶ X) :
    (kernelPower j 2).toPresheafOfModules ⟶ (kernelPower j 1).toPresheafOfModules :=
  PresheafOfModules.Submodule.homOfLE fun U ↦ by
    change RingHom.ker (j.app U.unop).hom ^ 2 ≤ RingHom.ker (j.app U.unop).hom ^ 1
    exact (Ideal.pow_le_self (n := 2) (by decide)).trans_eq (pow_one _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem squareInclusion_zero_on_center {X Y : Scheme.{u}} (j : Y ⟶ X)
    (M : Y.Modules)
    (f : (kernelPower j 1).toPresheafOfModules ⟶ ((Scheme.Modules.pushforward j).obj M).val) :
    squareInclusion j ≫ f = 0 := by
  ext U x
  let J := RingHom.ker (j.app U.unop).hom
  have hx : x.1 ∈ J ^ 2 := x.2
  change f.app U ⟨x.1, _⟩ = 0
  let g : (J ^ 2 : Ideal Γ(X, U.unop)) →+ Γ(M, j ⁻¹ᵁ U.unop) :=
    (f.app U).hom.toAddMonoidHom.comp
      (Submodule.inclusion (show (J ^ 2 : Ideal Γ(X, U.unop)) ≤ J ^ 1 from
        (Ideal.pow_le_self (n := 2) (by decide)).trans_eq (pow_one _).symm)).toAddMonoidHom
  change g ⟨x.1, hx⟩ = 0
  generalize x.1 = a at hx ⊢
  have hpow : J * J = J ^ 2 := (pow_two J).symm
  have ha : a ∈ J * J := hpow.symm ▸ hx
  have hzero (a : Γ(X, U.unop)) (ha : a ∈ J * J) : g ⟨a, hpow ▸ ha⟩ = 0 := by
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have hb' : b ∈ J ^ 1 := (pow_one J).symm ▸ hb
      have hh := (f.app U).hom.map_smul a (⟨b, hb'⟩ : (kernelPower j 1).toPresheafOfModules.obj U)
      change g ⟨a * b, hpow ▸ Ideal.mul_mem_mul ha hb⟩ = j.app U.unop a •
        (show Γ(M, j ⁻¹ᵁ U.unop) from f.app U ⟨b, hb'⟩) at hh
      rw [hh, show j.app U.unop a = 0 from ha, zero_smul]
    | add a ha b hb hza hzb =>
      change g (⟨a, hpow ▸ ha⟩ + ⟨b, hpow ▸ hb⟩) = 0
      rw [map_add, hza, hzb, add_zero]
  exact hzero a ha

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the ideal to its closed subscheme is canonically
the conormal module. -/
theorem idealRestrictionIsoConormal {X : Scheme.{u}} (I : X.IdealSheafData) :
    ∃ F : (Scheme.Modules.pullback (i I)).obj (idealModule I) ≅ conormal (i I),
      ∀ (U : X.Opens) (r : RingHom.ker ((i I).app U).hom),
        F.hom.app (i I ⁻¹ᵁ U) (pullSection (i I) (idealModule I) U (idealSection I U r)) =
          conormalSection (i I) U r := by
  let j := i I
  let L := sheafifyModules X ⋙ Scheme.Modules.pullback j
  let a : L ⊣ Scheme.Modules.pushforward j ⋙ SheafOfModules.forget _ ⋙
      PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj) :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction j)
  have : L.IsLeftAdjoint := a.isLeftAdjoint
  have : (Scheme.Modules.pushforward j ⋙ SheafOfModules.forget _ ⋙
      PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).IsRightAdjoint := a.isRightAdjoint
  let k := squareInclusion j
  have hk : L.map k = 0 := by
    apply (a.homEquiv _ _).injective
    rw [show a.homEquiv _ _ (0 : L.obj (kernelPower j 2).toPresheafOfModules ⟶
        L.obj (kernelPower j 1).toPresheafOfModules) = 0 from by
      rw [a.homEquiv_unit, Functor.map_zero, comp_zero]]
    rw [← Category.comp_id (L.map k), a.homEquiv_naturality_left]
    exact squareInclusion_zero_on_center j _ _
  let q : (kernelPower j 1).toPresheafOfModules ⟶ cotangentPresheaf j := cokernel.π k
  let F : L.obj (kernelPower j 1).toPresheafOfModules ≅ L.obj (cotangentPresheaf j) :=
    (cokernelZeroIsoTarget.symm ≪≫ (cokernelIsoOfEq hk).symm) ≪≫
      (PreservesCokernel.iso L k).symm
  have hF : F.hom = L.map q := by
    apply (cancel_mono (PreservesCokernel.iso L k).hom).mp
    rw [PreservesCokernel.π_iso_hom]
    simp [F, cokernelZeroIsoTarget_inv]
  refine ⟨F, fun U r ↦ ?_⟩
  let m : (kernelPower j 1).toPresheafOfModules.obj (op U) :=
    ⟨r.1, by change r.1 ∈ RingHom.ker (j.app U).hom ^ 1; simpa only [pow_one] using r.2⟩
  have he : (a.homEquiv _ _ F.hom).app (op U) m =
      (a.homEquiv _ _ (𝟙 (L.obj (cotangentPresheaf j)))).app (op U) (q.app (op U) m) := by
    rw [hF, ← Category.comp_id (L.map q), a.homEquiv_naturality_left]
    rfl
  exact he

open private powerSubmodule powerSubmodule_isSheaf from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal
open private sectionMap_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open SchemeFoundations.LineBundleSpecs (IsLineBundle sectionMap restrictSection)
open Specs.SchemeFoundations.ClosedSubschemes (idealSections structureMap)
open Specs.SchemeFoundations.BlowupOfIdeal (powerSections)

set_option backward.isDefEq.respectTransparency false in
private lemma kernelPower_one_eq {X : Scheme.{u}} (I : X.IdealSheafData) :
    kernelPower (i I) 1 = powerSubmodule I 1 := by
  apply PresheafOfModules.Submodule.ext
  intro U
  change RingHom.ker ((i I).app U.unop).hom ^ 1 = idealSections (I ^ 1) U.unop
  rw [pow_one, pow_one]
  have h := (SchemeFoundations.ClosedSubschemes.structure_sheaf_quotient (i I)).1 U.unop
  change RingHom.ker ((i I).app U.unop).hom = idealSections (i I).ker U.unop at h
  rwa [I.ker_subschemeι] at h

private def kernelSheaf {X : Scheme.{u}} (I : X.IdealSheafData) : X.Modules where
  val := (kernelPower (i I) 1).toPresheafOfModules
  isSheaf := by rw [kernelPower_one_eq]; exact powerSubmodule_isSheaf I 1

private abbrev idealEquation {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens)
    (r : RingHom.ker ((i I).app U).hom) : Γ(kernelSheaf I, U) :=
  ⟨r.1, by change r.1 ∈ RingHom.ker ((i I).app U).hom ^ 1; simpa only [pow_one] using r.2⟩

set_option backward.isDefEq.respectTransparency false in
private def idealModuleIsoKernelSheaf {X : Scheme.{u}} (I : X.IdealSheafData) :
    idealModule I ≅ kernelSheaf I := by
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  have hA : IsIso A.counit := by dsimp only [A]; infer_instance
  letI : IsIso (A.counit.app (kernelSheaf I)) := (NatTrans.isIso_iff_isIso_app _).mp hA _
  exact asIso (A.counit.app (kernelSheaf I))

set_option backward.isDefEq.respectTransparency false in
private lemma idealModuleIsoKernelSheaf_section {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.Opens) (r : RingHom.ker ((i I).app U).hom) :
    (idealModuleIsoKernelSheaf I).hom.app U (idealSection I U r) = idealEquation I U r := by
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  have h := A.right_triangle_components (kernelSheaf I)
  change (Scheme.Modules.Hom.app
      (M := idealModule I) (N := kernelSheaf I) (A.counit.app (kernelSheaf I)) U)
      ((A.homEquiv _ _ (𝟙 (idealModule I))).app (op U) (idealEquation I U r)) = _
  have hunit : A.homEquiv (kernelPower (i I) 1).toPresheafOfModules (idealModule I)
      (𝟙 (idealModule I)) = A.unit.app (kernelPower (i I) 1).toPresheafOfModules :=
    A.homEquiv_id _
  rw [hunit]
  exact congrArg (fun f ↦ f.app (op U) (idealEquation I U r)) h

set_option backward.isDefEq.respectTransparency false in
private lemma powerSections_one_eq_ker {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    powerSections I U 1 = RingHom.ker ((i I).app U).hom ^ 1 := by
  exact (congrArg (fun P ↦ P.obj (op U)) (kernelPower_one_eq I)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The degree-one module in any Rees model is the actual ideal sheaf,
with the original sections corresponding to their Rees monomials. -/
theorem idealModuleIsoReesDegreeOne : IdealModuleIsoReesDegreeOneStatement.{u} := by
  intro X I M
  let N := kernelSheaf I
  let w (U : X.Opens) : Γ(N, U) ≃ₗ[Γ(X, U)] powerSections I U 1 :=
    LinearEquiv.ofEq _ _ (powerSections_one_eq_ker I U).symm
  let v (U : X.Opens) : Γ(N, U) ≃ₗ[Γ(X, U)] Γ(M.algebra.degree 1, U) :=
    (w U).trans ((M.term U 1).trans (M.algebra.degreeSections U 1).symm)
  have hv (U : X.Opens) (x : Γ(N, U)) :
      M.polynomial U (M.algebra.degreeSections U 1 (v U x) : M.algebra.ring U) =
        Polynomial.monomial (R := Γ(X, U)) 1 (w U x).val := by
    change M.polynomial U (M.algebra.degreeSections U 1
      ((M.algebra.degreeSections U 1).symm (M.term U 1 (w U x))) : M.algebra.ring U) = _
    rw [LinearEquiv.apply_symm_apply, M.polynomial_term]
  let θ : N ⟶ M.algebra.degree 1 :=
    ⟨PresheafOfModules.homMk
      { app := fun U ↦ AddCommGrpCat.ofHom (v U.unop).toLinearMap.toAddMonoidHom
        naturality := by
          intro U V f
          ext x
          let h : V.unop ≤ U.unop := f.unop.le
          change v V.unop (N.presheaf.map (homOfLE h).op x) =
            (M.algebra.degree 1).presheaf.map (homOfLE h).op (v U.unop x)
          apply (M.algebra.degreeSections V.unop 1).injective
          apply Subtype.ext
          apply M.injective V.unop
          rw [M.algebra.degreeSections_res h]
          change _ = M.polynomial V.unop
            (M.algebra.res h (M.algebra.degreeSections U.unop 1 (v U.unop x) : M.algebra.ring U.unop))
          rw [M.naturality h, hv, hv, Polynomial.map_monomial]
          rfl }
      (fun U r x ↦ (v U.unop).map_smul r x)⟩
  have hθ : IsIso θ := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (v U).bijective
  refine ⟨idealModuleIsoKernelSheaf I ≪≫ asIso θ, fun U r ↦ ?_⟩
  change M.algebra.degreeSections U.1 1
      (v U.1 ((idealModuleIsoKernelSheaf I).hom.app U.1
        (idealSection I U.1 (affineIdealEquation I U r)))) = _
  rw [idealModuleIsoKernelSheaf_section]
  change M.algebra.degreeSections U.1 1
    ((M.algebra.degreeSections U.1 1).symm (M.term U.1 1
      (w U.1 (idealEquation I U.1 (affineIdealEquation I U r))))) = _
  rw [LinearEquiv.apply_symm_apply]
  congr 1

set_option backward.isDefEq.respectTransparency false in
theorem idealModuleAffineSections : IdealModuleAffineSectionsStatement.{u} := by
  intro X I U
  let e := (idealModuleIsoKernelSheaf I).symm
  let F : Γ(kernelSheaf I, U.1) ≃ₗ[Γ(X, U.1)] Γ(idealModule I, U.1) :=
    LinearEquiv.ofBijective (e.hom.val.app (op U.1)).hom
      (ConcreteCategory.bijective_of_isIso (e.hom.app U.1))
  let h : I.ideal U = RingHom.ker ((i I).app U.1).hom ^ 1 := by
    rw [pow_one, affineIdeal_eq_kernel]
  refine ⟨(LinearEquiv.ofEq _ _ h).trans F, fun r ↦ ?_⟩
  apply (ConcreteCategory.bijective_of_isIso ((idealModuleIsoKernelSheaf I).hom.app U.1)).1
  rw [idealModuleIsoKernelSheaf_section]
  change ((idealModuleIsoKernelSheaf I).inv ≫ (idealModuleIsoKernelSheaf I).hom).app U.1
      (idealEquation I U.1 (affineIdealEquation I U r)) = _
  rw [Iso.inv_hom_id]
  all_goals rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
theorem idealModuleFrame : IdealModuleFrameStatement.{u} := by
  intro X I U r hr hI
  let t := idealSection I U.1 (affineIdealEquation I U
    ⟨r, hI.symm ▸ Ideal.mem_span_singleton_self r⟩)
  let f := sectionMap t
  change IsIso f
  let F : U.1.toScheme.Modules ⥤ TopCat.Sheaf Ab U.1.toScheme := SheafOfModules.toSheaf _
  suffices hF : IsIso (F.map f) by
    let : IsIso (F.map f) := hF
    have : IsIso ((Scheme.Modules.toPresheaf U.1.toScheme).map f) :=
      Functor.map_isIso (TopCat.Sheaf.forget Ab U.1.toScheme) (F.map f)
    exact isIso_of_reflects_iso f (Scheme.Modules.toPresheaf U.1.toScheme)
  have hb : TopologicalSpace.Opens.IsBasis (Set.range (fun W : U.1.toScheme.affineOpens ↦ W.1)) := by
    rw [Subtype.range_coe]
    exact U.1.toScheme.isBasis_affineOpens
  apply TopCat.Sheaf.isIso_iff_isIso_basis (φ := F.map f) hb
  intro W
  change IsIso (f.app W.1)
  let V : X.affineOpens := ⟨U.1.ι ''ᵁ W.1, W.2.image_of_isOpenImmersion _⟩
  let hV : V.1 ≤ U.1 := U.1.ι_image_le W.1
  let ρ := X.presheaf.map (homOfLE hV).op
  let e := idealModuleIsoKernelSheaf I
  let M := idealModule I
  have hspan : I.ideal V = Ideal.span {ρ r} := by
    rw [← I.map_ideal hV, hI, Ideal.map_span, Set.image_singleton]
    rfl
  have hflat : ρ.hom.Flat := by
    have h := (𝟙 X : X ⟶ X).flat_appLE U.2 V.2
      (show V.1 ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ U.1 from by simpa using hV)
    convert h using 1
    congr 1
  let : Algebra Γ(X, U.1) Γ(X, V.1) := ρ.hom.toAlgebra
  let : Module.Flat Γ(X, U.1) Γ(X, V.1) := hflat
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X, V.1)) hr
  have hval (a : Γ(U.1.toScheme, W.1)) :
      (e.hom.app V.1 ((M.restrictAppIso U.1.ι W.1).hom (f.app W.1 a))).val =
        (U.1.ι.appIso W.1).inv a * ρ r := by
    rw [sectionMap_app, Scheme.Modules.Hom.app_smul]
    have hnat := congrArg (fun g ↦ g t) (e.hom.val.naturality (homOfLE hV).op)
    change (e.hom.app V.1 (restrictSection (homOfLE hV) t)) =
      (kernelSheaf I).presheaf.map (homOfLE hV).op (e.hom.app U.1 t) at hnat
    rw [hnat]
    change _ = _
    dsimp only [t]
    rw [idealModuleIsoKernelSheaf_section]
    rfl
  let v : Γ(U.1.toScheme, W.1) → Γ(kernelSheaf I, V.1) :=
    fun a ↦ e.hom.app V.1 ((M.restrictAppIso U.1.ι W.1).hom (f.app W.1 a))
  have hv : Function.Bijective v := by
    constructor
    · intro a b h
      apply (ConcreteCategory.bijective_of_isIso (U.1.ι.appIso W.1).inv).1
      apply hreg
      change ρ r * (U.1.ι.appIso W.1).inv a = ρ r * (U.1.ι.appIso W.1).inv b
      rw [mul_comm (ρ r), mul_comm (ρ r), ← hval a, ← hval b]
      exact congrArg Subtype.val h
    · intro m
      have hm : m.val ∈ I.ideal V := by
        rw [affineIdeal_eq_kernel, ← pow_one (RingHom.ker ((i I).app V.1).hom)]
        exact m.property
      rw [hspan] at hm
      obtain ⟨a, ha⟩ := (Ideal.mem_span_singleton' (α := Γ(X, V.1))).mp hm
      refine ⟨(U.1.ι.appIso W.1).hom a, Subtype.ext ?_⟩
      rw [hval, Iso.hom_inv_id_apply]
      exact ha
  apply (ConcreteCategory.isIso_iff_bijective _).2
  have hv' := ((ConcreteCategory.bijective_of_isIso (e.hom.app V.1)).of_comp_iff'
    (fun a ↦ (M.restrictAppIso U.1.ι W.1).hom (f.app W.1 a))).1 hv
  exact ((ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.1.ι W.1).hom).of_comp_iff'
    (fun a ↦ f.app W.1 a)).1 hv'

theorem idealModuleLineBundle : IdealModuleLineBundleStatement.{u} := by
  intro X I hI x
  obtain ⟨U, hx, r, hr, he⟩ := hI x
  let t := idealSection I U.1 (affineIdealEquation I U
    ⟨r, he.symm ▸ Ideal.mem_span_singleton_self r⟩)
  let : IsIso (sectionMap t) := idealModuleFrame I U r hr he
  exact ⟨U.1, hx, ⟨(asIso (sectionMap t)).symm⟩⟩

end IdealModules

section Jacobian

open Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- In the exceptional coordinate chart the only off-diagonal entries of
the Jacobian are in the column of the exceptional variable. -/
private def chartJacobian (S : Finset ι) (i : ι) (a : R) (t : ι → R) : Matrix ι ι R :=
  (diagonal (fun j ↦ if j ∈ S.erase i then a else 1)).updateCol i
    (fun j ↦ if j = i then 1 else if j ∈ S.erase i then t j else 0)

private lemma det_chartJacobian (S : Finset ι) (i : ι) (a : R) (t : ι → R) :
    (chartJacobian S i a t).det = a ^ (S.erase i).card := by
  let d : ι → R := fun j ↦ if j ∈ S.erase i then a else 1
  let M : Matrix ι ι R := diagonal d
  have hcol (j : ι) :
      (if j = i then 1 else if j ∈ S.erase i then t j else 0) =
        ∑ k, (if k = i then 1 else if k ∈ S.erase i then t k else 0) •
          (1 : Matrix ι ι R) j k := by
    classical
    simp [Matrix.one_apply, smul_eq_mul, mul_ite]
  let N := (1 : Matrix ι ι R).updateCol i
    (fun j ↦ if j = i then 1 else if j ∈ S.erase i then t j else 0)
  have hN : N.det = 1 := by
    rw [show N = (1 : Matrix ι ι R).updateCol i
        (fun j ↦ ∑ k, (if k = i then 1 else if k ∈ S.erase i then t k else 0) •
          (1 : Matrix ι ι R) j k) from congrArg ((1 : Matrix ι ι R).updateCol i) (funext hcol)]
    rw [det_updateCol_sum]
    simp
  have hM : chartJacobian S i a t = N * M := by
    ext j k
    simp only [M, mul_diagonal, N, chartJacobian, updateCol_apply]
    by_cases hk : k = i
    · subst k
      simp [d]
    · by_cases hjk : j = k
      · subst j
        simp [hk, d]
      · simp [hk, hjk]
  rw [hM, det_mul, hN, one_mul]
  rw [show M.det = ∏ j, d j from det_diagonal, show (∏ j, d j) = ∏ _j ∈ S.erase i, a from
    Finset.prod_ite_mem_eq _ _, Finset.prod_const]

/-- The actual coordinate substitution has Jacobian determinant equal to
the exceptional equation raised to the codimension minus one. -/
private theorem det_polynomialChart {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]
    (S : Finset σ) (i : σ) (hi : i ∈ S) :
    (Matrix.of (fun j l : σ ↦ MvPolynomial.pderiv l
      (chartSubstitution k S i (MvPolynomial.X j)))).det =
        (MvPolynomial.X (R := k) i) ^ (S.card - 1) := by
  classical
  have he : Matrix.of (fun j l : σ ↦ MvPolynomial.pderiv l
      (chartSubstitution k S i (MvPolynomial.X j))) =
        chartJacobian S i (MvPolynomial.X (R := k) i) MvPolynomial.X := by
    apply Matrix.ext
    intro j l
    change MvPolynomial.pderiv l (chartSubstitution k S i (MvPolynomial.X j)) = _
    rw [show chartSubstitution k S i (MvPolynomial.X j) =
      (if j ∈ S.erase i then MvPolynomial.X i * MvPolynomial.X j else MvPolynomial.X j) from
      MvPolynomial.aeval_X _ j]
    simp only [chartJacobian, Matrix.updateCol_apply, Matrix.diagonal_apply]
    by_cases hj : j ∈ S.erase i
    · have hji := (Finset.mem_erase.mp hj).1
      rw [ite_eq_left hj, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      by_cases hli : l = i
      · subst l
        simp [MvPolynomial.pderiv_X, hji, (Finset.mem_erase.mp hj).2]
      · by_cases hjl : j = l
        · subst l
          simp [MvPolynomial.pderiv_X, hj, hji, Ne.symm hji]
        · simp [MvPolynomial.pderiv_X, hjl, hli, Ne.symm hli]
    · rw [ite_eq_right hj, MvPolynomial.pderiv_X]
      by_cases hli : l = i
      · subst l
        by_cases hji : j = i
        · subst j
          simp
        · simp [hj, hji]
      · by_cases hjl : j = l
        · subst l
          simp [hli, hj]
        · simp [hjl, hli]
  rw [he, det_chartJacobian, Finset.card_erase_of_mem hi]

open KaehlerDifferential

/-- On the polynomial blowup chart, the pulled-back top wedge is exactly
the chart frame multiplied by the prescribed power of the exceptional equation. -/
theorem polynomialChart_topWedge {k : Type*} [Field k] {d : ℕ}
    (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) :
    let P := MvPolynomial (Fin d) k
    (exteriorPower.ιMulti P d) (fun j ↦ D k P (chartSubstitution k S i (MvPolynomial.X j))) =
      (MvPolynomial.X (R := k) i) ^ (S.card - 1) •
        (exteriorPower.ιMulti P d) (fun j ↦ D k P (MvPolynomial.X j)) := by
  let P := MvPolynomial (Fin d) k
  let b := mvPolynomialBasis k (Fin d)
  let v : Fin d → Ω[P⁄k] := fun j ↦ D k P (chartSubstitution k S i (MvPolynomial.X j))
  let F := exteriorPower.ιMulti P d (M := Ω[P⁄k])
  change F v = _ • F (fun j ↦ D k P (MvPolynomial.X j))
  have hF : F = (b.det).smulRight (F b) := by
    refine Module.Basis.ext_alternating b fun u hu ↦ ?_
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hu)
    change F (b ∘ σ) = (b.det.smulRight (F b)) (b ∘ σ)
    simp [AlternatingMap.smulRight_eq_comp, AlternatingMap.map_perm, Module.Basis.det_self]
  have hmat : (b.toMatrix v).transpose =
      Matrix.of (fun j l ↦ MvPolynomial.pderiv l
        (chartSubstitution k S i (MvPolynomial.X j))) := by
    apply Matrix.ext
    intro j l
    exact mvPolynomialBasis_repr_apply k (Fin d) _ _
  have hdet : b.det v = (MvPolynomial.X (R := k) i) ^ (S.card - 1) := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose, hmat, det_polynomialChart S i hi]
  calc
    F v = b.det v • F b := by
      nth_rw 1 [hF]
      rfl
    _ = _ := by
      rw [hdet]
      exact congrArg (fun w ↦ (MvPolynomial.X (R := k) i) ^ (S.card - 1) • F w)
        (funext (mvPolynomialBasis_apply k (Fin d)))

end Jacobian

end SchemeFoundations.SmoothCenterBlowupCharts
