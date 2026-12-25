import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Primary
import MathGenome.Internal.AlgebraCore.P103.Ch05.PrimaryDecomposition
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.Basic

namespace JointGeometry.Primary

open Specs.JointGeometry.Primary
open Specs.JointGeometry.Residual (S IsDecomposition P saturation t)

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem contraction_finset {R L ι : Type*} [CommRing R] [CommRing L]
    (U : Submonoid R) [Algebra R L] [IsLocalization U L]
    (s : Finset ι) (D : ι → Ideal R) (hp : ∀ i ∈ s, (D i).IsPrimary) :
    haveI := Classical.propDecidable
    ((s.inf D).map (algebraMap R L)).comap (algebraMap R L) =
      (s.filter fun i => Disjoint (U : Set R) (D i).radical).inf D := by
  classical
  change ((IsLocalization.mapFrameHom U L) (s.inf D)).comap (algebraMap R L) = _
  rw [map_finset_inf, Ideal.comap_finsetInf]
  have hfilter :
      (s.inf fun i => if Disjoint (U : Set R) ((D i).radical : Set R) then D i else ⊤) =
        (s.filter fun i => Disjoint (U : Set R) ((D i).radical : Set R)).inf D := by
    rw [Finset.inf_ite, Finset.inf_top, inf_top_eq]
  rw [← hfilter]
  apply Finset.inf_congr rfl
  intro i hi
  change (((D i).map (algebraMap R L)).comap (algebraMap R L)) = _
  split_ifs with h
  · exact IsLocalization.under_map_of_isPrimary_disjoint U L (hp i hi)
      (h.mono_right Ideal.le_radical)
  · have htop : (D i).map (algebraMap R L) = ⊤ := by
      by_contra hne
      have hd := (IsLocalization.map_algebraMap_ne_top_iff_disjoint U L (D i)).mp hne
      apply h
      rw [Set.disjoint_left] at hd ⊢
      intro x hx hxr
      obtain ⟨m, hm⟩ := hxr
      exact hd (pow_mem hx m) hm
    rw [htop, Ideal.comap_top]

/-- Contracting a localized finite intersection keeps the components whose radicals avoid
the denominators. -/
theorem localizationContraction : localizationContractionType := by
  intro R _ U L _ _ _ s hp
  exact contraction_finset U s id hp

open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

private def dilate (a : K) : S K n →ₐ[K] S K n :=
  MvPolynomial.aeval (fun i => C a * X i)

private theorem dilate_mul (a b : K) (f : S K n) :
    dilate a (dilate b f) = dilate (a * b) f := by
  have h : (dilate (n := n) a).comp (dilate b) = dilate (a * b) := by
    apply MvPolynomial.algHom_ext
    intro i
    change dilate a (dilate b (X i)) = dilate (a * b) (X i)
    simp [dilate, mul_comm, mul_left_comm]
  exact DFunLike.congr_fun h f

private theorem dilate_one (f : S K n) : dilate 1 f = f := by
  simp [dilate, MvPolynomial.aeval_X_left_apply]

private def dilation (a : Kˣ) : S K n ≃ₐ[K] S K n :=
  AlgEquiv.ofAlgHom (dilate (a : K)) (dilate (↑a⁻¹ : K))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      change dilate (a : K) (dilate (↑a⁻¹ : K) (X i)) = X i
      rw [dilate_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, dilate_one])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      change dilate (↑a⁻¹ : K) (dilate (a : K) (X i)) = X i
      rw [dilate_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, dilate_one])

private theorem dilate_monomial (a : K) (d : Fin (n + 1) →₀ ℕ) (b : K) :
    dilate a (monomial d b) = a ^ d.degree • (monomial d b : S K n) := by
  rw [dilate, aeval_def, eval₂_monomial]
  simp only [MvPolynomial.algebraMap_eq, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, map_pow, Algebra.smul_def,
    monomial_eq]
  ac_rfl

private theorem dilate_homogeneous (a : K) {f : S K n} {j : ℕ}
    (hf : f.IsHomogeneous j) : dilate a f = a ^ j • f := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d hd => by
    rw [dilate_monomial, Finsupp.degree_apply, ← hf.degree_eq_sum_deg_support hd]

private theorem dilate_sum (a : K) (f : S K n) :
    dilate a f = ∑ j ∈ Finset.range (f.totalDegree + 1), a ^ j • homogeneousComponent j f := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => dilate_homogeneous a (homogeneousComponent_isHomogeneous j f))

private theorem dilate_mem (a : K) {H : Ideal (S K n)}
    (hH : H.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K)) {f : S K n}
    (hf : f ∈ H) : dilate a f ∈ H := by
  rw [dilate_sum]
  apply H.sum_mem
  intro j hj
  rw [Algebra.smul_def]
  exact H.mul_mem_left _ (homogeneousComponent_mem_of_mem hH hf j)

private theorem homogeneous_of_dilate_mem [Infinite K] (D : Ideal (S K n))
    (hD : ∀ (a : Kˣ) f, f ∈ D → dilate (a : K) f ∈ D) :
    D.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) := by
  classical
  intro j f hf
  rw [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
  let W : Submodule K (S K n) := D.restrictScalars K
  let q := W.mkQ
  change homogeneousComponent j f ∈ W
  rw [← Submodule.Quotient.mk_eq_zero W]
  change q (homogeneousComponent j f) = 0
  by_cases hj : j ∈ Finset.range (f.totalDegree + 1)
  · apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro ℓ
    let g := ℓ.comp q
    let p : Polynomial K := ∑ i ∈ Finset.range (f.totalDegree + 1),
      Polynomial.monomial i (g (homogeneousComponent i f))
    have heval (a : K) (ha : a ≠ 0) : p.eval a = 0 := by
      have hm := hD (Units.mk0 a ha) f hf
      have hz : q (dilate a f) = 0 := Submodule.Quotient.mk_eq_zero W |>.mpr hm
      have hg : g (dilate a f) = 0 := by simp [g, hz]
      rw [dilate_sum, map_sum] at hg
      simpa [p, Polynomial.eval_finsetSum, mul_comm] using hg
    have hp : p = 0 := by
      have hXp : Polynomial.X * p = 0 := by
        apply Polynomial.zero_of_eval_zero
        intro a
        by_cases ha : a = 0
        · simp [ha]
        · simp [heval a ha]
      exact (mul_eq_zero.mp hXp).resolve_left Polynomial.X_ne_zero
    have hcoeff : p.coeff j = g (homogeneousComponent j f) := by
      simp [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hj]
    rw [hp, Polynomial.coeff_zero] at hcoeff
    exact hcoeff.symm
  · rw [homogeneousComponent_eq_zero j f (by simpa using hj : f.totalDegree < j), map_zero]

private theorem associated_comap_dilate {H p : Ideal (S K n)}
    (hH : H.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K))
    (hp : p ∈ H.associatedPrimes) (a : Kˣ) :
    p.comap (dilation a).toRingHom ∈ H.associatedPrimes := by
  rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff] at hp ⊢
  obtain ⟨hp, f, rfl⟩ := hp
  let := hp
  refine ⟨Ideal.comap_isPrime _ _, dilation a⁻¹ f, ?_⟩
  have ht : ∀ y : S K n, dilation a y ∈ H ↔ y ∈ H := by
    intro y
    constructor
    · intro hy
      have hh := dilate_mem (↑a⁻¹ : K) hH hy
      change dilate (↑a⁻¹ : K) (dilate (a : K) y) ∈ H at hh
      simpa only [dilate_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, dilate_one] using hh
    · exact dilate_mem (a : K) hH
  ext x
  rw [Ideal.mem_comap, Submodule.mem_colon_singleton, Submodule.mem_colon_singleton]
  change dilation a x * f ∈ H ↔ x * dilation a⁻¹ f ∈ H
  rw [← ht (x * dilation a⁻¹ f), map_mul]
  change _ ↔ dilation a x * dilate (a : K) (dilate (↑a⁻¹ : K) f) ∈ H
  rw [dilate_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, dilate_one]

/-- A dilation by an arbitrary scalar is a power of a dilation by a root of
that scalar. Taking the exponent to be the order of the finite permutation
group makes that power act trivially on the associated primes. -/
private theorem associated_homogeneous [IsAlgClosed K] {H p : Ideal (S K n)}
    (hH : H.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K))
    (hfin : H.associatedPrimes.Finite) (hp : p ∈ H.associatedPrimes) :
    p.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) := by
  let A := H.associatedPrimes
  let : Finite A := hfin.to_subtype
  let : MulAction Kˣ A :=
    { smul := fun a q => ⟨q.val.comap (dilation a).toRingHom,
        associated_comap_dilate hH q.property a⟩
      one_smul := fun q => Subtype.ext (by
        ext x
        change dilate (1 : K) x ∈ q.val ↔ x ∈ q.val
        rw [dilate_one])
      mul_smul := fun a b q => Subtype.ext (by
        ext x
        change dilate (↑(a * b) : K) x ∈ q.val ↔
          dilate (b : K) (dilate (a : K) x) ∈ q.val
        rw [dilate_mul, Units.val_mul, mul_comm (a : K)]) }
  apply homogeneous_of_dilate_mem
  intro a f hf
  let N := Nat.card (Equiv.Perm A)
  have hN : 0 < N := Nat.card_pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) hN
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by simpa [zero_pow hN.ne'] using hb.symm)
  let c := Units.mk0 b hb0
  have hc : c ^ N = a := Units.ext (by simpa [c] using hb)
  have hperm : MulAction.toPermHom Kˣ A a = 1 := by
    rw [← hc, map_pow, pow_card_eq_one']
  have hfix : a • (⟨p, hp⟩ : A) = ⟨p, hp⟩ :=
    DFunLike.congr_fun hperm _
  have hmem : f ∈ ((a • (⟨p, hp⟩ : A)).val) := by rw [hfix]; exact hf
  exact hmem

/-- The part of a component fixed under all scalar tests for membership. -/
private def dilationCore (D : Ideal (S K n)) : Ideal (S K n) :=
  ⨅ a : Kˣ, D.comap (dilate (a : K)).toRingHom

private theorem core_le (D : Ideal (S K n)) : dilationCore D ≤ D := by
  intro f hf
  have h := Ideal.mem_iInf.mp hf (1 : Kˣ)
  change dilate (1 : K) f ∈ D at h
  simpa only [dilate_one] using h

private theorem mem_dilationCore {D : Ideal (S K n)} {f : S K n} :
    f ∈ dilationCore D ↔ ∀ a : Kˣ, dilate (a : K) f ∈ D :=
  Ideal.mem_iInf (I := fun a : Kˣ => D.comap (dilate (a : K)).toRingHom)

private theorem core_dilate (D : Ideal (S K n)) (a : Kˣ) (f : S K n)
    (hf : f ∈ dilationCore D) : dilate (a : K) f ∈ dilationCore D := by
  apply mem_dilationCore.mpr
  intro b
  rw [dilate_mul, ← Units.val_mul]
  exact mem_dilationCore.mp hf (b * a)

private theorem core_homogeneous [Infinite K] (D : Ideal (S K n)) :
    (dilationCore D).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) :=
  homogeneous_of_dilate_mem (dilationCore D) (core_dilate D)

private theorem core_primary {D : Ideal (S K n)} (hD : D.IsPrimary)
    (hP : D.radical.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K)) :
    (dilationCore D).IsPrimary ∧ (dilationCore D).radical = D.radical := by
  obtain ⟨m, hm⟩ := D.exists_radical_pow_le_of_fg D.radical.fg_of_isNoetherianRing
  have hrad : (dilationCore D).radical = D.radical := by
    apply le_antisymm (Ideal.radical_mono (core_le D))
    intro x hx
    refine ⟨m, Ideal.mem_iInf.mpr ?_⟩
    intro a
    change dilate (a : K) (x ^ m) ∈ D
    rw [map_pow]
    exact hm (Ideal.pow_mem_pow (dilate_mem (a : K) hP hx) m)
  refine ⟨Ideal.isPrimary_iff.mpr ⟨?_, ?_⟩, hrad⟩
  · intro ht
    exact (Ideal.isPrimary_iff.mp hD).1 (top_le_iff.mp (ht ▸ core_le D))
  · intro x y hxy
    rw [hrad]
    by_cases hy : y ∈ D.radical
    · exact Or.inr hy
    · left
      apply Ideal.mem_iInf.mpr
      intro a
      have hy' : dilate (a : K) y ∉ D.radical := by
        intro ha
        have hinv := dilate_mem (↑a⁻¹ : K) hP ha
        rw [dilate_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, dilate_one] at hinv
        exact hy hinv
      have h := Ideal.mem_iInf.mp hxy a
      change dilate (a : K) (x * y) ∈ D at h
      rw [map_mul] at h
      exact ((Ideal.isPrimary_iff.mp hD).2 h).resolve_right hy'

private theorem associated_eq_radicals {R : Type*} [CommRing R] [IsNoetherianRing R]
    {H : Ideal R} {s : Finset (Ideal R)} (h : H.IsMinimalPrimaryDecomposition s) :
    H.associatedPrimes = Ideal.radical '' (s : Set (Ideal R)) := by
  simpa only [Submodule.colon_univ] using h.image_radical_eq_associated_primes.symm

private theorem quotient_associated_eq {R : Type*} [CommRing R] [IsNoetherianRing R]
    (H : Ideal R) : associatedPrimes R (R ⧸ H) = H.associatedPrimes := by
  rw [← P103.Ch05.PrimaryDecomposition.associatedPrimes_quotient]
  ext p
  exact isAssociatedPrime_iff

/-- Replace the initial components by the intersections of their dilates,
then delete redundant components. -/
theorem homogeneousPrimaryDecomposition : homogeneousPrimaryDecompositionType := by
  classical
  intro K _ _ n H hH hproper
  obtain ⟨s, hs⟩ := P103.Ch05.PrimaryDecomposition.exists_decomposition
    (S K n) (S K n) H hproper
  have hs' := P103.Ch05.PrimaryDecomposition.minimal_of_decomposition hs
  have hr := associated_eq_radicals hs'
  have hfin : H.associatedPrimes.Finite := hr.symm ▸ s.finite_toSet.image Ideal.radical
  have hcore (D : Ideal (S K n)) (hD : D ∈ s) :
      (dilationCore D).IsPrimary ∧ (dilationCore D).radical = D.radical := by
    apply core_primary (hs'.primary hD)
    apply associated_homogeneous hH hfin
    rw [hr]
    exact Set.mem_image_of_mem _ hD
  let v := s.image dilationCore
  have hv : v.inf id = H := by
    rw [← hs'.inf_eq, Finset.inf_image]
    apply le_antisymm
    · exact Finset.le_inf fun D hD => (Finset.inf_le hD).trans (core_le D)
    · apply Finset.le_inf
      intro D hD f hf
      apply Ideal.mem_iInf.mpr
      intro a
      change dilate (a : K) f ∈ D
      have hfH : f ∈ H := hs'.inf_eq ▸ hf
      have hmem : dilate (a : K) f ∈ s.inf id := hs'.inf_eq.symm ▸
        dilate_mem (a : K) hH hfH
      exact (Finset.inf_le (f := id) hD) hmem
  obtain ⟨w, hwv, hw, hmin⟩ := Submodule.decomposition_erase_inf hv
  have hmain : H.IsMinimalPrimaryDecomposition w := by
    refine ⟨hw, ?_, ?_, hmin⟩
    · intro Q hQ
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp (hwv hQ)
      exact (hcore D hD).1
    · intro Q hQ Q' hQ' hne
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp (hwv hQ)
      obtain ⟨D', hD', rfl⟩ := Finset.mem_image.mp (hwv hQ')
      change ((dilationCore D).colon Set.univ).radical ≠
        ((dilationCore D').colon Set.univ).radical
      rw [Submodule.colon_univ, Submodule.colon_univ, (hcore D hD).2, (hcore D' hD').2]
      simpa only [Function.onFun, Submodule.colon_univ] using
        hs'.distinct hD hD' (fun heq => hne (congrArg dilationCore heq))
  refine ⟨w, ?_, hw, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp (hwv hQ)
    exact ⟨(hcore D hD).1, core_homogeneous D⟩
  · simpa only [Function.onFun, Submodule.colon_univ] using hmain.distinct
  · intro Q hQ heq
    exact hmin hQ (heq.symm ▸ hw ▸ Finset.inf_le hQ)
  · exact (quotient_associated_eq H).trans (associated_eq_radicals hmain)

/-- The associated primes of the quotient ring are the radicals of any
decomposition of its zero ideal satisfying the residual interface. -/
theorem associatedPrimes_of_decomposition {H : Ideal (S K n)}
    {s : Finset (Ideal (S K n ⧸ H))} (hs : IsDecomposition H s) :
    associatedPrimes (S K n ⧸ H) (S K n ⧸ H) =
      Ideal.radical '' (s : Set (Ideal (S K n ⧸ H))) := by
  classical
  obtain ⟨_, hp, hinf, hd, hirr⟩ := hs
  apply associated_eq_radicals
  refine ⟨hinf, fun _ hQ => (hp _ hQ).1, ?_, ?_⟩
  · simpa only [Function.onFun, Submodule.colon_univ] using hd
  · intro Q hQ hle
    apply hirr Q hQ
    rw [Finset.filter_ne']
    calc
      (s.erase Q).inf id = s.inf id := by
        conv_rhs => rw [← Finset.insert_erase hQ, Finset.inf_insert]
        exact (inf_eq_right.mpr hle).symm
      _ = ⊥ := hinf

theorem quotientPrimaryDecomposition : quotientPrimaryDecompositionType := by
  classical
  intro K _ _ n H hH hproper
  obtain ⟨s, hs, hsinf, hdistinct, hmin, _⟩ := homogeneousPrimaryDecomposition H hH hproper
  let f := Ideal.Quotient.mk H
  let v := s.image (Ideal.map f)
  have hsurj : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hbot : (⊥ : Ideal (S K n ⧸ H)).comap f = H := Ideal.mk_ker
  have hrecover (D : Ideal (S K n)) (hD : D ∈ s) : (D.map f).comap f = D := by
    rw [Ideal.comap_map_of_surjective _ hsurj, hbot, sup_eq_left.mpr]
    rw [← hsinf]
    exact Finset.inf_le hD
  have hprim (D : Ideal (S K n)) (hD : D ∈ s) : (D.map f).IsPrimary := by
    rw [Ideal.isPrimary_iff]
    refine ⟨?_, ?_⟩
    · intro heq
      have hh := hrecover D hD
      rw [heq, Ideal.comap_top] at hh
      exact (Ideal.isPrimary_iff.mp (hs D hD).1).1 hh.symm
    · intro x y hxy
      obtain ⟨a, rfl⟩ := hsurj x
      obtain ⟨b, rfl⟩ := hsurj y
      rw [← map_mul] at hxy
      change a * b ∈ (D.map f).comap f at hxy
      rw [hrecover D hD] at hxy
      have hc := (Ideal.isPrimary_iff.mp (hs D hD).1).2 hxy
      change a ∈ (D.map f).comap f ∨ b ∈ (D.map f).radical.comap f
      rwa [Ideal.comap_radical, hrecover D hD]
  have hv : v.inf id = ⊥ := by
    apply Ideal.comap_injective_of_surjective f hsurj
    rw [Ideal.comap_finsetInf, hbot]
    unfold v
    rw [Finset.inf_image]
    calc
      _ = s.inf id := Finset.inf_congr rfl hrecover
      _ = H := hsinf
  have hrad (D : Ideal (S K n)) (hD : D ∈ s) :
      (D.map f).radical.comap f = D.radical := by
    rw [Ideal.comap_radical, hrecover D hD]
  have hd : (v : Set (Ideal (S K n ⧸ H))).Pairwise
      (fun D D' => D.radical ≠ D'.radical) := by
    intro Q hQ Q' hQ' hne heq
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨D', hD', rfl⟩ := Finset.mem_image.mp hQ'
    apply hdistinct hD hD' (fun he => hne (congrArg (Ideal.map f) he))
    simpa only [hrad D hD, hrad D' hD'] using congrArg (Ideal.comap f) heq
  have hirr : ∀ Q ∈ v, (v.erase Q).inf id ≠ ⊥ := by
    intro Q hQ heq
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hQ
    apply hmin D hD
    have herase : (s.erase D).image (Ideal.map f) = v.erase (D.map f) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_erase, v]
      constructor
      · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
        refine ⟨fun h => hne ?_, x, hx, rfl⟩
        simpa only [hrecover x hx, hrecover D hD] using congrArg (Ideal.comap f) h
      · rintro ⟨hne, x, hx, rfl⟩
        exact ⟨x, ⟨fun h => hne (congrArg (Ideal.map f) h), hx⟩, rfl⟩
    rw [← hbot, ← heq, ← herase, Ideal.comap_finsetInf, Finset.inf_image]
    exact Finset.inf_congr rfl (fun Q hQ => (hrecover Q (Finset.mem_of_mem_erase hQ)).symm)
  have hdecomp : IsDecomposition H v := by
    refine ⟨hH, ?_, hv, hd, ?_⟩
    · intro Q hQ
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hQ
      rw [hrecover D hD]
      exact ⟨hprim D hD, (hs D hD).2⟩
    · simpa only [Finset.filter_ne'] using hirr
  exact ⟨v, hdecomp, associatedPrimes_of_decomposition hdecomp⟩

theorem saturationEqComapP : saturationEqComapPType := by
  classical
  intro K _ n H s hs
  let f := Ideal.Quotient.mk H
  let D := fun Q : Ideal (S K n ⧸ H) => Q.comap f
  have hH : s.inf D = H := by
    change (s.inf fun Q => (id Q).comap f) = H
    rw [← Ideal.comap_finsetInf f s id, hs.2.2.1]
    exact Ideal.mk_ker
  have hchoose (Q : Ideal (S K n ⧸ H)) (hQ : Q ∈ s) :
      Disjoint (Submonoid.powers (t K n) : Set (S K n)) ((D Q).radical : Set (S K n)) ↔
        f (t K n) ∉ Q.radical := by
    rw [Ideal.disjoint_powers_iff_notMem _ (Ideal.radical_isRadical _), ← Ideal.comap_radical]
    rfl
  unfold saturation P
  change ((H.map (algebraMap _ (Localization.Away (t K n)))).comap (algebraMap _ _)) =
    ((s.filter fun Q => f (t K n) ∉ Q.radical).inf id).comap f
  conv_lhs => rw [← hH]
  rw [contraction_finset (Submonoid.powers (t K n)) s D
    (fun Q hQ => (hs.2.1 Q hQ).1.comap f)]
  rw [Ideal.comap_finsetInf]
  congr 1
  exact Finset.filter_congr hchoose

end

end JointGeometry.Primary
