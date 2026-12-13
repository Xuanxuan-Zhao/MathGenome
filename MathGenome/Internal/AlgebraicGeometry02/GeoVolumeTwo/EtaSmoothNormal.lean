import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSmoothNormal
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Localization.LocalizationLocalization

open TensorProduct PrimeSpectrum
open scoped nonZeroDivisors
namespace GeoVolumeTwo.EtaSmoothNormal
noncomputable section

private lemma field_of_local (S T : Type*) [CommRing S] [IsLocalRing S]
    [CommRing T] [Algebra S T] [IsIntegrallyClosedIn S T]
    [IsArtinianRing T] [IsReduced T] : IsField T := by
  have inj := (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn S T)).1
  have : Nontrivial T := inj.nontrivial
  refine ⟨Nontrivial.exists_pair_ne, mul_comm, fun {x} hx ↦ ?_⟩
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : T)
  replace hy : x ^ n * (x * y - 1) = 0 := by
    rw [mul_sub, sub_eq_zero]
    convert hy using 1
    simp [Nat.succ_eq_add_one, pow_add, mul_assoc]
  have hz : x * (x * y - 1) = 0 := by
    apply IsReduced.eq_zero
    use n + 1
    rw [mul_pow, pow_succ, pow_succ, show x ^ n * x * ((x * y - 1) ^ n * (x * y - 1)) =
      x ^ n * (x * y - 1) * (x * (x * y - 1) ^ n) by ring, hy, zero_mul]
  have he : x * y * (x * y) = x * y := by
    rw [mul_sub, mul_one, sub_eq_zero] at hz
    rw [mul_right_comm, hz]
  have hi : IsIntegral S (x * y) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X,
      Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; norm_num), ?_⟩
    simp [pow_two, he]
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hi
  have haa : a * a = a := inj (by rw [map_mul, ha, he])
  refine ⟨y, ?_⟩
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with h | h
  · have : a = 1 := h.mul_left_cancel (by rw [haa, mul_one])
    rw [← ha, this, map_one]
  · have : a = 0 := h.mul_left_cancel (by rw [sub_mul, one_mul, haa, sub_self, mul_zero])
    rw [this, map_zero] at ha
    simp [← ha, hx] at hz

private lemma generic_inj (A S : Type*) [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Module.Flat A S] :
    Function.Injective (algebraMap S (S ⊗[A] FractionRing A)) := by
  apply IsLocalization.injective _ (M := Algebra.algebraMapSubmonoid S A⁰)
  rintro _ ⟨a, ha, rfl⟩
  rw [mem_nonZeroDivisors_iff_right]
  intro b hb
  rw [mul_comm, ← Algebra.smul_def] at hb
  exact (smul_eq_zero.mp hb).resolve_left (nonZeroDivisors.ne_zero ha)

private lemma generic_closed (A S : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing S] [Algebra A S] [Module.Flat A S]
    (h : Function.Bijective (toIntegralClosure A S (FractionRing A))) :
    IsIntegrallyClosedIn S (S ⊗[A] FractionRing A) := by
  refine isIntegrallyClosedIn_iff.mpr ⟨generic_inj A S, ?_⟩
  intro x hx
  obtain ⟨z, hz⟩ := h.2 ⟨x, hx⟩
  change ∃ y, algebraMap _ _ y = _
  rw [← show (toIntegralClosure A S (FractionRing A) z).val = x from congrArg Subtype.val hz]
  clear hz
  induction z with
  | add a b ha hb =>
    obtain ⟨a', ea⟩ := ha
    obtain ⟨b', eb⟩ := hb
    exact ⟨a' + b', by rw [map_add, ea, eb, map_add]; rfl⟩
  | tmul s a =>
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp a.property
    refine ⟨r • s, ?_⟩
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, TensorProduct.smul_tmul]
    simp [toIntegralClosure, ← hr,
      Algebra.smul_def]

private lemma normal_etale_localization (A B S : Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
    [CommRing S] [IsLocalRing S] [Algebra B S] [Algebra A S] [IsScalarTower A B S]
    (M : Submonoid B) [IsLocalization M S] :
    IsDomain S ∧ IsIntegrallyClosed S := by
  let K := FractionRing A
  have := IsLocalization.flat S M
  have := Module.Flat.trans A B S
  have := Algebra.EssFiniteType.of_isLocalization S M
  have := Algebra.EssFiniteType.comp A B S
  have : Algebra.FormallyUnramified B S := .of_isLocalization M
  have := Algebra.FormallyUnramified.comp A B S
  have : IsIntegrallyClosedIn S (S ⊗[A] K) :=
    generic_closed A S (toIntegralClosure_bijective_of_tower (S := B)
      toIntegralClosure_bijective_of_smooth (toIntegralClosure_bijective_of_isLocalization M))
  have := Algebra.FormallyUnramified.finite_of_free K (K ⊗[A] S)
  have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[A] S)
  have := IsArtinianRing.of_finite K (K ⊗[A] S)
  let e := Algebra.TensorProduct.comm A S K
  have := isReduced_of_injective e e.injective
  have := e.symm.toRingEquiv.isArtinianRing
  have hf := field_of_local S (S ⊗[A] K)
  have := hf.isDomain
  have hinj := generic_inj A S
  have := Function.Injective.isDomain _ hinj
  have : IsFractionRing S (S ⊗[A] K) := by
    apply IsLocalization.of_le (Algebra.algebraMapSubmonoid S A⁰)
    · rintro _ ⟨a, ha, rfl⟩
      rw [mem_nonZeroDivisors_iff_ne_zero]
      exact fun h => nonZeroDivisors.ne_zero ha
        (FaithfulSMul.algebraMap_injective A S (h.trans (map_zero _).symm))
    · intro s hs
      obtain ⟨b, hb⟩ := hf.mul_inv_cancel (fun h => nonZeroDivisors.ne_zero hs
        (hinj (h.trans (map_zero _).symm)))
      exact isUnit_of_dvd_one ⟨b, hb.symm⟩
  exact ⟨inferInstance, (isIntegrallyClosed_iff_isIntegrallyClosedIn (S ⊗[A] K)).mpr inferInstance⟩

private lemma polynomial_normal (A : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) A) := by
  induction n with
  | zero => exact .of_equiv (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm
  | succ n ih => exact .of_equiv (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv

theorem local_normal (A B : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [Algebra A B] [Algebra.Smooth A B] (p : Ideal B) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  obtain ⟨f, hf, n, alg, _, het⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := p)
  have hle : Submonoid.powers f ≤ p.primeCompl := Submonoid.powers_le.mpr hf
  let S := Localization.AtPrime p
  let C := Localization.Away f
  let P := MvPolynomial (Fin n) A
  let := IsLocalization.localizationAlgebraOfSubmonoidLe C S _ _ hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le C S _ _ hle
  have := IsLocalization.isLocalization_of_submonoid_le C S _ _ hle
  have := polynomial_normal A n
  let := Algebra.compHom S (algebraMap P C)
  have : IsScalarTower P C S := IsScalarTower.of_algebraMap_eq' rfl
  exact normal_etale_localization P C S (p.primeCompl.map (algebraMap B C))

private lemma components_localization {B : Type*} [CommRing B] (T : Type*) [CommRing T]
    [Algebra B T] (M : Submonoid B) [IsLocalization M T]
    (hinj : Function.Injective (algebraMap B T)) [IsNoetherianRing T] :
    (irreducibleComponents (PrimeSpectrum B)).Finite ∧
    Set.BijOn (fun C => comap (algebraMap B T) ⁻¹' C)
      (irreducibleComponents (PrimeSpectrum B)) (irreducibleComponents (PrimeSpectrum T)) := by
  have hmin : minimalPrimes B = Ideal.comap (algebraMap B T) '' minimalPrimes T := by
    simpa only [Ideal.comap_bot_of_injective _ hinj] using
      IsLocalization.minimalPrimes_comap M T ⊥
  have pre (J : Ideal T) : comap (algebraMap B T) ⁻¹' zeroLocus (J.comap (algebraMap B T)) =
      zeroLocus J := by
    rw [preimage_comap_zeroLocus, ← zeroLocus_span, ← Ideal.map, IsLocalization.map_under M T]
  rw [← zeroLocus_minimalPrimes, ← zeroLocus_minimalPrimes, hmin]
  refine ⟨((minimalPrimes.finite_of_isNoetherianRing T).image _).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨J,hJ,rfl⟩,rfl⟩
    exact ⟨J,hJ,(pre J).symm⟩
  · rintro _ ⟨_, ⟨I,_,rfl⟩,rfl⟩ _ ⟨_, ⟨J,_,rfl⟩,rfl⟩ e
    simp only [Function.comp_apply, pre] at e
    simp only [Function.comp_apply, ← closure_image_comap_zeroLocus, e]
  · rintro _ ⟨J,hJ,rfl⟩
    exact ⟨_, ⟨_, ⟨J,hJ,rfl⟩, rfl⟩, pre J⟩

private lemma unique_minimal {B : Type*} [CommRing B] (p : Ideal B) [p.IsPrime]
    [IsDomain (Localization.AtPrime p)] (I : Ideal B) (hI : I ∈ minimalPrimes B)
    (hle : I ≤ p) : I = Ideal.under B (⊥ : Ideal (Localization.AtPrime p)) := by
  let T := Localization.AtPrime p
  have hu := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl T hI.1.1
    (Set.disjoint_left.mpr fun _ hx hy => hx (hle hy))
  have hm : I.map (algebraMap B T) ∈ minimalPrimes T := by
    change _ ∈ (⊥ : Ideal T).minimalPrimes
    rw [← Ideal.map_bot (f := algebraMap B T), IsLocalization.minimalPrimes_map p.primeCompl,
      Set.mem_preimage, hu]
    exact hI
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hm
  rw [← hu, hm]

private lemma clopen_components {B : Type*} [CommRing B]
    (hn : ∀ p : Ideal B, ∀ [p.IsPrime], IsDomain (Localization.AtPrime p))
    (hfin : (irreducibleComponents (PrimeSpectrum B)).Finite)
    (C : Set (PrimeSpectrum B)) (hc : C ∈ irreducibleComponents (PrimeSpectrum B)) :
    IsClopen C := by
  refine ⟨isClosed_of_mem_irreducibleComponents C hc, isClosed_compl_iff.mp ?_⟩
  have h : Cᶜ = ⋃₀ (irreducibleComponents (PrimeSpectrum B) \ {C}) := by
    ext x
    constructor
    · intro hx
      exact Set.mem_sUnion.mpr ⟨irreducibleComponent x,
        ⟨irreducibleComponent_mem_irreducibleComponents x,
        fun e => hx ((show irreducibleComponent x = C from e) ▸ mem_irreducibleComponent)⟩,
        mem_irreducibleComponent⟩
    · rintro ⟨D, ⟨hd, hne⟩, hx⟩ hxc
      apply hne
      rw [← zeroLocus_minimalPrimes] at hd hc
      obtain ⟨I,hI,rfl⟩ := hd
      obtain ⟨J,hJ,rfl⟩ := hc
      have := hn x.asIdeal
      have e := (unique_minimal x.asIdeal I hI hx).trans (unique_minimal x.asIdeal J hJ hxc).symm
      subst I
      rfl
  rw [h]
  exact hfin.sdiff.isClosed_sUnion fun D hd => isClosed_of_mem_irreducibleComponents D hd.1

universe u
theorem smoothNormal : Specs.GeoVolumeTwo.EtaSmoothNormal.smoothNormal.{u} := by
  intro A B _ _ _ _ _ _
  have := Algebra.FiniteType.isNoetherianRing (FractionRing A) (FractionRing A ⊗[A] B)
  let e := Algebra.TensorProduct.comm A (FractionRing A) B
  have := isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective
  obtain ⟨hfin,hbij⟩ := components_localization (B ⊗[A] FractionRing A)
    (Algebra.algebraMapSubmonoid B A⁰) (generic_inj A B)
  exact ⟨local_normal A B, hfin, clopen_components (fun p _ => (local_normal A B p).1) hfin, hbij⟩

private lemma components_eq_range {X : Type*} [TopologicalSpace X]
    (h : ∀ C ∈ irreducibleComponents X, IsClopen C) :
    irreducibleComponents X = Set.range (@connectedComponent X _) := by
  have eq (C : Set X) (hc : C ∈ irreducibleComponents X) (x : X) (hx : x ∈ C) :
      connectedComponent x = C :=
    Set.Subset.antisymm ((h C hc).connectedComponent_subset hx)
      ((show IsIrreducible C from hc.1).2.isPreconnected.subset_connectedComponent hx)
  ext C
  constructor
  · intro hc
    obtain ⟨x,hx⟩ := (show IsIrreducible C from hc.1).1
    exact ⟨x, eq C hc x hx⟩
  · rintro ⟨x,rfl⟩
    have hc := irreducibleComponent_mem_irreducibleComponents x
    rw [eq _ hc x mem_irreducibleComponent]
    exact hc

/-- In particular the inverse image gives the connected-component correspondence
used for étale charts and for smooth families with a section. -/
theorem connected_components (A B : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [Algebra A B] [Algebra.Smooth A B] :
    Set.BijOn (fun C => comap (algebraMap B (B ⊗[A] FractionRing A)) ⁻¹' C)
      (Set.range (@connectedComponent (PrimeSpectrum B) _))
      (Set.range (@connectedComponent (PrimeSpectrum (B ⊗[A] FractionRing A)) _)) := by
  obtain ⟨_, _, hc, hb⟩ := smoothNormal A B
  have ht : ∀ C ∈ irreducibleComponents (PrimeSpectrum (B ⊗[A] FractionRing A)), IsClopen C := by
    intro C hC
    obtain ⟨D,hD,rfl⟩ := hb.2.2 hC
    exact (hc D hD).preimage (continuous_comap _)
  rwa [components_eq_range hc, components_eq_range ht] at hb

end
end GeoVolumeTwo.EtaSmoothNormal
