import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGenericIntegral
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaGenericChart
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSpreadAffineIso
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSpreadRegularElement
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
open MvPolynomial
universe u
namespace GeoVolumeTwo.EtaGenericIntegral

variable {R : Type u} [CommRing R] [IsDomain R] {σ : Type} {I : Type u}

/-- A field specialization of the product that is still generic on the base. -/
lemma genericSpecialization {B : Type u} [CommRing B] (f : R →+* B)
    (hf : Function.Injective f) :
    ∃ (L : Type u) (_ : Field L) (g : B →+* L), Function.Injective (g.comp f) := by
  let S := (nonZeroDivisors R).map f
  have hd : Disjoint ((⊥ : Ideal B) : Set B) (S : Set B) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨r, hr, rfl⟩
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hr) (hf ((Ideal.mem_bot.mp hx).trans (map_zero f).symm))
  obtain ⟨p, hp, -, hdis⟩ := Ideal.exists_le_prime_disjoint _ _ hd
  let L := FractionRing (B ⧸ p)
  refine ⟨L, inferInstance, (algebraMap (B ⧸ p) L).comp (Ideal.Quotient.mk p), ?_⟩
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hn
  have hq : Ideal.Quotient.mk p (f r) = 0 :=
    IsFractionRing.injective _ L (hr.trans (map_zero _).symm)
  exact Set.disjoint_left.mp hdis (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hn, rfl⟩

variable {K : I → Type u} [∀ i, Field (K i)]

lemma assemble [Finite σ] (p : ∀ i, MvPolynomial σ (K i)) (d : ℕ)
    (h : ∀ i, (p i).totalDegree ≤ d) :
    ∃ P : MvPolynomial σ (∀ i, K i), ∀ i, map (Pi.evalRingHom K i) P = p i := by
  classical
  let s : Set (σ →₀ ℕ) := {m | ∀ j, m j ≤ d}
  have hs : s.Finite :=
    (Set.Finite.pi' fun _ : σ ↦ Set.finite_le_nat d).preimage DFunLike.coe_injective.injOn
  refine ⟨∑ m ∈ hs.toFinset, monomial m (fun i ↦ (p i).coeff m), ?_⟩
  intro i
  simp only [map_sum, map_monomial, Pi.evalRingHom_apply]
  have hsub : (p i).support ⊆ hs.toFinset := by
    intro m hm
    rw [Set.Finite.mem_toFinset]
    exact (mem_restrictDegree _ _ _).mp
      (restrictTotalDegree_le_restrictDegree σ (K i) d
        ((mem_restrictTotalDegree _ _ _).mpr (h i))) m hm
  exact (Finset.sum_subset hsub (by
    intro m _ hm
    rw [notMem_support_iff.mp hm, map_zero])).symm.trans (as_sum _).symm

lemma exists_nonconstant_coeff {F : Type u} [Field F] {p : MvPolynomial σ F}
    (hp : p ≠ 0) (hu : ¬ IsUnit p) : ∃ m, m ≠ 0 ∧ p.coeff m ≠ 0 := by
  classical
  by_contra! h
  have he : p = C (p.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · simp [hm]
    · simp [coeff_C, Ne.symm hm, h m hm]
  exact hu (he.symm ▸ (isUnit_iff_ne_zero.mpr (show p.coeff 0 ≠ 0 by
    intro hz
    exact hp (he.trans (by rw [hz, map_zero])))).map C)

/-- The nonconstant coefficients jointly generate the unit ideal if they do so
in each factor of a product of fields. -/
lemma nonunit_specialization (P : MvPolynomial σ (∀ i, K i))
    (h : ∀ i, ∃ m, m ≠ 0 ∧ P.coeff m i ≠ 0)
    {L : Type u} [Field L] (g : (∀ i, K i) →+* L) : ¬ IsUnit (map g P) := by
  classical
  choose m hm hn using h
  let b : (σ →₀ ℕ) → ∀ i, K i :=
    fun n i ↦ if n = m i then (P.coeff n i)⁻¹ else 0
  have e : ∑ n ∈ P.support.erase 0, b n * P.coeff n = 1 := by
    funext i
    change Pi.evalRingHom K i (∑ n ∈ P.support.erase 0, b n * P.coeff n) = 1
    rw [map_sum, Finset.sum_eq_single (m i)]
    · simp [b, hn]
    · intro n _ hne
      simp [b, hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_erase.mpr ⟨hm i, mem_support_iff.mpr
        (fun hz ↦ hn i (congrFun hz i))⟩))
  intro hu
  obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have eg := congrArg g e
  rw [map_sum, map_one, Finset.sum_eq_zero] at eg
  · exact zero_ne_one eg
  intro n hn'
  rw [map_mul, ← coeff_map, hc, coeff_C, ite_eq_right (Ne.symm (Finset.mem_erase.mp hn').1), mul_zero]

omit [IsDomain R] in
lemma degree_map_le {F : Type u} [Field F] (f : R →+* F) (P : MvPolynomial σ R) :
    (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_le fun _ hm ↦ le_totalDegree (support_map_subset f P hm)

lemma product_factor [Finite σ] (p : ∀ i, MvPolynomial σ (K i)) (d : ℕ)
    (h : ∀ i, (p i).totalDegree ≤ d) (hn : ∀ i, p i ≠ 0) (hu : ∀ i, ¬ IsUnit (p i)) :
    ∃ P : MvPolynomial σ (∀ i, K i), (∀ i, map (Pi.evalRingHom K i) P = p i) ∧
      ∀ (L : Type u) [Field L] (g : (∀ i, K i) →+* L), ¬ IsUnit (map g P) := by
  obtain ⟨P, hP⟩ := assemble p d h
  refine ⟨P, hP, fun L _ g ↦ nonunit_specialization P (fun i ↦ ?_) g⟩
  obtain ⟨m, hm, he⟩ := exists_nonconstant_coeff (hn i) (hu i)
  rw [← hP i, coeff_map] at he
  exact ⟨m, hm, he⟩

/-- Absolute irreducibility spreads to a principal open. Compare Stacks 37.27.4.
Use a product of bad specializations and a prime lying over zero in place
of a separate parameter scheme for each possible pair of degrees. -/
theorem spread_irreducible [Finite σ] (P : MvPolynomial σ R)
    (h : ∀ (L : Type u) [Field L] (f : R →+* L), Function.Injective f →
      Irreducible (map f P)) :
    ∃ r : R, r ≠ 0 ∧ ∀ (L : Type u) [Field L] (f : R →+* L),
      f r ≠ 0 → Irreducible (map f P) := by
  classical
  have hg := h (FractionRing R) _ (IsFractionRing.injective R _)
  obtain ⟨m, hm, hc⟩ := exists_nonconstant_coeff hg.ne_zero hg.not_isUnit
  rw [coeff_map] at hc
  have h0 : P.coeff m ≠ 0 := fun he ↦ hc (by rw [he, map_zero])
  by_contra! hbad
  let J := {r : R // r ≠ 0}
  have bad (i : J) : ∃ (F : Type u) (_ : Field F) (f : R →+* F)
      (a b : MvPolynomial σ F), f i.val ≠ 0 ∧ map f P = a * b ∧
      a ≠ 0 ∧ b ≠ 0 ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    obtain ⟨F, inst, f, hne, hirr⟩ := hbad (i.val * P.coeff m) (mul_ne_zero i.property h0)
    rw [map_mul, mul_ne_zero_iff] at hne
    have hcoeff : (map f P).coeff m ≠ 0 := by rw [coeff_map]; exact hne.2
    have hp : map f P ≠ 0 := by
      intro he
      exact hcoeff (by simp [he])
    have hu : ¬ IsUnit (map f P) := by
      intro he
      obtain ⟨c, -, he⟩ := isUnit_iff_eq_C_of_isReduced.mp he
      exact hcoeff (by rw [he, coeff_C, ite_eq_right (Ne.symm hm)])
    rw [irreducible_iff, not_and] at hirr
    have hh := hirr hu
    push Not at hh
    obtain ⟨a, b, hab, ha, hb⟩ := hh
    rw [hab, mul_ne_zero_iff] at hp
    exact ⟨F, inst, f, a, b, hne.1, hab, hp.1, hp.2, ha, hb⟩
  choose K inst f a b hf hab ha hb hua hub using bad
  have hd (i : J) : (a i).totalDegree + (b i).totalDegree ≤ P.totalDegree := by
    rw [← totalDegree_mul_of_isDomain (ha i) (hb i), ← hab i]
    exact degree_map_le _ _
  obtain ⟨A, hA, nuA⟩ := product_factor a P.totalDegree
    (fun i ↦ (Nat.le_add_right _ _).trans (hd i)) ha hua
  obtain ⟨B, hB, nuB⟩ := product_factor b P.totalDegree
    (fun i ↦ (Nat.le_add_left _ _).trans (hd i)) hb hub
  let φ := RingHom.pi f
  have hi : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hn
    exact hf ⟨r, hn⟩ (congrFun hr ⟨r, hn⟩)
  have he : map φ P = A * B := by
    ext n i
    have e : map (Pi.evalRingHom K i) (map φ P) = map (Pi.evalRingHom K i) (A * B) := by
      rw [map_map, map_mul, hA, hB]
      exact hab i
    simpa only [coeff_map, Pi.evalRingHom_apply] using congrArg (fun p : MvPolynomial σ (K i) ↦ p.coeff n) e
  obtain ⟨L, instL, g, hinj⟩ := genericSpecialization φ hi
  have hirr := h L _ hinj
  rw [← map_map, he, map_mul] at hirr
  exact (hirr.isUnit_or_isUnit rfl).elim (nuA L g) (nuB L g)

open scoped TensorProduct

omit [IsDomain R] in
lemma hypersurface_domain {n : ℕ} (L : Type u) [Field L] [Algebra R L]
    (P : MvPolynomial (Fin n) R) (h : Irreducible (map (algebraMap R L) P)) :
    IsDomain (L ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span {P})) := by
  have : (Ideal.span {map (algebraMap R L) P}).IsPrime :=
    (Ideal.span_singleton_prime h.ne_zero).mpr h.prime
  exact Function.Injective.isDomain (Chart.tensorModel L P) (Chart.tensorModel L P).injective

omit [IsDomain R] in
lemma away_domain {B : Type u} [CommRing B] [Algebra R B]
    (L : Type u) [Field L] [Algebra R L] (b : B)
    [IsDomain (L ⊗[R] B)] [Nontrivial (L ⊗[R] Localization.Away b)] :
    IsDomain (L ⊗[R] Localization.Away b) := by
  let e := IsLocalization.Away.tensorProductEquivTMulRight R L b (Localization.Away b)
  let c := (1 : L) ⊗ₜ[R] b
  have : Nontrivial (Localization.Away c) := e.injective.nontrivial
  have hc : c ≠ 0 := by
    intro hz
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c
    exact hu.ne_zero (by rw [hz, map_zero])
  have := IsLocalization.Away.isDomain (Localization.Away c) hc
  exact Function.Injective.isDomain e e.injective

variable {A : Type u} [CommRing A] [Algebra R A]

/-- Assembly from the chart, spreading of an isomorphism, and fibrewise
injectivity of localization. The last condition replaces dimension estimates. -/
lemma domain_of_chart {n : ℕ} (P : MvPolynomial (Fin n) R)
    (t : A) (g : MvPolynomial (Fin n) R ⧸ Ideal.span {P})
    (hirr : ∀ (L : Type u) [Field L] (f : R →+* L), Function.Injective f →
      Irreducible (map f P))
    (hiso : ∃ s : R, s ≠ 0 ∧ ∀ (L : Type u) [Field L] [Algebra R L],
      algebraMap R L s ≠ 0 →
      Nonempty ((L ⊗[R] Localization.Away t) ≃ₐ[L] (L ⊗[R] Localization.Away g)))
    (hinj : ∃ s : R, s ≠ 0 ∧ ∀ (L : Type u) [Field L] [Algebra R L],
      algebraMap R L s ≠ 0 → Nontrivial (L ⊗[R] A) ∧
      Function.Injective (Algebra.TensorProduct.map (AlgHom.id L L)
        (IsScalarTower.toAlgHom R A (Localization.Away t)))) :
    ∃ r : R, r ≠ 0 ∧ ∀ (L : Type u) [Field L] [Algebra R L],
      algebraMap R L r ≠ 0 → IsDomain (L ⊗[R] A) := by
  obtain ⟨r, hr, hP⟩ := spread_irreducible P hirr
  obtain ⟨s, hs, he⟩ := hiso
  obtain ⟨u, hu, hi⟩ := hinj
  refine ⟨r * s * u, mul_ne_zero (mul_ne_zero hr hs) hu, fun L _ _ h ↦ ?_⟩
  simp only [map_mul, mul_ne_zero_iff] at h
  obtain ⟨e⟩ := he L h.1.2
  obtain ⟨hnt, hj⟩ := hi L h.2
  have := hypersurface_domain L P (hP L _ h.1.1)
  let j := Algebra.TensorProduct.map (AlgHom.id L L)
    (IsScalarTower.toAlgHom R A (Localization.Away t))
  have hcomp : Function.Injective (e.toAlgHom.comp j) := e.injective.comp hj
  have := hcomp.nontrivial
  have := away_domain (R := R) L g
  exact Function.Injective.isDomain _ hcomp

/-- Geometric integrality of the generic fibre of a smooth affine family
over a Noetherian domain persists over a dense principal open. -/
theorem genericIntegral (R A : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A]
    (h : ∀ (K : Type u) [Field K] [Algebra R K],
      Function.Injective (algebraMap R K) → IsDomain (K ⊗[R] A)) :
    ∃ r : R, r ≠ 0 ∧ ∀ (K : Type u) [Field K] [Algebra R K],
      algebraMap R K r ≠ 0 → IsDomain (K ⊗[R] A) := by
  obtain ⟨n, P, t, g, ht, hirr, e⟩ := etaGenericChart R A h
  have : IsDomain (FractionRing R ⊗[R] A) :=
    h (FractionRing R) (IsFractionRing.injective R _)
  exact domain_of_chart P t g hirr
    (etaSpreadAffineIso R (Localization.Away t) (Localization.Away g) e)
    (spreadRegularElement R A t ht)

end GeoVolumeTwo.EtaGenericIntegral
