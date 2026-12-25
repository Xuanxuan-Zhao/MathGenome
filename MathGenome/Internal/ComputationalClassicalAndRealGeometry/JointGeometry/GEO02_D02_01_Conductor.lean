import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_01_Conductor
import Mathlib.RingTheory.Finiteness.Ideal

namespace JointGeometry

open scoped BigOperators

universe u v

variable {A : Type u} {K : Type v} [CommRing A] [IsDomain A]
  [Field K] [Algebra A K]

-- The colon by the whole normalization is the annihilator of its quotient by the base image.
private def normalizationConductor (A K : Type*) [CommRing A] [CommRing K]
    [Algebra A K] : Ideal A :=
  (Algebra.linearMap A (integralClosure A K)).range.colon Set.univ

-- Local normality puts every normalization element in the image of the
-- localization. Clearing its denominator gives an element of the base ring.
private theorem exists_denominator_atPrime [IsFractionRing A K]
    (p : Ideal A) [p.IsPrime] (hn : IsIntegrallyClosed (Localization.AtPrime p))
    (y : integralClosure A K) :
    ∃ s : p.primeCompl, ∃ z : A, algebraMap A (integralClosure A K) z = (s : A) • y := by
  let Ap := Localization.AtPrime p
  let f : Ap →+* K :=
    IsLocalization.map K (T := nonZeroDivisors A) (RingHom.id A) p.primeCompl_le_nonZeroDivisors
  let : Algebra Ap K := f.toAlgebra
  have : IsScalarTower A Ap K := IsScalarTower.of_algebraMap_eq' (by
    change algebraMap A K = f.comp (algebraMap A Ap)
    rw [show f.comp (algebraMap A Ap) = (algebraMap A K).comp (RingHom.id A) from
      IsLocalization.map_comp p.primeCompl_le_nonZeroDivisors, RingHom.comp_id])
  have : IsFractionRing Ap K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl Ap K
  have hy : IsIntegral A (y : K) := y.2
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff K).mp hn
    (hy.tower_top (A := Ap))
  obtain ⟨⟨z, s⟩, hzs⟩ := IsLocalization.surj p.primeCompl r
  refine ⟨s, z, Subtype.ext ?_⟩
  have h := congrArg (algebraMap Ap K) hzs
  rw [map_mul, hr, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
  simpa only [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, Algebra.smul_def]
    using h.symm.trans (mul_comm _ _)

private theorem conductor_not_le_of_normal_atPrime [IsFractionRing A K]
    [Module.Finite A (integralClosure A K)] (p : Ideal A) [p.IsPrime]
    (hn : IsIntegrallyClosed (Localization.AtPrime p)) :
    ¬ normalizationConductor A K ≤ p := by
  classical
  let B := integralClosure A K
  let base := (Algebra.linearMap A B).range
  obtain ⟨generators, hgenerators⟩ := Module.Finite.fg_top (R := A) (M := B)
  choose d z hz using exists_denominator_atPrime p hn (K := K)
  let s : p.primeCompl := ∏ y ∈ generators, d y
  have hs : (s : A) ∈ normalizationConductor A K := by
    apply Submodule.mem_colon.mpr
    intro y _
    change (s : A) • y ∈ base
    have hspan : Submodule.span A (↑generators : Set B) ≤ base.comap ((s : A) • LinearMap.id) := by
      apply Submodule.span_le.mpr
      intro b hb
      change (s : A) • b ∈ base
      have hfactor : s = (∏ t ∈ generators.erase b, d t) * d b :=
        (Finset.prod_erase_mul generators d hb).symm
      rw [hfactor, Submonoid.coe_mul, mul_smul, ← hz b]
      exact base.smul_mem _ ⟨z b, rfl⟩
    apply hspan
    rw [hgenerators]
    exact Submodule.mem_top
  exact fun h ↦ s.property (h hs)

/-- A sufficiently high power of a test ideal is contained in the conductor
of a finite normalization. -/
theorem conductorPower (A : Type u) (K : Type v) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Module.Finite A (integralClosure A K)]
    (J : Ideal A)
    (hJ : ∀ (p : Ideal A) [p.IsPrime], ¬ IsIntegrallyClosed (Localization.AtPrime p) → J ≤ p) :
    ∃ n : ℕ, ∀ x ∈ J ^ n, ∀ y : integralClosure A K,
      ∃ z : A, algebraMap A K z = algebraMap A K x * (y : K) := by
  have hradical : J ≤ (normalizationConductor A K).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    intro p hp
    have : p.IsPrime := hp.2
    exact hJ p (fun hn ↦ conductor_not_le_of_normal_atPrime p hn hp.1)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hradical
    ((isNoetherianRing_iff_ideal_fg A).mp inferInstance J)
  refine ⟨n, fun x hx y ↦ ?_⟩
  obtain ⟨z, hz⟩ := Submodule.mem_colon.mp (hn hx) y (Set.mem_univ y)
  refine ⟨z, ?_⟩
  simpa only [Algebra.linearMap_apply, Subalgebra.coe_algebraMap, Subalgebra.coe_mul,
    Algebra.smul_def] using congrArg Subtype.val hz

end JointGeometry
