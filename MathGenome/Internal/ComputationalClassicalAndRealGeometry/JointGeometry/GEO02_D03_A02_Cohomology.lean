import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Cohomology
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_CM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Dimension
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.GradeFromLocalCohomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Batteries.Tactic.OpenPrivate

open CategoryTheory
open CommutativeAlgebraNotes
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors (ExactPair)
open scoped ZeroObject

open private localCohomology_map_smul_id from
  MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.GradeFromLocalCohomology

namespace JointGeometry.GEO02_D03_A02_Cohomology

open JointGeometry.Specs.GEO02_D03_A02_Cohomology

universe u

theorem degreeZeroSections : degreeZeroSectionsType.{u} := by
  intro R _ _ I
  exact ⟨LocalCohomologySequence.degreeZeroIso I⟩

theorem memSupportedSections : memSupportedSectionsType.{u} := by
  intro R _ I M x
  exact mem_idealTorsion I x

theorem scalarAnnihilatesLocalCohomology : scalarAnnihilatesLocalCohomologyType.{u} := by
  intro R _ _ I M q a h
  cases q with
  | negSucc n =>
      have hz : Limits.IsZero ((localCohomology I (.negSucc n)).obj M) := by
        rw [localCohomology_of_neg I _ (Int.negSucc_lt_zero n)]
        exact (Functor.isZero_iff _).mp (Limits.isZero_zero _) M
      let := ModuleCat.isZero_iff_subsingleton.mp hz
      intro x
      exact Subsingleton.elim _ _
  | ofNat n =>
      have hM : a • 𝟙 M = 0 := by
        apply ModuleCat.hom_ext
        ext x
        exact h x
      have hz := localCohomology_map_smul_id I M n a
      let F := idealTorsionFunctor.{u} I
      let P := injectiveResolution M
      have hzero : (F.rightDerived n).map (0 : M ⟶ M) = 0 := by
        rw [F.rightDerived_map_eq n 0 (P := P) (Q := P) 0 (by simp)]
        simp only [Functor.map_zero, Limits.comp_zero, Limits.zero_comp]
      change (F.rightDerived n).map (a • 𝟙 M) = a • 𝟙 ((F.rightDerived n).obj M) at hz
      rw [hM, hzero] at hz
      intro x
      let H := (F.rightDerived n).obj M
      exact (congrArg (fun f : H ⟶ H => f x) hz).symm

/-- Apply the right-hand annihilator, lift the result to the left-hand term,
and then apply the left-hand annihilator. -/
private theorem annihilatorPowersOfExact {R : Type u} [CommRing R]
    {X Y Z : ModuleCat.{u} R} {f : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair f g)
    (t : R) (a b : ℕ) (ha : ∀ x : X, t ^ a • x = 0)
    (hb : ∀ z : Z, t ^ b • z = 0) (y : Y) : t ^ (a + b) • y = 0 := by
  have hg : g (t ^ b • y) = 0 := by
    change g.hom (t ^ b • y) = 0
    rw [map_smul]
    exact hb (g y)
  obtain ⟨x, hx⟩ :=
    (ShortComplex.moduleCat_exact_iff _).mp h.exact (t ^ b • y) hg
  change f.hom x = t ^ b • y at hx
  rw [pow_add, mul_smul, ← hx, ← map_smul, ha, map_zero]

theorem localCohomologyAnnihilatorPowers : localCohomologyAnnihilatorPowersType.{u} := by
  intro R _ _ I S hS q t a b
  have hq := LocalCohomologySequence.exact I hS q
  refine ⟨?_, annihilatorPowersOfExact hq.1 t a b,
    annihilatorPowersOfExact hq.2.1 t a b⟩
  generalize hj : q - 1 = j
  have h : j + 1 = q := by omega
  subst q
  exact annihilatorPowersOfExact (LocalCohomologySequence.exact I hS j).2.2 t a b

theorem localCohomologyEmptySupport : localCohomologyEmptySupportType.{u} := by
  intro R _ _ M q
  apply (Module.support_eq_empty_iff (R := R)).mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h := (localCohomologySupportSubset (⊤ : Ideal R) q M hp).1
  have htop : (⊤ : Ideal R) ≤ p.asIdeal := h
  exact p.isPrime.ne_top (top_le_iff.mp htop)

theorem localCohomologyBelowHeight : localCohomologyBelowHeightType.{u} := by
  intro R _ _ hCM I q hq
  by_cases hI : I = ⊤
  · subst I
    exact localCohomologyEmptySupport (ModuleCat.of R R) q
  let M := ModuleCat.of R R
  apply not_nontrivial_iff_subsingleton.mp
  intro hn
  have hg := grade_eq_inf_localCohomology I M
  change AdvCommAlg.Depth.grade I R =
    ⨅ j : {j : ℕ // Nontrivial ((localCohomology I (j : ℤ)).obj M)}, (j.val : ℕ∞) at hg
  rw [AdvCommAlg.CohenMacaulay.grade_eq_height hCM I hI] at hg
  have hle := iInf_le (fun j : {j : ℕ // Nontrivial ((localCohomology I (j : ℤ)).obj M)} =>
    (j.val : ℕ∞)) ⟨q, hn⟩
  exact (not_le_of_gt hq) (hg.trans_le hle)

theorem polynomialLocalCohomologyBelowCodimension :
    polynomialLocalCohomologyBelowCodimensionType.{u} := by
  intro K _ m
  let R := MvPolynomial (Fin m) K
  dsimp only
  intro I e q he hq
  by_cases hI : I = ⊤
  · subst I
    exact localCohomologyEmptySupport (ModuleCat.of R R) q
  have hd : ringKrullDim R = m := by
    simp [R, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field]
  have hequidim (P : Ideal R) (hP : P ∈ minimalPrimes R) :
      ringKrullDim (R ⧸ P) = m := by
    have hbot : P = ⊥ := by simpa [IsDomain.minimalPrimes_eq_singleton_bot] using hP
    subst P
    exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)).trans hd
  have hh := JointGeometry.GEO02_D03_A02_Dimension.equidimensionalCodimension
    K R I m e hI hd hequidim he
  apply localCohomologyBelowHeight (JointGeometry.polynomialCohenMacaulay K m) I q
  rw [hh]
  exact_mod_cast hq

end JointGeometry.GEO02_D03_A02_Cohomology
