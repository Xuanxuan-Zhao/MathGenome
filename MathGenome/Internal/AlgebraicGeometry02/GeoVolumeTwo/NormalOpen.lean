import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.NormalOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Regrings
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.CoefficientRings.CompleteRegularPowerSeries
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularLocalLocalization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

namespace GeoVolumeTwo.NormalOpen
open PrimeSpectrum CommutativeAlgebraNotes.Excellence IsLocalRing
universe u v
variable {C : Type v} [CommRing C] [IsDomain C]

theorem normal_generization (q p : Ideal C) [q.IsPrime] [p.IsPrime] (h : q ≤ p)
    [IsIntegrallyClosed (Localization.AtPrime p)] :
    IsIntegrallyClosed (Localization.AtPrime q) := by
  let S := Localization.AtPrime p
  let T := Localization.AtPrime q
  have hs : p.primeCompl ≤ q.primeCompl := fun _ hx hy => hx (h hy)
  let : Algebra S T :=
    IsLocalization.localizationAlgebraOfSubmonoidLe S T _ _ hs
  have : IsScalarTower C S T :=
    IsLocalization.localization_isScalarTower_of_submonoid_le S T _ _ hs
  have := IsLocalization.isLocalization_of_submonoid_le S T _ _ hs
  apply isIntegrallyClosed_of_isLocalization T (q.primeCompl.map (algebraMap C S))
  exact Submonoid.map_le_iff_le_comap.mpr (q.primeCompl_le_nonZeroDivisors.trans
    (IsLocalization.nonZeroDivisors_le_comap p.primeCompl S))

variable [IsNoetherianRing C]

theorem regular_normal (p : Ideal C) [p.IsPrime] [IsRegularLocalRing (Localization.AtPrime p)] :
    IsIntegrallyClosed (Localization.AtPrime p) := by
  apply (RegDepth.normal_iff_integrallyClosed _).mp
  exact RegDepth.normal_of_regular _ fun q =>
    AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime _ q.asIdeal

theorem regular_of_normal_below (hd : ringKrullDim C ≤ 2)
    (q p : Ideal C) [q.IsPrime] [p.IsPrime] (h : q < p)
    (hn : IsIntegrallyClosed (Localization.AtPrime q)) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have hp : p.height ≤ 2 := by
    apply WithBot.coe_le_coe.mp
    exact (Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top' (I := p))).trans hd
  have hq : q.height + 1 ≤ 2 := (Ideal.height_add_one_le_of_lt_of_isPrime h).trans hp
  by_cases hz : q = ⊥
  · let : Field (Localization.AtPrime q) := IsField.toField <| by
      simp [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal, hz]
    infer_instance
  have he : q.height = 1 := by
    have hne := mt (Ideal.height_eq_zero_iff_eq_bot (I := q)).mp hz
    exact le_antisymm ((ENat.add_le_add_iff_right (by simp : (1 : ENat) ≠ ⊤)).mp hq)
      (Order.one_le_iff_ne_zero.mpr hne)
  apply (RegDepth.dimensionOne _ ?_).1.mp hn
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q, he]
  rfl

/-- In dimension at most two the nonnormal locus is the union of the
singular components whose generic points are nonnormal. -/
theorem of_open_regular (hd : ringKrullDim C ≤ 2) (ho : IsOpen (regularLocus C)) :
    IsOpen {p : PrimeSpectrum C | IsIntegrallyClosed (Localization.AtPrime p.asIdeal)} := by
  let I := vanishingIdeal (regularLocus C)ᶜ
  have hI : zeroLocus (I : Set C) = (regularLocus C)ᶜ :=
    (zeroLocus_vanishingIdeal_eq_closure _).trans ho.isClosed_compl.closure_eq
  let bad : Set (Ideal C) := {q | q ∈ I.minimalPrimes ∧
    ∃ _ : q.IsPrime, ¬ IsIntegrallyClosed (Localization.AtPrime q)}
  have hf : bad.Finite := (I.finite_minimalPrimes_of_isNoetherianRing C).subset fun _ h => h.1
  apply isClosed_compl_iff.mp
  suffices {p : PrimeSpectrum C | IsIntegrallyClosed (Localization.AtPrime p.asIdeal)}ᶜ =
      ⋃ q ∈ bad, zeroLocus (q : Set C) by
    rw [this]
    exact hf.isClosed_biUnion fun q _ => isClosed_zeroLocus _
  ext p
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, mem_zeroLocus,
    SetLike.coe_subset_coe]
  constructor
  · intro hp
    have hs : p ∈ (regularLocus C)ᶜ := fun hr => hp (by
      have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := hr
      exact regular_normal _)
    rw [← hI, mem_zeroLocus, SetLike.coe_subset_coe] at hs
    obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le hs
    have hprime := hq.isPrime
    refine ⟨q, ⟨hq, hprime, ?_⟩, hle⟩
    intro hn
    rcases hle.eq_or_lt with he | hlt
    · subst q
      exact hp hn
    · have hs' : (⟨q, hprime⟩ : PrimeSpectrum C) ∈ (regularLocus C)ᶜ := by
        rw [← hI, mem_zeroLocus, SetLike.coe_subset_coe]
        exact hq.1.2
      exact hs' (regular_of_normal_below hd q _ hlt hn)
  · rintro ⟨q, ⟨_, hprime, hbad⟩, hle⟩ hp
    exact hbad (normal_generization q _ hle)

theorem fieldBase (k : Type u) (C : Type v) [Field k] [CommRing C] [IsDomain C]
    [Algebra k C] [Algebra.EssFiniteType k C] (hd : ringKrullDim C ≤ 2) :
    IsOpen {p : PrimeSpectrum C | IsIntegrallyClosed (Localization.AtPrime p.asIdeal)} := by
  have := Algebra.EssFiniteType.isNoetherianRing k C
  exact of_open_regular hd
    (Regrings.excellentConsequences C (Regrings.excellentFieldAlgebra k C)).2.1

theorem seriesBase (k : Type u) (C : Type v) [Field k] [CommRing C] [IsDomain C]
    [Algebra (MvPowerSeries (Fin 2) k) C] [Algebra.EssFiniteType (MvPowerSeries (Fin 2) k) C]
    (hd : ringKrullDim C ≤ 2) :
    IsOpen {p : PrimeSpectrum C | IsIntegrallyClosed (Localization.AtPrime p.asIdeal)} := by
  have := Algebra.EssFiniteType.isNoetherianRing (MvPowerSeries (Fin 2) k) C
  have : IsAdicComplete (maximalIdeal k) k := by
    rw [maximalIdeal_eq_bot]
    infer_instance
  have := CommutativeAlgebraNotes.CompleteRegularPowerSeries.isAdicComplete (D := k) 2
  exact of_open_regular hd (Regrings.excellentConsequences C
    (Regrings.excellentCompleteAlgebra (MvPowerSeries (Fin 2) k) C)).2.1

end GeoVolumeTwo.NormalOpen
