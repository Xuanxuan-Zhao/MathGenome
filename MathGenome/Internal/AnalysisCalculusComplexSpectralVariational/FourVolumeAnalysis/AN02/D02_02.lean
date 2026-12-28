import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D02_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.FiniteIntegral
import MathGenome.Internal.MultivariableAnalysis.D04.C08.FiniteRepeated

namespace FourVolumeAnalysis.AN02
open D04 JordanRegions FiniteIntegral

theorem repeatedJordan : Specs.FourVolumeAnalysis.AN02.repeatedJordan := by
  intro n m k J P hJ hP r f T hd hc he
  have hex (x : J) : ∀ j ≤ r, ∀ p ∈ P, TimesDifferentiableAt j P (f x) p := by
    intro j
    induction j with
    | zero =>
      intro _ p hp
      exact (pointwise_zero _ _ _).mpr ⟨hP, hp⟩
    | succ j ih =>
      intro hj p hp
      exact (pointwise_succ _ _ _ _).mpr
        ⟨P, hP, hp, Set.Subset.rfl, ih (Nat.le_of_succ_le hj), hd x j hj p hp⟩
  obtain ⟨hi, hcr, hv, _⟩ := FiniteRepeated.finite_repeated hJ hP r f T
    (fun x => hex x r le_rfl) hc he
  have hF := (finite_iff_crOn r P _ hP).mpr hcr
  refine ⟨hi, hF, hF.continuousOn, ?_⟩
  intro j hj p hp
  refine ⟨hv j hj p hp, ?_⟩
  intro ι inst b
  let g := fun x : J => higherDifferential j (f x) p
  have hg : CoordIntegrable b g := by
    intro i
    have heq : g = fun x : J => T j ⟨x, subset_closure x.property⟩ p :=
      funext fun x => (he j hj x p hp).symm
    change RegionIntegrable (fun x => b.repr (g x) i)
    rw [heq]
    by_cases hn : n = 0
    · subst n
      exact region_integrable_zero_dim _ _
    let := Module.Finite.of_basis b
    have ht : Continuous (fun x : closure J => T j x p) :=
      (hc j hj).comp (continuous_id.prodMk (continuous_const (y := (⟨p,hp⟩ : P))))
    exact integrable_continuous_on_closure (Nat.pos_of_ne_zero hn) hJ
      (fun y => b.coord i (T j y p)) ((b.coord i).continuous_of_finiteDimensional.comp ht)
  refine ⟨hg, ?_⟩
  apply ContinuousMultilinearMap.ext
  intro v
  exact (hv j hj p hp v).2.trans
    (((vector (fun x => g x v) hJ).2).symm.trans (multiEval b (standardBasis k) g v hJ hg).2)

end FourVolumeAnalysis.AN02
