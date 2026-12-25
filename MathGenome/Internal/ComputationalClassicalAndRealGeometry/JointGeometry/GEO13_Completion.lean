import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Completion
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealAffine
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Regrings
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.FlatLocalCohenMacaulay

namespace JointGeometry.Completion

open IsLocalRing
open AdvCommAlg.Normality

universe u

abbrev completedLocalRingAt := @Specs.JointGeometry.Completion.completedLocalRingAt

/-- Normality and the dimension comparisons for completion at a real point. -/
theorem completionAtRealPoint :
    Specs.JointGeometry.Completion.completionAtRealPointType.{u} := by
  intro A _ _ _ _ _ p
  let L := RealAffine.localRingAt p
  let C := completedLocalRingAt p
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℝ A
  let : IsNoetherianRing C :=
    P103.Ch07.CompletedNoetherian.completed_noetherian L (maximalIdeal L)
  have : IsIntegrallyClosed L :=
    isIntegrallyClosed_of_isLocalization L (RealAffine.pointIdeal p).primeCompl
      (RealAffine.pointIdeal p).primeCompl_le_nonZeroDivisors
  have hL : IsNormal L := fun q =>
    ⟨inferInstance, isIntegrallyClosed_of_isLocalization _ q.asIdeal.primeCompl
      q.asIdeal.primeCompl_le_nonZeroDivisors⟩
  have hC : IsNormal C := GeoVolumeTwo.Regrings.normalCompletion L
    (GeoVolumeTwo.Regrings.excellentConsequences L
      (GeoVolumeTwo.Regrings.excellentFieldAlgebra ℝ L)).2.2 hL
  obtain ⟨hDomain, hClosed⟩ := hC ⟨maximalIdeal C, inferInstance⟩
  let e : C ≃ₐ[C] Localization.AtPrime (maximalIdeal C) :=
    IsLocalization.atUnits C (maximalIdeal C).primeCompl fun _ hx =>
      notMem_maximalIdeal.mp hx
  have hDim : ringKrullDim C = ringKrullDim L := by
    have h := AdvCommAlg.CohenMacaulay.completion_dimension L L
    change Module.supportDim C C = Module.supportDim L L at h
    simpa only [Module.supportDim_self_eq_ringKrullDim] using h
  have hCotangent :
      Module.finrank (ResidueField C) (CotangentSpace C) =
        Module.finrank (ResidueField L) (CotangentSpace L) := by
    rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact AdicCompletion.spanFinrank_maximalIdeal_eq
  refine ⟨inferInstance, inferInstance, e.injective.isDomain e.toRingHom,
    IsIntegrallyClosed.of_equiv e.symm.toRingEquiv, hDim, hCotangent, ?_⟩
  intro hRegular
  apply (IsRegularLocalRing.iff_finrank_cotangentSpace (R := L)).mpr
  rw [← hCotangent, ← hDim]
  exact (IsRegularLocalRing.iff_finrank_cotangentSpace (R := C)).mp hRegular

end JointGeometry.Completion
