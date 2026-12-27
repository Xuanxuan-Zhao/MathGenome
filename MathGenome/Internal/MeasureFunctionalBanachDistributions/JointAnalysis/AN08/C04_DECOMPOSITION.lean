import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_DECOMPOSITION
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Absorption
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C04_SATURATION
import Mathlib.Topology.Algebra.Module.Equiv.Prod

universe u
namespace JointAnalysis.AN08.Decomposition
variable {𝕜 E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem decompose (sat : Saturation.Spec.ComplementedCopies 𝕜 E)
    (absorb : ∀ Z : Submodule 𝕜 E, Z.ClosedComplemented → Nonempty ((E × Z) ≃L[𝕜] E))
    (Y : Submodule 𝕜 E) (hc : IsClosed (Y : Set E)) (hy : Y.ClosedComplemented)
    (hi : ¬ FiniteDimensional 𝕜 Y) : Nonempty (Y ≃L[𝕜] E) := by
  obtain ⟨W, J, P, hWY, _, _, hr, hp, _⟩ := sat Y hc hi 1 zero_lt_one
  obtain ⟨Q, hQ⟩ := hy
  -- Restrict the projection to Y and split off W.
  let f : Y →L[𝕜] W := (P.comp Y.subtypeL).codRestrict W fun y => by
    rw [← hr]
    exact ⟨y.val, rfl⟩
  let g : W →L[𝕜] Y := W.subtypeL.codRestrict Y fun w => hWY w.property
  have hfg : Function.RightInverse g f := by
    intro w
    apply Subtype.ext
    change P w.val = w.val
    have hw : w.val ∈ LinearMap.range P.toLinearMap := (le_of_eq hr.symm) w.property
    obtain ⟨x, hx⟩ := hw
    change P x = w.val at hx
    rw [← hx, hp]
  let split := ContinuousLinearEquiv.equivOfRightInverse f g hfg
  -- Realize the kernel as a complemented subspace of E via its inclusion.
  let i := Y.subtypeL.comp f.ker.subtypeL
  let r := (f.projKerOfRightInverse g hfg).comp Q
  have hri : Function.LeftInverse r i := by
    intro z
    change f.projKerOfRightInverse g hfg (Q (z.val : E)) = z
    rw [hQ z.val, ContinuousLinearMap.projKerOfRightInverse_apply_idem]
  let k : f.ker ≃L[𝕜] i.range :=
    ContinuousLinearEquiv.equivOfInverse i.rangeRestrict (r.comp i.range.subtypeL)
      hri (by
        rintro ⟨_, z, rfl⟩
        exact Subtype.ext (congrArg i (hri z)))
  obtain ⟨a⟩ := absorb i.range (i.closedComplemented_range_of_leftInverse r hri)
  exact ⟨(split.trans (J.symm.prodCongr k)).trans a⟩

theorem c0Decomposition : Spec.c0Decomposition.{u} := by
  intro 𝕜 _
  exact decompose (Saturation.c0Saturation 𝕜) (Absorption.absorbC0 𝕜)

theorem lpDecomposition : Spec.lpDecomposition.{u} := by
  intro 𝕜 _ p _ hp
  exact decompose (Saturation.lpSaturation 𝕜 p hp) (Absorption.absorbLp 𝕜 p hp)

end JointAnalysis.AN08.Decomposition
