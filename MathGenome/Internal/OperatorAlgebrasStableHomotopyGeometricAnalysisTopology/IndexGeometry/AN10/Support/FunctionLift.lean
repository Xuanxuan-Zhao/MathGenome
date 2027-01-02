import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Analysis.CStarAlgebra.Spectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FunctionLift
import Mathlib.Topology.Semicontinuity.Michael
import Mathlib.Analysis.Normed.Operator.Banach

namespace IndexGeometry.AN10.FunctionLift
open scoped CStarAlgebra
open MatrixNorm.Spec (Mat)
universe u v w

private theorem section_exists {A : Type u} {B : Type v}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (π : A →⋆ₙₐ[ℂ] B) (hp : Function.Surjective π) :
    ∃ s : B → A, Continuous s ∧ ∀ b, π (s b) = b := by
  have hc : Continuous π := map_continuous π
  let L : A →L[ℂ] B := ⟨(π : A →ₗ[ℂ] B), hc⟩
  have ho : IsOpenMap π := L.isOpenMap hp
  let F : B → Set A := fun b => π ⁻¹' {b}
  have hf : LowerHemicontinuous F := by
    apply lowerHemicontinuous_iff_isOpen_inter_nonempty.mpr
    intro U hU
    have eq : {b | (F b ∩ U).Nonempty} = π '' U := by
      ext b
      exact ⟨fun ⟨a, ha, hu⟩ => ⟨a, hu, ha⟩, fun ⟨a, hu, ha⟩ => ⟨a, ha, hu⟩⟩
    rw [eq]
    exact ho U hU
  exact hf.exists_continuous_selection hp
    (fun b => (convex_singleton b).linear_preimage (L.toLinearMap.restrictScalars ℝ))
    (fun _ => isClosed_singleton.preimage hc)

theorem lifts : Spec.Lifts.{u,v,w} := by
  intro A B _ _ π hp X _ _ f hf
  obtain ⟨s, hs, hπ⟩ := section_exists π hp
  let t : B → A := fun b => s b - s 0
  have ht : Continuous t := hs.sub continuous_const
  have hpt (b : B) : π (t b) = b := by simp [t, hπ]
  refine ⟨fun x => (⅟2 : ℂ) • (t (f x) + star (t (star (f x)))), ?_, ?_, ?_, ?_⟩
  · exact continuous_const.smul ((ht.comp hf).add (ht.comp hf.star).star)
  · intro x
    rw [map_smul, map_add, map_star, hpt, hpt, star_star, smul_add,
      invOf_two_smul_add_invOf_two_smul]
  · intro x hx
    simp [hx, t]
  · intro x hx
    simp only [hx.star_eq, IsSelfAdjoint, star_smul, star_add, star_star, invOf_eq_inv, star_inv₀, star_ofNat]
    rw [add_comm]

theorem matrixLifts : Spec.MatrixLifts.{u,v,w} := by
  intro A B _ _ π hp n X _ _ f hf
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  apply lifts (Mat n A) (Mat n B) (CStarMatrix.mapₙₐ π) _ X f hf
  intro M
  choose a ha using fun i j => hp (M i j)
  exact ⟨CStarMatrix.ofMatrix (Matrix.of a), CStarMatrix.ext ha⟩

end IndexGeometry.AN10.FunctionLift
