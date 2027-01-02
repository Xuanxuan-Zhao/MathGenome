import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Spin

noncomputable section
namespace IndexGeometry.GEO12.Support

abbrev unitaryConnection := @Spin.Unitary
abbrev cliffordModule := @Spin.CliffordModule
abbrev grading := @Spin.Grading
abbrev contraction := @Spin.contraction
abbrev dirac := @Spin.dirac
abbrev chiralSection := @Spin.ChiralSection
abbrev chiral := @Spin.chiral
abbrev supertrace := @Spin.supertrace
abbrev twist := @Spin.Twist
abbrev twistedDirac := @Spin.twistedDirac
abbrev twistedGamma := @Spin.twistedGamma
abbrev spinor := @Spin.Spinor
abbrev creation := @Spin.creation
abbrev paired := @Spin.paired
abbrev volumeMatrix := @Spin.volumeMatrix
abbrev generator := @Spin.generator
abbrev vectorMatrix := @Spin.vectorMatrix
abbrev reflection := @Spin.reflection
abbrev spinPair := @Spin.SpinPair
abbrev liftElement := @Spin.LiftElement
abbrev frameLift := @Spin.FrameLift
abbrev determinantConnection := @Spin.Determinant
abbrev associatedSpinors := @Spin.Associated
abbrev spinMetric := @Spin.SpinMetric
abbrev spinAction := @Spin.SpinAction
abbrev chirality := @Spin.Chirality
abbrev spinMatrix := @Spin.spinMatrix
abbrev spinConnection := @Spin.SpinConnection

end IndexGeometry.GEO12.Support

namespace IndexGeometry.GEO12.Spin
variable {M : Manifold} {g : RiemannianMetric M} {o : Orientation M} {b : Bool}
  {E : SmoothBundle M ℂ} {P : FrameLift g o b} {f : SpinCoordinates E} {Γ : EndField E}

theorem Chirality.of_dim_ne_zero (hd : M.dim ≠ 0) :
    Chirality P f Γ ↔ Even M.dim ∧ ∀ a x, x ∈ P.U a → ∀ u,
      f a x (Γ x u) = (volumeMatrix M.dim).mulVec (f a x u) := by
  unfold Chirality
  refine and_congr_right fun _ => ⟨?_, ?_⟩ <;> intro h a x hx u <;>
    simpa only [P.oriented a x hx hd, Complex.ofReal_one, one_smul] using h a x hx u

theorem Chirality.apply_of_dim_zero (h : Chirality P f Γ) (hd : M.dim = 0)
    (a x : M) (hx : x ∈ P.U a) (u : E.fiber x) :
    Γ x u = (o.sign x (P.e a x) : ℂ) • u := by
  have hv : volumeMatrix M.dim = 1 := by
    rw [hd]
    simp [volumeMatrix]
  apply (f a x).injective
  rw [h.2 a x hx u, hv, Matrix.one_mulVec, map_smul]

end IndexGeometry.GEO12.Spin
