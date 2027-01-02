import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Classical

noncomputable section
namespace IndexGeometry.GEO12.Support.Psi

abbrev ClassicalKernel := @_root_.IndexGeometry.GEO12.Psi.ClassicalKernel
abbrev Leading := @_root_.IndexGeometry.GEO12.Psi.Leading
abbrev SmoothKernel := @_root_.IndexGeometry.GEO12.Psi.SmoothKernel
abbrev Presentation := @_root_.IndexGeometry.GEO12.Psi.Presentation
abbrev Acts := @_root_.IndexGeometry.GEO12.Psi.Acts
abbrev Represents := @_root_.IndexGeometry.GEO12.Psi.Represents
abbrev IsClassical := @_root_.IndexGeometry.GEO12.Psi.IsClassical
abbrev PrincipalSymbol := @_root_.IndexGeometry.GEO12.Psi.PrincipalSymbol
abbrev Elliptic := @_root_.IndexGeometry.GEO12.Psi.Elliptic
abbrev Smoothing := @_root_.IndexGeometry.GEO12.Psi.Smoothing
abbrev SmoothRemainder := @_root_.IndexGeometry.GEO12.Psi.SmoothRemainder

end IndexGeometry.GEO12.Support.Psi

open JointExpansions.AN19 TopologicalSpace
namespace IndexGeometry.GEO12.Psi
variable {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
  {m : ℝ} {K : BundleKernel B R}

/-- Recover the actual local quantization, its smooth error and the whole
expansion. Any principal field reads off the zeroth coefficient here. -/
theorem ClassicalKernel.localExpansion (h : ClassicalKernel m K)
    (i : A.Index) (r : Fin p) (s : Fin q) (x : E n) (hx : x ∈ patch A i) :
    ∃ (V : Opens (E n)) (L Q : Kernel V) (a : Sym n) (χ : E n → ℂ) (b : ℕ → Sym n),
      x ∈ V ∧ KernelRestriction (diagonalKernel K i r s) L ∧
      IsAmplitudeKernel (fun z => a (z.1, z.2.2)) Q ∧ IsSmoothingKernel (L - Q) ∧
      ClassicalExpansion V m a χ b ∧
      ∀ f, Leading m K f → ∀ ξ, ξ ≠ 0 → b 0 (x, ξ) = f i (x, ξ) r s := by
  obtain ⟨V, hxV, a, ⟨L, hr, ha, Q, hQ, hs⟩, χ, b, hb⟩ := (h.2 i r s).2 x hx
  refine ⟨V, L, Q, a, χ, b, hxV, hr, hQ, hs, hb, ?_⟩
  intro f hf ξ hξ
  apply (hf.2 i x hx ξ hξ r s _).mp
  exact ⟨V, a, b 0, hxV, ⟨L, hr, ha, Q, hQ, hs⟩,
    ⟨χ, b, hb, fun _ _ _ _ => rfl⟩, rfl⟩

end IndexGeometry.GEO12.Psi
