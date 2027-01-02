import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Heat

noncomputable section
namespace IndexGeometry.GEO12.Support.Heat

abbrev Data := @_root_.IndexGeometry.GEO12.Heat.Data
abbrev L := @_root_.IndexGeometry.GEO12.Heat.L
abbrev Solves := @_root_.IndexGeometry.GEO12.Heat.Solves
abbrev ScalarSolves := @_root_.IndexGeometry.GEO12.Heat.ScalarSolves
abbrev Volume := @_root_.IndexGeometry.GEO12.Heat.Volume
abbrev Kernel := @_root_.IndexGeometry.GEO12.Heat.Kernel
abbrev diagonal := @_root_.IndexGeometry.GEO12.Heat.diagonal
abbrev Acts := @_root_.IndexGeometry.GEO12.Heat.Acts
abbrev ScalarActs := @_root_.IndexGeometry.GEO12.Heat.ScalarActs
abbrev SmoothKernel := @_root_.IndexGeometry.GEO12.Heat.SmoothKernel
abbrev SmoothLimit := @_root_.IndexGeometry.GEO12.Heat.SmoothLimit
abbrev Represents := @_root_.IndexGeometry.GEO12.Heat.Represents
abbrev Presentation := @_root_.IndexGeometry.GEO12.Heat.Presentation
abbrev Graph := @_root_.IndexGeometry.GEO12.Heat.Graph
abbrev Diagonalizes := @_root_.IndexGeometry.GEO12.Heat.Diagonalizes
abbrev Semigroup := @_root_.IndexGeometry.GEO12.Heat.Semigroup
abbrev IsKernel := @_root_.IndexGeometry.GEO12.Heat.IsKernel
abbrev HasTrace := @_root_.IndexGeometry.GEO12.Heat.HasTrace

end IndexGeometry.GEO12.Support.Heat

namespace IndexGeometry.GEO12.Heat
variable {M : Manifold} {E : SmoothBundle M ℂ} {A : Data E} {μ : Volume A.g}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Q : Presentation A μ H} {P : Sobolev.Partition E Set.univ} {T : ℝ → H →L[ℂ] H}

theorem Semigroup.zero_apply (h : Semigroup A μ Q P T) (x : H) : T 0 x = x := by
  obtain ⟨ι, b, e, _, he⟩ := h
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply, b.repr_apply_apply]
  simpa [pairing] using he 0 le_rfl x i

theorem Semigroup.add_apply (h : Semigroup A μ Q P T) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) : T (s + t) x = T s (T t x) := by
  obtain ⟨ι, b, e, _, he⟩ := h
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply, b.repr_apply_apply]
  change pairing _ (b i) = pairing _ (b i)
  rw [he _ (add_nonneg hs ht), he s hs, he t ht, neg_add, add_mul,
    Real.exp_add, Complex.ofReal_mul, mul_assoc]

end IndexGeometry.GEO12.Heat
