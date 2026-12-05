import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TimeDependentEvolution

/-! The total-domain clause of GEO-06 C03.06. -/
namespace Specs.Geo06.CompactSupportEvolutionCompleteness

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.EvolutionData Set

universe u

/-- Each compact time interval admits a common compact set containing the
closed supports in (M) of its time slices. -/
def HasLocallyUniformCompactSupport {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
    {J : Set ℝ} (X : SmoothTimeDependentField B (J ×ˢ (univ : Set M))) : Prop :=
  ∀ a b : ℝ, Icc a b ⊆ J →
    ∃ K : Set M, IsCompact K ∧
      ∀ (s : J), (s : ℝ) ∈ Icc a b →
        sectionSupport (fun p : M => X.val ⟨((s : ℝ), p), s.property, mem_univ p⟩) ⊆ K

/-- The domain of every maximal evolution is the full set of permitted terminal
times, initial times, and states. -/
def maximal_domain_eqType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (B : TangentBundleStructure S)
    (J : Set ℝ), IsOpen J → OrdConnected J →
    ∀ X : SmoothTimeDependentField B (J ×ˢ (univ : Set M)),
      HasLocallyUniformCompactSupport X →
      ∀ F : EvolutionFamily (J ×ˢ (univ : Set M)), IsMaximalFamily X F →
        evolutionDomain F = J ×ˢ (J ×ˢ (univ : Set M))

/-- An intrinsically boundaryless manifold admits the equivalent Euclidean
presentation of the upstream evolution theorem, in which the maximal evolution
of every field with the stated support condition has full domain. -/
def complete_evolution_on_boundarylessType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M), intrinsicBoundary S = ∅ →
    ∃ E : SmoothManifold n .euclidean M,
      IsSmoothMap S E id ∧ IsSmoothMap E S id ∧ Nonempty (TangentBundleStructure E) ∧
      ∀ (B : TangentBundleStructure E)
        (J : Set ℝ), IsOpen J → OrdConnected J →
        ∀ X : SmoothTimeDependentField B (J ×ˢ (univ : Set M)),
          HasLocallyUniformCompactSupport X →
          ∃ F : EvolutionFamily (J ×ˢ (univ : Set M)), IsMaximalFamily X F ∧
            evolutionDomain F = J ×ˢ (J ×ˢ (univ : Set M))

end Specs.Geo06.CompactSupportEvolutionCompleteness
