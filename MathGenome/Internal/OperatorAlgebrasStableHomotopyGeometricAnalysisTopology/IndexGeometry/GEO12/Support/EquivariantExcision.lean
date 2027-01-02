import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantExcision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSeamSmoothing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantClosedSeamIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSeamGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantPatchComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantExtensionComparison

noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open scoped _root_.Manifold ContDiff

namespace Relative
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}

/-- Allow an extension of any representative of the relative homotopy class.
This includes the smoothed representative produced by gluing. -/
private def ambientValues (p : Seam a b) : Set (G → ℂ → ℤ) :=
  {k | ∃ r : Seam a b, Path p r ∧
    ∃ (M : Manifold) (_ : MulAction G M) (_ : ContMDiffSMul I M.model ∞ G M),
      Closed M ∧ ∃ i : D01_02.Inclusion U M, (∀ (g : G) x, i.f (g • x) = g • i.f x) ∧
      ∃ (S R : Psi.Summand M) (c : SummandAction (G := G) I S)
        (e : SummandAction (G := G) I R) (q : Seam c e),
        Nonempty (Extension i r q) ∧ ClosedValue q k}

private lemma closed_mem {p : Seam a b} (hu : Closed U) {k : G → ℂ → ℤ}
    (hk : ClosedValue p k) : k ∈ ambientValues p := by
  obtain ⟨i, _, hi, ext⟩ := identityExtension p
  exact ⟨p, Path.refl p, U, inferInstance, inferInstance, hu, i, hi, D, T, a, b, p, ext, hk⟩

/-- The assignment is total. The zero branch is unused whenever there is
an equivariant open inclusion into a closed model. -/
private def selectIndex (values : Set (G → ℂ → ℤ)) : G → ℂ → ℤ := by
  classical
  exact if h : values.Nonempty then h.some else 0

private def ambientIndex (p : Seam a b) : G → ℂ → ℤ :=
  selectIndex (ambientValues p)

private lemma ambientIndex_path {p q : Seam a b} (h : Path p q) :
    ambientIndex p = ambientIndex q := by
  have eq : ambientValues p = ambientValues q := by
    apply Set.Subset.antisymm
    · rintro k ⟨r, pr, w⟩
      exact ⟨r, h.symm.trans pr, w⟩
    · rintro k ⟨r, qr, w⟩
      exact ⟨r, h.trans qr, w⟩
  exact congrArg selectIndex eq

end Relative
open Relative

/-- Equivariant excision for compactly supported relative symbols, with the
index computed on every closed model by all equivariant quantizations. -/
theorem geometricExcision : Spec.geometricExcision := by
  intro cut split bundle add unit strong path ci L H G ι _ _ _ I _ _ _ _ _ _ _ _ ρ hc hm inj
  have agrees {U : Manifold} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
      {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
      {b : SummandAction (G := G) I T} {p : Seam a b} {k : G → ℂ → ℤ}
      (hk : k ∈ ambientValues p) : ambientIndex p = k := by
    have ne : (ambientValues p).Nonempty := ⟨k, hk⟩
    rw [ambientIndex, selectIndex, dite_eq_left ne]
    obtain ⟨r, pr, M, _, _, hM, i, hi, A, B, α, β, q, ⟨e⟩, v⟩ := ne.some_mem
    obtain ⟨s, ps, N, _, _, hN, j, hj, C, E, γ, δ, t, ⟨f⟩, w⟩ := hk
    exact extensionComparison cut split bundle add unit strong path ci I ρ hc hm inj
      r s (pr.symm.trans ps) hM hN i j hi hj q t e f _ _ v w
  refine ⟨fun p => ambientIndex p, ?_⟩
  intro U _ _ D T a b p
  refine ⟨fun _ h => ambientIndex_path h, ?_, ?_⟩
  · intro hu hp
    obtain ⟨k, hk, _⟩ := closedValueUnique cut unit strong path ci hu p
    change Computes p (ambientIndex p)
    rw [agrees (closed_mem hu hk)]
    exact (closedValueComputes cut unit strong path ci hu p hp k).mp hk
  · intro M _ _ i hM hi
    constructor
    · intro S R c e q ext
      obtain ⟨k, hk, _⟩ := closedValueUnique cut unit strong path ci hM q
      have h : k ∈ ambientValues p :=
        ⟨p, Relative.Path.refl p, M, inferInstance, inferInstance, hM, i, hi, S, R, c, e, q, ext, hk⟩
      exact (agrees h).trans (agrees (closed_mem hM hk)).symm
    · obtain ⟨r, S, R, c, e, q, pr, fr, ext, fq, hq⟩ :=
        seamGluing cut split I ρ hc hm inj p i hM hi
      obtain ⟨d, ν, spaces⟩ := commonDensity (G := G) unit hM I
      obtain ⟨k, hk, _⟩ := closedIndex unit strong path ci hM q hq
      have h : k ∈ ambientValues p :=
        ⟨r, pr, M, inferInstance, inferInstance, hM, i, hi, S, R, c, e, q, ext,
          q, Relative.Path.refl q, hq, hk⟩
      refine ⟨r, S, R, c, e, q, pr, fr, ext, fq, hq, ⟨d, ν, spaces S c, spaces R e⟩, ?_⟩
      change Computes q (ambientIndex p)
      rw [agrees h]
      exact hk

end IndexGeometry.GEO12.Equivariant
