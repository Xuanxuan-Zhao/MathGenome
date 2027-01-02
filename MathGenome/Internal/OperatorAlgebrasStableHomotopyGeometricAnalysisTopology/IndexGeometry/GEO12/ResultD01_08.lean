import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_08
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.C0519
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.EulerPoincare
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.LocalSigned

noncomputable section
namespace IndexGeometry.GEO12.D01_08
open Set Topology P202.Cellular P202Specs.EulerPoincare
open SmoothManifolds.LocalIntegrationData SmoothManifolds.FormPullbackData
universe u

theorem positiveProof : positive.{u} :=
  Geo0702.Euler.C0519.chernGaussBonnet.{u}

private def pointCells (M : Type u) [TopologicalSpace M] : CellStructure M where
  Cell
    | 0 => M
    | _+1 => PEmpty
  characteristic
    | 0, x => ContinuousMap.const _ x
    | _+1, x => PEmpty.elim x

private theorem discreteEuler (M : Type u) [TopologicalSpace M] [DiscreteTopology M]
    [Finite M] : ∃ hQ : HomologyFiniteType ℚ M, topologicalEuler M hQ = Nat.card M := by
  classical
  let := pointCells M
  have hz : ∀ n : ℕ, 1 ≤ n → IsEmpty (Cell M n) := by
    rintro (_|n) h
    · omega
    · exact (inferInstance : IsEmpty PEmpty)
  let inc : M → Σ n, Cell M n := fun x => ⟨0,x⟩
  have hs : Function.Surjective inc := by
    rintro ⟨(_|n),x⟩
    · exact ⟨x,rfl⟩
    · exact (hz _ (Nat.succ_pos n)).elim x
  have ho (x : M) : openCell M 0 x = {x} := by
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      rfl
    · rintro rfl
      exact ⟨⟨0, Metric.mem_ball_self one_pos⟩,rfl⟩
  let : CWStructure M := by
    refine P202.Topology.cwStructureOfWeak ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (_|n) x
      · exact IsEmbedding.of_subsingleton _
      · exact (hz _ (Nat.succ_pos n)).elim x
    · intro i _ j _ hij
      obtain ⟨x,rfl⟩ := hs i
      obtain ⟨y,rfl⟩ := hs j
      change Disjoint (openCell M 0 x) (openCell M 0 y)
      rw [ho, ho, Set.disjoint_singleton]
      exact fun h => hij (congrArg inc h)
    · apply eq_univ_of_forall
      intro x
      exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨x, by rw [ho]; exact mem_singleton x⟩⟩
    · rintro (_|n) x
      · intro v _
        have h := Metric.mem_sphere.mp v.property
        rw [Subsingleton.elim v.val 0, dist_self] at h
        exact (zero_ne_one h).elim
      · exact (hz _ (Nat.succ_pos n)).elim x
    · intro n x
      cases n with
      | succ n => exact (hz _ (Nat.succ_pos n)).elim x
      | zero =>
        refine ⟨{inc x}, ?_⟩
        rintro z ⟨v,rfl⟩
        refine mem_iUnion₂.mpr ⟨inc x, Finset.mem_singleton_self _, ?_⟩
        exact ⟨⟨0, Metric.mem_ball_self one_pos⟩,rfl⟩
    · intro B
      exact ⟨fun h n c => h.preimage (characteristic M n c).continuous,
        fun _ => isClosed_discrete _⟩
  exact P202.Homology.EulerPoincare.zeroDimensionalFormula M (Finite.of_surjective inc hs) hz

theorem pointsProof : points.{u} := by
  intro M _ S o h
  let := SmoothManifolds.LocalIntegrationResults.zero_manifold_discrete S
  let : Finite M := Set.finite_univ_iff.mp h.1.finite_of_discrete
  let := Fintype.ofFinite M
  obtain ⟨hQ,he⟩ := discreteEuler M
  refine ⟨hQ, ?_⟩
  have hp (x : M) : zeroSign o x * zeroCoefficient (scalarField S (zeroSign o)) x = 1 := by
    unfold zeroCoefficient scalarField
    rw [LinearEquiv.apply_symm_apply]
    unfold zeroSign
    split <;> norm_num
  rw [he, zeroIntegral, finsum_eq_sum_of_fintype]
  simp [hp, Nat.card_eq_fintype_card]

end IndexGeometry.GEO12.D01_08
