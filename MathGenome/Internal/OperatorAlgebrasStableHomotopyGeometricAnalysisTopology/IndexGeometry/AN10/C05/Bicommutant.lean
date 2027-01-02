import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Bicommutant
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Topologies

namespace IndexGeometry.AN10.C05
open IndexGeometry.AN10.Star
universe u
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem double_commutant (A : StarSubalgebra ℂ (Operator H)) :
    Set.centralizer (Set.centralizer (A : Set (Operator H))) =
      @closure _ (sot H) (A : Set (Operator H)) ∧
    @closure _ (sot H) (A : Set (Operator H)) =
      @closure _ (wot H) (A : Set (Operator H)) := by
  rw [sot_eq_strong, wot_eq_weak]
  obtain ⟨hsw, hwc⟩ := ExpandedFA.OperatorTopology.double_commutant H A
  exact ⟨(hsw.trans hwc).symm, hsw⟩

theorem commutant_vonNeumann (s : Set (Operator H)) (hs : ∀ T ∈ s, star T ∈ s) :
    ∃ M : StarSubalgebra ℂ (Operator H),
      (M : Set (Operator H)) = Set.centralizer s ∧ isVonNeumann H M := by
  have he : (StarSubalgebra.centralizer ℂ s : Set (Operator H)) = Set.centralizer s := by
    ext T
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff, Set.mem_centralizer_iff]
    exact ⟨fun h g hg => (h g hg).1, fun h g hg => ⟨h g hg, h _ (hs g hg)⟩⟩
  refine ⟨StarSubalgebra.centralizer ℂ s, he, ?_⟩
  change @IsClosed _ (wot H) (StarSubalgebra.centralizer ℂ s : Set (Operator H))
  rw [he, wot_eq_weak]
  exact ExpandedFA.OperatorTopology.weak_closed_centralizer s

theorem isVonNeumann_iff_bicommutant (A : StarSubalgebra ℂ (Operator H)) :
    isVonNeumann H A ↔
      (A : Set (Operator H)) = Set.centralizer (Set.centralizer (A : Set (Operator H))) := by
  obtain ⟨hcs, hsw⟩ := double_commutant H A
  rw [hcs, hsw, eq_comm]
  exact (@closure_eq_iff_isClosed _ (wot H) (A : Set (Operator H))).symm

end IndexGeometry.AN10.C05
