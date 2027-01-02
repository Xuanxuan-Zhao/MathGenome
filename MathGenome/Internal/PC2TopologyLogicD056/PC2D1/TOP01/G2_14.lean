import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_14
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.SeparateDense
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.SeparateOpen

namespace PC2D1.TOP01

/-- The complete space of continuous maps has an open dense set of maps
separating pairs at each prescribed positive distance scale. -/
theorem smallFibers (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ) (hd : DimValue.DimLE X n) :
    CompleteSpace C(X, EuclideanSpace ℝ (Fin (2 * n + 1))) ∧
    ∀ (e : ℝ) (he : 0 < e), IsOpen (Sep X n e he) ∧ Dense (Sep X n e he) := by
  refine ⟨inferInstance, fun e he => ⟨isOpen_sep X n e he, Metric.dense_iff.mpr ?_⟩⟩
  intro f η hη
  obtain ⟨g, hg, hdist⟩ := separateDense X n hd e he f η hη
  refine ⟨g, Metric.mem_ball.mpr ?_, hg⟩
  rw [dist_comm]
  exact hdist.trans_lt (by linarith)

end PC2D1.TOP01
