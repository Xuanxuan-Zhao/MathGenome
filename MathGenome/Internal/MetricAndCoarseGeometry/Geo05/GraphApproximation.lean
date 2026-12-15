import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Coarse
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.NetConnectivity
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.NetLocalFinite

open scoped NNReal

namespace Geo05

universe u

/-- The threshold graph of a maximal separated set gives a quasi-isometric
model of the geodesic space. Its vertices have finite degree when the space is proper. -/
theorem maximalSeparated_graphApproximation
    {X : Type u} [MetricSpace X] [Nonempty X] {r : ℝ} {V : Set X}
    (hX : Geodesic X) (hr : 0 < r) (hV : IsMaximalSeparated r V) :
    IsNet ⟨r, hr.le⟩ Set.univ V ∧
      ∃ hconn : (netGraph r V).Connected,
        letI := netGraphMetric r V hconn
        IsQuasiIsometry (netGraphInclusion (r := r) (V := V)) ∧
        IsQuasiIsometricEmbeddingWith (max 1 (max (3 * r) (1 / r))) r
          (netGraphInclusion (r := r) (V := V)) ∧
        IsDenseWithin ⟨r, hr.le⟩ Set.univ
          (Set.range (netGraphInclusion (r := r) (V := V))) ∧
        (∀ [ProperSpace X], ∀ v : V, ((netGraph r V).neighborSet v).Finite) := by
  have hnet := maximalSeparated_isNet hr hV
  have hr' : (0 : ℝ≥0) < ⟨r, hr.le⟩ := hr
  have hconn : (netGraph r V).Connected := netGraph_connected hX hr' hnet
  refine ⟨hnet, hconn, ?_⟩
  let _ : MetricSpace (NetGraphVertex r V) := netGraphMetric r V hconn
  let lam : ℝ := max 1 (max (3 * r) (1 / r))
  let inclusion := netGraphInclusion (r := r) (V := V)
  have hlam : 1 ≤ lam := le_max_left _ _
  have hupper : 3 * r ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
  have hlower : lam⁻¹ ≤ r :=
    (inv_le_comm₀ (zero_lt_one.trans_le hlam) hr).mpr
      (by simpa only [lam, one_div] using
        (le_max_right (3 * r) (1 / r)).trans (le_max_right 1 (max (3 * r) (1 / r))))
  have hembedding : IsQuasiIsometricEmbeddingWith lam r inclusion := by
    refine ⟨hlam, hr.le, fun v w => ⟨?_, ?_⟩⟩
    · calc
        lam⁻¹ * dist v w - r ≤ r * dist v w - r :=
          sub_le_sub_right (mul_le_mul_of_nonneg_right hlower dist_nonneg) r
        _ = r * (dist v w - 1) := by rw [mul_sub, mul_one]
        _ ≤ dist (inclusion v) (inclusion w) :=
          mul_netGraphDist_sub_one_le_dist hX hr' hnet v.vertex w.vertex
    · calc
        dist (inclusion v) (inclusion w) ≤ 3 * r * dist v w :=
          dist_le_three_mul_netGraphDist hconn v.vertex w.vertex
        _ ≤ lam * dist v w := mul_le_mul_of_nonneg_right hupper dist_nonneg
        _ ≤ lam * dist v w + r := le_add_of_nonneg_right hr.le
  have hdense : IsDenseWithin ⟨r, hr.le⟩ Set.univ (Set.range inclusion) := by
    apply isDenseWithin_iff.mpr
    intro x hx
    obtain ⟨v, hv, hdist⟩ := isDenseWithin_iff.mp hnet.2 x hx
    exact ⟨v, ⟨⟨⟨v, hv⟩⟩, rfl⟩, hdist⟩
  exact ⟨⟨⟨lam, r, hembedding⟩, ⟨⟨r, hr.le⟩, hdense⟩⟩, hembedding, hdense,
    fun [ProperSpace X] v => netGraph_finite_neighborSet hr hV.1 v⟩

end Geo05
