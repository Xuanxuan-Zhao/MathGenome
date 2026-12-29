import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_SMOOTH_GRAPH
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.StationaryHigherDerivatives

open scoped NNReal ContDiff
namespace A056.StationaryGraph
variable {m : ℕ} {D : Disk m} {u : E m → ℝ} {σ β : ℝ≥0}

/-- Apply the homogeneous linear estimate to each coordinate derivative
on interior disks, then reassemble the derivative of the height function. -/
theorem firstGain (hb : 0 < β) (hlt : β < σ) (hs : σ < 1)
    (hu : D.LocalHolder 1 σ u) (hw : WeakEquation D u) :
    D.LocalHolder 2 β u := by
  have hc : ContDiffOn ℝ 1 u D.domain := by simpa using hu.1
  have hA := lh_matrix (n := 0) hs.le hu
  apply lh_rebuild (n := 1) (hlt.trans hs).le ((lh_succ (n := 0)).mp hu).1
  intro i
  have hp := (lh_partial (n := 0) hs.le hu i).1.continuousOn
  apply lh_local
  intro B hB
  obtain ⟨v,hv,hsol⟩ := linearization D u hc hw i B hB
  obtain ⟨K,hK⟩ := (lh_zero.mp hA).2 B hB
  have hz : HolderOnWith 1 σ (0 : E m → E m) B.domain :=
    HolderWith.zero.holderOnWith _
  exact graph_linear_gain hb hlt hs
    (fun x hx => hc.contDiffAt (Metric.isOpen_ball.mem_nhds (hB hx)))
    (hp.mono (subset_closure.trans hB)) hK hz hv hsol

private lemma initialExponent (hs : 0 < σ) (hu : D.LocalHolder 1 σ u) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ < 1 ∧ D.LocalHolder 1 ρ u := by
  obtain ⟨ρ,hρ,hr⟩ := exists_between (lt_min hs zero_lt_one)
  refine ⟨ρ,hρ,(lt_min_iff.mp hr).2,hu.1,?_⟩
  intro B hB
  obtain ⟨C,hC⟩ := hu.2 B hB
  have hfin : Metric.ediam B.domain ≠ ⊤ := Metric.isBounded_ball.ediam_ne_top
  have bound : ∀ x ∈ B.domain, ∀ y ∈ B.domain,
      edist x y ≤ ↑(Metric.ediam B.domain).toNNReal := by
    rw [ENNReal.coe_toNNReal hfin]
    exact fun _ hx _ hy => Metric.edist_le_ediam_of_mem hx hy
  exact ⟨_,hC.of_le bound (lt_min_iff.mp hr).1.le⟩

theorem smoothGraph : smoothGraphSpec := by
  intro m D u σ hs hu hstat
  have hw := vertical D u (by simpa using hu.1) hstat
  have orders (k : ℕ) : ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ < 1 ∧ D.LocalHolder (k+1) ρ u := by
    induction k with
    | zero => exact initialExponent hs hu
    | succ k ih =>
      obtain ⟨ρ,hρ,hr,hk⟩ := ih
      obtain ⟨β,hβ,hlt⟩ := exists_between hρ
      refine ⟨β,hβ,hlt.trans hr,?_⟩
      cases k with
      | zero => exact firstGain hβ hlt hr hk hw
      | succ j => exact higherDerivatives D u (j+1) ρ (Nat.succ_pos j) hρ hr hk hw β hβ hlt
  refine ⟨hw,orders,contDiffOn_infty.mpr ?_⟩
  intro n
  obtain ⟨_,_,_,hn⟩ := orders n
  exact hn.1.of_le (Nat.cast_le.mpr (Nat.le_succ n))

end A056.StationaryGraph
