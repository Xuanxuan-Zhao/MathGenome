import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LipschitzDomains
import MathGenome.Internal.FourierSobolev.P102.Sobolev.LipschitzGeometry

noncomputable section
open Set MeasureTheory Metric P102.U4 P102.U4.GraphPieces P102.Sobolev.Geometry
open P102.Fractional (Domain geometryCoordinates IsBoundedLipschitzOpen)
namespace JointAnalysis.AN11

def Domains.H : Expected.HType := @JointAnalysis.AN11.H
def Domains.surfaceMeasure : Expected.surfaceMeasureType := @JointAnalysis.AN11.surfaceMeasure
def Domains.HasFiniteChartCover : Expected.predicateType := @JointAnalysis.AN11.HasFiniteChartCover
def Domains.IsBoundedSmoothOpen : Expected.predicateType := @JointAnalysis.AN11.IsBoundedSmoothOpen

theorem surfaceMeasure_one_dim : Expected.counting := by
  intro G
  unfold surfaceMeasure
  rw [normalized_zero_eq_count]

private theorem recenter {n : ℕ} {Ω : Set (Ambient n)} (C : BoundaryChart Ω)
    (x : Space n) (hx : x ∈ ball C.center C.radius) :
    ∃ D : BoundaryChart Ω, D.frame (graph D.graphFunction D.center) =
      C.frame (graph C.graphFunction x) := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
  have incl : chartImage C.frame C.graphFunction x r C.height ⊆
      chartImage C.frame C.graphFunction C.center C.radius C.height :=
    image_mono (image_mono (fun _ h => ⟨sub h.1, h.2⟩))
  refine ⟨{ C with center := x, radius := r, radius_pos := hr,
                    graph_lipschitz := C.graph_lipschitz.mono sub,
                    side := ?_, boundary := ?_ }, rfl⟩
  · apply Subset.antisymm
    · rintro p ⟨hp, h⟩
      have ho := C.side ▸ (show p ∈ Ω ∩ chartImage C.frame C.graphFunction C.center
        C.radius C.height from ⟨hp, incl h⟩)
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := h
      obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := ho
      have eq : w = z := by
        simpa only [unshear_shear] using congrArg (unshear C.graphFunction) (C.frame.injective he)
      subst w
      exact ⟨_, ⟨z, ⟨hz.1, hw.2⟩, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      constructor
      · apply (show Ω ∩ chartImage C.frame C.graphFunction C.center C.radius C.height ⊆ Ω
          from inter_subset_left)
        rw [C.side]
        exact ⟨_, ⟨z, ⟨sub hz.1, hz.2⟩, rfl⟩, rfl⟩
      · exact ⟨_, ⟨z, ⟨hz.1, (neg_lt_zero.mpr C.height_pos).trans hz.2.1, hz.2.2⟩, rfl⟩, rfl⟩
  · apply Subset.antisymm
    · rintro p ⟨hp, h⟩
      have ho : p ∈ frontier Ω ∩ chartImage C.frame C.graphFunction C.center C.radius C.height :=
        ⟨hp, incl h⟩
      rw [C.boundary] at ho
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := h
      obtain ⟨_, ⟨w, _, rfl⟩, he⟩ := ho
      have eq : w = z.ofLp.1 :=
        congrArg (fun a : Ambient n => a.ofLp.1) (C.frame.injective he)
      exact ⟨_, ⟨w, eq.symm ▸ hz.1, rfl⟩, he⟩
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      constructor
      · apply (show frontier Ω ∩ chartImage C.frame C.graphFunction C.center C.radius C.height ⊆
            frontier Ω from inter_subset_left)
        rw [C.boundary]
        exact ⟨_, ⟨w, sub hw, rfl⟩, rfl⟩
      · refine ⟨_, ⟨WithLp.toLp 2 (w, (0 : ℝ)), ⟨hw, neg_lt_zero.mpr C.height_pos,
          C.height_pos⟩, ?_⟩, rfl⟩
        simp [shear, graph]

theorem boundedLipschitz_iff_finiteCover : Expected.finiteCover := by
  intro n G
  constructor
  · intro h
    obtain ⟨k, C, hc⟩ := finite_boundary_cover h
    refine ⟨h.1, h.2.1, k, C, hc.trans (iUnion_mono fun i => ?_)⟩
    exact chartImage_mono _ _ _ (half_lt_self (C i).radius_pos).le
      (half_lt_self (C i).height_pos).le
  · rintro ⟨ho, hb, k, C, hc⟩
    refine ⟨ho, hb, ?_⟩
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hp)
    have hg : p ∈ (C i).frame '' (graph (C i).graphFunction '' ball (C i).center (C i).radius) := by
      rw [← (C i).boundary]
      exact ⟨hp, hi⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hg
    exact recenter (C i) x hx
end JointAnalysis.AN11
