import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleReverseForwardChart
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleReverseSectorFit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleReverseWallSmoothing

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
open JointTopology Set Topology SmoothManifolds.CornerData

/-- Smooth the remaining compact portion of the joining wall. The change of
shell coordinates fixes the marked faces and the entire prescribed base germ. -/
theorem forward_chart {X : Type} [TopologicalSpace X] [CompactSpace X] {d : ℕ}
    {W : CornerManifold (d+1) X} {L U S : Set X} {c : ℕ → ℕ}
    (p : Sided W L U S c) (hp : SmoothSided p)
    (i : Fin (d+2)) (hi : 0 < i.val) (hm : 0 < c i.val) (hq : 0 < d+1-i.val)
    (C : AttachmentCharts (p.trace i)) (E : (p.trace i).Enlargement)
    (sub : ∀ j, E.footprint j ⊆ C.tube j)
    (norm : ∀ j, Original.NormalizedPlane C E j)
    (j : Fin (c i.val)) (D : RimPlane.Coordinates C) (B : RimPlane.Upper C j D.radius)
    (align : D.Aligned B) (inside : range (D.incoming j).map ⊆ interior (E.footprint j))
    (P : Parameters C E j D B) : Nonempty (ForwardChart C E j D B P) := by
  obtain ⟨R⟩ := sector_fit p hp i hi hm hq C E sub norm j D B align inside P
  have emb : IsEmbedding (Subtype.val ∘ R.Y) := IsEmbedding.subtypeVal.comp R.Y.isEmbedding
  obtain ⟨e,fix,smooth⟩ := wall_smoothing hi hq C.dim W (Subtype.val ∘ R.Y) emb
    R.K R.compact R.wall R.smooth R.inner R.outer
  refine ⟨⟨e.trans R.Y,smooth,?_,?_,R.width,R.pos,R.small,?_,?_⟩⟩
  · intro x u z hz
    have h : ‖z.val.1‖ = 1 := by rw [hz]; exact x.property
    rw [Homeomorph.trans_apply,fix z (Or.inl (by linarith))]
    exact R.foot x u z hz
  · intro y v z hz
    have h : ‖z.val.2‖ = 1 := by rw [hz]; exact y.property
    rw [Homeomorph.trans_apply,fix z (Or.inr h.ge)]
    exact R.free y v z hz
  · intro r s t z hz ht
    have h : 1 ≤ ‖z.val.2‖ := by
      rw [hz]
      change 1 ≤ ‖(1+s.val) • r.2.val‖
      rw [norm_smul,r.2.property,mul_one,Real.norm_of_nonneg
        (by linarith [s.property.1] : 0 ≤ 1+s.val)]
      exact le_add_of_nonneg_right s.property.1
    rw [Homeomorph.trans_apply,fix z (Or.inr h)]
    exact R.band r s t z hz ht
  · intro r s h z hs hh hz
    have a : 3/4 ≤ ‖z.val.1‖ := by
      rw [hz]
      change 3/4 ≤ ‖(1-h.val) • r.1.val‖
      rw [norm_smul,r.1.property,mul_one,Real.norm_of_nonneg
        (sub_nonneg.mpr h.property.2)]
      linarith [R.small,D.depth]
    rw [Homeomorph.trans_apply,fix z (Or.inl a)]
    exact R.base r s h z hs hh hz

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
