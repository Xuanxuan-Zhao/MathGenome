import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceFrames

noncomputable section
namespace JointTopology.Surgery.TraceCharts
open SmoothManifolds HandleData SurgeryData TraceData Set ModelData OrientationData
universe u
variable {d k q : ℕ}
open TangentData Filter Topology OrientationProductData
def shrinkDisk (t : unitInterval) (p : Disk k) : Disk k :=
  ⟨t.val • p.val,by
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans p.property⟩

def shrinkHandle (z : unitInterval × Handle k q) : Handle k q :=
  (shrinkDisk z.1 z.2.1,shrinkDisk z.1 z.2.2)

variable {L M : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    {D : Prepared P} (A : Prepared.Atlas D)
def AtCenter (h : HandleRay d k q) (r : ∀ y, DeterminantRay A.S (P.block y)) : Prop :=
  let x := P.block (origin k q)
  ∃ c ∈ A.S.smoothStructure.val, ∃ _ : x ∈ c.source,
    ∃ E : TangentSpace A.S x ≃ₗ[ℝ] ModelData.Euclidean (d+1),
      DifferentialData.IsChartCoordinates A.S x c E ∧
      ∃ b : V k × V q → ModelData.Euclidean (d+1), DifferentiableAt ℝ b 0 ∧
        (∀ᶠ p in 𝓝 (origin k q), b (p.1.val,p.2.val) = (c (P.block p)).val) ∧
        ∀ η, IsPositive h η →
          IsPositive (r (origin k q)) (exteriorPower.map (d+1)
            (E.symm.toLinearMap.comp (fderiv ℝ b 0).toLinearMap) η)

def handleEndFrameType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} {a : Framing L k q}
    {P : Joined (topFoot a)} {D : Prepared P} {A : Prepared.Atlas D}
    {h : HandleRay d k q} {r : ∀ p, DeterminantRay A.S (P.block p)},
    Along A.S P.block r → AtCenter A h r →
    ∀ y : Handle k q, y.2.val = 0 →
      ∃ R : (V k × V q) ≃ₗ[ℝ] TangentSpace A.S (P.block y),
        IsParamFrame A.S handleVal P.block y R ∧
        r y = Module.Ray.map (determinantMap (d+1) R) h

end JointTopology.Surgery.TraceCharts
