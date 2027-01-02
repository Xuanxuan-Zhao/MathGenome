import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleRimLocal

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
open JointTopology HandleData SurgeryData Topology Set Filter Surgery.TraceCharts
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}

def NormalizedPlane (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m) : Prop :=
  let R := C.rimChart j
  ∃ (K : Set (angle R.radius)) (J : angle R.radius ≃ₜ R.domain),
    AdmissibleSupport C E j K ∧
    (∀ p ∉ K, J p = R.change p) ∧
    (∀ p, (R.change p).val.2 = 0 → J p = R.change p) ∧
    (∀ p : leftHalf R.radius, il p ∈ K → p.val ≠ 0 →
      matchesAt (ambient Subtype.val) (ambient Subtype.val) (J ∘ il) p) ∧
    (∀ p : quadrant R.radius, ir p ∈ K → p.val ≠ 0 →
      matchesAt (ambient Subtype.val) (ambient Subtype.val) (J ∘ ir) p) ∧
    ∃ r V, VertexModel R r V ∧
      ∀ (p : angle r) (u : angle R.radius), u.val = p.val → J u = V p

def plane_extensionSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
    {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
    (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m), 0 < k → 0 < q →
      NormalizedPlane C E j

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
