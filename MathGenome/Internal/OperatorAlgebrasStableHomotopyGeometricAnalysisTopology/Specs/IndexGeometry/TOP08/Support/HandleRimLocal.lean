import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMiddleCollars

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
open JointTopology HandleData SurgeryData Topology Set Filter Surgery.TraceCharts
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}

/-- Parameters in the closed support square over the original block at every angle. -/
def commonSupport (C : AttachmentCharts T) (j : Fin m) : Set (angle (C.rimChart j).radius) :=
  {p | ‖p.val‖ ≤ (C.rimChart j).support ∧ ∀ z : Rim k q,
    (C.rimChart j).chart (z,(C.rimChart j).change p) ∈
      T.cyl '' {u | u.1 ∈ range (T.foot j)} ∪ range (T.disk j)}

def AdmissibleSupport (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m)
    (K : Set (angle (C.rimChart j).radius)) : Prop :=
  IsCompact K ∧ commonSupport C j ⊆ interior K ∧
    ∀ p ∈ K, ∀ z : Rim k q,
      (C.rimChart j).chart (z,(C.rimChart j).change p) ∈ E.block j ∧
      (C.rimChart j).chart (z,(C.rimChart j).change p) ∉
        T.cyl '' {u | u.1 ∉ interior (E.footprint j)} ∪
          ⋃ l : {l // l ≠ j}, range (T.disk l.val)

def VertexModel {H : T.Replacement} {j : Fin m} (R : T.RimChart H j)
    (r : ℝ) (V : angle r → R.domain) : Prop :=
  0 < r ∧ r < R.support ∧ IsOpenEmbedding V ∧
  (∀ p : angle r, p.val.1 ≤ 0 → p.val.2 ≤ 0 →
    ∀ u : angle R.radius, u.val = p.val → V p = R.change u) ∧
  (∀ p : angle r, p.val ≠ 0 →
    matchesAt (ambient Subtype.val) (ambient Subtype.val) V p) ∧
  ∃ a b : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ a 0 = 0 ∧ b 0 = 0 ∧
    (∀ t ∈ Ioo (-r) r, 0 < deriv a t ∧ 0 < deriv b t) ∧
    ∀ p : angle r, (V p).val =
      (a p.val.1 - b p.val.2, a p.val.1 + b p.val.2 +
        Real.sqrt ((a p.val.1)^2 + (b p.val.2)^2))

def local_plane_dataSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
    {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
    (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m), 0 < k → 0 < q →
    ∃ (δ : ℝ) (K : Set (angle (C.rimChart j).radius)),
      (C.rimChart j).support < δ ∧ δ < (C.rimChart j).radius ∧
      AdmissibleSupport C E j K ∧ K ⊆ {p | ‖p.val‖ < δ} ∧
      (∀ p : leftHalf (C.rimChart j).radius, ‖p.val‖ ≤ δ → il p ∉ commonSupport C j →
        matchesAt (ambient Subtype.val) (ambient Subtype.val) ((C.rimChart j).change ∘ il) p) ∧
      (∀ p : quadrant (C.rimChart j).radius, ‖p.val‖ ≤ δ → ir p ∉ commonSupport C j →
        matchesAt (ambient Subtype.val) (ambient Subtype.val) ((C.rimChart j).change ∘ ir) p) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ V, VertexModel (C.rimChart j) r V

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
