import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

noncomputable section
namespace JointTopology.RimData
open HandleData SurgeryData Topology
universe u
variable {d k q : ℕ} {L : Closed.{u} d}

abbrev Wide (k q : ℕ) (r : ℝ) := Sphere k × {v : V q // ‖v‖ ≤ r}

def includeWall {r : ℝ} (h : 1 < r) (p : Wall k q) : Wide k q r :=
  (p.1, ⟨p.2.val, p.2.property.trans h.le⟩)

def Full (L : Closed.{u} d) {r : ℝ} (b : Wide k q r → L.X) : Prop :=
  IsEmbedding b ∧ ∀ p, matchesAt (ambient (fun z => (z.1.val, z.2.val)))
    (charts L.smooth) b p

/-- Test joint smoothness on the product, including the time endpoints. -/
def Family (L : Closed.{u} d) {r : ℝ} (b : unitInterval → Wide k q r → L.X) : Prop :=
  ∀ n (s : Set (SmoothManifolds.ModelData.Euclidean n))
    (f : s → unitInterval × Wide k q r) (x : s),
    ambient (fun z => (z.1.val, z.2.1.val, z.2.2.val)) s f x →
    charts L.smooth s (fun y => b (f y).1 (f y).2) x

def extendType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d}, 0 < q → ∀ a : Framing L k q,
    ∃ r : ℝ, ∃ h : 1 < r, ∃ b : Wide k q r → L.X,
      Full L b ∧ ∀ p, b (includeWall h p) = a.a p

def extendFamilyType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d}, 0 < q → ∀ a : unitInterval → Framing L k q,
    Family L (r := 1) (fun t => (a t).a) →
    ∃ r : ℝ, ∃ h : 1 < r, ∃ b : unitInterval → Wide k q r → L.X,
      Family L b ∧ ∀ t, Full L (b t) ∧ ∀ p, b t (includeWall h p) = (a t).a p

end JointTopology.RimData
