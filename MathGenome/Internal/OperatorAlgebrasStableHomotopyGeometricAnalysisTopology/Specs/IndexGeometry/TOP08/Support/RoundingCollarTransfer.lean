import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Rounding

noncomputable section
open scoped Manifold ContDiff Topology
open Set Topology TopologicalSpace JointTopology.HandleData SmoothManifolds.ModelData
open IndexGeometry.TOP08.Geometry IndexGeometry.TOP08.Surgery IndexGeometry.TOP08.Surgery.Rounding
namespace IndexGeometry.TOP08.CollarTransfer

variable {M : Space} {p q : ℕ} {A : Datum M p q}

def CylinderCases (G : Germs A) : Prop :=
  ∀ {d : ℕ} {s : Set (Euclidean d)} {x : s} {f : s → M × unitInterval},
    ((f x).2 = 1 → (f x).1 ∉ range A.a) →
    tracePlots A G s (cylinder A ∘ f) x →
    pair (charts M.presentation) (ambient Subtype.val) s f x ∨
    ∃ top, sector (charts G.B.presentation) (1/2) (min G.product.width 1)
      (sideCorner A G top) s (cylinder A ∘ f) x

def TopSliceType : Prop :=
  ∀ {M : Space} {p q : ℕ} {A : Datum M p q} (G : Germs A),
    IsClosedEmbedding (cylinder A) → CylinderCases G →
    ∀ {d : ℕ} (s : Set (Euclidean d)) (f : s → M) (x : s), f x ∉ range A.a →
      (charts M.presentation s f x ↔ tracePlots A G s (fun y => cylinder A (f y,1)) x)

def Testing : Prop :=
  ∀ {M N : Space} {f : M → N} (x : M),
    (∀ (d : ℕ) (s : Set (Euclidean d)) (g : s → M) (z : s), g z = x →
      charts M.presentation s g z → charts N.presentation s (f ∘ g) z) →
    ContMDiffAt M.model N.model ∞ f x

def IntoOpen : Prop :=
  ∀ {M N : Space} {W : Opens N} {V : Opens M} (f : V → W),
    ContMDiff M.model N.model ∞ (Subtype.val ∘ f) →
    ContMDiff M.model N.model ∞ f

def TransferType : Prop :=
  Testing → IntoOpen →
  ∀ {M : Space} {p q : ℕ} {A : Datum M p q} (G : Germs A),
    IsClosedEmbedding (cylinder A) → CylinderCases G → IsClosedEmbedding (outgoingMap A) →
    ∀ (P : Presentation A G) (old : BoundaryMarking G.B P.N),
    range old.incl = P.N.model.boundary P.N →
    (∀ x, topEnd G P (old.incl x) = P.body (cylinder A (G.side.incl x,1))) →
    ∀ c : CollarChart G.side, (↑c.patch : Set M) ⊆ (range A.a)ᶜ →
    ∃ b : CollarChart old, b.width = c.width ∧
      ∀ z, z.2 ∈ Ico 0 b.width →
        topEnd G P (b.enter z) = P.body (cylinder A (c.enter z,1))

end IndexGeometry.TOP08.CollarTransfer
