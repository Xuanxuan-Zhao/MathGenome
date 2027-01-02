import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_3

noncomputable section
open scoped Manifold ContDiff Topology
open Set JointTopology.HandleData IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry
namespace IndexGeometry.TOP08.Surgery.Rounding

/-- Coordinates are (v,u). The same map acts in every normal slice. -/
def graphComparison : Prop := ∀ a : ℝ, 0 < a →
  ∃ (χ : ℝ → ℝ) (e : Plane ≃ₜ Plane) (c : Plane ≃ₜ Plane),
    let g := fun v => χ v * |v|
    ContDiff ℝ ∞ χ ∧ Function.Even χ ∧
    (∀ v, χ v ∈ Icc (0 : ℝ) 1) ∧
    (∀ v, |v| ≤ a → χ v = 0) ∧ (∀ v, 2*a ≤ |v| → χ v = 1) ∧
    ContDiff ℝ ∞ g ∧
    (∀ v u, (e (v,u)).1 = v ∧ ((e (v,u)).2 ≤ g v ↔ u ≤ |v|)) ∧
    (∀ v, e (v,|v|) = (v,g v)) ∧
    (∀ v u, 2*a ≤ |v| ∨ u ≤ -(3*a) → e (v,u) = (v,u)) ∧
    (∀ v u, u ∈ Icc (-(3*a)) |v| →
      (e (v,u)).2 = -(3*a) + (u+3*a) * ((g v+3*a)/(|v|+3*a))) ∧
    ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ c.symm ∧ ∀ v t, c (v,t) = (v,g v-t)

variable {M : Space} {p q : ℕ} (A : Datum M p q)

/-- A one-handle has two attaching components. The disk orientations
measured at their centers must be opposite for the orientation to extend. -/
def Compatible (o : GEO12.Orientation M) : Prop :=
  p = 0 → ∀ x y : S p, x ≠ y →
    ∀ b : Module.Basis (Fin M.dim) ℝ (V p × V (q+1)),
      o.sign _ (b.map (splitting A x)) = -o.sign _ (b.map (splitting A y))

def EndSign (B W : Space) (j : B → W) (d : W.dim = B.dim + 1)
    (o : GEO12.Orientation B) (w : GEO12.Orientation W) (s : ℝ) : Prop :=
  ∀ (x : B) (b : Frame B x) (v : Tangent W (j x)), Outward W (j x) v →
    ∃ a : Frame W (j x), a (Fin.cast d.symm 0) = v ∧
      (∀ i : Fin B.dim, a (Fin.cast d.symm i.succ) =
        mfderiv B.model W.model j x (b i)) ∧ w.sign _ a = s * o.sign x b

variable {A} (G : Germs A) (P : Presentation A G)

def bottom := P.body ∘ incoming A
def topEnd := P.body ∘ outgoingMap A ∘ P.level.symm
def sideMap (z : G.B × unitInterval) := P.body (cylinder A (G.side.incl z.1,z.2))

/-- Restrict one full boundary collar to the marked faces. Product
coordinates on the old side are retained, including at both ends. -/
structure Ends where
  compact : CompactSpace M → CompactSpace P.N ∧ CompactSpace P.W
  left : M → P.face
  right : P.N → P.face
  side : G.B × unitInterval → P.face
  leftEmb : Embedding M P.face left
  rightEmb : Embedding P.N P.face right
  sideEmb : Topology.IsEmbedding side
  sidePlots : ∀ z, matchesAt (pair (charts G.B.presentation) (ambient Subtype.val))
    (charts P.face.presentation) side z
  leftEq : P.marking.incl ∘ left = bottom G P
  rightEq : P.marking.incl ∘ right = topEnd G P
  sideEq : P.marking.incl ∘ side = sideMap G P
  separate : Disjoint (range left) (range right)
  old : BoundaryMarking G.B P.N
  full : range old.incl = P.N.model.boundary P.N
  join : ∀ x, side (x,0) = left (G.side.incl x) ∧ side (x,1) = right (old.incl x)
  product : CollarChart old
  preserved : ∀ x : G.B, ∀ᶠ z in 𝓝[{p : G.B × ℝ | 0 ≤ p.2}] (x,0),
    topEnd G P (product.enter z) = P.body (cylinder A (G.product.enter z,1))
  oriented : ∀ o, Compatible A o →
    ∃ (w : GEO12.Orientation P.W) (n : GEO12.Orientation P.N),
      EndSign M P.W (bottom G P) P.traceDim o w (-1) ∧
      EndSign P.N P.W (topEnd G P) (P.levelDim ▸ P.traceDim) n w 1

def realization : Prop := ∀ {M : Space} {p q : ℕ} (A : Datum M p q),
  (∃ G : Germs A, ∃ P : Presentation A G, Nonempty (Ends G P)) ∧
  ∀ (B : Space) (i : BoundaryMarking B M), range i.incl = M.model.boundary M →
    ∀ c : CollarChart i, ∃ G : Germs A, G.B = B ∧ HEq G.side i ∧ HEq G.product c ∧
      ∃ P : Presentation A G, Nonempty (Ends G P)

end IndexGeometry.TOP08.Surgery.Rounding
