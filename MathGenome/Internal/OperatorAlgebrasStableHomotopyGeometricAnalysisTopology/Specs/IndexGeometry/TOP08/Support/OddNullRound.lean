import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddNullTrace

noncomputable section
namespace IndexGeometry.TOP08.OddNullRoundSpec
open GEO12 Geometry IntersectionSpec OddNullTraceSpec
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

def axes {k : ℕ} (c : E (k+1)) (R : E k →ₗ[ℝ] E (k+1)) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of fun i j => (Fin.cons (α := fun _ => E (k+1)) c
    (fun l => R (Pi.single l 1)) j) i

def radial (F : Family) (x : F.S) : E (F.P.dim+1) :=
  fun l => F.sphere.radial x (Fin.cast (congrArg Nat.succ F.eqdim.symm) l)

structure Round (F : Family) where
  T : Space
  j : BoundaryMarking F.P T
  full : Set.range j.incl = T.model.boundary T
  compact : CompactSpace T
  o : GEO12.Orientation T
  induced : BoundaryOrientation j o F.sp
  u : T → E (F.P.dim+2)
  c : Fin F.n → E (F.P.dim+2)
  r : ℝ
  R : Fin F.n → E (F.P.dim+1) →ₗ[ℝ] E (F.P.dim+2)
  pos : 0 < r
  small : r < 1
  unit : ∀ i, ∑ l, (c i l)^2 = 1
  apart : ∀ i j, i ≠ j → (2*r)^2 < ∑ l, (c i l - c j l)^2
  emb : Topology.IsEmbedding u
  smooth : ContMDiff T.model 𝓘(ℝ,E (F.P.dim+2)) ∞ u
  regular : ∀ x, Function.Injective (NormalSpec.derivative T u x)
  image : Set.range u = {v | (∑ l, (v l)^2) = 1 ∧ ∀ i, r^2 ≤ ∑ l, (v l - c i l)^2}
  hole : ∀ i, Set.range (u ∘ j.incl ∘ F.e i) =
    {v | (∑ l, (v l)^2) = 1 ∧ (∑ l, (v l - c i l)^2) = r^2}
  iso : ∀ i v, ∑ l, (R i v l)^2 = ∑ l, (v l)^2
  onto : ∀ i, Set.range (R i) = {v | ∑ l, c i l * v l = 0}
  common : ∀ i j, NormalSpec.polarity (axes (c i) (R i)).det =
    NormalSpec.polarity (axes (c j) (R j)).det
  rim : ∀ i x, u (j.incl (F.e i x)) =
    (1-r^2/2) • c i + Real.sqrt (1-(1-r^2/2)^2) • R i (radial F x)

def conclusion : Prop := ∀ F : Family, Nonempty (Round F)

end IndexGeometry.TOP08.OddNullRoundSpec
