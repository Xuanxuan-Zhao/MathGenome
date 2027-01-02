import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureRadial
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureWordModel

noncomputable section
namespace IndexGeometry.GEO12.SignatureLocalOperator
open Geometry Spin
open scoped _root_.Manifold ContDiff
variable {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
  {C : CliffordModule g E}

abbrev Coordinates (E : SmoothBundle M ℂ) :=
  ∀ x, E.fiber x ≃ₗ[ℂ] (∀ q, FormAt x ℂ q)

structure Identities (o : Orientation M) (k : ℕ) (G : Grading C) (T : Coordinates E) : Prop where
  smooth : ∀ U, IsOpen U → ∀ s, E.SectionOn U s → ∀ q (Y : Fin q → TangentField M),
    (∀ i, VectorFieldOn M U (Y i)) →
    ScalarOn M U (fun x => T x (s x) q (fun i => Y i x))
  metric : ∃ b : ∀ x, Frame M x, (∀ x, orthonormal g x (b x)) ∧
    ∀ x u v, C.h.h x u v = ∑ q : Fin (M.dim+1), (q.val.factorial : ℂ)⁻¹ *
      ∑ t : Fin q.val → Fin M.dim, T x u q.val (b x ∘ t) * star (T x v q.val (b x ∘ t))
  action : ∀ x w u, T x (C.c x w u) 0 = -(T x u 1).curryLeft w ∧
    ∀ q (v : Fin (q+1) → Tangent M x), T x (C.c x w u) (q+1) v =
      (∑ i : Fin (q+1), ((-1:ℂ)^i.val * (g.g x w (v i) : ℂ)) *
        T x u q (v ∘ i.succAbove)) - T x u (q+2) (Fin.cons w v)
  grade : ∀ x u a b (h : a+b=M.dim), ∃ z : FormAt x ℂ b,
    hodgeStar g o x h (T x u a) z ∧
    T x (G.gamma x u) b = (Complex.I^(2*k) * SignatureTrace.phase a) • z
  connection : ∀ U, IsOpen U → ∀ s, E.SectionOn U s → ∀ x ∈ U, ∀ w q
    (Y : Fin q → TangentField M), (∀ i, VectorFieldOn M U (Y i)) →
    T x (covD C.D s x w) q (fun i => Y i x) =
      mvfderiv M.model (fun y => T y (s y) q (fun i => Y i y)) x w -
      ∑ i, T x (s x) q (Function.update (fun j => Y j x) i (leviCivita g (Y i) x w))

def realizeType : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M) (o : Orientation M)
    (k : ℕ), M.dim = 4*k → 0 < M.dim → ∀ (p : M) (R : SignatureRadial.Model g o k p)
    {E : SmoothBundle M ℂ} (C : CliffordModule g E) (G : Grading C) (T : Coordinates E),
    Identities o k G T →
    ∃ B : SupertraceDensity.LocalSpin G (2*k) (Fintype.card (Word (2*(2*k)))) p,
      B.Q = R.Q ∧ B.s = fun _ => true

end IndexGeometry.GEO12.SignatureLocalOperator
