import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationBlock
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignBlock
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Oscillator

noncomputable section
namespace IndexGeometry.GEO12.D01_03
open Vertical Equivariant Equivariant.Relative LiftBundleGeometry ExpandedFA.Fredholm
open scoped _root_.Manifold ContDiff InnerProductSpace
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
variable {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Orthogonal block recursion, recording the product of the two local characters. -/
inductive Product (g : V ≃ₗᵢ[ℝ] V) (s : ℤˣ → ℂ) (t : Circle → ℂ) :
    Submodule ℝ V → ℂ → Prop
  | point : Product g s t ⊥ 1
  | line {W : Submodule ℝ V} {u : V} {a : ℤˣ} {c : ℂ}
    (hu : u ∈ W) (nu : ‖u‖ = 1) (gu : g u = ((a.val : ℤ) : ℝ) • u)
    (rest : Product g s t (W ⊓ (ℝ ∙ u)ᗮ) c) : Product g s t W (s a * c)
  | plane {W : Submodule ℝ V} {u v : V} {a : Circle} {c : ℂ}
    (hu : u ∈ W) (hv : v ∈ W) (nu : ‖u‖ = 1) (nv : ‖v‖ = 1)
    (orth : ⟪u,v⟫_ℝ = 0)
    (gu : g u = (a : ℂ).re • u + (a : ℂ).im • v)
    (gv : g v = -(a : ℂ).im • u + (a : ℂ).re • v)
    (rest : Product g s t (W ⊓ (ℝ ∙ u)ᗮ ⊓ (ℝ ∙ v)ᗮ) c) :
    Product g s t W (t a * c)

def char {G : Type} (k : G → ℂ → ℤ) (g : G) := ∑ᶠ z : ℂ, (k g z : ℂ) * z
def unitIndex (G : Type) : G → ℂ → ℤ := fun _ z => if z = 1 then 1 else 0

def blocks : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (g : V ≃ₗᵢ[ℝ] V), Product g (char (unitIndex ℤˣ)) (char RotationBlock.trivial) ⊤ 1

def detects : Prop :=
  ∀ {G E F : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : Action G E) (B : Action G F) (T : E →L[ℂ] F) (h : IsFredholm T)
    (i : Intertwines A B T), (∀ g, char (index A B T h i) g = 1) →
    ∃ e : T.ker ≃ₗ[ℂ] (ℂ × T.adjoint.ker), ∀ g x,
      e (kernelRep i g x) = ((e x).1, kernelRep i.adjoint g (e x).2)

def frame {U : Manifold} (D : Psi.Summand U) (E : ∀ x, D.fiber x →ₗ[ℂ] Fiber r)
    (a : ℂ) : Prop :=
  (∀ x, Function.Injective (E x) ∧
    Set.range (E x) = {v | grading r v = a • v}) ∧
  (∀ u v, ContinuousOn (fun x => E x (D.project x ((D.B.coord u x).symm v))) (D.B.patch u)) ∧
  ∀ w, grading r w = a • w → ∃ s : ∀ x, D.fiber x, (∀ x, E x (s x) = w) ∧
    ∀ u, ContinuousOn (fun x => D.B.coord u x (s x).val) (D.B.patch u)

variable [FiniteDimensional ℝ V]
/-- The vacuum and covariance for both position and momentum determine the
exterior action on every monomial. -/
def localModel (e : OrthonormalBasis (Fin r) ℝ V) {K : CompactGroup}
    (j : K.G ≃* (V ≃ₗᵢ[ℝ] V)) {U : Manifold} [MulAction K.G U]
    [ContMDiffSMul K.G.model U.model ∞ K.G U] {D T : Psi.Summand U}
    {a : SummandAction (G := K.G) K.G.model D} {b : SummandAction (G := K.G) K.G.model T}
    (p : Seam a b) : Prop :=
  ∃ (f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,V)⟯ V) (E : ∀ x, D.fiber x →ₗ[ℂ] Fiber r)
    (F : ∀ x, T.fiber x →ₗ[ℂ] Fiber r) (R : Action K.G (Fiber r)),
    (∀ (g : K.G) x, f (g • x) = j g (f x)) ∧ frame D E 1 ∧ frame T F (-1) ∧
    (∀ g, R g (EuclideanSpace.single ∅ 1) = EuclideanSpace.single ∅ 1) ∧
    (∀ g v η w, R g (bott e v η w) = bott e (j g v) (j g η) (R g w)) ∧
    (∀ g x v, E x (a.act g x v) = R g (E _ v)) ∧
    (∀ g x v, F x (b.act g x v) = R g (F _ v)) ∧ p.K = {x | f x = 0} ∧
    ∀ x l (η : V),
      let ξ : Cotangent U x := ((metricDual V η).toLinearMap).comp
        (mfderiv U.model 𝓘(ℝ,V) f x).toLinearMap
      Edge p.K x l ξ → ∀ v, F x (p.s l x ξ v) =
        bott e (f x) ((l / ‖η‖) • η) (E x v)

def compact : Prop :=
  ∀ {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (e : OrthonormalBasis (Fin r) ℝ V),
  ∃ (K : CompactGroup) (j : K.G ≃* (V ≃ₗᵢ[ℝ] V)),
    (∀ v, Continuous fun g => j g v) ∧
    ∃ (U : Manifold) (_ : MulAction K.G U) (_ : ContMDiffSMul K.G.model U.model ∞ K.G U)
      (D T : Psi.Summand U) (a : SummandAction (G := K.G) K.G.model D)
      (b : SummandAction (G := K.G) K.G.model T) (p s : Seam a b),
      localModel e (K := K) j p ∧ Path p s ∧
      ∃ (M : Manifold) (_ : MulAction K.G M) (_ : ContMDiffSMul K.G.model M.model ∞ K.G M),
        Closed M ∧ (r = 0 → Subsingleton M) ∧
        ∃ i : D01_02.Inclusion U M, (∀ (g : K.G) x, i.f (g • x) = g • i.f x) ∧
        ∃ (S R : Psi.Summand M) (c : SummandAction (G := K.G) K.G.model S)
          (d : SummandAction (G := K.G) K.G.model R) (q : Seam c d),
          Nonempty (Extension i s q) ∧ ClosedValue q (unitIndex K.G) ∧
          (r = 0 → ∀ x, Module.finrank ℂ (S.fiber x) = 1 ∧ Module.finrank ℂ (R.fiber x) = 0)

def oscillatorResult : Prop :=
  Specs.IndexGeometry.GEO12.Vertical.spectral ∧ Specs.IndexGeometry.GEO12.Vertical.rankZero ∧
  ∀ {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin r) ℝ V) [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (x : Hilbert V r), (x,0) ∈ Bosc e →
    (∀ᵐ v ∂MeasureTheory.volume, grading r (x v) = -x v) → x = 0

def ingredients : Prop := SignBlock.compactIndex ∧ RotationBlock.result ∧
  BottKoszul.comparison ∧ BottKoszul.normal ∧ BottKoszul.directSum ∧ CompactProduct.Spec.external
end IndexGeometry.GEO12.D01_03
