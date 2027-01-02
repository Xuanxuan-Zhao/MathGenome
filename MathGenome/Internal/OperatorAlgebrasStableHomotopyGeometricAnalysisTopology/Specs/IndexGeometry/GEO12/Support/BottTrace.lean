import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_03

noncomputable section
namespace IndexGeometry.GEO12.D01_03
open Vertical Equivariant Equivariant.Relative LiftBundleGeometry ExpandedFA.Fredholm
open scoped _root_.Manifold ContDiff InnerProductSpace
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
variable {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


def MatrixGroup (K : CompactGroup) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ρ : K.G → Matrix ι ι ℝ),
    (∀ i j, Continuous fun g => ρ g i j) ∧
    (∀ g h, ρ (g*h) = ρ g * ρ h) ∧ Function.Injective ρ

variable [FiniteDimensional ℝ V]

def SmoothOrth {K : CompactGroup} (j : K.G →* (V ≃ₗᵢ[ℝ] V)) : Prop :=
  ContMDiff (K.G.model.prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞ (fun p : K.G × V => j p.1 p.2)

def traceModel (e : OrthonormalBasis (Fin r) ℝ V) {K : CompactGroup}
    (j : K.G →* (V ≃ₗᵢ[ℝ] V)) {U : Manifold} [MulAction K.G U]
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


def BottTrace (K : CompactGroup) (j : K.G →* (V ≃ₗᵢ[ℝ] V)) (t : K.G → ℂ) : Prop :=
  ∃ (r : ℕ) (e : OrthonormalBasis (Fin r) ℝ V)
    (U : Manifold) (_ : MulAction K.G U) (_ : ContMDiffSMul K.G.model U.model ∞ K.G U)
    (D T : Psi.Summand U) (a : SummandAction (G := K.G) K.G.model D)
    (b : SummandAction (G := K.G) K.G.model T) (p : Seam a b),
    traceModel e (K := K) j p ∧ ∃ k : K.G → ℂ → ℤ,
    (∃ s : Seam a b, Path p s ∧
      ∃ (M : Manifold) (_ : MulAction K.G M) (_ : ContMDiffSMul K.G.model M.model ∞ K.G M),
        Closed M ∧ ∃ i : D01_02.Inclusion U M, (∀ (g : K.G) x, i.f (g • x) = g • i.f x) ∧
        ∃ (S R : Psi.Summand M) (c : SummandAction (G := K.G) K.G.model S)
          (d : SummandAction (G := K.G) K.G.model R) (q : Seam c d),
          Nonempty (Extension i s q) ∧ ClosedValue q k) ∧ ∀ g, char k g = t g

end IndexGeometry.GEO12.D01_03

namespace IndexGeometry.GEO12.Support.BottTrace.Spec
open D01_03 LiftBundleGeometry
open scoped _root_.Manifold ContDiff
def trace_unique : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : CompactGroup} {j : K.G →* (V ≃ₗᵢ[ℝ] V)} {t : K.G → ℂ} {u : K.G → ℂ},
    MatrixGroup K → SmoothOrth (K := K) j → BottTrace K j t → BottTrace K j u → t = u

def trace_isometry : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : CompactGroup} {j : K.G →* (V ≃ₗᵢ[ℝ] V)} {t : K.G → ℂ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {l : K.G →* (W ≃ₗᵢ[ℝ] W)} (A : V ≃ₗᵢ[ℝ] W),
    (∀ g v, A (j g v) = l g (A v)) → BottTrace K j t → BottTrace K l t

def trace_pullback : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : CompactGroup} {j : K.G →* (V ≃ₗᵢ[ℝ] V)} {t : K.G → ℂ}
    {H : CompactGroup} (φ : H.G →* K.G), ContMDiff H.G.model K.G.model ∞ φ →
    BottTrace K j t → BottTrace H (j.comp φ) (t ∘ φ)

end IndexGeometry.GEO12.Support.BottTrace.Spec
