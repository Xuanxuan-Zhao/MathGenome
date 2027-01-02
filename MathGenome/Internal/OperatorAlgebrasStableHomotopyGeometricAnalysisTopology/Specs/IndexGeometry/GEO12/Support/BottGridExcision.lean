import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottProductData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottGridCharacter

noncomputable section
namespace IndexGeometry.GEO12.Support.BottGridExcision
open Vertical CompactProduct LiftBundleGeometry D01_03 Equivariant.Relative
open scoped _root_.Manifold ContDiff InnerProductSpace TensorProduct
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000

variable {V₁ V₂ V : Type}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def Comparison (A : (V₁ × V₂) ≃ₗ[ℝ] V) : Prop :=
  ∀ {m n r : ℕ} (e₁ : OrthonormalBasis (Fin m) ℝ V₁)
    (e₂ : OrthonormalBasis (Fin n) ℝ V₂) (e : OrthonormalBasis (Fin r) ℝ V),
    ∃ T : (Fiber m ⊗[ℂ] Fiber n) ≃ₗ[ℂ] Fiber r,
      (∀ a b, grading r (T (a ⊗ₜ[ℂ] b)) = T (grading m a ⊗ₜ[ℂ] grading n b) ∧
      ∀ x y ξ η, bott e (A (x,y)) (A (ξ,η)) (T (a ⊗ₜ[ℂ] b)) =
        T (bott e₁ x ξ a ⊗ₜ[ℂ] b) + T (grading m a ⊗ₜ[ℂ] bott e₂ y η b)) ∧
      ∀ (g₁ : V₁ ≃ₗᵢ[ℝ] V₁) (g₂ : V₂ ≃ₗᵢ[ℝ] V₂) (g : V ≃ₗᵢ[ℝ] V),
      (∀ x y, A (g₁ x,g₂ y) = g (A (x,y))) →
      ∀ (P : Fiber m ≃ₗᵢ[ℂ] Fiber m) (Q : Fiber n ≃ₗᵢ[ℂ] Fiber n)
        (R : Fiber r ≃ₗᵢ[ℂ] Fiber r),
      P (EuclideanSpace.single ∅ 1) = EuclideanSpace.single ∅ 1 →
      Q (EuclideanSpace.single ∅ 1) = EuclideanSpace.single ∅ 1 →
      R (EuclideanSpace.single ∅ 1) = EuclideanSpace.single ∅ 1 →
      (∀ x ξ a, P (bott e₁ x ξ a) = bott e₁ (g₁ x) (g₁ ξ) (P a)) →
      (∀ y η b, Q (bott e₂ y η b) = bott e₂ (g₂ y) (g₂ η) (Q b)) →
      (∀ v w u, R (bott e v w u) = bott e (g v) (g w) (R u)) →
      ∀ a b, R (T (a ⊗ₜ[ℂ] b)) = T (P a ⊗ₜ[ℂ] Q b)

def Realizes [FiniteDimensional ℝ V] {d : BundleData} {J : ProductAction d}
    {c : Corners d} {p : Grid c} {Z : LinearAction J.z c.fourth.total}
    (j : J.group.G →* (V ≃ₗᵢ[ℝ] V)) (W : BottGridCharacter.GridSeam J p Z) : Prop :=
  letI := W.base
  letI := W.smooth
  ∃ (r : ℕ) (e : OrthonormalBasis (Fin r) ℝ V)
    (U : Manifold) (_ : MulAction J.group.G U)
    (_ : ContMDiffSMul J.group.G.model U.model ∞ J.group.G U)
    (D T : Psi.Summand U) (a : Equivariant.SummandAction (G := J.group.G) J.group.G.model D)
    (b : Equivariant.SummandAction (G := J.group.G) J.group.G.model T) (u s : Seam a b),
    traceModel e (K := J.group) j u ∧ Path u s ∧
    ∃ i : D01_02.Inclusion U d.M, (∀ (g : J.group.G) x, i.f (g • x) = g • i.f x) ∧
    ∃ q : Seam W.a W.b, Nonempty (Extension i s q) ∧ Path q W.seam

def Spec.excision : Prop :=
  ∀ {V₁ V₂ V : Type}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {d : BundleData} (J : ProductAction d)
    {j₁ : J.group.G →* (V₁ ≃ₗᵢ[ℝ] V₁)} {j₂ : J.group.G →* (V₂ ≃ₗᵢ[ℝ] V₂)}
    {j : J.group.G →* (V ≃ₗᵢ[ℝ] V)} {t₁ t₂ : J.group.G → ℂ},
    MatrixGroup J.group → 0 < Module.finrank ℝ V₁ → 0 < Module.finrank ℝ V₂ →
    SmoothOrth (K := J.group) j₁ → SmoothOrth (K := J.group) j₂ →
    ∀ A : (V₁ × V₂) ≃ₗ[ℝ] V,
    (∀ x y, ⟪A x, A y⟫_ℝ = ⟪x.1,y.1⟫_ℝ + ⟪x.2,y.2⟫_ℝ) →
    (∀ g x y, A (j₁ g x, j₂ g y) = j g (A (x,y))) →
    Comparison A → Subsingleton d.K.G → d.P.n = 1 →
    BottProductData.Factor J.e J.e' d.A d.α j₁ t₁ →
    BottProductData.Factor J.f J.f' d.B d.β j₂ t₂ →
    ∀ {c : Corners d} (p : Grid c) (Z : LinearAction J.z c.fourth.total),
    p.Result → TensorAction c.fourth J.i J.globalChart J.e' J.f' Z J.product →
    Intertwines J.e' J.e c.a.op → Intertwines J.f' J.f c.b.op →
    (∀ g s t, PairTranslates J.src Z g s t →
      PairTranslates J.hor J.ver g (p.plus.graded s) (p.plus.graded t)) →
    ∃ W : BottGridCharacter.GridSeam J p Z, Realizes j W

end IndexGeometry.GEO12.Support.BottGridExcision
