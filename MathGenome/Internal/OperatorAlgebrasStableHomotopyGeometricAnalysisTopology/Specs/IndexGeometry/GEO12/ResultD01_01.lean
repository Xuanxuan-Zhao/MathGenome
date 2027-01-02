import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SymbolTriples
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrderChange

noncomputable section
namespace IndexGeometry.GEO12.D01_01
open IndexGeometry.TOP05 RelativeKSpec SymbolSpec ExpandedFA.Fredholm
variable {M : Manifold} {D T : SmoothBundle M ℂ}

/-- The boundary clutching map is exactly the principal symbol in the underlying bundles. -/
def Clutches (C : SymbolSpec.Model M) (σ : Psi.Symbol D T) (t : Triple (A C)) : Prop :=
  ∃ (E F : B M) (l : Forget.Underlying D E) (r : Forget.Underlying T F)
    (u : Seam C E F), Represents C E F t u ∧
    ∀ p : S C, ∀ v : D.fiber (πs C p),
      u.e p (l.identify _ v) = r.identify _ (σ (πs C p)
        (C.dual _ (C.V.vector p.val.val)) v)

def HasIndex (m : ℝ) (P : Psi.Action D T) (n : ℤ) : Prop :=
  ∀ {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    (U : Sobolev.Partition D Set.univ) (V : Sobolev.Partition T Set.univ)
    (s : ℝ) (X : Sobolev.Scale.Model d U (s+m)) (Y : Sobolev.Scale.Model d V s),
    ∃ L, Psi.ExtendsAction ν X Y P L ∧ ∃ hf : IsFredholm L, fredholmIndex L hf = n

/-- Disk/sphere triple presentation of compactly supported K-theory. -/
def analytic : Prop := ∀ {M : Manifold}, Closed M → ∀ C : SymbolSpec.Model M,
  ∃ ind : Classes (A C) → ℤ, (∀ a b, ind (add a b) = ind a + ind b) ∧
    ∀ {D T : SmoothBundle M ℂ} {m : ℝ} {P : Psi.Action D T} {σ : Psi.Symbol D T},
      Psi.Elliptic m P → Psi.PrincipalSymbol m P σ →
      (∃ t, Clutches C σ t) ∧ ∀ t, Clutches C σ t → HasIndex m P (ind (mk t))

def reduction : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {m : ℝ} {P : Psi.Action D T} {σ : Psi.Symbol D T},
    Psi.Elliptic m P → Psi.PrincipalSymbol m P σ →
    ∀ (g : RiemannianMetric M) {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    (h : D.Metric) (U : Sobolev.Partition D Set.univ) (V : Sobolev.Partition T Set.univ),
    ∃ Q : Psi.Action D D, Psi.PrincipalSymbol (-m) Q (OrderChange.radial g D (-m)) ∧
      Psi.Elliptic (-m) Q ∧ OrderChange.Symmetric ν h Q ∧
      Psi.Elliptic 0 (P.comp Q) ∧
      (∃ τ, Psi.PrincipalSymbol 0 (P.comp Q) τ ∧
        ∀ x (ξ : Cotangent M x), ξ (Geometry.sharp g x ξ) = 1 → τ x ξ = σ x ξ) ∧
      ∀ (s : ℝ) (X : Sobolev.Scale.Model d U s) (Y : Sobolev.Scale.Model d U (s+m))
        (Z : Sobolev.Scale.Model d V s),
        ∃ (L : X.V →L[ℂ] Y.V) (K : Y.V →L[ℂ] Z.V),
          Psi.ExtendsAction ν X Y Q L ∧ Psi.ExtendsAction ν Y Z P K ∧
          Psi.ExtendsAction ν X Z (P.comp Q) (K.comp L) ∧
          ∃ (_ : IsFredholm L) (hk : IsFredholm K) (hw : IsFredholm (K.comp L)),
            fredholmIndex (K.comp L) hw = fredholmIndex K hk
end IndexGeometry.GEO12.D01_01
