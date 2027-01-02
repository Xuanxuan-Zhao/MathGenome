import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_01

noncomputable section
namespace IndexGeometry.GEO12.SmoothSplitSymbol
open IndexGeometry.TOP05 RelativeKSpec SymbolSpec
variable {M : Manifold}

structure Split (D : SmoothBundle M ℂ) {E : B M} (P : Summand E) where
  inc : ∀ x, D.fiber x →ₗ[ℂ] (Fin P.n → ℂ)
  ret : ∀ x, (Fin P.n → ℂ) →ₗ[ℂ] D.fiber x
  hi : ∀ a v j, ScalarOn M (D.patch a) (fun x => inc x ((D.coord a x).symm v) j)
  hr : ∀ a v j, ScalarOn M (D.patch a) (fun x => D.coord a x (ret x v) j)
  left : ∀ x v, ret x (inc x v) = v
  right : ∀ x v, inc x (ret x v) = P.i x (P.r x v)

def existence : Prop := ∀ {M : Manifold}, Closed M → ∀ (C : SymbolSpec.Model M)
    {D T : SmoothBundle M ℂ} {K : Psi.Action D T} {τ : Psi.Symbol D T},
    Psi.Elliptic 0 K → Psi.PrincipalSymbol 0 K τ →
    ∀ t, D01_01.Clutches C τ t →
    ∃ (a : SymbolSpec.Symbol C) (w : Triple (A C)), Realizes a w ∧ Rel t w ∧
      ∃ (s : Split D a.P) (r : Split T a.Q), ∀ p : S C, ∀ v,
        a.Q.i _ (a.u.e p (a.P.r _ v)) =
          r.inc (πs C p) (τ (πs C p) (C.dual _ (C.V.vector p.val.val)) (s.ret _ v))

end IndexGeometry.GEO12.SmoothSplitSymbol
