import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec
open scoped ContDiff Classical
namespace IndexGeometry.TOP08.MarkedCylinderGeometry
open NormalSpec NormalMapSpec

variable {M : Manifold} {d n : ℕ}

def graph (e : Time → M → V n) (p : Time × M) : Ambient n := (p.1.val, e p.1 p.2)

def plane {x : M} (L : Tangent M x →ₗ[ℝ] V n) (w : V n) :
    Submodule ℝ (Ambient n) :=
  Submodule.span ℝ (insert (1,w) (Set.range fun a => ((0 : ℝ), L a)))

structure CylinderFamily (M : Manifold) (o : Orientation M) (u v : M → V d) (j : ℕ) where
  e : Time → M → V (d+j)
  continuous : Continuous (Function.uncurry e)
  embedded : ∀ t, Embedded M (e t)
  splitting : Splitting (fun p : Time × M => LinearMap.range (derivative M (e p.1) p.2))
  induced : Induced o Prod.snd (fun p : Time × M => derivative M (e p.1) p.2)
  w : Time × M → V (d+j)
  velocity : Continuous w
  dt : ∀ p : Time × M, HasDerivWithinAt
    (fun t : ℝ => e (Set.projIcc 0 1 zero_le_one t) p.2) (w p) (Set.Icc 0 1) p.1.val
  δ : ℝ
  positive : 0 < δ
  left : ∀ t : Time, t.val < δ → ∀ x, e t x = Fin.append (u x) (0 : V j) ∧ w (t,x) = 0
  right : ∀ t : Time, 1 - δ < t.val → ∀ x, e t x = Fin.append (v x) (0 : V j) ∧ w (t,x) = 0
  homeo : (Time × M) ≃ₜ Set.range (graph (M := M) e)
  formula : ∀ p, (homeo p).val = graph (M := M) e p
  patch : ∀ p : Time × M, Patch (Set.range (graph (M := M) e)) (graph (M := M) e p)
    (M.dim+1) (if p.1.val = 0 ∨ p.1.val = 1 then 1 else 0)
    (plane (M := M) (x := p.2) (derivative M (e p.1) p.2) (w p))

def existsFamilyType : Prop :=
  ∀ (M : Manifold) [CompactSpace M], M.model.boundary M = ∅ →
    ∀ (o : Orientation M) (d : ℕ) (u v : M → V d), Embedded M u → Embedded M v →
    ∀ lower : ℕ, ∃ j : ℕ, lower ≤ j ∧ Even j ∧ Nonempty (CylinderFamily M o u v j)

end IndexGeometry.TOP08.MarkedCylinderGeometry
