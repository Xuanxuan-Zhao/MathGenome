import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedCollapse

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open P202Specs.Topology P202Specs.SingularChains P202.Cellular CategoryTheory
open scoped OnePoint Classical
namespace IndexGeometry.TOP08.FixedFiberCapSpec
open NormalSpec NormalMapSpec PDSpec FixedCollapseSpec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def localCapType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X], Finite (Σ l, Cell X l) →
    ∀ {A : Oriented X} {n k : ℕ} (R : Representative n A), bd R.M = ∅ →
    ∀ r, 0 < r → Topology.IsOpenEmbedding (tube R r) →
    Even k → (∀ x, A.bundle.rank x + R.b.extra = k) →
    ∀ (h : R.b.ambient = k+n)
      (g : TopCat.of (Domain R) ⟶ TotalCat A R.b.extra)
      (π : TopCat.of (Domain R) ⟶ space R.M)
      (i : TopCat.of (Domain R) ⟶ SCat R.b.ambient),
    (∀ y, g y = Thom.pullbackTotal (stabilized A R.b.extra) R.f y) →
    (∀ y, π y = ((stabilized A R.b.extra).pullback R.f).proj y) →
    (∀ y, i y = OnePoint.some (tube R r y)) →
    ∀ (c : cycles (X := SCat R.b.ambient) {∞} R.b.ambient)
      (a : P202Specs.CupProduct.Cochain ℤ (TotalCat A R.b.extra) k),
    PositiveSphere c → ThomCocycle A R.b.extra k a →
    ∀ (z : cycles (X := TopCat.of (Domain R)) (g ⁻¹' away A R.b.extra) R.b.ambient)
      (u v : cycles (X := SCat R.b.ambient)
        (Set.range (fun x => OnePoint.some (R.b.emb x)))ᶜ R.b.ambient),
    u.val = push (𝟙 (SCat R.b.ambient)) R.b.ambient c.val →
    v.val = push i R.b.ambient z.val → cls u = cls v →
    ∃ b : cycles (X := space R.M) (bd R.M) n,
      b.val = push π n (integerCap k n (a.comp (push g k)) (h ▸ z.val)) ∧ cls b = R.z

end IndexGeometry.TOP08.FixedFiberCapSpec
