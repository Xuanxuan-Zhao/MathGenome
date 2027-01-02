import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDObstruction

noncomputable section
open scoped Manifold Matrix
namespace IndexGeometry.GEO12.ASD.Obstruction
open Geometry Gauge
set_option maxHeartbeats 1500000
variable {M : Manifold} {r k : ℕ} {G : StructureGroup r}
  (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
  (dim : M.dim = 4) (A : Loc M r 1)
  {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
  {W : Submodule ℝ (Loc M r 2)}

def Preserves (P : ChartPartition M) (p : ℝ) (σ : M → M → Mat r)
    {L : Submodule ℝ (Loc M r k)} (e : L ≃ₗ[ℝ] L) :=
  (∀ b, Conj B σ b.val (e b).val) ∧
  (∀ b c, pair g G P (e b).val (e c).val = pair g G P b.val c.val) ∧
  ∀ b, lp g P p G (e b).val = lp g P p G b.val

def Quadratic (b : Loc M r 1) (z : Loc M r 2) :=
  ∀ i x, x ∈ B.patch i → ∃ f m, Split g o dim x f (z i x) m ∧
    ∀ v, f v = wedge (b i) (b i) x v

def ParallelAction (D : U →ₗ[ℝ] V) (S : V →ₗ[ℝ] U) (T : V →ₗ[ℝ] W) (Q : W →ₗ[ℝ] V) :=
  ∀ (P : ChartPartition M) (p : ℝ), 2 < p → p < 4 → ∀ σ, Stabilizes B A σ →
  ∃ (u : U ≃ₗ[ℝ] U) (v : V ≃ₗ[ℝ] V) (w : W ≃ₗ[ℝ] W),
    Preserves B g P p σ u ∧ Preserves B g P p σ v ∧ Preserves B g P p σ w ∧
    (∀ b, wOne g A P p G (v b).val = wOne g A P p G b.val) ∧
    (∀ a, D (u a) = v (D a)) ∧ (∀ b, S (v b) = u (S b)) ∧
    (∀ b, T (v b) = w (T b)) ∧ (∀ z, Q (w z) = v (Q z)) ∧
    ∀ b z, Quadratic B g o dim b.val z.val → Quadratic B g o dim (v b).val (w z).val

def parallelActionSpec : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
    ∃ (U : Submodule ℝ (Loc M r 0)) (V : Submodule ℝ (Loc M r 1))
      (W : Submodule ℝ (Loc M r 2)) (D : U →ₗ[ℝ] V) (S : V →ₗ[ℝ] U)
      (T : V →ₗ[ℝ] W) (Q : W →ₗ[ℝ] V),
      Sections B U ∧ Sections B V ∧ PlusSections B g o dim W ∧
      (∀ u a x, x ∈ B.patch a → ∀ v, (D u).val a x v = dA (A a) (u.val a) x v) ∧
      (∀ b a x, x ∈ B.patch a → ∃ z m, Split g o dim x z ((T b).val a x) m ∧
        ∀ v, z v = dA (A a) (b.val a) x v) ∧
      (∀ b a x, x ∈ B.patch a → ∀ v, (S b).val a x v =
        let e := basis x
        Neg.neg (∑ i, ∑ j, (gram g x e)⁻¹ i j •
          (diff (fun y => part (b.val a) y (extend x (e i) y)) x (e j) +
          (part (A a) x (e j) * part (b.val a) x (e i) -
           part (b.val a) x (e i) * part (A a) x (e j)) -
          part (b.val a) x (leviCivita g (extend x (e i)) x (e j))))) ∧
      (∀ z a x, x ∈ B.patch a → ∀ v, part ((Q z).val a) x v =
        adjointTwo g (A a) (z.val a) x v) ∧ ParallelAction B g o dim A D S T Q
end IndexGeometry.GEO12.ASD.Obstruction
