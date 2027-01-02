import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.EvenFrame

noncomputable section
open scoped Manifold ContDiff Topology unitInterval
open Set Filter JointTopology.Kink IndexGeometry.GEO12
namespace IndexGeometry.TOP08.EvenIsolatedKink
open MiddleSpec NormalMapSpec
set_option maxHeartbeats 1600000

variable {k n : ℕ} {P M : Manifold}

structure Patch (k : ℕ) (P M : Manifold) (u : Fin n → P → M) (i : Fin n) where
  e : OpenPartialHomeomorph (X k) P
  c : OpenPartialHomeomorph (Y k) M
  es : ∀ x ∈ e.source, ContMDiffAt 𝓘(ℝ, X k) P.model ∞ e x
  ei : ∀ p ∈ e.target, ContMDiffAt P.model 𝓘(ℝ, X k) ∞ e.symm p
  cs : ∀ z ∈ c.source, ContMDiffAt 𝓘(ℝ, Y k) M.model ∞ c z
  ci : ∀ p ∈ c.target, ContMDiffAt M.model 𝓘(ℝ, Y k) ∞ c.symm p
  inside : c.target ⊆ M.model.interior M
  radius : ℝ
  pos : 0 < radius
  domain : Metric.ball 0 radius ⊆ c.source
  slice : ∀ x : X k, (x,0) ∈ Metric.ball (0 : Y k) radius → x ∈ e.source
  sheet : ∀ z ∈ Metric.ball (0 : Y k) radius, ∀ p, u i p = c z ↔ z.2 = 0 ∧ p = e z.1
  away : ∀ j, j ≠ i → ∀ p, u j p ∉ c '' Metric.ball 0 radius

variable {Z : TopCat.{0}} {f : C(M,Z)} {i : Fin n}

structure Patch.Result [NeZero k] (a : Fin n → Core P M Z f)
    (L : Patch k P M (fun j => (a j).u) i) (s : ℝ) where
  b : Core P M Z f
  h : (a i).u.Homotopy b.u
  D : C(I × I × P,Z)
  start : ∀ r x, D (0,r,x) = (a i).disk (r,x)
  finish : ∀ r x, D (1,r,x) = b.disk (r,x)
  centre : ∀ t x, D (t,0,x) = (a i).disk (0,x)
  rim : ∀ t x, D (t,1,x) = f (h (t,x))
  fixed : ∀ t x, (a i).u x ∉ L.c '' Metric.ball 0 L.radius → h (t,x) = (a i).u x
  localImage : ∀ t x, (a i).u x ∈ L.c '' Metric.ball 0 L.radius →
    h (t,x) ∈ L.c '' Metric.ball 0 L.radius
  position : Position P M (fun j => (Function.update a i b j).u)
  d : ℝ
  pos : 0 < d
  chart : ∀ x ∈ disk k, d • x ∈ L.e.source ∧
    b.u (L.e (d • x)) ∈ L.c '' Metric.ball 0 L.radius ∧
    (d • x, (0 : X k)) ∈ Metric.ball (0 : Y k) L.radius ∧
    (written L.e L.c d (a i).u =ᶠ[𝓝 x] fun y => (y,0)) ∧
    (36 < radiusSq x → b.u =ᶠ[𝓝 (L.e (d • x))] (a i).u)
  outside : ∀ p, p ∉ (fun x => L.e (d • x)) '' disk k → b.u =ᶠ[𝓝 p] (a i).u
  change : normalChange (written L.e L.c d (a i).u) (written L.e L.c d b.u) s

def realizeType : Prop :=
  EvenFrameSpec.kink → EvenFrameSpec.update →
  ∀ {k : ℕ} (hk : 4 ≤ k), Even k → ∀ {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    (R : Representative (2*k) A) (S : Sphere k) (n : ℕ)
    (a : Fin n → Core S.P R.M Z R.f), Position S.P R.M (fun i => (a i).u) →
    ∀ i : Fin n, letI : NeZero k := ⟨by omega⟩
                 ∃ L : Patch k S.P R.M (fun j => (a j).u) i,
                   ∀ s ∈ ({-1,1} : Set ℝ), Nonempty (Patch.Result a L s)

end IndexGeometry.TOP08.EvenIsolatedKink
