import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC02_02

noncomputable section
namespace IndexGeometry.GEO12.C02_04
open Geometry Forms Exterior Operators
open scoped ComplexConjugate
variable {M : Manifold} {E : SmoothBundle M ℂ} {q p : ℕ}

def exactForm (D : E.Connection) : ∀ k, BundleForm E k → Prop
  | 0, u => u = 0
  | k+1, u => ∃ v : BundleForm E k, CovariantExterior D v u

/-- Coordinates for the chapter's finite elliptic complex of smooth forms,
with the induced form metrics and volume pairing. -/
structure DeRhamComplex (g : RiemannianMetric M) (D : E.Connection) (h : E.Metric) where
  C : FirstOrderComplex M ℂ (M.dim+1)
  elliptic : C.Elliptic
  A : C.Adjoints
  ν : Sobolev.DensityMeasure A.density
  P : ChartPartition M
  b : ∀ x : M, Frame M x
  onb : ∀ x, orthonormal g x (b x)
  form : ∀ i, (C.B i).sections → BundleForm E i.val
  inj : ∀ i, Function.Injective (form i)
  add : ∀ i u v, form i (u+v) = form i u + form i v
  scale : ∀ i (c : ℂ) u x t, form i (c • u) x t = c • (@id (E.fiber x) (form i u x t))
  smooth : ∀ i u, SmoothForm (form i u)
  onto : ∀ i u, SmoothForm u → ∃ v, form i v = u
  closed : ∀ i u, u ∈ C.cycles i ↔ CovariantExterior D (form i u) 0
  exact : ∀ i u, u ∈ LinearMap.range (block C.d (prev i) i) ↔ exactForm D i.val (form i u)
  metric : ∀ i u v, L2 g h P b (form i u) (form i v) =
    Sobolev.l2Pair ν (A.metric i) Set.univ u.val v.val

/-- The second form is in metric coordinates for the dual, i.e. its
value w denotes the functional v ↦ h(v,w). -/
def wedgeIntegral (h : E.Metric) (o : Orientation M) (P : ChartPartition M)
    (e : q+p=M.dim) (u : BundleForm E q) (v : BundleForm E p) (z : ℂ) : Prop :=
  ∃ w : ScalarForm M ℂ M.dim, integrateForm o P w = z ∧
    ∀ x t, w x t = ((q.factorial:ℝ) * p.factorial)⁻¹ •
      ∑ σ : Equiv.Perm (Fin M.dim), Equiv.Perm.sign σ •
        h.h x (u x (fun i => t (σ (Fin.cast e (Fin.castAdd p i)))))
          (v x (fun j => t (σ (Fin.cast e (Fin.natAdd q j)))))

def Duality {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (X : Submodule ℂ U) (Y : Submodule ℂ W) (I : U → W → ℂ → Prop) :=
  ∃ B : (U ⧸ X) →ₗ[ℂ] (W ⧸ Y) →ₛₗ[starRingEnd ℂ] ℂ,
    (∀ u v, I u v (B (X.mkQ u) (Y.mkQ v))) ∧
    (∀ u, u ≠ 0 → ∃ v, B u v ≠ 0) ∧
    (∀ v, v ≠ 0 → ∃ u, B u v ≠ 0)

set_option maxHeartbeats 800000
/-- In the unitary metric coordinates the dual differential is the same
real operator and scalar multiplication on the dual is conjugated. -/
def result : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M) (o : Orientation M)
    {E : SmoothBundle M ℂ} (D : E.Connection) (h : E.Metric), Flat D →
    Integration.Compatible D h →
    (∃ τ : ∀ x, E.fiber x ≃ₛₗ[starRingEnd ℂ] Module.Dual ℂ (E.fiber x),
      (∀ x v w, τ x w v = h.h x v w) ∧
      ∀ (s t : E.Section) (L : ℂ →L[ℝ] ℝ) (x : M) (v : Tangent M x),
        Geometry.d (fun y => L (τ y (t.val y) (s.val y))) x v =
          L (τ x (t.val x) (covD D s.val x v)) + L (τ x (covD D t.val x v) (s.val x))) ∧
    ∀ (R : DeRhamComplex g D h)
    (i j : Fin (M.dim+1)) (e : i.val+j.val=M.dim),
    (∃ S : R.C.harmonic R.A i ≃ₗ[ℂ] R.C.harmonic R.A j,
      ∀ u, StarGraph g o e (R.form i u.val) (R.form j (S u).val)) ∧
    Duality (U := ↥(R.C.cycles i)) (W := ↥(R.C.cycles j)) (R.C.boundaries i) (R.C.boundaries j) (fun u v =>
      wedgeIntegral h o R.P e (R.form i u.val) (R.form j v.val))

scoped instance fiberComm (x : M) : @SMulCommClass ℝ ℂ (E.fiber x)
    (Module.restrictScalars ℝ ℂ (E.fiber x)).toSMul _ :=
  ⟨fun r k v => smul_comm (algebraMap ℝ ℂ r) k v⟩

/-- Closed and coclosed, using the star formula for the codifferential. -/
def harmonicForms (g : RiemannianMetric M) (o : Orientation M) (D : E.Connection)
    (e : q+p=M.dim) (u : BundleForm E q) :=
  CovariantExterior D u 0 ∧ ∃ v : BundleForm E p,
    StarGraph g o e u v ∧ CovariantExterior D v 0

def harmonicResult : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M) (o : Orientation M)
    {E : SmoothBundle M ℂ} (D : E.Connection) (h : E.Metric), Flat D →
    Integration.Compatible D h → ∀ (q p : ℕ) (e : q+p=M.dim),
    ∃ (U : Submodule ℂ (BundleForm E q)) (V : Submodule ℂ (BundleForm E p)),
      (∀ u, u ∈ U ↔ harmonicForms g o D e u) ∧
      (∀ v, v ∈ V ↔ harmonicForms g o D ((Nat.add_comm p q).trans e) v) ∧
      ∃ T : U ≃ₗ[ℂ] V, ∀ u, StarGraph g o e u.val (T u).val

def pairingResult : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M) (o : Orientation M)
    {E : SmoothBundle M ℂ} (D : E.Connection) (h : E.Metric), Flat D →
    Integration.Compatible D h → ∀ (P : ChartPartition M) (q p : ℕ) (e : q+p=M.dim),
    ∃ (U : Submodule ℂ (BundleForm E q)) (V : Submodule ℂ (BundleForm E p))
      (X : Submodule ℂ U) (Y : Submodule ℂ V),
      (∀ u, u ∈ U ↔ CovariantExterior D u 0) ∧
      (∀ v, v ∈ V ↔ CovariantExterior D v 0) ∧
      (∀ u : U, u ∈ X ↔ exactForm D q u.val) ∧
      (∀ v : V, v ∈ Y ↔ exactForm D p v.val) ∧
      Duality X Y (fun u v => wedgeIntegral h o P e u.val v.val)

def descentResult : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (_g : RiemannianMetric M) (o : Orientation M)
    {E : SmoothBundle M ℂ} (D : E.Connection) (h : E.Metric), Flat D →
    Integration.Compatible D h → ∀ (P : ChartPartition M) (q p : ℕ) (e : q+p=M.dim),
    ∃ (U : Submodule ℂ (BundleForm E q)) (V : Submodule ℂ (BundleForm E p))
      (X : Submodule ℂ U) (Y : Submodule ℂ V),
      (∀ u, u ∈ U ↔ CovariantExterior D u 0) ∧
      (∀ v, v ∈ V ↔ CovariantExterior D v 0) ∧
      (∀ u : U, u ∈ X ↔ exactForm D q u.val) ∧
      (∀ v : V, v ∈ Y ↔ exactForm D p v.val) ∧
      ∃ B : (↥U ⧸ X) →ₗ[ℂ] (↥V ⧸ Y) →ₛₗ[starRingEnd ℂ] ℂ,
        ∀ (u : U) (v : V), wedgeIntegral h o P e u.val v.val (B (X.mkQ u) (Y.mkQ v))

end IndexGeometry.GEO12.C02_04
