import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SpinCFormula
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KahlerLift

noncomputable section
namespace IndexGeometry.GEO12.C0504
open Geometry Forms Spin Kahler

variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W T : SmoothBundle M ℂ}

def root : ℂ := ↑(Real.sqrt 2)

/-- Exterior multiplication by the (0,1) projection of the metric dual,
in the Clifford normalization of the unitary coframe. -/
def wedge (A : ComplexAtlas M) (C : CliffordModule g T) (x : M) (v : Tangent M x) :=
  (2 * root)⁻¹ • (C.c x v - Complex.I • C.c x (complexStructure A x v))

/-- Component notation for the total exterior bundle with W coefficients.
The two operations are specified on fibers and unalternated tensor derivatives.
No condition on the Dirac operator or the Dolbeault differential is imposed. -/
structure ExteriorCoordinates (A : ComplexAtlas M) (D : W.Connection)
    (C : CliffordModule g T) where
  ev : ∀ (x : M) (q : ℕ), (Fin q → Tangent M x) → T.fiber x →ₗ[ℂ] W.fiber x
  part : ∀ q, Sec T → BiForm W 0 q
  evaluate : ∀ q s x v u, part q s x v u = ev x q v (s x)
  smooth : ∀ q (s : T.Section), SmoothBiForm A (part q s.val)
  zero : ∀ x v t, ev x 0 Fin.elim0 (wedge A C x v t) = 0
  exterior : ∀ x v t q (w : Fin (q+1) → Tangent M x),
    ev x (q+1) w (wedge A C x v t) =
      ∑ i : Fin (q+1), ((-1 : ℂ)^i.val *
        (((g.g x v (w i) : ℂ) + Complex.I * g.g x v (complexStructure A x (w i))) / 2)) •
          ev x q (i.removeNth w) t
  tensor : ∀ (s : T.Section) q U, IsOpen U → ∀ X : Fin q → TangentField M,
    (∀ j, VectorFieldOn M U (X j)) → ∀ x ∈ U, ∀ v,
      ev x q (fun j => X j x) (covD C.D s.val x v) =
        covD D (fun y => ev y q (fun j => X j y) (s.val y)) x v -
          ∑ j, ev x q (Function.update (fun k => X k x) j
            (leviCivita g (X j) x v)) (s.val x)

def adjoint (C : CliffordModule g T) (P Q : Sec T → Sec T) : Prop :=
  ∀ (s t : T.Section) (L : ℂ →L[ℝ] ℝ),
    ∃ G : P202.MetricData.RiemannianMetric M.presentation,
      Transport.Matches g G ∧ P202.GreenData.IntegralZero G
        (fun x => L (C.h.h x (P s.val x) (t.val x) - C.h.h x (s.val x) (Q t.val x)))

/-- The Clifford projection in the canonical model is wedge by the
projected metric dual. The real axes have coframe coefficient 1/√2. -/
def projection : Prop :=
  ∀ n : ℕ, ∀ j : Fin (n/2),
    (2 * root)⁻¹ • (paired n (2*j.val) - Complex.I • paired n (2*j.val+1)) =
      root⁻¹ • creation n j.val ∧
    (2 * root)⁻¹ • (paired n (2*j.val+1) + Complex.I • paired n (2*j.val)) =
      (Complex.I / root) • creation n j.val

def identity : Prop :=
  ∀ {M : Manifold} (A : ComplexAtlas M) (g : RiemannianMetric M), IsKahler A g →
    ∀ {W T : SmoothBundle M ℂ} (H : HolomorphicBundle A W) (h : W.Metric)
      (D : W.Connection), Represents H D (fun a => form A (gramH H h a)) →
    ∀ (C : CliffordModule g T) (F : ExteriorCoordinates A D C),
    ∃ P Q : Sec T → Sec T, adjoint C P Q ∧
      ∀ s : T.Section, T.SectionOn Set.univ (P s.val) ∧ T.SectionOn Set.univ (Q s.val) ∧
        (∀ x, F.ev x 0 Fin.elim0 (P s.val x) = 0) ∧
        (∀ q, Dolbeault H (F.part q s.val) (F.part (q+1) (P s.val))) ∧
        ∀ x, dirac C s.val x = root • (P s.val x + Q s.val x)


namespace Direct
variable {q : ℕ}

def anti (A : ComplexAtlas M) (u : BundleForm W q) : Prop :=
  ∀ x v i, u x (Function.update v i (complexStructure A x (v i))) =
    (-Complex.I) • (@id (W.fiber x) (u x v))

def bi (u : BundleForm W q) : BiForm W 0 q := fun x =>
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  (AlternatingMap.constLinearEquivOfIsEmpty (R' := ℝ) (M'' := Tangent M x) (ι := Fin 0)).toLinearMap.compAlternatingMap (u x)

/-- Tensor connection in a chart extension. -/
def deriv (g : RiemannianMetric M) (D : W.Connection) (u : BundleForm W q)
    (x : M) (p : Tangent M x) (v : Fin q → Tangent M x) : W.fiber x :=
  covD D (fun y => u y (fun i => extend x (v i) y)) x p -
    ∑ i, u x (Function.update v i (leviCivita g (extend x (v i)) x p))

def metric (h : W.Metric) (u v : BundleForm W q) (x : M) (b : Frame M x) :=
  (q.factorial : ℂ)⁻¹ * ∑ t : Fin q → Fin M.dim, h.h x (u x (b ∘ t)) (v x (b ∘ t))

/-- Degree components of the canonical Dirac sum divided by √2.
The action on real vectors is √2 times projected wedge minus insertion
(on antiholomorphic forms insertion automatically projects the vector). -/
def up (A : ComplexAtlas M) (g : RiemannianMetric M) (D : W.Connection)
    (u : BundleForm W q) (x : M) (b : Frame M x) (v : Fin (q+1) → Tangent M x) :=
  ∑ j, ∑ i : Fin (q+1), ((-1 : ℂ)^i.val *
    (((g.g x (b j) (v i) : ℂ) + Complex.I * g.g x (b j) (complexStructure A x (v i))) / 2)) •
      deriv g D u x (b j) (i.removeNth v)

def down (g : RiemannianMetric M) (D : W.Connection)
    (w : BundleForm W (q+1)) (x : M) (b : Frame M x) (v : Fin q → Tangent M x) :=
  -∑ j, deriv g D w x (b j) (Matrix.vecCons (b j) v)

def formula : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (A : ComplexAtlas M) (g : RiemannianMetric M),
    IsKahler A g → ∀ {W : SmoothBundle M ℂ} (H : HolomorphicBundle A W) (h : W.Metric)
    (D : W.Connection), Represents H D (fun a => form A (gramH H h a)) →
    ∀ q (u : BundleForm W q), SmoothForm u → anti A u →
    ∃ v : BundleForm W (q+1), Dolbeault H (bi u) (bi v) ∧
      (∀ x b, orthonormal g x b → ∀ z, root • up A g D u x b z =
        root • (@id (W.fiber x) (v x z))) ∧
      ∀ w : BundleForm W (q+1), SmoothForm w → anti A w →
      ∃ t : BundleForm W q, SmoothForm t ∧ anti A t ∧
        (∀ x b, orthonormal g x b → ∀ z, root • down g D w x b z =
          root • (@id (W.fiber x) (t x z))) ∧
        ∀ (b : ∀ x : M, Frame M x), (∀ x, orthonormal g x (b x)) →
        ∀ L : ℂ →L[ℝ] ℝ, ∃ G : P202.MetricData.RiemannianMetric M.presentation,
          Transport.Matches g G ∧ P202.GreenData.IntegralZero G
            (fun x => L (metric h v w x (b x) - metric h u t x (b x)))
namespace Local
open KahlerLift
open scoped Matrix
abbrev Idx (M : Manifold) := Fin (M.dim / 2)
def first {n : ℕ} (j : Fin (n/2)) : Fin n := ⟨2*j.val,by omega⟩
def second {n : ℕ} (j : Fin (n/2)) : Fin n := ⟨2*j.val+1,by omega⟩

structure Adapted (A : ComplexAtlas M) (g : RiemannianMetric M) where
  U : Set M
  opened : IsOpen U
  b : ∀ x : M, Frame M x
  smooth : FrameOn M U b
  onb : ∀ x ∈ U, orthonormal g x (b x)
  pair : ∀ x ∈ U, ∀ j : Idx M, b x (second j) = complexStructure A x (b x (first j))

variable (E F : Adapted A g)
def axisE (i : Idx M) : TangentField M := fun x => E.b x (first i)
def coord (x : M) (i : Idx M) (v : Tangent M x) : ℂ :=
  ↑(g.g x (E.b x (first i)) v) + Complex.I * ↑(g.g x (E.b x (second i)) v)
def theta (x : M) (i : Idx M) (v : Tangent M x) := star (coord E x i v) / root
def change (x : M) : CM M.dim := Matrix.of fun i j => coord E x i (axisE F j x)
def conn (x : M) (v : Tangent M x) : CM M.dim :=
  Matrix.of fun i j => coord E x i (leviCivita g (axisE E j) x v)

/-- Compare the exterior representations on generators. In a unitary frame
the dual conjugate transition and connection act on all wedge powers by
the vacuum and creation rules. -/
def comparison (even : Even M.dim) (x : M) (v : Tangent M x) : Prop :=
  let R := change E F x
  let B := conn E x v
  Rᴴ * R = 1 ∧ Bᴴ = -B ∧
  (∀ i j, realify even R i j = g.g x (E.b x i) (F.b x j)) ∧
  (∀ i j, realify even B i j = g.g x (E.b x i) (leviCivita g (fun y => E.b y j) x v)) ∧
  (∀ j z, theta F x j z = ∑ i, R i j * theta E x i z) ∧
  ((R.map (starRingEnd ℂ))ᵀ)⁻¹ = R ∧ -(B.map (starRingEnd ℂ))ᵀ = B ∧
  R.det * ((R⁻¹)ᵀ).det = 1 ∧ -(-(Bᵀ)).trace = B.trace ∧
  (∃ S : Spin.Mat M.dim, LiftElement true (realify even R) S R.det ∧
    (∀ I, S I ∅ = if I = ∅ then 1 else 0) ∧
    ∀ j : Idx M, S * creation M.dim j = wedgeColumn R j * S) ∧
  (∀ I, liftedForm even B I ∅ = 0) ∧
  ∀ j : Idx M, liftedForm even B * creation M.dim j - creation M.dim j * liftedForm even B =
    wedgeColumn B j

/-- Actual components in the coframe, with the common degree normalization
omitted. The slot correction is the exterior derivation of B. -/
def components (x : M) : Prop :=
  ∀ {W : SmoothBundle M ℂ} (h : W.Metric) (D : W.Connection), Integration.Compatible D h →
  ∀ q (u : BundleForm W q), SmoothForm u → anti A u →
  ∀ (p : Tangent M x) (r : Fin q → Idx M),
    let t := fun y => fun k => axisE E (r k) y
    deriv g D u x p (t x) =
      covD D (fun y => u y (t y)) x p +
        ∑ k, ∑ i, conn E x p (r k) i •
          (@id (W.fiber x) (u x (Function.update (t x) k (axisE E i x))))

/-- Paired generators ε-ι, i(ε+ι), acting on the actual alternating tensors. -/
def action (x : M) : Prop :=
  ∀ {W : SmoothBundle M ℂ} (h : W.Metric) (D : W.Connection), Integration.Compatible D h →
  Closed M → ∀ q (u : BundleForm W q) (w : BundleForm W (q+1)), SmoothForm w → anti A w →
  (∀ z, root • up A g D u x (E.b x) z =
    ∑ j : Idx M, ∑ k : Fin (q+1), ((-1 : ℂ)^k.val * theta E x j (z k)) •
      (deriv g D u x (axisE E j x) (k.removeNth z) +
        Complex.I • deriv g D u x (E.b x (second j)) (k.removeNth z))) ∧
  ∀ z, root • down g D w x (E.b x) z =
    ∑ j : Idx M, root • (-deriv g D w x (axisE E j x) (Matrix.vecCons (axisE E j x) z) +
      Complex.I • deriv g D w x (E.b x (second j)) (Matrix.vecCons (axisE E j x) z))


/-- Coefficients converting the holomorphic coordinate frame to the adapted
frame (the two index sets have the same size). -/
def label (A : ComplexAtlas M) : Fin A.n ≃ Idx M :=
  finCongr (by have := A.dimension; omega)

def mixed (a y : M) : Kahler.Mat A.n :=
  Matrix.of fun i j => coord E y (label A i) (axis A a j y)

def determinantGauge (x : M) : Prop :=
  ∀ a, x ∈ (A.chart a).source →
    IsUnit (mixed E a x).det ∧ ∀ v,
      Spin.diff (fun y => (mixed E a y).det) x v +
        (conn E x v).trace * (mixed E a x).det =
          (mixed E a x).det * (form A (tangentGram A g a) x v).trace

/-- Axis evaluations separate forms, and on overlaps each slot transforms
by the conjugate tangent matrix. -/
def coordinates (x : M) : Prop :=
  ∀ {W : SmoothBundle M ℂ} (q : ℕ) (u : BundleForm W q), anti A u →
    ((∀ r : Fin q → Idx M, u x (fun k => axisE E (r k) x) = 0) → ∀ z, u x z = 0) ∧
    ∀ z k j, u x (Function.update z k (axisE F j x)) =
      ∑ i, star (change E F x i j) •
        (@id (W.fiber x) (u x (Function.update z k (axisE E i x))))

def frames : Prop :=
  ∀ {M : Manifold} (A : ComplexAtlas M) (g : RiemannianMetric M), IsKahler A g →
  (∀ x : M, ∃ E : Adapted A g, x ∈ E.U) ∧
  ∀ E F : Adapted A g, ∀ x ∈ E.U ∩ F.U, components E x ∧ action E x ∧
    coordinates E F x ∧ determinantGauge E x ∧
    ∀ even v, comparison E F even x v
end Local
end Direct
end IndexGeometry.GEO12.C0504

namespace Specs.IndexGeometry.GEO12
def resultC05_04 : Prop :=
  SpinC.descent ∧ SpinC.formula ∧ KahlerLift.canonical ∧ KahlerLift.parity ∧
  KahlerLift.connection ∧ Kahler.parallel ∧ Kahler.chern ∧
  _root_.IndexGeometry.GEO12.C0504.projection ∧ _root_.IndexGeometry.GEO12.C0504.identity ∧
  _root_.IndexGeometry.GEO12.C0504.Direct.formula ∧
  _root_.IndexGeometry.GEO12.C0504.Direct.Local.frames
end Specs.IndexGeometry.GEO12
