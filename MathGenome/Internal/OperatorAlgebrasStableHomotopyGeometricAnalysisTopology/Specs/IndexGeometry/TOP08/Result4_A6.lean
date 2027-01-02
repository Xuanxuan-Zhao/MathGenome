import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.EvenFrame
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Intersections

noncomputable section
open scoped Manifold unitInterval
namespace IndexGeometry.TOP08.FramedKernelSpec
open GEO12 MiddleSpec NormalMapSpec PDSpec IntersectionSpec
open P202Specs.Topology JointTopology.Homotopy.HCover.Spec
open P202.Topology.MappingCylinder JointTopology.Homotopy.HRel.Spec
open Quadratic (Lambda Q project bar)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ} {M P : Manifold} {b : M}
abbrev Chain {M : Manifold} (b : M) (k : ℕ) := Cn (Total b) k
abbrev RingAt {M : Manifold} (b : M) := Lambda (Pi1 M b)
abbrev Pairing {M : Manifold} (b : M) (k : ℕ) := Chain b k → Chain b k → RingAt b

def Value (L : Pairing b k) (x : Chain b k) (q : Q (Pi1 M b) k) : Prop :=
  ∃ a, q = project k a ∧ L x x = a + bar a

def Refinement (D : Pi1 M b → C(Total b,Total b)) (L : Pairing b k) : Prop :=
  ∀ x, cycle x → ∀ q, Value L x q →
    (∀ y, cycle y → homologous x y → ∀ t, Value L y t ↔ t = q) ∧
    (∀ y, cycle y → ∀ t, Value L y t →
      cycle (x+y) ∧ Value L (x+y) (q+t+project k (L x y))) ∧
    ∀ a, cycle (right D x a) ∧ ∀ v, project k v = q →
      Value L (right D x a) (project k (bar a * v * a))

def PairData (h : k+k=M.dim) (o : GEO12.Orientation M)
    (D : Pi1 M b → C(Total b,Total b)) (L : Pairing b k) : Prop :=
  (∀ g x, D g x = prepend g x) ∧ Laws D L ∧ Counts h o L ∧
  (∀ y, cycle y → (∃ φ, Dual o h y φ) ∧
    ∀ φ, Dual o h y φ → ∀ x, cycle x → ∀ g,
      (L x y).coeff g = φ (imageChain (D g⁻¹) x))

def quadratic : Prop :=
  ∀ (M : Manifold) [ConnectedSpace M] (b : M) (k : ℕ), Even k →
    ∀ (h : k+k=M.dim) (o : GEO12.Orientation M),
      (∃ D L, PairData (b:=b) h o D L) ∧
      ∀ D L, PairData (b:=b) h o D L → Refinement D L

def Orders (f : C(P,Total b)) (r : Finset (P × P)) (a : P × P → Pi1 M b) : Prop :=
  (∀ i ∈ r, i.1 ≠ i.2 ∧ baseMap f i.1 = baseMap f i.2) ∧
  (∀ x y, x ≠ y → baseMap f x = baseMap f y → ((x,y) ∈ r ↔ (y,x) ∉ r)) ∧
  ∀ i ∈ r, prepend (a i) (f i.2) = f i.1

def Counted (h : P.dim+P.dim=M.dim) (o : GEO12.Orientation M) (f : C(P,Total b))
    (u : GEO12.Orientation P) (x : Chain b P.dim) : Prop :=
  (∃ r a, Orders f r a) ∧
  ∀ D L, PairData (b:=b) h o D L → ∀ r a, Orders f r a →
    Value L x (project P.dim (∑ i ∈ r,
      MonoidAlgebra.single (a i) (orientedSign h o u f f i.1 i.2)))

variable {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
def Extends (hk : 4 ≤ k) (R : Representative (2*k) A) (S : Sphere k)
    (c : Core S.P R.M Z R.f) : Prop :=
  let F : MiddleSpec.Family R S.P := ⟨c.u,c.disk,c.rim⟩
  (∃ r, Nonempty (Triv R F r (fun _ _ => True))) ∧
  ∀ r (T : Triv R F r (fun _ _ => True)), ∃ L H, Actual R F L ∧ Stable T L H ∧
    ∀ x v, L x (radial S (by omega) x v 0) = NormalSpec.derivative R.M R.b.emb (F.u x)
      (mfderiv S.P.model R.M.model F.u x v)

variable {Y : Type} [TopologicalSpace Y]
def representatives : Prop :=
  ∀ {k : ℕ} (hk : 4 ≤ k), Even k → ∀ {Z : TopCat.{0}} [ConnectedSpace Z]
    {A : NormalSpec.Oriented Z} (R : Representative (2*k) A),
    relativeConnected k (Set.range (bottom R.f)) →
    ∀ (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y] (p : C(Y,Z)),
    IsCoveringMap p →
    let U := CoveringSpec.Pull R.f p
    let g : C(U,Y) := ⟨fun q => q.val.2, continuous_snd.comp continuous_subtype_val⟩
    ∀ (n : ℕ) (a : Fin n → Absolute (TopCat.of U) k),
    (∀ i, degreeOne (TopCat.ofHom g) (a i) 0) →
    ∃ (S : Sphere k) (c : Fin n → Core S.P R.M Z R.f) (v : Fin n → C(S.P,U)),
      Position S.P R.M (fun i => (c i).u) ∧
      ∀ i, (∀ x, (v i x).val.1 = (c i).u x) ∧
        degreeOne (TopCat.ofHom (v i)) S.z (a i) ∧ Extends hk R S (c i)

/-- Compare the pullback model of the source cover with the path model. -/
def identification : Prop :=
  ∀ {k : ℕ}, 4 ≤ k → ∀ {Z : TopCat.{0}} [ConnectedSpace Z]
    {A : NormalSpec.Oriented Z} (R : Representative (2*k) A),
    relativeConnected k (Set.range (bottom R.f)) →
    ∀ (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y] (p : C(Y,Z)),
    IsCoveringMap p → ∀ b : R.M, ∃ e : CoveringSpec.Pull R.f p ≃ₜ Total b,
      ∀ x, down (e x) = x.val.1

/-- The diagonal for every lift of every framed representative. The generator
may have either sign, since both slots use the same cycle. -/
def diagonal : Prop :=
  ∀ {k : ℕ} (hk : 4 ≤ k), Even k → ∀ {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    (R : Representative (2*k) A) [ConnectedSpace R.M] (S : Sphere k)
    (n : ℕ) (c : Fin n → Core S.P R.M Z R.f),
    Position S.P R.M (fun i => (c i).u) → ∀ i, Extends hk R S (c i) →
    ∀ (b : R.M) (f : C(S.P,Total b)), (∀ x, down (f x) = (c i).u x) →
    ∃ (u : GEO12.Orientation S.P) (d : cycles (X:=space S.P) ∅ k),
      cls d = S.z ∧ cycle d.val ∧
      Counted (show S.P.dim + S.P.dim = R.M.dim by rw [S.dim,R.dim,two_mul])
        R.o f u (imageChain f (S.dim.symm ▸ d.val : Cn S.P S.P.dim))

end IndexGeometry.TOP08.FramedKernelSpec
