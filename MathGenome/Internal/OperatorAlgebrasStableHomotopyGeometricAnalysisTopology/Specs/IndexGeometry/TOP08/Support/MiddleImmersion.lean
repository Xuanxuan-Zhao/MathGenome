import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelGenerators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ColumnRange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MultiJet

noncomputable section
open scoped Manifold ContDiff unitInterval
open Set IndexGeometry.GEO12
namespace IndexGeometry.TOP08.MiddleSpec
open TOP05.BordismSpec NormalSpec NormalMapSpec PDSpec
open P202.Topology.MappingCylinder JointTopology.Homotopy.HRel.Spec

set_option maxHeartbeats 1600000
variable {k n : ℕ}

def Position (P M : Manifold) (u : Fin n → P → M) : Prop :=
  (∀ i, Immersion P M (u i) ∧ ∀ x, u i x ∈ M.model.interior M) ∧
  (∀ (z : Fin 2 → Fin n × P), Function.Injective z →
    (∀ j l, u (z j).1 (z j).2 = u (z l).1 (z l).2) →
    ∀ a : V M.dim, ∃ v w : V P.dim,
      @id (V M.dim) (mfderiv P.model M.model (u (z 0).1) (z 0).2 v) -
      @id (V M.dim) (mfderiv P.model M.model (u (z 1).1) (z 1).2 w) = a) ∧
  ∀ (z : Fin 3 → Fin n × P), Function.Injective z →
    (∀ j l, u (z j).1 (z j).2 = u (z l).1 (z l).2) → False

def generalPosition : Prop :=
  ∀ (P M : Manifold) [CompactSpace P], P.model.boundary P = ∅ →
    0 < P.dim → M.dim = 2 * P.dim →
    ∀ (n : ℕ) (f : Fin n → C(P,M)), (∀ i x, f i x ∈ M.model.interior M) →
    ∃ u : Fin n → C(P,M), Position P M (fun i => u i) ∧ ∀ i, (f i).Homotopic (u i)

structure Sphere (k : ℕ) where
  P : Manifold
  dim : P.dim = k
  closed : GEO12.Closed P
  e : P → V (k+1)
  smooth : Embedded P e
  image : range e = {v | ∑ i, v i * v i = 1}
  z : Absolute (space P) k
  generator : ∀ a : Absolute (space P) k, ∃! m : ℤ, m • z = a

/-- A cone coordinate of 0 denotes the centre. -/
structure Core (P M X : Type) [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace X] (f : C(M,X)) where
  u : C(P,M)
  disk : C(I × P,X)
  centre : ∀ x y, disk (0,x) = disk (0,y)
  rim : ∀ x, disk (1,x) = f (u x)

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}

/-- The full pair homotopy, also usable upstairs with the lifted arrow. -/
def collar : Prop :=
  ∀ {P M Y : Type} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace Y]
    {f : C(M,Y)} (c : Core P M Y f) (v : C(P,M)) (h : c.u.Homotopy v),
    ∃ d : C(I × I × P,Y), (∀ r x, d (0,r,x) = c.disk (r,x)) ∧
      (∀ t x, d (t,0,x) = c.disk (0,x)) ∧ ∀ t x, d (t,1,x) = f (h (t,x))


/-- Use the pullback of the target universal cover. Its second projection is
the lift of f. The disk itself is recorded upstairs. -/
def represent : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ {X : TopCat.{0}} [ConnectedSpace X] {A : NormalSpec.Oriented X}
    (R : Representative (2*k) A) [ConnectedSpace R.M],
    relativeConnected k (range (bottom R.f)) →
    ∀ (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y] (p : C(Y,X)),
    IsCoveringMap p →
    let U := CoveringSpec.Pull R.f p
    let g : C(U,Y) := ⟨fun q => q.val.2, continuous_snd.comp continuous_subtype_val⟩
    ∀ (n : ℕ) (a : Fin n → Absolute (TopCat.of U) k),
    (∀ i, degreeOne (TopCat.ofHom g) (a i) 0) →
    ∃ (S : Sphere k) (c : Fin n → Core S.P U Y g),
      (∀ i, degreeOne (TopCat.ofHom (c i).u) S.z (a i)) ∧
      Position S.P R.M (fun i x => ((c i).u x).val.1)

variable {B : Type} [TopologicalSpace B] (R : Representative (2*k) A)

structure Family (R : Representative (2*k) A) (B : Type) [TopologicalSpace B] where
  u : C(B,R.M)
  disk : C(I × B,X)
  rim : ∀ x, disk (1,x) = R.f (u x)

/-- Trivialize the stabilized target over the disk, with an oriented basis
in the order of the original bundle followed by the extra coordinates. -/
structure Triv (F : Family R B) (r : ℕ) (same : B → B → Prop) where
  size : 2*k+r = R.b.ambient
  basis : ∀ y : I × B, Module.Basis (Fin r) ℝ ((stabilized A R.b.extra).Fiber (F.disk y))
  cont : ∀ i, Continuous (fun y => (stabilized A R.b.extra).point (F.disk y) (basis y i))
  reference : V R.b.ambient ≃ₗ[ℝ] V R.b.ambient
  standard : 0 < r → ∀ v, reference v = v
  positive : ∀ y, ∃ h : (A.bundle.part (A.bundle.rank (F.disk y))).rank + R.b.extra = r,
    let a := (blockFrame A R.b.extra (F.disk y)).reindex (finSumFinEquiv.trans (finCongr h))
    polarity (a.toMatrix (basis y)).det * polarity (LinearMap.det reference.toLinearMap) = chartSign A (F.disk y)
  constant : ∀ x y, same x y →
    ∀ i, HEq (basis (0,x) i) (basis (0,y) i)
  tail : B → V r →ₗ[ℝ] V R.b.ambient
  matchRim : ∀ x i, ∃ v : (stabilized A R.b.extra).Fiber (R.f (F.u x)),
    HEq v (basis (1,x) i) ∧ tail x (Pi.single i 1) = ((R.b.iso (F.u x)).symm v).val

abbrev Columns := V (2*k) →ₗ[ℝ] V R.b.ambient

def Actual (F : Family R B) (L : B → Columns R) : Prop :=
  Continuous (fun p : B × V (2*k) => L p.1 p.2) ∧
  ∀ x, Function.Injective (L x) ∧
    range (L x) = range (derivative R.M R.b.emb (F.u x))

/-- A homotopy of full frames from the standard frame to the tangent
columns followed by the prescribed normal columns. -/
abbrev PathGL := I × B → V R.b.ambient ≃ₗ[ℝ] V R.b.ambient

variable {R} {r : ℕ} {F : Family R B} {same : B → B → Prop}
def Stable (T : Triv R F r same) (L : B → Columns R) (H : PathGL (B := B) R) : Prop :=
  Continuous (fun p : (I × B) × V R.b.ambient => H p.1 p.2) ∧
  (∀ x v, H (0,x) v = T.reference v) ∧
  ∀ x v w, H (1,x) (resize T.size (Fin.append v w)) = L x v + T.tail x w

def single : Prop :=
  ∀ {k : ℕ}, 3 ≤ k → ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    (R : Representative (2*k) A) (S : Sphere k) (F : Family R S.P),
    (∀ x y, F.disk (0,x) = F.disk (0,y)) →
    (∃ r, Nonempty (Triv R F r (fun _ _ => True))) ∧
    ∀ r (T : Triv R F r (fun _ _ => True)), ∃ L H, Actual R F L ∧ Stable T L H

def cylinder : Prop :=
  ∀ {k : ℕ}, 3 ≤ k → ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    (R : Representative (2*k) A) (S : Sphere k) (F : Family R (I × S.P)),
    (∀ t x y, F.disk (0,t,x) = F.disk (0,t,y)) →
    (∃ r, Nonempty (Triv R F r (fun x y => x.1 = y.1))) ∧
    ∀ r (T : Triv R F r (fun x y => x.1 = y.1)) (L : I × S.P → Columns R) (H : PathGL (B := I × S.P) R),
    (∀ t : I, t = 0 ∨ t = 1 →
      Continuous (fun p : (I × S.P) × V R.b.ambient => H (p.1.1,t,p.1.2) p.2) ∧
      (∀ x v, H (0,t,x) v = T.reference v) ∧
      ∀ x v w, H (1,t,x) (resize T.size (Fin.append v w)) = L (t,x) v + T.tail (t,x) w ∧
        range (L (t,x)) = range (derivative R.M R.b.emb (F.u (t,x)))) →
    ∃ L' H', Actual R F L' ∧ Stable T L' H' ∧
      ∀ t : I, t = 0 ∨ t = 1 → ∀ x, L' (t,x) = L (t,x) ∧ ∀ a, H' (a,t,x) = H (a,t,x)

/-- The first normal coordinate is radial, with the tangent-first sign
for the outward-first sphere orientation. -/
def radial (S : Sphere k) (hk : 3 ≤ k) (x : S.P) (v : Tangent S.P x) (w : V k) :
    V (2*k) :=
  resize (show k+1+(k-1) = 2*k by omega)
    (Fin.append (derivative S.P S.e x v + ((-1 : ℝ)^k * w ⟨0,by omega⟩) • S.e x)
      (fun i : Fin (k-1) => w ⟨i.val+1,by omega⟩))

/-- Transport along the whole monomorphism homotopy in the ambient embedding.
The last k columns at time one then give a frame modulo the differential,
and Stable supplies the comparison over the core collar. -/
def transport : Prop :=
  ∀ {k : ℕ} (hk : 3 ≤ k) {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    (R : Representative (2*k) A) (S : Sphere k) (F : Family R S.P),
    (∀ x y, F.disk (0,x) = F.disk (0,y)) → Immersion S.P R.M F.u →
    ∀ r (T : Triv R F r (fun _ _ => True)) L H, Actual R F L → Stable T L H →
    ∀ J : I → ∀ x : S.P, Tangent S.P x →ₗ[ℝ] V R.b.ambient,
    Continuous (fun p : I × TangentBundle S.P.model S.P => J p.1 p.2.1 p.2.2) →
    (∀ t x, Function.Injective (J t x) ∧
      range (J t x) ⊆ range (derivative R.M R.b.emb (F.u x))) →
    (∀ x v, J 0 x v = L x (radial S hk x v 0)) →
    (∀ x v, J 1 x v = derivative R.M R.b.emb (F.u x)
      (mfderiv S.P.model R.M.model F.u x v)) →
    ∃ (D : I → S.P → Columns R) (K : I → PathGL (B := S.P) R),
      D 0 = L ∧ K 0 = H ∧
      Continuous (fun p : I × S.P × V (2*k) => D p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : I × (I × S.P) × V R.b.ambient => K p.1 p.2.1 p.2.2) ∧
      ∀ t, Actual R F (D t) ∧ Stable T (D t) (K t) ∧
        ∀ x v, D t x (radial S hk x v 0) = J t x v

end IndexGeometry.TOP08.MiddleSpec
