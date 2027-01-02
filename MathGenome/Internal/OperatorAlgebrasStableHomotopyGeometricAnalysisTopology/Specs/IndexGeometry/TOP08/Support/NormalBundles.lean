import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bordism
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Collars
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open JointTopology JointTopology.Bundles
open scoped Manifold ContDiff InnerProductSpace
namespace IndexGeometry.TOP08.NormalSpec

variable {d e : ℕ} {M : Manifold} {X : Type*} [TopologicalSpace X]

/-- A finite representative, including the two possible orientations at rank zero. -/
structure Oriented (X : Type*) [TopologicalSpace X] where
  bundle : PlaneBundle ℝ X
  orientation : bundle.Orientation

/-- Reference frame in the selected chart. -/
def frame (A : Oriented X) (x : X) :=
  let D := A.bundle.part (A.bundle.rank x)
  let y : Level A.bundle.rank (A.bundle.rank x) := ⟨x,rfl⟩
  (Module.finBasis ℝ D.F).map
    (VectorBundle.continuousLinearEquivAt ℝ D.F D.E y).symm.toLinearEquiv

def chartSign (A : Oriented X) (x : X) : ℝ :=
  let y : Level A.bundle.rank (A.bundle.rank x) := ⟨x,rfl⟩
  if (A.orientation _).sign y ⟨y,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩
    then 1 else -1

abbrev stabilized (A : Oriented X) (j : ℕ) :=
  A.bundle.sum (PlaneBundle.trivial ℝ X j)

def blockFrame (A : Oriented X) (j : ℕ) (x : X) :=
  let B := PlaneBundle.trivial ℝ X j
  ((frame A x).prod (Pi.basisFun ℝ (Fin j))).map
    (PlaneBundle.Assembly.fiberEquiv (A.bundle.rank.prodMk B.rank)
      (fun i => (A.bundle.jointLeft B i).sum (A.bundle.jointRight B i)) x).toLinearEquiv

def polarity (z : ℝ) : ℝ := if 0 < z then 1 else -1

/-- Isomorphism at a specified finite stage. Compare ordered frames by the
determinant after the order-preserving identification of the index sets. -/
structure StableIso (A B : Oriented X) where
  left : ℕ
  right : ℕ
  iso : (stabilized A left).Iso (stabilized B right)
  oriented : ∀ x, ∃ h : (A.bundle.part (A.bundle.rank x)).rank + left =
      (B.bundle.part (B.bundle.rank x)).rank + right,
    let a := ((blockFrame A left x).map (Transport.fiberIso iso x)).reindex
      ((finSumFinEquiv.trans (finCongr h)).trans finSumFinEquiv.symm)
    chartSign A x = polarity (((blockFrame B right x).toMatrix a).det) * chartSign B x

def derivative (M : Manifold) (u : M → V d) (x : M) : Tangent M x →ₗ[ℝ] V d :=
  (mfderiv M.model 𝓘(ℝ,V d) u x).toLinearMap

def perp (D : Submodule ℝ (V d)) : Submodule ℝ (V d) where
  carrier := {v | ∀ w ∈ D, Frames.pairing w v = 0}
  zero_mem' := by simp [Frames.pairing]
  add_mem' := by
    intro a b ha hb w hw
    simp only [Frames.pairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (ha w hw) (hb w hw)).trans (zero_add _)
  smul_mem' := by
    intro r a ha w hw
    simpa [Frames.pairing, Finset.mul_sum, mul_left_comm] using
      congrArg (r * ·) (ha w hw)

abbrev normal (M : Manifold) (u : M → V d) (x : M) :=
  perp (LinearMap.range (derivative M u x))

/-- The local frame model for subbundles of the TOP05 trivial bundle. -/
def Splitting {Y : Type} [TopologicalSpace Y] (D : Y → Submodule ℝ (V d)) : Prop :=
  Projection.Subbundle (VBundle.trivial ℝ Y d) D ∧
  Projection.Subbundle (VBundle.trivial ℝ Y d) (fun y => perp (D y)) ∧
  ∀ y, IsCompl (D y) (perp (D y))

def ambientType : Prop := ∀ (M : Manifold) [CompactSpace M],
  (∃ d, ∃ u : M → V d, Embedded M u) ∧
  ∀ d (u : M → V d), Embedded M u →
    Splitting (fun x => LinearMap.range (derivative M u x)) ∧
    ∀ x, ∃ L : (Tangent M x × normal M u x) ≃ₗ[ℝ] V d,
      ∀ a b, L (a,b) = derivative M u x a + b.val

def rotated (u : M → V d) (v : M → V e) (p : M × Time) : Set (V (d+e)) :=
  Set.range fun a : Tangent M p.1 =>
    Fin.append (Real.cos (Real.pi*p.2.val/2) • derivative M u p.1 a)
      (Real.sin (Real.pi*p.2.val/2) • derivative M v p.1 a)

def rotateEmbedding (u : M → V d) (v : M → V e) (t : Time) (x : M) :=
  Fin.append (Real.cos (Real.pi*t.val/2) • u x) (Real.sin (Real.pi*t.val/2) • v x)

def paddingType : Prop :=
  ∀ (M : Manifold) [CompactSpace M] (d : ℕ) (u : M → V d), Embedded M u →
  ∀ j : ℕ, let f := fun x => Fin.append (u x) (0 : V j)
           Embedded M f ∧ ∀ x a (b : V j), Fin.append a b ∈ normal M f x ↔ a ∈ normal M u x

def independenceType : Prop :=
  ∀ (M : Manifold) [CompactSpace M] (d e : ℕ) (u : M → V d) (v : M → V e),
    Embedded M u → Embedded M v →
    ∃ D : M × Time → Submodule ℝ (V (d+e)), Splitting D ∧
      (∀ t, Embedded M (rotateEmbedding u v t)) ∧
      (∀ p, D p = LinearMap.range (derivative M (rotateEmbedding u v p.2) p.1)) ∧
      (∀ p, (D p : Set _) = rotated u v p) ∧
      (∀ p, Module.finrank ℝ (D p) = M.dim) ∧
      ∀ x (a : V d) (b : V e),
        (Fin.append a b ∈ perp (D (x,0)) ↔ a ∈ normal M u x) ∧
        (Fin.append a b ∈ perp (D (x,1)) ↔ b ∈ normal M v x)

def evenType : Prop :=
  (∀ r lower : ℕ, ∃ j : ℕ, lower ≤ j ∧ Even (r+j)) ∧
  (∀ k l : ℕ, Even k → Even l → k ≤ l → ∃ j, Even j ∧ k+j = l) ∧
  ∀ k n : ℕ, Even k → (-1 : ℤ)^(k*n) = 1 ∧ (-1 : ℤ)^(k*(n-1)) = 1

/-- The normal representative is taken in the actual codimension after
stabilizing the embedding. The comparison is a specified isomorphism over f.
Its inverse carries the ordered target frame to the normal columns. -/
structure Identification (M : Manifold) (o : Orientation M)
    (A : Oriented X) (f : C(M,X)) where
  ambient : ℕ
  emb : M → V ambient
  regular : Embedded M emb
  extra : ℕ
  size : ∀ x, ambient = M.dim + ((A.bundle.part (A.bundle.rank (f x))).rank + extra)
  iso : ∀ x, normal M emb x ≃ₗ[ℝ] (stabilized A extra).Fiber (f x)
  forward : Continuous (fun p : {z : M × V ambient // z.2 ∈ normal M emb z.1} =>
    (stabilized A extra).point (f p.val.1) (iso p.val.1 ⟨p.val.2,p.property⟩))
  inverse : Continuous (fun p : ((stabilized A extra).pullback f).Total =>
    let B := (stabilized A extra).pullback f
    ((iso (B.proj p)).symm (B.vector p)).val)
  tangentFirst : ∀ x (b : Frame M x),
    let c := ((blockFrame A extra (f x)).map (iso x).symm).reindex finSumFinEquiv
    let cols := Fin.append (fun i => derivative M emb x (b i)) (fun j => (c j).val)
    let mat : Matrix (Fin ambient) (Fin ambient) ℝ :=
      fun i j => cols (Fin.cast (size x) j) i
    o.sign x b * chartSign A (f x) = polarity mat.det

open CollarSpec in
def collarType : Prop :=
  ∀ (W M : Manifold) (n k : ℕ) (f : W → E n × E k × ℝ) (u : M → E n)
    (w : W) (x : M), tangents W f w = tangents M u x ×ˢ ({0} ×ˢ Set.univ) →
    ∀ (v : E n) (b : E k) (s : ℝ),
    (∀ z ∈ tangents W f w, ⟪v,z.1⟫_ℝ + ⟪b,z.2.1⟫_ℝ + s * z.2.2 = 0) ↔
      (∀ a ∈ tangents M u x, ⟪v,a⟫_ℝ = 0) ∧ s = 0

def OrientedValue.{u} := @Oriented.{u}
def OrientedType.{u} := BundleSpec.signature (@Oriented.{u})
def StableIsoValue.{u} := @StableIso.{u}
def StableIsoType.{u} := BundleSpec.signature (@StableIso.{u})
def IdentificationValue.{u} := @Identification.{u}
def IdentificationType.{u} := BundleSpec.signature (@Identification.{u})
def normalType := BundleSpec.signature (@normal)

abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def ordered {r : ℕ} (h : d = M.dim + r) {x : M} (L : Tangent M x →ₗ[ℝ] V d)
    (b : Frame M x) (c : Module.Basis (Fin r) ℝ (perp (LinearMap.range L))) : Square d :=
  fun i j => Fin.append (fun k => L (b k)) (fun k => (c k).val) (Fin.cast h j) i

/-- Frame formulation of an orientation on the normal subbundle.
Continuity is tested in every continuous family of local frames. -/
def Induced {Y : Type} [TopologicalSpace Y] (o : Orientation M) (p : Y → M)
    (L : ∀ y, Tangent M (p y) →ₗ[ℝ] V d) : Prop :=
  ∀ r : ℕ, ∀ h : d = M.dim + r,
    let B := fun y => Module.Basis (Fin r) ℝ (perp (LinearMap.range (L y)))
    ∃ s : ∀ y, B y → ℝ,
      (∀ y c, |s y c| = 1) ∧
      (∀ y b c, o.sign (p y) b * s y c = polarity (ordered h (L y) b c).det) ∧
      (∀ y a c, s y c = polarity (a.toMatrix c).det * s y a) ∧
      ∀ (Z : Type) [TopologicalSpace Z] (q : Z → Y), Continuous q →
        ∀ c : ∀ z, B (q z), (∀ i, Continuous fun z => (c z i).val) →
          Continuous fun z => s (q z) (c z)

def inducedType : Prop :=
  ∀ (M : Manifold) [CompactSpace M] (o : Orientation M) (d : ℕ)
    (u : M → V d), Embedded M u →
    Induced o id (derivative M u) ∧
    ∀ (e : ℕ) (v : M → V e), Embedded M v →
      Induced o Prod.fst (fun p : M × Time => derivative M (rotateEmbedding u v p.2) p.1)

/-- Append the trivial frame after all spatial columns. -/
def padded (A : Square d) (B : Square e) : Square (d+e) :=
  fun i j => Fin.append (fun k => Fin.append (fun l => A l k) (0 : V e))
    (fun k => Fin.append (0 : V d) (fun l => B l k)) j i

def orientedPaddingType : Prop :=
  (∀ d e (A : Square d) (B : Square e), A.det ≠ 0 → B.det ≠ 0 →
    polarity (padded A B).det = polarity A.det * polarity B.det) ∧
  ∀ (M : Manifold) [CompactSpace M] (d : ℕ) (u : M → V d), Embedded M u →
    ∀ j (x : M) a, derivative M (fun y => Fin.append (u y) (0 : V j)) x a =
      Fin.append (derivative M u x a) (0 : V j)

/-- Spatial columns comprise the entire tangent-first end frame, including
any stabilizing coordinates. Height is last in the ambient coordinates. -/
def outward (A : Square d) (ε : ℝ) : Square (d+1) :=
  fun i j => Fin.cons (α := fun _ => V (d+1)) (Fin.snoc (α := fun _ => ℝ) (0 : V d) ε)
    (fun k => Fin.snoc (α := fun _ => ℝ) (fun l => A l k) (0 : ℝ)) j i

/-- Incoming has both outward height and boundary sign negative.
Multiplying the restricted normal sign by the coordinate correction
recovers the end sign at either face. -/
def orientedCollarType : Prop :=
  ∀ d (A : Square d) (ε t n : ℝ), (ε = -1 ∨ ε = 1) → A.det ≠ 0 →
    t * n = polarity A.det →
      (outward A ε).det = (-1 : ℝ)^d * ε * A.det ∧
      (ε * t) * ((-1 : ℝ)^d * n) = polarity (outward A ε).det


def commonOrientationType : Prop :=
  ∀ (M : Manifold) [CompactSpace M] (o : Orientation M) (d : ℕ)
    (u v : M → V d), Embedded M u → Embedded M v → ∀ lower : ℕ,
    ∃ j : ℕ, lower ≤ j ∧ Even j ∧
      ∃ f g : Time → M → V (d+j),
        (∀ t, Embedded M (f t) ∧ Embedded M (g t)) ∧
        (∀ a ∈ ({f,g} : Set (Time → M → V (d+j))),
          Splitting (fun p : M × Time => LinearMap.range (derivative M (a p.2) p.1)) ∧
          Induced o Prod.fst (fun p : M × Time => derivative M (a p.2) p.1)) ∧
        f 0 = (fun x => Fin.append (u x) (0 : V j)) ∧
        g 0 = (fun x => Fin.append (v x) (0 : V j)) ∧ f 1 = g 1
end IndexGeometry.TOP08.NormalSpec
