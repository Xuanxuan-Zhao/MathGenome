import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSmoothBundle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DetOrientation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Basic.Real.Sign

noncomputable section
namespace JointTopology.DoubleData
open SmoothManifolds ModelData TangentData OrientationData DifferentialData
open Module Matrix Filter
universe u v w
variable {m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold (m+m) b N}

def DoublePair {X : Type v} {Y : Type w} (f : X → Y) (x y : X) : Prop :=
  x ≠ y ∧ f x = f y

def TripleFree {X : Type v} {Y : Type w} (f : X → Y) : Prop :=
  ∀ z, Set.Subsingleton {x | f x = z} ∨
    ∃ x y, ∀ p, f p = z → p = x ∨ p = y

/-- Transport both differentials to the common target fiber. -/
def AtValue (S : Manifold m a M) (T : Manifold (m+m) b N) (f : M → N)
    (x : M) (z : N) (L : TangentSpace S x →ₗ[ℝ] TangentSpace T z) : Prop :=
  ∃ h : z = f x, IsDifferential S T f x (h ▸ L)

def TransverseDouble (S : Manifold m a M) (T : Manifold (m+m) b N)
    (f : M → N) (x y : M) : Prop :=
  DoublePair f x y ∧ ∃ (A : TangentSpace S x →ₗ[ℝ] TangentSpace T (f x))
    (B : TangentSpace S y →ₗ[ℝ] TangentSpace T (f x)),
    AtValue S T f x (f x) A ∧ AtValue S T f y (f x) B ∧
    IsCompl (LinearMap.range A) (LinearMap.range B)

abbrev Block (m : ℕ) := Matrix (Fin m ⊕ Fin m) (Fin m) ℝ

def joinFrames (A B : Block m) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun i => Sum.elim (A i) (B i)

def orderedSign (A B : Block m) : ℝ := Real.sign (joinFrames A B).det

def HasOrderedSign (o : DetData.SmoothOrientation S) (t : DetData.SmoothOrientation T)
    (f : M → N) (x y : M) (s : ℝ) : Prop :=
  DoublePair f x y ∧ ∃ (A : TangentSpace S x →ₗ[ℝ] TangentSpace T (f x))
    (B : TangentSpace S y →ₗ[ℝ] TangentSpace T (f x))
    (p : Basis (Fin m) ℝ (TangentSpace S x)) (q : Basis (Fin m) ℝ (TangentSpace S y))
    (e : Basis (Fin (m+m)) ℝ (TangentSpace T (f x))),
    AtValue S T f x (f x) A ∧ AtValue S T f y (f x) B ∧
    IsCompl (LinearMap.range A) (LinearMap.range B) ∧
    IsPositive (o.val x) (exteriorPower.ιMulti ℝ m p) ∧
    IsPositive (o.val y) (exteriorPower.ιMulti ℝ m q) ∧
    IsPositive (t.val (f x)) (exteriorPower.ιMulti ℝ (m+m) e) ∧
    let E := e.reindex finSumFinEquiv.symm
    orderedSign (LinearMap.toMatrix p E A) (LinearMap.toMatrix q E B) = s

/-- A vertical derivative in the quotient fiber, tested on coordinate germs. -/
def IsZeroDerivative {f : M → N} (B : BundleDefs.NormalBundle S T f)
    (σ : BundleDefs.NormalSection B) (x : M)
    (D : TangentSpace S x →ₗ[ℝ] BundleDefs.NormalFiber B x) : Prop :=
  letI := B.ambientRealization.space.topology
  letI := B.pullback.space.topology
  letI := B.quotient.topology
  σ.val x = 0 ∧ Function.Bijective D ∧
    ∀ i, x ∈ B.quotient.bundle.baseSet i → ∀ j : Fin ((m+m)-m),
      ∃ g : SmoothGerm S x,
        g.val = Germ.ofFun (fun y => (B.quotient.bundle.trivialization i ⟨y, σ.val y⟩).2 j) ∧
        ∀ v : TangentSpace S x, v.val g =
          (B.quotient.bundle.trivialization i ⟨x, D v⟩).2 j

variable {V : Type v} {W : Type w} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- In a positive ambient basis, append lifts of the derivative images
of the same tangent basis. The quotient orientation is thus tangent first. -/
def zeroSign (e : Basis (Fin m ⊕ Fin m) ℝ W) (p : Basis (Fin m) ℝ V)
    (A L : V →ₗ[ℝ] W) : ℝ :=
  orderedSign (LinearMap.toMatrix p e A) (LinearMap.toMatrix p e L)

def HasZeroSign {f : M → N} (B : BundleDefs.NormalBundle S T f)
    (t : DetData.SmoothOrientation T) (σ : BundleDefs.NormalSection B) (x : M) (s : ℝ) : Prop :=
  ∃ (D : TangentSpace S x →ₗ[ℝ] BundleDefs.NormalFiber B x)
    (L : TangentSpace S x →ₗ[ℝ] TangentSpace T (f x))
    (p : Basis (Fin m) ℝ (TangentSpace S x))
    (e : Basis (Fin (m+m)) ℝ (TangentSpace T (f x))),
    IsZeroDerivative B σ x D ∧
    (QuotientData.quotientProjection (E := fun p => TangentSpace T (f p))
      (fun p => LinearMap.range (B.differential p)) x).comp L = D ∧
    IsPositive (t.val (f x)) (exteriorPower.ιMulti ℝ (m+m) e) ∧
    zeroSign (m := m) (V := TangentSpace S x) (W := TangentSpace T (f x)) (e.reindex finSumFinEquiv.symm) p (B.differential x) L = s

def exchangeType : Prop := ∀ {m : ℕ} (A B : Block m),
  orderedSign B A = (-1 : ℝ)^m * orderedSign A B

def independentType : Prop := ∀ {m : ℕ} {V : Type v} {W : Type w}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : Basis (Fin m ⊕ Fin m) ℝ W) (p q : Basis (Fin m) ℝ V)
    (A L K : V →ₗ[ℝ] W),
    (LinearMap.range A).mkQ.comp L = (LinearMap.range A).mkQ.comp K →
    zeroSign e p A L = zeroSign e q A K
def DoublePairType := type_of% (@DoublePair.{v,w})
def TripleFreeType := type_of% (@TripleFree.{v,w})
def AtValueType := type_of% (@AtValue.{u})
def TransverseDoubleType := type_of% (@TransverseDouble.{u})
def joinFramesType := type_of% (@joinFrames)
def orderedSignType := type_of% (@orderedSign)
def HasOrderedSignType := type_of% (@HasOrderedSign.{u})
def IsZeroDerivativeType := type_of% (@IsZeroDerivative.{u})
def zeroSignType := type_of% (@zeroSign.{v,w})
def HasZeroSignType := type_of% (@HasZeroSign.{u})
end JointTopology.DoubleData
