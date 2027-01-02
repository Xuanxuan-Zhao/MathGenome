import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Gauge
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
open scoped Manifold
namespace IndexGeometry.GEO12.ASD
open Geometry Gauge
variable {M : Manifold} {r k : ℕ} {G : StructureGroup r}
  (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
  (dim : M.dim = 4) (A : M → Form M r 1)

def AntiSelfDual : Prop :=
  PrincipalConnection B A ∧ ∀ a, ∃ F, Curvature (B.patch a) (A a) F ∧
    ∀ x ∈ B.patch a, hodgeStar g o x (show 2+2=M.dim from dim.symm) (F x) (-F x)

abbrev Loc (M : Manifold) (r k : ℕ) := M → Form M r k

/-- Canonical representatives with zero extension outside each patch. -/
def Sections (V : Submodule ℝ (Loc M r k)) : Prop :=
  ∀ u, u ∈ V ↔ AdjointForm B u ∧ ∀ a x, x ∉ B.patch a → u a x = 0

def SD {x : M} (b : FormAt x (Mat r) 2) :=
  hodgeStar g o x (show 2+2=M.dim from dim.symm) b b

def PlusSections (V : Submodule ℝ (Loc M r 2)) : Prop :=
  ∀ u, u ∈ V ↔ AdjointForm B u ∧ (∀ a x, x ∉ B.patch a → u a x = 0) ∧
    ∀ a x, x ∈ B.patch a → SD g o dim (u a x)

def pair (G : StructureGroup r) (P : ChartPartition M) (u v : Loc M r k) :=
  integral g P fun x => formPair g (fun a b => G.inner a b) (u x) (v x) x

def Fiber {x : M} (V : Submodule ℝ (FormAt x (Mat r) k)) (G : StructureGroup r) :=
  ∀ b, b ∈ V ↔ ∀ v, b v ∈ G.lie

/-- In real and imaginary coordinates multiplication by i sends (u,v) to (-v,u). -/
def iSymbol {U V : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (L : U →ₗ[ℝ] V) (z : U × U) : V × V := (-L z.2, L z.1)

def Test {x : M} (ξ : Cotangent M x) (f : M → ℝ) :=
  ScalarOn M Set.univ f ∧ f x = 0 ∧ ∀ v, Geometry.d f x v = ξ v

def SymbolOf {j : ℕ} {V : Submodule ℝ (Loc M r k)} {W : Submodule ℝ (Loc M r j)}
    (D : V →ₗ[ℝ] W) {x : M} (ξ : Cotangent M x)
    {E : Submodule ℝ (FormAt x (Mat r) k)} {F : Submodule ℝ (FormAt x (Mat r) j)}
    (L : E →ₗ[ℝ] F) :=
  ∀ a, x ∈ B.patch a → ∀ u : V, ∀ b : E, u.val a x = b.val →
    ∀ f, Test ξ f → ∃ w : V, w.val = (fun c y => f y • u.val c y) ∧
      (D w).val a x = (L b).val

def Symbols {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
    {W : Submodule ℝ (Loc M r 2)} (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U) :=
  ∀ (x : M) (ξ : Cotangent M x), ξ ≠ 0 →
    (∃ f, Test ξ f) ∧
    ∃ (E : Submodule ℝ (FormAt x (Mat r) 0)) (F : Submodule ℝ (FormAt x (Mat r) 1))
      (H : Submodule ℝ (FormAt x (Mat r) 2))
      (e : E →ₗ[ℝ] F) (p : F →ₗ[ℝ] H) (c : F →ₗ[ℝ] E),
      Fiber E G ∧ Fiber F G ∧ (∀ b, b ∈ H ↔ (∀ v, b v ∈ G.lie) ∧ SD g o dim b) ∧
      SymbolOf B D ξ e ∧ SymbolOf B T ξ p ∧ SymbolOf B S ξ c ∧
      (∀ b v, (e b).val v = ξ (v 0) • b.val Fin.elim0) ∧
      (∀ b v, (c b).val v = -b.val ![sharp g x ξ]) ∧
      (∀ b, ∃ z m, Split g o dim x z (p b).val m ∧
        ∀ v, z v = ξ (v 0) • b.val ![v 1] - ξ (v 1) • b.val ![v 0]) ∧
      Function.Injective (iSymbol e) ∧
      (∀ b, iSymbol p b = 0 ↔ b ∈ Set.range (iSymbol e)) ∧
      Function.Surjective (iSymbol p) ∧
      Function.Bijective (fun b => (iSymbol c b, iSymbol p b))

/-- Harmonic representatives for the complexification (as ordered pairs over ℝ)
and its conjugation-fixed real part. -/
def Descent {V : Type} [AddCommGroup V] [Module ℝ V] (Z R H : Submodule ℝ V) :=
  H ≤ Z ∧ R ≤ Z ∧ FiniteDimensional ℝ (H × H) ∧
  (∀ z : V × V, z.1 ∈ Z → z.2 ∈ Z →
    ∃! h : H × H, z.1 - h.1.val ∈ R ∧ z.2 - h.2.val ∈ R) ∧
  FiniteDimensional ℝ H ∧ ∀ z ∈ Z, ∃! h : H, z - h.val ∈ R

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : M → Form M r 1), AntiSelfDual B g o dim A →
    ∃ (U : Submodule ℝ (Loc M r 0)) (V : Submodule ℝ (Loc M r 1))
      (W : Submodule ℝ (Loc M r 2)) (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W)
      (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V),
      Sections B U ∧ Sections B V ∧ PlusSections B g o dim W ∧
      (∀ u a x, x ∈ B.patch a → ∀ v, (D u).val a x v = dA (A a) (u.val a) x v) ∧
      (∀ b a x, x ∈ B.patch a → ∃ z m, Split g o dim x z ((T b).val a x) m ∧
        ∀ v, z v = dA (A a) (b.val a) x v) ∧
      (∀ P : ChartPartition M, (∀ (u : U) (b : V), pair g G P (D u).val b.val = pair g G P u.val (S b).val) ∧
        ∀ (b : V) (z : W), pair g G P (T b).val z.val = pair g G P b.val (Q z).val) ∧
      (∀ u, T (D u) = 0) ∧ Symbols B g o dim D T S ∧
      Descent (LinearMap.ker D) ⊥ (LinearMap.ker D) ∧
      Descent (LinearMap.ker T) (LinearMap.range D) (LinearMap.ker T ⊓ LinearMap.ker S) ∧
      Descent ⊤ (LinearMap.range T) (LinearMap.ker Q)

end IndexGeometry.GEO12.ASD
