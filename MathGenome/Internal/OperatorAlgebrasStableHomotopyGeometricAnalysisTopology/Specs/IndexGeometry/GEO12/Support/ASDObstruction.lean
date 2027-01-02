import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDComplex
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
open scoped Manifold ContDiff Matrix Topology
namespace IndexGeometry.GEO12.ASD.Obstruction
open Geometry Gauge
set_option maxHeartbeats 1000000
variable {M : Manifold} {r k : ℕ} {G : StructureGroup r}
  (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
  (dim : M.dim = 4) (A : Loc M r 1)
  {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
  {W : Submodule ℝ (Loc M r 2)}

def Operators (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V) :=
  Sections B U ∧ Sections B V ∧ PlusSections B g o dim W ∧
  (∀ u a x, x ∈ B.patch a → ∀ v, (D u).val a x v = dA (A a) (u.val a) x v) ∧
  (∀ b a x, x ∈ B.patch a → ∃ z m, Split g o dim x z ((T b).val a x) m ∧
    ∀ v, z v = dA (A a) (b.val a) x v) ∧
  (∀ P : ChartPartition M, (∀ u b, pair g G P (D u).val b.val = pair g G P u.val (S b).val) ∧
    ∀ b z, pair g G P (T b).val z.val = pair g G P b.val (Q z).val) ∧
  (∀ u, T (D u) = 0) ∧ FiniteDimensional ℝ (LinearMap.ker T ⊓ LinearMap.ker S : Submodule ℝ V) ∧
  FiniteDimensional ℝ (LinearMap.ker Q)

def Green (T : V →ₗ[ℝ] W) (Q : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W) :=
  (∀ z, R z ∈ LinearMap.range T) ∧ (∀ z, Q z = 0 → R z = 0) ∧
    ∀ z, Q (z - T (Q (R z))) = 0

def smoothGreen : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
    ∃ (U : Submodule ℝ (Loc M r 0)) (V : Submodule ℝ (Loc M r 1))
      (W : Submodule ℝ (Loc M r 2)) (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W)
      (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W),
      Operators B g o dim A D T S Q ∧ Green T Q R ∧ ∀ b, T (Q (R (T b))) = T b

structure Banach where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [complete : CompleteSpace E]
attribute [instance] Banach.group Banach.space Banach.complete

variable (P : ChartPartition M) (p : ℝ)

def lp (G : StructureGroup r) (b : Loc M r k) :=
  (integral g P fun x => (formPair g (fun u v => G.inner u v) (b x) (b x) x) ^ (p/2)) ^ p⁻¹

def wOne (G : StructureGroup r) (b : Loc M r 1) :=
  lp g P p G b + (integral g P fun x =>
    let e := basis x
    let H := (gram g x e)⁻¹
    let c := fun i j =>
      let a := part (A x) x (e i)
      let u := part (b x) x (e j)
      diff (fun y => part (b x) y (extend x (e j) y)) x (e i) + a*u - u*a -
        part (b x) x (leviCivita g (extend x (e j)) x (e i))
    (∑ i, ∑ j, ∑ l, ∑ m, H i l * H j m * G.inner (c i j) (c l m)) ^ (p/2)) ^ p⁻¹

structure Completion (G : StructureGroup r) (L : Submodule ℝ (Loc M r k))
    (size : Loc M r k → ℝ) where
  space : Banach
  inc : L →ₗ[ℝ] space.E
  dense : DenseRange inc
  inj : Function.Injective inc
  norm : ∀ u, ‖inc u‖ = size u.val
  test : L → space.E →L[ℝ] ℝ
  eval : ∀ u v, test v (inc u) = pair g G P u.val v.val

def Stabilizes (s : M → M → Mat r) :=
  (∀ a, SmoothMatrix (B.patch a) (s a) ∧ ∀ x ∈ B.patch a, s a x ∈ G.carrier ∧
    ∀ v, transform (A a) (s a) x v = part (A a) x v) ∧
  ∀ a b x, x ∈ B.patch a ∩ B.patch b → s b x = (B.t a b x)ᴴ * s a x * B.t a b x

def Conj (s : M → M → Mat r) (a b : Loc M r k) :=
  ∀ i x, x ∈ B.patch i → ∀ v, b i x v = (s i x)ᴴ * a i x v * s i x

def Regular (D : U →ₗ[ℝ] V) (Q : W →ₗ[ℝ] V) :=
  ∃ (E : Completion g P G V (lp g P p G)) (F : Completion g P G U (lp g P p G))
    (Y : Completion g P G W (lp g P p G)) (X : Completion g P G V (wOne g A P p G))
    (C : ℝ), 0 < C ∧ ∀ (a : E.space.E) (u : F.space.E) (z : Y.space.E),
      (∀ v, E.test (D v) a = F.test v u) → (∀ w, E.test (Q w) a = Y.test w z) →
      ∃ b : X.space.E, (∀ v, X.test v b = E.test v a) ∧ ‖b‖ ≤ C * (‖a‖ + ‖u‖ + ‖z‖)

def Graph (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W) :=
  ∃ (X : Completion g P G V (wOne g A P p G)) (Y : Completion g P G W (lp g P p G))
    (F : Completion g P G U (lp g P p G))
    (s : X.space.E →L[ℝ] F.space.E) (t : X.space.E →L[ℝ] Y.space.E)
    (L : Y.space.E →L[ℝ] X.space.E) (N : X.space.E →L[ℝ] X.space.E →L[ℝ] Y.space.E),
    (∀ b, s (X.inc b) = F.inc (S b) ∧ t (X.inc b) = Y.inc (T b)) ∧
    (∀ z, L (Y.inc z) = X.inc (Q (R z))) ∧
    (∀ b, ∃ z, N (X.inc b) (X.inc b) = Y.inc z ∧
      ∀ i x, x ∈ B.patch i → ∃ f m, Split g o dim x f (z.val i x) m ∧
        ∀ v, f v = wedge (b.val i) (b.val i) x v) ∧
    let H := LinearMap.ker T ⊓ LinearMap.ker S
    let K := LinearMap.ker Q
    let slice := fun a => s a = 0 ∧ ∀ b ∈ H, X.test b a = 0
    (∀ z, slice (L z) ∧ ((∀ w ∈ K, Y.test w z = 0) ↔ t (L z) = z)) ∧
    (∀ a, slice a → L (t a) = a) ∧
    let J := H.map X.inc
    let I := K.map Y.inc
    ∃ (O : Set J) (U' : Set X.space.E) (a : J → V) (κ : J → I),
      IsOpen O ∧ (0 : J) ∈ O ∧ IsOpen U' ∧ (0 : X.space.E) ∈ U' ∧
      let x := fun h => X.inc (a h) - h.val
      ContDiffOn ℝ ∞ x O ∧ x 0 = 0 ∧ HasFDerivAt x (0 : J →L[ℝ] X.space.E) 0 ∧
      ContDiffOn ℝ ∞ κ O ∧ κ 0 = 0 ∧ HasFDerivAt κ (0 : J →L[ℝ] I) 0 ∧
      (∀ h ∈ O, slice (x h) ∧ X.inc (a h) ∈ U' ∧
        t (X.inc (a h)) + N (X.inc (a h)) (X.inc (a h)) = (κ h).val ∧
        (κ h = 0 ↔ AntiSelfDual B g o dim (A + (a h).val))) ∧
      (∀ b ∈ U', s b = 0 → (L (t b + N b b) = 0 ↔ ∃ h ∈ O, X.inc (a h) = b)) ∧
      (∀ σ, Stabilizes B A σ → ∀ h ∈ O, ∀ u, X.inc u = h.val →
        ∃ h' ∈ O, ∃ v z w, X.inc v = h'.val ∧ Y.inc z = (κ h).val ∧ Y.inc w = (κ h').val ∧
          Conj B σ u.val v.val ∧ Conj B σ (a h).val (a h').val ∧ Conj B σ z.val w.val) ∧
      ∀ i (c : M) (j : Fin M.dim) (l m : Fin r),
        let e := extChartAt M.model c
        ContDiffOn ℝ ∞ (fun y : J × Model M =>
          part ((a y.1).val i) (e.symm y.2) (chartFrame c (e.symm y.2) j) l m)
          (O ×ˢ (e.target ∩ e.symm ⁻¹' B.patch i))

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
    ∃ (U : Submodule ℝ (Loc M r 0)) (V : Submodule ℝ (Loc M r 1))
      (W : Submodule ℝ (Loc M r 2)) (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W)
      (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V) (R : W →ₗ[ℝ] W),
      Operators B g o dim A D T S Q ∧ Green T Q R ∧
      ∀ (P : ChartPartition M) (p : ℝ), 2 < p →
        Regular g A P p (G := G) D Q ∧ (p < 4 → Graph B g o dim A P p T S Q R)

end IndexGeometry.GEO12.ASD.Obstruction
