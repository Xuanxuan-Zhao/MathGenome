import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_03

noncomputable section
open TopologicalSpace MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN19.BundleCalculus
open _root_.JointExpansions.AN19.Composition
variable {n p q r : ℕ} {A : SmoothAtlas n}
  {D : FrameBundle A r} {B : FrameBundle A q} {R : FrameBundle A p}

def liftCut (A : SmoothAtlas n) (i : A.Index) (f : TestSpace (patch A i)) : A.Base → ℂ :=
  (A.chart i).source.indicator (fun x => f (A.chart i x))

structure Cutoffs (A : SmoothAtlas n) where
  I : Type
  idx : I → A.Index
  outCut : (k : I) → TestSpace (patch A (idx k))
  inCut : (k : I) → TestSpace (patch A (idx k))
  nonneg : ∀ k t, (outCut k t).im = 0 ∧ 0 ≤ (outCut k t).re
  unity : ∀ x, HasSum (fun k => liftCut A (idx k) (outCut k) x) 1
  around : ∀ k t, t ∈ tsupport (outCut k) → ∀ᶠ s in 𝓝 t, inCut k s = 1
  finite : LocallyFinite (fun k => tsupport (liftCut A (idx k) (inCut k)))

abbrev Field (A : SmoothAtlas n) (p q : ℕ) := A.Index → MatrixSym n p q

def Symbol (B : FrameBundle A q) (R : FrameBundle A p) (m : ℝ) (a : Field A p q) : Prop :=
  (∀ i, EntrywiseSym (HomogeneousOn (patch A i) m) (a i) ∧
    EntrywiseSym (fun f => ContDiffOn ℝ ∞ f ((patch A i : Set _) ×ˢ {ξ | ξ ≠ 0})) (a i)) ∧
  ∀ i j t, t ∈ overlap A i j → ∀ ξ, ξ ≠ 0 →
    a i (transition A i j t, cotangentTransition A i j t ξ) * B.S i j t =
      R.S i j t * a j (t,ξ)

def Principal (m : ℝ) (K : BundleKernel B R) (a : Field A p q) : Prop :=
  Symbol B R m a ∧ ∀ i x, x ∈ patch A i → ∀ ξ, ξ ≠ 0 → ∀ u v c,
    Change.PrincipalAt (diagonalKernel K i u v) m x ξ c ↔ c = a i (x,ξ) u v

abbrev Tests (A : SmoothAtlas n) (i : A.Index) (q : ℕ) := Fin q → TestSpace (patch A i)

/-- Components in chart i of a test supported in chart j. -/
def components (B : FrameBundle A q) (i j : A.Index) (u : Tests A j q)
    (x : E n) : Fin q → ℂ :=
  (overlap A j i).indicator (fun t => (B.S i j (transition A j i t)).mulVec
    (fun b => u b (transition A j i t))) x

/-- Decompose L u into a finite sum of compactly supported chart tests.
The equality is tested in every output chart. -/
def Output (L : BundleKernel D B) (j : A.Index) (u : Tests A j r)
    (N : ℕ) (s : Fin N → A.Index) (w : (k : Fin N) → Tests A (s k) q) : Prop :=
  ∀ i v, bundleKernelAction L i j u v =
    ∑ a, testPairing (fun x => ∑ k, components B i (s k) (w k) x a) (v a)

def Product (K : BundleKernel B R) (L : BundleKernel D B) (M : BundleKernel D R) : Prop :=
  ∀ j u, (∃ N s w, Output L j u N s w) ∧
    ∀ N s w, Output L j u N s w → ∀ i v,
      bundleKernelAction M i j u v = ∑ k, bundleKernelAction K i (s k) (w k) v

def DualTest (G : HermitianMetric B) (μ : PositiveDensity A) (i : A.Index)
    (u v : Tests A i q) : Prop :=
  ∀ x ∈ patch A i, ∀ b, v b x = (μ.weight i x : ℂ) *
    conj ((G.gram i x).mulVec (fun a => u a x) b)

def IsAdjoint (G : HermitianMetric B) (H : HermitianMetric R) (μ : PositiveDensity A)
    (K : BundleKernel B R) (L : BundleKernel R B) : Prop :=
  ∀ i j u v, ∃ u' v', DualTest G μ j u u' ∧ DualTest H μ i v v' ∧
    bundleKernelAction K i j u v' = conj (bundleKernelAction L j i v u')

def star (G : HermitianMetric B) (H : HermitianMetric R) (i : A.Index)
    (a : MatrixSym n p q) : MatrixSym n q p :=
  fun z => (G.gram i z.1)⁻¹ * (a z).conjTranspose * H.gram i z.1

/-- Smoothness off the diagonal together with smoothness on every chart square
covers the entire product. -/
def Smooth (K : BundleKernel B R) : Prop :=
  BundleSmoothOffDiagonal K ∧ ∀ i, EntrywiseKernel IsSmoothingKernel (diagonalKernel K i)

def Proper (m : ℝ) (K : BundleKernel B R) : Prop :=
  BundleProperlySupported K ∧ IsBundlePsi m K

def Leading {U : Opens (E n)} (V : Opens (E n)) (m : ℝ) (K : MatrixKernel U p q)
    (a : MatrixSym n p q) : Prop :=
  ∃ b : MatrixSym n p q, LocalMatrixSymbol V m K b ∧
    ∀ i j, (fun z => a z i j) ∈ LeadingSymbol V m (fun z => b z i j)

namespace Expected

def cutoffs : Prop := ∀ {n : ℕ} (A : SmoothAtlas n), Nonempty (Cutoffs A)

def quantize : Prop :=
  ∀ {n p q : ℕ} {A : SmoothAtlas n} (B : FrameBundle A q) (R : FrameBundle A p)
    (m : ℝ) (a : Field A p q), Symbol B R m a →
    ∃ K : BundleKernel B R, BundleProperlySupported K ∧ IsClassicalBundlePsi m K ∧ Principal m K a

def principal : Prop :=
  ∀ {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
    {m : ℝ} {K : BundleKernel B R}, IsClassicalBundlePsi m K → ∃ a, Principal m K a

def composition : Prop :=
  ∀ {n p q r : ℕ} {A : SmoothAtlas n} {D : FrameBundle A r} {B : FrameBundle A q}
    {R : FrameBundle A p} {m l : ℝ} {K : BundleKernel B R} {L : BundleKernel D B},
    Proper m K → Proper l L → (∃ M, Product K L M) ∧ ∀ M, Product K L M →
    Proper (m+l) M ∧
    (∀ i V a b, V ≤ patch A i → LocalMatrixSymbol V m (diagonalKernel K i) a →
      LocalMatrixSymbol V l (diagonalKernel L i) b →
      Leading V (m+l) (diagonalKernel M i) (fun z => a z * b z)) ∧
    (IsClassicalBundlePsi m K → IsClassicalBundlePsi l L → IsClassicalBundlePsi (m+l) M ∧
      ∀ a b, Principal m K a → Principal l L b → Principal (m+l) M (fun i z => a i z * b i z))

def adjoint : Prop :=
  ∀ {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
    (G : HermitianMetric B) (H : HermitianMetric R) (μ : PositiveDensity A)
    {m : ℝ} {K : BundleKernel B R}, Proper m K →
    ∃ L, IsAdjoint G H μ K L ∧ Proper m L ∧
    (∀ i V a, V ≤ patch A i → LocalMatrixSymbol V m (diagonalKernel K i) a →
      Leading V m (diagonalKernel L i) (star G H i a)) ∧
    (IsClassicalBundlePsi m K → IsClassicalBundlePsi m L ∧
      ∀ a, Principal m K a → Principal m L (fun i => star G H i (a i)))

def smoothing : Prop :=
  ∀ {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
    (K : BundleKernel B R), (∀ m, IsBundlePsi m K) ↔ Smooth K

def ideal : Prop :=
  ∀ {n p q r : ℕ} {A : SmoothAtlas n} {D : FrameBundle A r} {B : FrameBundle A q}
    {R : FrameBundle A p} {m l : ℝ} {K : BundleKernel B R} {L : BundleKernel D B},
    Proper m K → Proper l L → Smooth K ∨ Smooth L →
    ∃ M, Product K L M ∧ BundleProperlySupported M ∧ Smooth M

end Expected
end JointExpansions.AN19.BundleCalculus
