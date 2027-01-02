import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleCalculus

noncomputable section
open JointExpansions.AN19
open scoped Manifold
namespace IndexGeometry.GEO12.Psi
variable {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}

/-- Distribution kernels in smooth frames. AN19.HasLeftSymbol subtracts the
left quantization modulo a smooth kernel. Its cutoffKernel evaluates inverseFourier
at x-y, with positive phase and factor (2π)⁻ⁿ. ClassicalExpansion controls the
remainder after N cutoff homogeneous terms in order m-N. -/
def ClassicalKernel (m : ℝ) (K : BundleKernel B R) : Prop :=
  IsClassicalBundlePsi m K

/-- The degree m term on nonzero real covectors, with both frame changes. -/
def Leading (m : ℝ) (K : BundleKernel B R) (a : BundleCalculus.Field A p q) : Prop :=
  BundleCalculus.Principal m K a

def SmoothKernel (K : BundleKernel B R) : Prop := BundleCalculus.Smooth K

variable {M : Manifold} (D T : SmoothBundle M ℂ)

/-- A common refinement by restrictions of preferred coordinates and frames.
The atlas can use a homeomorphic copy of the base. -/
structure Presentation where
  atlas : SmoothAtlas M.dim
  base : M ≃ₜ atlas.Base
  center : atlas.Index → M
  domain : ∀ i x, base x ∈ (atlas.chart i).source → x ∈ operatorPatch D T (center i)
  coordinates : ∀ i x, base x ∈ (atlas.chart i).source → ∀ l,
    atlas.chart i (base x) l = extChartAt M.model (center i) x l
  src : FrameBundle atlas D.rank
  dst : FrameBundle atlas T.rank
  src_change : ∀ i j x, base x ∈ (atlas.chart i).source → base x ∈ (atlas.chart j).source →
    ∀ v, Matrix.toLin' (src.S i j (atlas.chart j (base x))) (D.coord (center j) x v) =
      D.coord (center i) x v
  dst_change : ∀ i j x, base x ∈ (atlas.chart i).source → base x ∈ (atlas.chart j).source →
    ∀ v, Matrix.toLin' (dst.S i j (atlas.chart j (base x))) (T.coord (center j) x v) =
      T.coord (center i) x v

abbrev Action := D.sections →ₗ[ℂ] T.sections
abbrev Symbol := ∀ x : M, Cotangent M x → D.fiber x →ₗ[ℂ] T.fiber x

variable {D T} (C : Presentation D T)

/-- Test the action against arbitrary compactly supported output components.
The kernel already incorporates the input density. -/
def Acts (K : BundleKernel C.src C.dst) (P : Action D T) : Prop :=
  ∀ i j (s : D.sections), sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart j).source →
    ∀ u : BundleCalculus.Tests C.atlas j D.rank,
      (∀ x, C.base x ∈ (C.atlas.chart j).source → ∀ b,
        u b (C.atlas.chart j (C.base x)) = D.coord (C.center j) x (s.val x) b) →
    ∀ v : BundleCalculus.Tests C.atlas i T.rank,
      bundleKernelAction K i j u v = ∑ a, testPairing (fun t =>
        let x := C.base.symm ((C.atlas.chart i).symm t)
        T.coord (C.center i) x ((P s).val x) a) (v a)

def Represents (a : BundleCalculus.Field C.atlas T.rank D.rank) (σ : Symbol D T) : Prop :=
  ∀ i x, C.base x ∈ (C.atlas.chart i).source → ∀ ξ : Cotangent M x, ξ ≠ 0 →
    ∀ v, T.coord (C.center i) x (σ x ξ v) =
      Matrix.toLin' (a i (C.atlas.chart i (C.base x),
        WithLp.toLp 2 (fun l => ξ (chartBasis (C.center i) x l)))) (D.coord (C.center i) x v)

variable (m : ℝ) (P : Action D T)
def IsClassical : Prop :=
  ∃ (F : Presentation D T) (K : BundleKernel F.src F.dst), Acts F K P ∧ ClassicalKernel m K

def PrincipalSymbol (σ : Symbol D T) : Prop :=
  ∃ (F : Presentation D T) (K : BundleKernel F.src F.dst) (a : BundleCalculus.Field F.atlas T.rank D.rank),
    Acts F K P ∧ ClassicalKernel m K ∧ Leading m K a ∧ Represents F a σ

def Elliptic : Prop :=
  ∃ σ, PrincipalSymbol m P σ ∧ ∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ)

def Smoothing : Prop :=
  ∃ (F : Presentation D T) (K : BundleKernel F.src F.dst), Acts F K P ∧ SmoothKernel K

def SmoothRemainder (Q : Action D T) : Prop := Smoothing (P - Q)
end IndexGeometry.GEO12.Psi
namespace Specs.IndexGeometry.GEO12.Psi
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Psi
def ClassicalKernelType := {n p q : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A q} → {R : FrameBundle A p} → ℝ → BundleKernel B R → Prop
def ClassicalKernelValue := @_root_.IndexGeometry.GEO12.Psi.ClassicalKernel
def LeadingType := {n p q : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A q} → {R : FrameBundle A p} → ℝ → BundleKernel B R → BundleCalculus.Field A p q → Prop
def LeadingValue := @_root_.IndexGeometry.GEO12.Psi.Leading
def SmoothKernelType := {n p q : ℕ} → {A : SmoothAtlas n} → {B : FrameBundle A q} → {R : FrameBundle A p} → BundleKernel B R → Prop
def SmoothKernelValue := @_root_.IndexGeometry.GEO12.Psi.SmoothKernel
def PresentationType := {M : Manifold} → SmoothBundle M ℂ → SmoothBundle M ℂ → Type 1
def PresentationValue := @_root_.IndexGeometry.GEO12.Psi.Presentation
def ActsType := {M : Manifold} → {D T : SmoothBundle M ℂ} → (C : Presentation D T) → BundleKernel C.src C.dst → Action D T → Prop
def ActsValue := @_root_.IndexGeometry.GEO12.Psi.Acts
def RepresentsType := {M : Manifold} → {D T : SmoothBundle M ℂ} → (C : Presentation D T) → BundleCalculus.Field C.atlas T.rank D.rank → Symbol D T → Prop
def RepresentsValue := @_root_.IndexGeometry.GEO12.Psi.Represents
def IsClassicalType := {M : Manifold} → {D T : SmoothBundle M ℂ} → ℝ → Action D T → Prop
def IsClassicalValue := @_root_.IndexGeometry.GEO12.Psi.IsClassical
def PrincipalSymbolType := {M : Manifold} → {D T : SmoothBundle M ℂ} → ℝ → Action D T → Symbol D T → Prop
def PrincipalSymbolValue := @_root_.IndexGeometry.GEO12.Psi.PrincipalSymbol
def EllipticType := {M : Manifold} → {D T : SmoothBundle M ℂ} → ℝ → Action D T → Prop
def EllipticValue := @_root_.IndexGeometry.GEO12.Psi.Elliptic
def SmoothingType := {M : Manifold} → {D T : SmoothBundle M ℂ} → Action D T → Prop
def SmoothingValue := @_root_.IndexGeometry.GEO12.Psi.Smoothing
def SmoothRemainderType := {M : Manifold} → {D T : SmoothBundle M ℂ} → Action D T → Action D T → Prop
def SmoothRemainderValue := @_root_.IndexGeometry.GEO12.Psi.SmoothRemainder
end Specs.IndexGeometry.GEO12.Psi
