import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevData
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Flat boundary conventions (AN19 D01). The parameter n is d − 1,
including n = 0. Ambient functions on the closed side are read only
at nonnegative last coordinate. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Flat

def point : {n : ℕ} → E n → ℝ → E (n + 1) :=
  fun y t => concat y (WithLp.toLp 2 (fun _ : Fin 1 => t))

def Expected.pointType := {n : ℕ} → E n → ℝ → E (n + 1)

def X : (n : ℕ) → Set (E (n + 1)) :=
  fun n => {x | 0 < x (Fin.last n)}

def Expected.XType := (n : ℕ) → Set (E (n + 1))

def Xminus : (n : ℕ) → Set (E (n + 1)) :=
  fun n => {x | x (Fin.last n) < 0}

def Expected.XminusType := (n : ℕ) → Set (E (n + 1))

def Xclosed : (n : ℕ) → Set (E (n + 1)) :=
  fun n => {x | 0 ≤ x (Fin.last n)}

def Expected.XclosedType := (n : ℕ) → Set (E (n + 1))

def smoothUpTo : {n : ℕ} → (E (n + 1) → ℂ) → Prop :=
  fun {n} u => ContDiffOn ℝ ∞ u (Xclosed n)

def Expected.smoothUpToType := {n : ℕ} → (E (n + 1) → ℂ) → Prop

def compactSmoothUpTo : {n : ℕ} → (E (n + 1) → ℂ) → Prop :=
  fun {n} u => smoothUpTo u ∧
    ∃ K : Set (E (n + 1)), IsCompact K ∧ ∀ x ∈ Xclosed n, x ∉ K → u x = 0

def Expected.compactSmoothUpToType := {n : ℕ} → (E (n + 1) → ℂ) → Prop

def smoothExtension : {n : ℕ} → (↥(X n) → ℂ) → Prop :=
  fun u => ∃ v, smoothUpTo v ∧ ∀ x, v x.val = u x

def Expected.smoothExtensionType := {n : ℕ} → (↥(X n) → ℂ) → Prop

/-- Classical outward derivative evaluated from the closed side. -/
def outward : {n : ℕ} → (E (n + 1) → ℂ) → E n → ℂ :=
  fun {n} u y => -(fderivWithin ℝ u (Xclosed n) (point y 0)
    (EuclideanSpace.single (Fin.last n) (1 : ℝ)))

def Expected.outwardType := {n : ℕ} → (E (n + 1) → ℂ) → E n → ℂ

def rPlus : {n : ℕ} → (E (n + 1) → ℂ) → (↥(X n) → ℂ) :=
  fun u x => u x.val

def Expected.rPlusType := {n : ℕ} → (E (n + 1) → ℂ) → (↥(X n) → ℂ)

def ePlus : {n : ℕ} → (↥(X n) → ℂ) → (E (n + 1) → ℂ) :=
  fun {n} u x => by classical exact if h : x ∈ X n then u ⟨x, h⟩ else 0

def Expected.ePlusType := {n : ℕ} → (↥(X n) → ℂ) → (E (n + 1) → ℂ)

def rMinus : {n : ℕ} → (E (n + 1) → ℂ) → (↥(Xminus n) → ℂ) :=
  fun u x => u x.val

def Expected.rMinusType := {n : ℕ} → (E (n + 1) → ℂ) → (↥(Xminus n) → ℂ)

def eMinus : {n : ℕ} → (↥(Xminus n) → ℂ) → (E (n + 1) → ℂ) :=
  fun {n} u x => by classical exact if h : x ∈ Xminus n then u ⟨x, h⟩ else 0

def Expected.eMinusType := {n : ℕ} → (↥(Xminus n) → ℂ) → (E (n + 1) → ℂ)

def kappa : {n : ℕ} → E n → ℝ :=
  fun η => rho η

def Expected.kappaType := {n : ℕ} → E n → ℝ

/-- Integral formula on integrable tangential slices. -/
def tangentialFourier : {n : ℕ} → (E (n + 1) → ℂ) → E n → ℝ → ℂ :=
  fun u η t => fourier (fun y => u (point y t)) η

def Expected.tangentialFourierType := {n : ℕ} → (E (n + 1) → ℂ) → E n → ℝ → ℂ

def coordDeriv : {n : ℕ} → Fin (n + 1) → (E (n + 1) → ℂ) → E (n + 1) → ℂ :=
  fun j u x => fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))

def Expected.coordDerivType := {n : ℕ} → Fin (n + 1) → (E (n + 1) → ℂ) → E (n + 1) → ℂ

/-- Classical expression on the full space or in the interior. -/
def L : {n : ℕ} → (E (n + 1) → ℂ) → E (n + 1) → ℂ :=
  fun u x => u x - ∑ j, coordDeriv j (coordDeriv j u) x

def Expected.LType := {n : ℕ} → (E (n + 1) → ℂ) → E (n + 1) → ℂ

def Leta : {n : ℕ} → E n → (ℝ → ℂ) → ℝ → ℂ :=
  fun η v t => -deriv (deriv v) t + (kappa η : ℂ) ^ 2 * v t

def Expected.LetaType := {n : ℕ} → E n → (ℝ → ℂ) → ℝ → ℂ

def volumeX : (n : ℕ) → Measure (E (n + 1)) :=
  fun n => (euclideanVolume (n + 1)).restrict (X n)

def Expected.volumeXType := (n : ℕ) → Measure (E (n + 1))

abbrev L2 : ℕ → Type :=
  fun n => Lp ℂ 2 (volumeX n)

def Expected.L2Type := ℕ → Type

/-- Bilinear test identity for ∂ⱼu = v. No boundary condition is imposed. -/
def weakPartial : {n : ℕ} → Fin (n + 1) → L2 n → L2 n → Prop :=
  fun {n} j u v => ∀ φ : E (n + 1) → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ X n →
    (∫ x, v x * φ x ∂volumeX n) = -(∫ x, u x * coordDeriv j φ x ∂volumeX n)

def Expected.weakPartialType := {n : ℕ} → Fin (n + 1) → L2 n → L2 n → Prop

/-- Graph of the weak gradient in L². -/
abbrev H1 : ℕ → Type :=
  fun n => {p : L2 n × (Fin (n + 1) → L2 n) //
    ∀ j, weakPartial j p.1 (p.2 j)}

def Expected.H1Type := ℕ → Type

/-- Graph including all ordered second derivatives. -/
abbrev H2 : ℕ → Type :=
  fun n => {p : H1 n × (Fin (n + 1) → Fin (n + 1) → L2 n) //
    ∀ i j, weakPartial i (p.1.val.2 j) (p.2 i j)}

def Expected.H2Type := ℕ → Type

def h1Norm : {n : ℕ} → H1 n → ℝ :=
  fun p => Real.sqrt (‖p.val.1‖ ^ 2 + ∑ j, ‖p.val.2 j‖ ^ 2)

def Expected.h1NormType := {n : ℕ} → H1 n → ℝ

/-- Sum of squares with mixed derivatives counted in both orders. -/
def h2Norm : {n : ℕ} → H2 n → ℝ :=
  fun p => Real.sqrt (h1Norm p.val.1 ^ 2 + ∑ i, ∑ j, ‖p.val.2 i j‖ ^ 2)

def Expected.h2NormType := {n : ℕ} → H2 n → ℝ

def weakL : {n : ℕ} → H2 n → L2 n :=
  fun p => p.val.1.val.1 - ∑ j, p.val.2 j j

def Expected.weakLType := {n : ℕ} → H2 n → L2 n

end JointExpansions.AN19.Flat
