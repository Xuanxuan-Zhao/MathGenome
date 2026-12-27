import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Schwartz
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.TemperedMultipliers
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
open P102.Specs.U3 (Euclidean WeakTempered)
namespace Specs.JointAnalysis.AN11.Diagonal

variable {d : ℕ}

abbrev Axis (d : ℕ) := Fin d → ℝ
def Valid (a : Axis d) := ∀ i, 1 ≤ a i
def Q (a : Axis d) := ∑ i, a i
def rho (a : Axis d) (x : Euclidean d) : ℝ := ⨆ i, |x i| ^ (1 / a i)
def dilation (a : Axis d) (t : ℝ) : Euclidean d →ₗ[ℝ] Euclidean d where
  toFun x := WithLp.toLp 2 (fun i => t ^ a i * x i)
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' c x := by ext i; exact mul_left_comm _ _ _
def interval (x r : ℝ) := Set.Ioo (x-r) (x+r)
def sides (a : Axis d) (x : Euclidean d) (r : ℝ) (i : Fin d) := interval (x i) (r ^ a i)
def box (a : Axis d) (x : Euclidean d) (r : ℝ) :=
  {y : Euclidean d | ∀ i, y i ∈ sides a x r i}

def subadditiveType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ x y, rho a (x+y) ≤ rho a x + rho a y
def homogeneousType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ {t : ℝ}, 0 < t → ∀ x, rho a (dilation a t x) = t * rho a x
def determinantType : Prop := ∀ {d : ℕ} (a : Axis d) {t : ℝ}, 0 < t →
  LinearMap.det (dilation a t) = t ^ Q a
def ballType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ (x : Euclidean d) {r : ℝ}, 0 < r → {y | rho a (y-x) < r} = box a x r
def volumeBoxType : Prop := ∀ {d : ℕ} (a : Axis d) (x : Euclidean d) {r : ℝ}, 0 < r →
  volume (box a x r) = ENNReal.ofReal (2 ^ d * r ^ Q a)

def maximal (a : Axis d) (f : Euclidean d → ℂ) (x : Euclidean d) :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, ∫⁻ y, ‖f y‖ₑ ∂(cond volume (box a x r))

variable {X : Type} [MeasureSpace X]
def Weight (w : X → ℝ) := AEMeasurable w volume ∧ ∀ᵐ x, 0 < w x
/-- Product of the first average and the reciprocal moment with exponent
1/(h-1), raised to h-1. Absolute values agree with the weights a.e. -/
def characteristic (h : ℝ) (w : X → ℝ) (μ : Measure X) :=
  eLpNorm' w 1 μ * eLpNorm' (fun x => (w x)⁻¹) (1 / (h-1)) μ
def Ah (a : Axis d) (h : ℝ) (w : Euclidean d → ℝ) :=
  1 < h ∧ Weight w ∧ (⨆ x, ⨆ r : ℝ, ⨆ _ : 0 < r,
    characteristic h w (cond volume (box a x r))) < ∞
def LineAh (h : ℝ) (w : ℝ → ℝ) :=
  1 < h ∧ Weight w ∧ (⨆ x, ⨆ r : ℝ, ⨆ _ : 0 < r,
    characteristic h w (cond volume (interval x r))) < ∞
def productWeight (v : Fin d → ℝ → ℝ) (x : Euclidean d) := ∏ i, v i (x i)
def Allowed (a : Axis d) (w : Euclidean d → ℝ) :=
  (a = 1 ∧ ∃ h, Ah a h w) ∨
  ∃ v, w = productWeight v ∧ ∀ i, ∃ h, LineAh h (v i)
def persistentType : Prop := ∀ {d : ℕ} {a : Axis d} {w : Euclidean d → ℝ} {h k : ℝ},
  Ah a h w → h ≤ k → Ah a k w
def linePersistentType : Prop := ∀ {w : ℝ → ℝ} {h k : ℝ}, LineAh h w → h ≤ k → LineAh k w
def productType : Prop := ∀ {d : ℕ} (a : Axis d) {h : ℝ} {v : Fin d → ℝ → ℝ},
  1 < h → (∀ i, LineAh h (v i)) → Ah a h (productWeight v)
def membershipType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d} {w : Euclidean d → ℝ},
  Allowed a w → ∃ h, Ah a h w

def weighted (w : X → ℝ) : Measure X := volume.withDensity fun x => ENNReal.ofReal (w x)
def spatial (w : X → ℝ) (p : ℝ≥0∞) := if p = ∞ then volume else weighted w

abbrev Symbol (d : ℕ) := {m : Euclidean d → ℂ //
  ContDiff ℝ (↑(⊤ : ℕ∞)) m ∧ HasCompactSupport m}

def rescale (a : Axis d) (j : ℕ) (m : Symbol d) : Symbol d := by
  let t := ((2 : ℝ)^j)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let e : Euclidean d ≃ₗ[ℝ] Euclidean d :=
    { dilation a t with
      invFun := fun x => WithLp.toLp 2 fun i => (t ^ a i)⁻¹ * x i
      left_inv := by
        intro x; ext i
        exact inv_mul_cancel_left₀ (Real.rpow_pos_of_pos ht (a i)).ne' _
      right_inv := by
        intro x; ext i
        exact mul_inv_cancel_left₀ (Real.rpow_pos_of_pos ht (a i)).ne' _ }
  exact ⟨m.val ∘ dilation a t, m.property.1.comp e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff,
    m.property.2.comp_homeomorph e.toContinuousLinearEquiv.toHomeomorph⟩

def cutoffSymbols (a : Axis d) (χ : Symbol d) : ℕ → Symbol d
  | 0 => χ
  | j+1 =>
    let m := rescale a (j+1) χ
    let n := rescale a j χ
    ⟨m.val - n.val, m.property.1.sub n.property.1, m.property.2.sub n.property.2⟩

def Admissible (a : Axis d) (φ : ℕ → Symbol d) :=
  (∃ χ : Symbol d, (∀ᶠ ξ in 𝓝 0, χ.val ξ = 1) ∧ φ = cutoffSymbols a χ) ∨
  (∃ m : Symbol d, (∀ᶠ ξ in 𝓝 0, m.val ξ = 0) ∧
    (∀ j : ℕ, φ (j+1) = rescale a (j+1) m) ∧ ∀ ξ, HasSum (fun j => (φ j).val ξ) 1)

def block (φ : ℕ → Symbol d) (j : ℕ) (u : WeakTempered d) : WeakTempered d :=
  AN06.Fourier.Tempered.multiplier (φ j).val u

/-- Canonical evaluation of F⁻¹(φⱼ û), using the bilinear convention. -/
def blockFun (φ : ℕ → Symbol d) (u : WeakTempered d) (j : ℕ) (x : Euclidean d) : ℂ := by
  let phase := fun ξ : Euclidean d =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ))
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) phase := by
    have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun ξ : Euclidean d => ⟪x, ξ⟫) :=
      contDiff_const.inner ℝ contDiff_id
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp
  exact AN06.Fourier.Tempered.fourier d u
    (((φ j).property.2.mul_left (f := phase)).toSchwartzMap (hs.mul (φ j).property.1))

def factor (s : ℝ) (j : ℕ) := ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s))
def bSize (w : Euclidean d → ℝ) (s : ℝ) (p q : ℝ≥0∞) (g : ℕ → Euclidean d → ℂ) :=
  eLpNorm (fun j => factor s j * eLpNorm (g j) p (spatial w p)) q Measure.count
def fSize (w : Euclidean d → ℝ) (s : ℝ) (p q : ℝ≥0∞) (g : ℕ → Euclidean d → ℂ) :=
  eLpNorm (fun x => eLpNorm (fun j => factor s j * ‖g j x‖ₑ) q Measure.count) p (spatial w p)
def Besov (a : Axis d) (φ : ℕ → Symbol d) (w : Euclidean d → ℝ)
    (s : ℝ) (p q : ℝ≥0∞) : Set (WeakTempered d) :=
  {u | Valid a ∧ Admissible a φ ∧ Allowed a w ∧ 0 < p ∧ 0 < q ∧
    bSize w s p q (blockFun φ u) < ∞}
def TriebelLizorkin (a : Axis d) (φ : ℕ → Symbol d) (w : Euclidean d → ℝ)
    (s : ℝ) (p q : ℝ≥0∞) : Set (WeakTempered d) :=
  {u | Valid a ∧ Admissible a φ ∧ Allowed a w ∧ 0 < p ∧ p < ∞ ∧ 0 < q ∧
    fSize w s p q (blockFun φ u) < ∞}
-- Interfaces
abbrev AxisType := type_of% @Axis
abbrev ValidType := type_of% @Valid
abbrev QType := type_of% @Q
abbrev rhoType := type_of% @rho
abbrev dilationType := type_of% @dilation
abbrev intervalType := type_of% @interval
abbrev sidesType := type_of% @sides
abbrev boxType := type_of% @box
abbrev maximalType := type_of% @maximal
abbrev WeightType := type_of% @Weight
abbrev characteristicType := type_of% @characteristic
abbrev AhType := type_of% @Ah
abbrev LineAhType := type_of% @LineAh
abbrev productWeightType := type_of% @productWeight
abbrev AllowedType := type_of% @Allowed
abbrev weightedType := type_of% @weighted
abbrev spatialType := type_of% @spatial
abbrev SymbolType := type_of% @Symbol
abbrev rescaleType := type_of% @rescale
abbrev cutoffSymbolsType := type_of% @cutoffSymbols
abbrev AdmissibleType := type_of% @Admissible
abbrev blockType := type_of% @block
abbrev blockFunType := type_of% @blockFun
abbrev factorType := type_of% @factor
abbrev bSizeType := type_of% @bSize
abbrev fSizeType := type_of% @fSize
abbrev BesovType := type_of% @Besov
abbrev TriebelLizorkinType := type_of% @TriebelLizorkin
end Specs.JointAnalysis.AN11.Diagonal
