import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CShiftData

noncomputable section

open Set
open scoped ENNReal

namespace Specs.YeChenExp.CMomentDef

open Base (T)
open Geometry (conformalRadius green)
open CPuzzleDef (centralPiece centralRadius)
open CShiftData
open CChainDef

/-- The central pieces from depth `m + a` through depth `m + ℓ`, inclusive. -/
abbrev momentChain_type := ℂ → Set ℂ → (S : ShiftInterval) →
  Fin (S.hi - S.lo + 1) → Set ℂ

def momentChain : momentChain_type :=
  fun c Γ S r => centralPiece c Γ (S.m + (S.lo + r.val))

/-- The time Kᵢ corresponding to the active piece 𝒰ᵢ. -/
abbrev momentTime_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ℕ → ℝ

def momentTime : momentTime_type :=
  fun c Γ S g i =>
    Real.log (centralRadius c Γ (S.m + S.lo) / conformalRadius (shiftPiece c Γ S g i) 0)

/-- The Poisson kernel in the disk coordinates centered at zero in the dynamical plane. -/
abbrev momentPoisson_type := (ℝ → Set ℂ) → ℝ → ℂ → T → ℝ

def momentPoisson : momentPoisson_type :=
  fun U K z ξ => chainPoissonKernel (chainChart U K z) ξ.val

/-- The Green height gᵢ(K) for zᵢ = xᵢ₊ᵦ, used on [Kᵢ, Kᵢ₊ᵦ]. -/
abbrev momentHeight_type := ℂ → ShiftInterval → ShiftProgression → (ℝ → Set ℂ) → ℕ → ℝ → ℝ≥0∞

def momentHeight : momentHeight_type :=
  fun c S g U i K => green (U K) 0 (shiftPoint c S g i)

/-- The summand Aᵢ, with the finite Green height on the half-open time interval
and value zero outside that interval. -/
abbrev momentTerm_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression →
  (ℝ → Set ℂ) → ℕ → ℝ → T → ℝ

def momentTerm : momentTerm_type :=
  fun c Γ S g U i K ξ =>
    if K ∈ Ico (momentTime c Γ S g i) (momentTime c Γ S g (i + shiftBlock g)) then
      (momentHeight c S g U i K).toReal * momentPoisson U K (shiftPoint c S g i) ξ
    else 0

/-- The finite sum 𝒮 over the middle third of the energy. -/
abbrev momentSum_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression →
  (ℝ → Set ℂ) → ℝ → T → ℝ

def momentSum : momentSum_type :=
  fun c Γ S g U K ξ => ∑ i ∈ shiftMiddle c Γ S g, momentTerm c Γ S g U i K ξ

/-- The row entries Lⱼ,ₖ for j in the middle third and 1 ≤ k ≤ b.
The row beyond the last such index is zero. Values on the middle third
retain the infinite Green value at an interior pole. -/
abbrev momentLagGreen_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ℕ → ℕ → ℝ≥0∞

def momentLagGreen : momentLagGreen_type :=
  fun c Γ S g j k =>
    if j ∈ shiftMiddle c Γ S g then
      green (shiftPiece c Γ S g j) (shiftPoint c S g j) (shiftPoint c S g (j - k))
    else 0

def momentTime_realizes_piece_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression) (U : ℝ → Set ℂ),
    IsShiftProgression c Γ S g → IsChainInterpolation (momentChain c Γ S) U →
    ∀ i ≤ g.N, U (momentTime c Γ S g i) = shiftPiece c Γ S g i

def momentChain_endTime_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval), S.lo ≤ S.hi →
    chainEndTime (momentChain c Γ S) = shiftRadiusDrop c Γ S

def momentLagGreen_terminal_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression) (k : ℕ),
    momentLagGreen c Γ S g (shiftMiddleLast c Γ S g + 1) k = 0

end Specs.YeChenExp.CMomentDef
