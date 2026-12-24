import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergyDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open Filter
open scoped ENNReal Topology

namespace Specs.YeChenExp.CShiftData

open CEnergyDef CPuzzleDef CHeightDef

/-- The varying data of one orbit interval for the fixed exponential map and puzzle boundary. -/
structure ShiftIntervalData where
  x : ℂ
  q : ℕ
  m : ℕ
  lo : ℕ
  hi : ℕ
  rStar : ℝ

abbrev ShiftInterval : Type := ShiftIntervalData

/-- The fixed parameters of the repeated-shift comparison. -/
structure ShiftParametersData where
  E₀ : ℝ
  η : ℝ
  M : ℝ
  j₀ : ℝ
  C₀ : ℝ
  A : ℝ

abbrev ShiftParameters : Type := ShiftParametersData

def shiftEnergy (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) : ℝ :=
  intervalEnergy c Γ S.x S.q S.m S.lo S.hi

def shiftRadiusDrop (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) : ℝ :=
  centralLogRadiusDrop c Γ S.m S.lo S.hi

def shiftSigma (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) : ℝ :=
  intervalSigma c Γ S.x S.q S.m S.lo S.hi S.rStar

def shiftTheta (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) : ℝ :=
  shiftEnergy c Γ S / p.E₀

def shiftTau (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) : ℝ :=
  Real.rpow (shiftSigma c Γ S) (1 / 4 : ℝ)

def shiftLog (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) : ℝ :=
  Real.log (p.C₀ / shiftTheta p c Γ S)

def shiftMax (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) : ℕ :=
  Nat.ceil (p.A * (shiftTheta p c Γ S) ^ (-3 : ℤ) * shiftLog p c Γ S)

/-- The input of the comparison. Use `Limits.freeFilter U` for the paper's
ultrafilter convention or `atTop` for ordinary sequence convergence. -/
def IsShiftComparison (l : Filter ℕ) (p : ShiftParameters) (c : ℂ) (Γ : Set ℂ)
    (S : ℕ → ShiftInterval) : Prop :=
  1 ≤ p.E₀ ∧ 0 < p.η ∧ 1 ≤ p.M ∧ 0 < p.j₀ ∧ Real.exp 1 ≤ p.C₀ ∧ 1 ≤ p.A ∧
  (∀ n, let s := S n
    EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar ∧
    PuzzlePieceDefined c Γ (s.m + s.hi) 0 ∧
    ShortIntervalMultiplicityBound c Γ s.x s.q s.m s.lo s.hi p.η p.M ∧
    shiftRadiusDrop c Γ s ≤ p.j₀ ∧
    0 < shiftEnergy c Γ s ∧ shiftEnergy c Γ s ≤ p.E₀ ∧ 0 < shiftSigma c Γ s) ∧
  Tendsto (fun n => shiftSigma c Γ (S n)) l (𝓝 0) ∧
  Asymptotics.IsLittleO l (fun n => Real.rpow (shiftSigma c Γ (S n)) (1 / 8 : ℝ))
    (fun n => shiftTheta p c Γ (S n) ^ 4)

/-- Candidate progression parameters for a comparison interval, with last index `N`. -/
structure ShiftProgressionData where
  T : ℕ
  d : ℕ
  t₀ : ℕ
  N : ℕ

abbrev ShiftProgression : Type := ShiftProgressionData

def shiftLag (g : ShiftProgression) (i : ℕ) : ℕ :=
  g.t₀ + i * g.d

def shiftBlock (g : ShiftProgression) : ℕ :=
  g.T / g.d

def shiftPiece (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression)
    (i : ℕ) : Set ℂ :=
  lagPiece c Γ S.x S.q S.m (shiftLag g i)

def shiftMark (c : ℂ) (S : ShiftInterval) (g : ShiftProgression) (i : ℕ) : ℂ :=
  lagPoint c S.x S.q (shiftLag g i)

def shiftHeight (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression)
    (i : ℕ) : ℝ :=
  (lagHeight c Γ S.x S.q S.m (shiftLag g i)).toReal

/-- The arithmetic progression enumerates exactly the active lags retained after
the first `2 * T` lags of the closed interval have been discarded. -/
def IsShiftProgression (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression) : Prop :=
  0 < g.T ∧ g.T ≤ S.hi - S.lo ∧ 0 < g.d ∧ g.d ∣ g.T ∧
  (∀ t ∈ Finset.Icc (S.lo + 2 * g.T) S.hi, leastPeriod c Γ (S.m + t) = g.d) ∧
  (∀ i ≤ g.N, shiftLag g i ∈ Finset.Icc (S.lo + 2 * g.T) S.hi ∧
    PuzzleActive c Γ S.x S.q S.m (shiftLag g i)) ∧
  (∀ t ∈ Finset.Icc (S.lo + 2 * g.T) S.hi, PuzzleActive c Γ S.x S.q S.m t →
    ∃ i ≤ g.N, shiftLag g i = t)

/-- Prefix energy. The last full prefix has index `N + 1`. -/
def shiftPrefixEnergy (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression)
    (i : ℕ) : ℝ :=
  ∑ h ∈ Finset.range i, shiftHeight c Γ S g h ^ 2

def shiftMiddle (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression) : Finset ℕ :=
  (Finset.range (g.N + 1)).filter fun i =>
    shiftEnergy c Γ S / 3 ≤ shiftPrefixEnergy c Γ S g i ∧
      shiftPrefixEnergy c Γ S g i ≤ 2 * shiftEnergy c Γ S / 3

/-- The first index of the middle third, with zero as the default for an empty set. -/
def shiftMiddleFirst (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression) : ℕ :=
  if h : (shiftMiddle c Γ S g).Nonempty then (shiftMiddle c Γ S g).min' h else 0

/-- The last index of the middle third, with zero as the default for an empty set. -/
def shiftMiddleLast (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression) : ℕ :=
  if h : (shiftMiddle c Γ S g).Nonempty then (shiftMiddle c Γ S g).max' h else 0

def shiftOffset (g : ShiftProgression) (k : ℕ) : ℕ :=
  k * shiftBlock g

/-- The two-point Green function for a shift `Q`. It includes the interior
pole and is extended by zero at the terminal index `N - Q + 1` for `Q ≤ N`. -/
def shiftGreen (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression)
    (i Q : ℕ) : ℝ≥0∞ :=
  if i + Q ≤ g.N then
    Geometry.green (shiftPiece c Γ S g i) (shiftMark c S g i) (shiftMark c S g (i + Q))
  else 0

/-- The Green height of the shifted mark in the original piece, with pole at zero.
Here and for the radius ratio the comparison uses `i + Q ≤ N`. -/
def shiftGreenAtZero (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression)
    (i Q : ℕ) : ℝ≥0∞ :=
  Geometry.green (shiftPiece c Γ S g i) 0 (shiftMark c S g (i + Q))

def shiftRadiusRatio (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression)
    (i Q : ℕ) : ℝ :=
  let z := shiftMark c S g (i + Q)
  Geometry.conformalRadius (shiftPiece c Γ S g (i + Q)) z /
    Geometry.conformalRadius (shiftPiece c Γ S g i) z

def shiftLogRadiusRatio (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression)
    (i Q : ℕ) : ℝ :=
  -Real.log (shiftRadiusRatio c Γ S g i Q)

/-- Total representatives for the forward centered disk maps and their inverses. -/
structure ShiftChartsData where
  forward : ℕ → ℂ → ℂ
  inverse : ℕ → ℂ → ℂ

abbrev ShiftCharts : Type := ShiftChartsData

def IsShiftChartFamily (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression)
    (χ : ShiftCharts) : Prop :=
  (∀ i ≤ g.N, IsLagRiemannPair c Γ S.x S.q S.m (shiftLag g i) (χ.forward i) (χ.inverse i)) ∧
  ∀ i < g.N, ∃ r : ℝ, 0 < r ∧
    deriv (lagTransition c (shiftLag g (i + 1)) (shiftLag g i)
      (χ.forward (i + 1)) (χ.inverse i)) 0 = (r : ℂ)

def shiftAlpha (χ : ShiftCharts) (i : ℕ) : ℂ :=
  χ.inverse i 0

/-- The direction in `αᵢ = exp(-βᵢ) ζᵢ`. The modulus identity from the
disk Green formula gives its unit norm on the comparison indices. -/
def shiftDirection (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression)
    (χ : ShiftCharts) (i : ℕ) : ℂ :=
  (Real.exp (shiftHeight c Γ S g i) : ℂ) * shiftAlpha χ i

/-- The shifted mark for one block. For other offsets use `shiftMark` at `i + Q`. -/
def shiftPoint (c : ℂ) (S : ShiftInterval) (g : ShiftProgression) (i : ℕ) : ℂ :=
  shiftMark c S g (i + shiftBlock g)

def shiftDiskPoint (c : ℂ) (S : ShiftInterval) (g : ShiftProgression) (χ : ShiftCharts)
    (i : ℕ) : ℂ :=
  χ.inverse i (shiftPoint c S g i)

def shiftPoissonKernel (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression)
    (χ : ShiftCharts) (i : ℕ) : ℝ :=
  CChainDef.chainPoissonKernel (shiftDiskPoint c S g χ i) (shiftDirection c Γ S g χ i)

def shiftAlpha_eq_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression) (χ : ShiftCharts)
    (i : ℕ), shiftAlpha χ i =
      (Real.exp (-shiftHeight c Γ S g i) : ℂ) * shiftDirection c Γ S g χ i

def shiftGreen_terminal_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (S : ShiftInterval) (g : ShiftProgression) (Q : ℕ),
    Q ≤ g.N → shiftGreen c Γ S g (g.N - Q + 1) Q = 0

abbrev ShiftInterval_type := Type
abbrev ShiftParameters_type := Type
abbrev shiftEnergy_type := ℂ → Set ℂ → ShiftInterval → ℝ
abbrev shiftRadiusDrop_type := ℂ → Set ℂ → ShiftInterval → ℝ
abbrev shiftSigma_type := ℂ → Set ℂ → ShiftInterval → ℝ
abbrev shiftTheta_type := ShiftParameters → ℂ → Set ℂ → ShiftInterval → ℝ
abbrev shiftTau_type := ℂ → Set ℂ → ShiftInterval → ℝ
abbrev shiftLog_type := ShiftParameters → ℂ → Set ℂ → ShiftInterval → ℝ
abbrev shiftMax_type := ShiftParameters → ℂ → Set ℂ → ShiftInterval → ℕ
abbrev IsShiftComparison_type := Filter ℕ → ShiftParameters → ℂ → Set ℂ → (ℕ → ShiftInterval) → Prop
abbrev ShiftProgression_type := Type
abbrev shiftLag_type := ShiftProgression → ℕ → ℕ
abbrev shiftBlock_type := ShiftProgression → ℕ
abbrev shiftPiece_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ℕ → Set ℂ
abbrev shiftMark_type := ℂ → ShiftInterval → ShiftProgression → ℕ → ℂ
abbrev shiftHeight_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ℕ → ℝ
abbrev IsShiftProgression_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → Prop
abbrev shiftPrefixEnergy_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ℕ → ℝ
abbrev shiftMiddle_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → Finset ℕ
abbrev shiftMiddleFirst_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ℕ
abbrev shiftMiddleLast_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ℕ
abbrev shiftOffset_type := ShiftProgression → ℕ → ℕ
abbrev shiftGreen_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ℕ → ℕ → ℝ≥0∞
abbrev shiftGreenAtZero_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ℕ → ℕ → ℝ≥0∞
abbrev shiftRadiusRatio_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ℕ → ℕ → ℝ
abbrev shiftLogRadiusRatio_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ℕ → ℕ → ℝ
abbrev ShiftCharts_type := Type
abbrev IsShiftChartFamily_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ShiftCharts → Prop
abbrev shiftAlpha_type := ShiftCharts → ℕ → ℂ
abbrev shiftDirection_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ShiftCharts → ℕ → ℂ
abbrev shiftPoint_type := ℂ → ShiftInterval → ShiftProgression → ℕ → ℂ
abbrev shiftDiskPoint_type := ℂ → ShiftInterval → ShiftProgression → ShiftCharts → ℕ → ℂ
abbrev shiftPoissonKernel_type := ℂ → Set ℂ → ShiftInterval → ShiftProgression → ShiftCharts → ℕ → ℝ

/-- Comparison for a sequence of intervals whose maps and puzzle boundaries may
vary. The parameters are common to all indices. Constant sequences recover
`IsShiftComparison` by reduction. -/
def IsShiftComparisonFamily (l : Filter ℕ) (p : ShiftParameters) (cs : ℕ → ℂ)
    (Γs : ℕ → Set ℂ) (S : ℕ → ShiftInterval) : Prop :=
  1 ≤ p.E₀ ∧ 0 < p.η ∧ 1 ≤ p.M ∧ 0 < p.j₀ ∧ Real.exp 1 ≤ p.C₀ ∧ 1 ≤ p.A ∧
  (∀ n, let s := S n
    let c := cs n
    let Γ := Γs n
    EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar ∧
    PuzzlePieceDefined c Γ (s.m + s.hi) 0 ∧
    ShortIntervalMultiplicityBound c Γ s.x s.q s.m s.lo s.hi p.η p.M ∧
    shiftRadiusDrop c Γ s ≤ p.j₀ ∧
    0 < shiftEnergy c Γ s ∧ shiftEnergy c Γ s ≤ p.E₀ ∧ 0 < shiftSigma c Γ s) ∧
  Tendsto (fun n => shiftSigma (cs n) (Γs n) (S n)) l (𝓝 0) ∧
  Asymptotics.IsLittleO l
    (fun n => Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 8 : ℝ))
    (fun n => shiftTheta p (cs n) (Γs n) (S n) ^ 4)

abbrev IsShiftComparisonFamily_type :=
  Filter ℕ → ShiftParameters → (ℕ → ℂ) → (ℕ → Set ℂ) → (ℕ → ShiftInterval) → Prop

end Specs.YeChenExp.CShiftData
