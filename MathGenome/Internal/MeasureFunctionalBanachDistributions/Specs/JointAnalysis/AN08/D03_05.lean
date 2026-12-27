import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
universe u v
namespace JointAnalysis.AN08.Summing.Spec

def listNorm {X : Type u} [NormedAddCommGroup X] (p : ℝ) {m : ℕ} (x : Fin m → X) : ℝ :=
  (∑ i, ‖x i‖ ^ p) ^ (1 / p)

def listNormType := ∀ {X : Type u} [NormedAddCommGroup X] (p : ℝ) {m : ℕ} (x : Fin m → X), ℝ

def testValues (𝕜 : Type) [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (p : ℝ) {m : ℕ} (x : Fin m → X) : Set ℝ :=
  {r | ∃ φ : X →L[𝕜] 𝕜, ‖φ‖ ≤ 1 ∧ listNorm p (φ ∘ x) = r}

def testValuesType := ∀ (𝕜 : Type) [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (p : ℝ) {m : ℕ} (x : Fin m → X), Set ℝ

def weakNorm (𝕜 : Type) [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (p : ℝ) {m : ℕ} (x : Fin m → X) : ℝ :=
  sSup (testValues 𝕜 p x)

def weakNormType := ∀ (𝕜 : Type) [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (p : ℝ) {m : ℕ} (x : Fin m → X), ℝ

def constants {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (p : ℝ) (T : X →L[𝕜] Y) : Set ℝ :=
  {C | 0 ≤ C ∧ ∀ (m : ℕ) (x : Fin m → X),
    listNorm p (T ∘ x) ≤ C * weakNorm 𝕜 p x}

def constantsType := ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (p : ℝ) (T : X →L[𝕜] Y), Set ℝ

def AbsolutelySumming {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (p : ℝ) (T : X →L[𝕜] Y) : Prop :=
  (constants p T).Nonempty

def AbsolutelySummingType := ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (p : ℝ) (T : X →L[𝕜] Y), Prop

def operators {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (p : ℝ)  : Set (X →L[𝕜] Y) :=
  {T | AbsolutelySumming p T}

def operatorsType := ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (p : ℝ) , Set (X →L[𝕜] Y)

def piNorm {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (p : ℝ) (T : X →L[𝕜] Y) : ℝ :=
  sInf (constants p T)

def piNormType := ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (p : ℝ) (T : X →L[𝕜] Y), ℝ

def weakNorm_boundsType : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ} (_hp : 1 ≤ p) {m : ℕ} (x : Fin m → X),
    (testValues 𝕜 p x).Nonempty ∧ BddAbove (testValues 𝕜 p x) ∧
    IsLUB (testValues 𝕜 p x) (weakNorm 𝕜 p x) ∧
    0 ≤ weakNorm 𝕜 p x ∧ weakNorm 𝕜 p x ≤ listNorm p x

def isClosed_constantsType : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (p : ℝ) (T : X →L[𝕜] Y),
    IsClosed (constants p T)

def isLeast_piNormType : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (p : ℝ) (T : X →L[𝕜] Y) (_h : AbsolutelySumming p T),
    IsLeast (constants p T) (piNorm p T)

end JointAnalysis.AN08.Summing.Spec
