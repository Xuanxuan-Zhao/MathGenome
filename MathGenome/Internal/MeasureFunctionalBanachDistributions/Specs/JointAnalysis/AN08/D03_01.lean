import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Approximable
import Mathlib.Analysis.RCLike.Basic

namespace JointAnalysis.AN08

universe k x y u v

/-- Candidate component with a separately specified norm function. -/
structure IdealComponent (𝕜 : Type k) [RCLike 𝕜] (X : Type x) (Y : Type y)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] where
  space : Submodule 𝕜 (X →L[𝕜] Y)
  α : space → ℝ

/-- Assign data to every pair of Banach spaces in the indicated universes. -/
abbrev IdealFamily (𝕜 : Type k) [RCLike 𝕜] :=
  ∀ (X : Type x) (Y : Type y)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y], IdealComponent 𝕜 X Y

namespace Specs

def IsIdealComponentType :=
  ∀ {𝕜 : Type k} [RCLike 𝕜] {X : Type x} {Y : Type y}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (I : IdealComponent 𝕜 X Y), Prop

def IsIdealComponent {𝕜 : Type k} [RCLike 𝕜] {X : Type x} {Y : Type y}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (I : IdealComponent 𝕜 X Y) : Prop :=
  finiteRank 𝕜 X Y ≤ I.space ∧
  (∀ T, 0 ≤ I.α T) ∧
  (∀ T, I.α T = 0 ↔ T = 0) ∧
  (∀ S T, I.α (S + T) ≤ I.α S + I.α T) ∧
  (∀ (c : 𝕜) T, I.α (c • T) = ‖c‖ * I.α T) ∧
  ∀ (f : X →L[𝕜] 𝕜) (z : Y), ∃ h : f.smulRight z ∈ I.space,
    I.α ⟨f.smulRight z, h⟩ = ‖f‖ * ‖z‖

def IdealCompositionType :=
  ∀ {𝕜 : Type k} [RCLike 𝕜] {X : Type x} {Y : Type y} {U : Type u} {V : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
    (I : IdealComponent 𝕜 X Y) (J : IdealComponent 𝕜 U V), Prop

def IdealComposition {𝕜 : Type k} [RCLike 𝕜] {X : Type x} {Y : Type y} {U : Type u} {V : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
    (I : IdealComponent 𝕜 X Y) (J : IdealComponent 𝕜 U V) : Prop :=
  ∀ (T : I.space) (A : U →L[𝕜] X) (B : Y →L[𝕜] V),
    ∃ h : B.comp (T.val.comp A) ∈ J.space,
      J.α ⟨B.comp (T.val.comp A), h⟩ ≤ ‖B‖ * I.α T * ‖A‖

def IdealNormCompleteType :=
  ∀ {𝕜 : Type k} [RCLike 𝕜] {X : Type x} {Y : Type y}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (I : IdealComponent 𝕜 X Y), Prop

def IdealNormComplete {𝕜 : Type k} [RCLike 𝕜] {X : Type x} {Y : Type y}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (I : IdealComponent 𝕜 X Y) : Prop :=
  ∀ s : ℕ → I.space,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, I.α (s m - s n) < ε) →
    ∃ T : I.space, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, I.α (s n - T) < ε

def IsNormedOperatorIdealType :=
  ∀ {𝕜 : Type k} [RCLike 𝕜] (I : IdealFamily.{k,x,y} 𝕜), Prop

def IsNormedOperatorIdeal {𝕜 : Type k} [RCLike 𝕜] (I : IdealFamily.{k,x,y} 𝕜) : Prop :=
  (∀ (X : Type x) (Y : Type y)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    IsIdealComponent (I X Y)) ∧
  ∀ (X U : Type x) (Y V : Type y)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V],
    IdealComposition (I X Y) (I U V)

def IsBanachOperatorIdealType :=
  ∀ {𝕜 : Type k} [RCLike 𝕜] (I : IdealFamily.{k,x,y} 𝕜), Prop

def IsBanachOperatorIdeal {𝕜 : Type k} [RCLike 𝕜] (I : IdealFamily.{k,x,y} 𝕜) : Prop :=
  IsNormedOperatorIdeal I ∧
  ∀ (X : Type x) (Y : Type y)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    IdealNormComplete (I X Y)

end Specs
end JointAnalysis.AN08
