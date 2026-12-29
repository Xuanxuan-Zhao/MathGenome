import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
open Set
namespace JointExpansions.AN15.Averaging

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def mean (P : ℝ) (q : ℝ → E → F) (x : E) : F :=
  P⁻¹ • ∫ t in (0 : ℝ)..P, q t x

def primitive (P : ℝ) (q : ℝ → E → F) (t : ℝ) (x : E) : F :=
  ∫ u in (0 : ℝ)..t, q u x - mean P q x

def centered (P : ℝ) (q : ℝ → E → F) (t : ℝ) (x : E) : F :=
  primitive P q t x - mean P (primitive P q) x

def Joint (U : Set E) (q : ℝ → E → F) : Prop :=
  Continuous (fun p : U × ℝ => q p.2 p.1)

def Spatial (U : Set E) (q : ℝ → E → F) (d : ℝ → E → E →L[ℝ] F) : Prop :=
  ∀ t x, x ∈ U → HasFDerivAt (q t) (d t x) x

def Data (P : ℝ) (U : Set E) (q : ℝ → E → F) : Prop :=
  Joint U q ∧ ∀ x ∈ U, Function.Periodic (fun t => q t x) P

def Bounds (P : ℝ) (q : ℝ → E → F) (x : E) (B : ℝ) : Prop :=
  ‖mean P q x‖ ≤ B ∧ ∀ t, ‖q t x‖ ≤ B ∧
    ‖primitive P q t x‖ ≤ 2 * P * B ∧ ‖centered P q t x‖ ≤ 4 * P * B

def Properties (P : ℝ) (U : Set E) (q : ℝ → E → F) : Prop :=
  ContinuousOn (mean P q) U ∧ Data P U (primitive P q) ∧ Data P U (centered P q) ∧
  (∀ x ∈ U, mean P (centered P q) x = 0 ∧ ∀ t,
    HasDerivAt (fun s => primitive P q s x) (q t x - mean P q x) t ∧
    HasDerivAt (fun s => centered P q s x) (q t x - mean P q x) t) ∧
  (∀ x ∈ U, ∀ B, (∀ t ∈ Icc 0 P, ‖q t x‖ ≤ B) → Bounds P q x B) ∧
  (∀ K : Set E, IsCompact K → K ⊆ U → ∃ B : ℝ, ∀ x ∈ K, Bounds P q x B)

def Lift (P : ℝ) (U : Set E) (q : ℝ → E → F) (d : ℝ → E → E →L[ℝ] F) : Prop :=
  Data P U d ∧ Properties P U d ∧
  (∀ x ∈ U, HasFDerivAt (mean P q) (mean P d x) x) ∧
  Spatial U (primitive P q) (primitive P d) ∧ Spatial U (centered P q) (centered P d)


def propertiesType : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ {P : ℝ} {U : Set E} {q : ℝ → E → F}, 0 < P → Data P U q → Properties P U q

def liftType : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ {P : ℝ} {U : Set E} {q : ℝ → E → F} {d : ℝ → E → E →L[ℝ] F},
    0 < P → IsOpen U → Data P U q → Joint U d → Spatial U q d → Lift P U q d

end JointExpansions.AN15.Averaging
