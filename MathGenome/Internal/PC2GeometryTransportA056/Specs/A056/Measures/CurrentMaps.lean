import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentData
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open Filter TopologicalSpace MeasureTheory
open scoped Topology ContDiff
namespace A056

abbrev AmbientCurrent (N : ℕ) (m : ℤ) := Current (⊤ : Opens (E N)) m
abbrev AmbientTest (N : ℕ) (m : ℤ) := TestForm (⊤ : Opens (E N)) m

variable {N q : ℕ} {m : ℤ}

def timeSlice (s : ℝ) (x : E N) : E (N+1) := WithLp.toLp 2 (Fin.cons s (⇑x))

def spaceProjection (N : ℕ) : E (N+1) →L[ℝ] E N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin N => z i.succ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def spaceInclusion (N : ℕ) : E N →L[ℝ] E (N+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := timeSlice 0
      map_add' := by
        intro x y
        ext i
        cases i using Fin.cases <;> simp [timeSlice]
      map_smul' := by
        intro c x
        ext i
        cases i using Fin.cases <;> simp [timeSlice] }

def timeComponent (N : ℕ) : (m : ℤ) → Covector (N+1) (m+1) →L[ℝ] Covector N m
  | .negSucc _ => 0
  | .ofNat k =>
    (exteriorPullback (spaceInclusion N) k).comp
      ((ContinuousLinearMap.apply ℝ (Covector (N+1) k) (timeSlice 1 (0 : E N))).comp
        (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E (N+1)) (F := ℝ) (n := k)).toContinuousLinearMap)

theorem timeSlice_smooth (s : ℝ) : ContDiff ℝ ∞ (timeSlice (N := N) s) := by
  have he : timeSlice (N := N) s = fun x => timeSlice s (0 : E N) + spaceInclusion N x := by
    funext x
    change timeSlice s x = timeSlice s (0 : E N) + timeSlice 0 x
    ext i
    cases i using Fin.cases <;> simp [timeSlice]
  rw [he]
  exact contDiff_const.add (spaceInclusion N).contDiff

def sliceTest (m : ℤ) (α : AmbientTest (N+1) (m+1)) (s : ℝ) : AmbientTest N m := by
  have hl : Function.LeftInverse (spaceProjection N) (timeSlice s) := by
    intro x
    ext i
    change (timeSlice s x) i.succ = x i
    simp [timeSlice]
  have hc := α.hasCompactSupport.comp_isClosedEmbedding
    (hl.isClosedEmbedding (spaceProjection N).continuous (timeSlice_smooth s).continuous)
  exact ⟨timeComponent N m ∘ (α ∘ timeSlice s),
    (timeComponent N m).contDiff.comp (α.contDiff.comp (timeSlice_smooth s)),
    hc.comp_left (map_zero (timeComponent N m)), Set.subset_univ _⟩

def intervalPairing (T : AmbientCurrent N m) (α : AmbientTest (N+1) (m+1)) : ℝ :=
  ∫ s in (0 : ℝ)..1, T (sliceTest m α s)

def IsIntervalProduct (T : AmbientCurrent N m) (P : AmbientCurrent (N+1) (m+1)) : Prop :=
  ∀ α, P α = intervalPairing T α

def CompactNormal (T : AmbientCurrent N m) : Prop :=
  IsCompact (currentSupport T) ∧ IsNormalCurrent T

def IsPushCutoff (T : AmbientCurrent N m) (f : E N → E q) (χ : E N → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
  (∀ x ∈ currentSupport T, χ =ᶠ[𝓝 x] fun _ => 1) ∧
  ∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ f x

/-- Extension by zero for inadmissible inputs only. -/
def cutoffPullback (f : E N → E q) (χ : E N → ℝ) (α : AmbientTest q m) :
    AmbientTest N m := by
  classical
  exact if h : ContDiff ℝ ∞ (χ • formPullback m f α) ∧ HasCompactSupport χ then
    ⟨χ • formPullback m f α, h.1, h.2.smul_right, Set.subset_univ _⟩ else 0

def smoothPushPairing (T : AmbientCurrent N m) (f : E N → E q) (χ : E N → ℝ)
    (α : AmbientTest q m) : ℝ := T (cutoffPullback f χ α)

def IsSmoothPush (T : AmbientCurrent N m) (f : E N → E q) (χ : E N → ℝ)
    (S : AmbientCurrent q m) : Prop :=
  IsPushCutoff T f χ ∧ ∀ α, S α = smoothPushPairing T f χ α

def IsCompactNeighborhood (K A : Set (E N)) : Prop :=
  IsCompact K ∧ A ⊆ interior K

def IsSmoothApproximation (A : Set (E N)) (f : E N → E q) (F : ℕ → E N → E q) : Prop :=
  ∃ K : Set (E N), IsCompactNeighborhood K A ∧ TendstoUniformlyOn F f atTop K ∧
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j, ∀ x ∈ K,
      ContDiffAt ℝ ∞ (F j) x ∧ ‖fderiv ℝ (F j) x‖ ≤ L

def IsPushApproximation (T : AmbientCurrent N m) (f : E N → E q)
    (F : ℕ → E N → E q) (χ : ℕ → E N → ℝ) : Prop :=
  IsSmoothApproximation (currentSupport T) f F ∧ ∀ j, IsPushCutoff T (F j) (χ j)

/-- The same limit must work for every approximation and every cutoff sequence. -/
def IsPushPairing (T : AmbientCurrent N m) (f : E N → E q)
    (α : AmbientTest q m) (r : ℝ) : Prop :=
  (∃ F χ, IsPushApproximation T f F χ) ∧
  ∀ F χ, IsPushApproximation T f F χ →
    Tendsto (fun j => smoothPushPairing T (F j) (χ j) α) atTop (𝓝 r)

/-- Also usable for maps Lipschitz only near the support. -/
def IsPushLimit (T : AmbientCurrent N m) (f : E N → E q) (S : AmbientCurrent q m) : Prop :=
  ∀ α, IsPushPairing T f α (S α)

def straightHomotopy (f g : E N → E q) (z : E (N+1)) : E q :=
  (1 - z 0) • f (spaceProjection N z) + z 0 • g (spaceProjection N z)

/-- Real sSup takes value zero on the empty set. -/
def supportDisplacement (T : AmbientCurrent N m) (f g : E N → E q) : ℝ :=
  sSup ((fun x => ‖f x - g x‖) '' currentSupport T)

def IsHomotopyCurrent (T : AmbientCurrent N m) (f g : E N → E q)
    (H : AmbientCurrent q (m+1)) : Prop :=
  ∃ P : AmbientCurrent (N+1) (m+1), IsIntervalProduct T P ∧
    IsPushLimit P (straightHomotopy f g) H

namespace CurrentMapsSpec

def cutoffPullback_apply : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q} {χ : E N → ℝ},
    IsPushCutoff T f χ → ∀ (α : AmbientTest q m) (x : E N),
      cutoffPullback f χ α x = χ x • formPullback m f α x

def supportDisplacement_empty : Prop :=
  ∀ {N q : ℕ} {m : ℤ} (T : AmbientCurrent N m) (f g : E N → E q),
    currentSupport T = ∅ → supportDisplacement T f g = 0

def straightHomotopy_slice : Prop :=
  ∀ {N q : ℕ} (f g : E N → E q) (s : ℝ) (x : E N),
    straightHomotopy f g (timeSlice s x) = (1-s) • f x + s • g x

def sliceTest_apply : Prop :=
  ∀ {N k : ℕ} (α : AmbientTest (N+1) (k+1 : ℤ)) (s : ℝ) (x : E N) (v : Fin k → E N),
    sliceTest k α s x v = α (timeSlice s x)
      (Matrix.vecCons (timeSlice 1 (0 : E N)) (spaceInclusion N ∘ v))

-- Types of the shared definitions
def AmbientCurrentType := ℕ → ℤ → Type
def AmbientCurrentValue : AmbientCurrentType := @A056.AmbientCurrent

def AmbientTestType := ℕ → ℤ → Type
def AmbientTestValue : AmbientTestType := @A056.AmbientTest

def timeSliceType := {N : ℕ} → ℝ → E N → E (N+1)
def timeSliceValue : timeSliceType := @A056.timeSlice

def spaceProjectionType := (N : ℕ) → (E (N+1) →L[ℝ] E N)
def spaceProjectionValue : spaceProjectionType := @A056.spaceProjection

def spaceInclusionType := (N : ℕ) → (E N →L[ℝ] E (N+1))
def spaceInclusionValue : spaceInclusionType := @A056.spaceInclusion

def timeComponentType := (N : ℕ) → (m : ℤ) → (Covector (N+1) (m+1) →L[ℝ] Covector N m)
def timeComponentValue : timeComponentType := @A056.timeComponent

def sliceTestType := {N : ℕ} → (m : ℤ) → AmbientTest (N+1) (m+1) → ℝ → AmbientTest N m
def sliceTestValue : sliceTestType := @A056.sliceTest

def intervalPairingType := {N : ℕ} → {m : ℤ} → AmbientCurrent N m → AmbientTest (N+1) (m+1) → ℝ
def intervalPairingValue : intervalPairingType := @A056.intervalPairing

def IsIntervalProductType := {N : ℕ} → {m : ℤ} → AmbientCurrent N m → AmbientCurrent (N+1) (m+1) → Prop
def IsIntervalProductValue : IsIntervalProductType := @A056.IsIntervalProduct

def CompactNormalType := {N : ℕ} → {m : ℤ} → AmbientCurrent N m → Prop
def CompactNormalValue : CompactNormalType := @A056.CompactNormal

def IsPushCutoffType := {N q : ℕ} → {m : ℤ} → AmbientCurrent N m → (E N → E q) → (E N → ℝ) → Prop
def IsPushCutoffValue : IsPushCutoffType := @A056.IsPushCutoff

def cutoffPullbackType := {N q : ℕ} → {m : ℤ} → (E N → E q) → (E N → ℝ) → AmbientTest q m → AmbientTest N m
def cutoffPullbackValue : cutoffPullbackType := @A056.cutoffPullback

def smoothPushPairingType := {N q : ℕ} → {m : ℤ} → AmbientCurrent N m → (E N → E q) → (E N → ℝ) → AmbientTest q m → ℝ
def smoothPushPairingValue : smoothPushPairingType := @A056.smoothPushPairing

def IsSmoothPushType := {N q : ℕ} → {m : ℤ} → AmbientCurrent N m → (E N → E q) → (E N → ℝ) → AmbientCurrent q m → Prop
def IsSmoothPushValue : IsSmoothPushType := @A056.IsSmoothPush

def IsCompactNeighborhoodType := {N : ℕ} → Set (E N) → Set (E N) → Prop
def IsCompactNeighborhoodValue : IsCompactNeighborhoodType := @A056.IsCompactNeighborhood

def IsSmoothApproximationType := {N q : ℕ} → Set (E N) → (E N → E q) → (ℕ → E N → E q) → Prop
def IsSmoothApproximationValue : IsSmoothApproximationType := @A056.IsSmoothApproximation

def IsPushApproximationType := {N q : ℕ} → {m : ℤ} → AmbientCurrent N m → (E N → E q) → (ℕ → E N → E q) → (ℕ → E N → ℝ) → Prop
def IsPushApproximationValue : IsPushApproximationType := @A056.IsPushApproximation

def IsPushPairingType := {N q : ℕ} → {m : ℤ} → AmbientCurrent N m → (E N → E q) → AmbientTest q m → ℝ → Prop
def IsPushPairingValue : IsPushPairingType := @A056.IsPushPairing

def IsPushLimitType := {N q : ℕ} → {m : ℤ} → AmbientCurrent N m → (E N → E q) → AmbientCurrent q m → Prop
def IsPushLimitValue : IsPushLimitType := @A056.IsPushLimit

def straightHomotopyType := {N q : ℕ} → (E N → E q) → (E N → E q) → E (N+1) → E q
def straightHomotopyValue : straightHomotopyType := @A056.straightHomotopy

def supportDisplacementType := {N q : ℕ} → {m : ℤ} → AmbientCurrent N m → (E N → E q) → (E N → E q) → ℝ
def supportDisplacementValue : supportDisplacementType := @A056.supportDisplacement

def IsHomotopyCurrentType := {N q : ℕ} → {m : ℤ} → AmbientCurrent N m → (E N → E q) → (E N → E q) → AmbientCurrent q (m+1) → Prop
def IsHomotopyCurrentValue : IsHomotopyCurrentType := @A056.IsHomotopyCurrent

end CurrentMapsSpec
end A056
