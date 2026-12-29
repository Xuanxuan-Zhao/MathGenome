import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothHomotopy
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothConvolution

noncomputable section
open Filter TopologicalSpace
open scoped NNReal ContDiff ENNReal Topology
namespace A056.NormalPushSpec

def mollify : Prop :=
  ∀ {N q : ℕ} {f : E N → E q} {L : ℝ≥0}, LipschitzWith L f →
    ∃ t : ℕ → ℝ, (∀ j, 0 < t j) ∧ Tendsto t atTop (𝓝 0) ∧
    let F := fun j => Smoothing.smooth (Smoothing.byFunction Set.univ f) (t j)
    (∀ j, ContDiff ℝ ∞ (F j) ∧ LipschitzWith L (F j)) ∧
    ∀ K, IsCompact K → TendstoUniformlyOn F f atTop K

def unique : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q} {S R},
    IsPushLimit T f S → IsPushLimit T f R → S = R

def properties {N q : ℕ} {m : ℤ} (T : AmbientCurrent N m) (f : E N → E q)
    (S : AmbientCurrent q m) : Prop :=
  IsPushLimit T f S ∧ CompactNormal S ∧ currentSupport S ⊆ f '' currentSupport T ∧
    IsPushLimit (currentBoundary T) f (currentBoundary S)

def localPush : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q} {L : ℝ≥0}
    {U : Set (E N)}, CompactNormal T → IsOpen U → currentSupport T ⊆ U →
      LipschitzOnWith L f U → ∃ S, properties T f S

def push : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q} {L : ℝ≥0},
    CompactNormal T → LipschitzWith L f → ∃ S, properties T f S ∧
      currentMass S ≤ ENNReal.ofReal (L : ℝ) ^ m.toNat * currentMass T

def continuity : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q}
    {F : ℕ → E N → E q} {S : AmbientCurrent q m} {R : ℕ → AmbientCurrent q m}
    {L : ℝ≥0} {U : Set (E N)}, CompactNormal T → IsOpen U → currentSupport T ⊆ U →
    (∀ j, LipschitzOnWith L (F j) U) → TendstoUniformlyOn F f atTop (currentSupport T) →
    IsPushLimit T f S → (∀ j, IsPushLimit T (F j) (R j)) →
    currentWeaklyConverges atTop R S

def homotopy : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f g : E N → E q}
    {K J : ℝ≥0} {F G}, CompactNormal T → LipschitzWith K f → LipschitzWith J g →
    IsPushLimit T f F → IsPushLimit T g G →
    ∃ H B, IsHomotopyCurrent T f g H ∧ IsHomotopyCurrent (currentBoundary T) f g B ∧
      CompactNormal H ∧ CompactNormal B ∧
      (∀ α : AmbientTest q m, G α - F α = H (formD ⊤ m α) +
        B (Eq.mpr (congrArg (AmbientTest q) (sub_add_cancel m 1)) α)) ∧
      (currentMass H).toReal ≤ supportDisplacement T f g * (max (K : ℝ) (J : ℝ)) ^ m.toNat *
        (currentMass T).toReal

end A056.NormalPushSpec
