import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LAut
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch10.HalfplaneAutomorphisms
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

noncomputable section

namespace Specs.YeChenExp.MAutomorphism

open Set _root_.D12Complex _root_.D12Complex.HalfplaneAutomorphisms
open Specs.YeChenExp.LAut
local notation "𝔻" => Base.unitDisk
local notation "ℍ" => upperHalfPlane

/-- The charts give rotations, real translations or positive dilations for a
nonidentity disk automorphism. -/
def disk_normal_forms_type : Prop :=
  ∀ f : Aut 𝔻, f ≠ 1 →
    (∃ (p q : ℂ → ℂ) (u : ℂ), BiholomorphicPair 𝔻 𝔻 p q ∧ ‖u‖ = 1 ∧ u ≠ 1 ∧
      EqOn (p ∘ toPlaneMap f) (fun z => u * p z) 𝔻) ∨
    (∃ (p q : ℂ → ℂ) (b : ℝ), BiholomorphicPair 𝔻 ℍ p q ∧ b ≠ 0 ∧
      EqOn (p ∘ toPlaneMap f) (fun z => p z + (b : ℂ)) 𝔻) ∨
    (∃ (p q : ℂ → ℂ) (r : ℝ), BiholomorphicPair 𝔻 ℍ p q ∧ 0 < r ∧ r ≠ 1 ∧
      EqOn (p ∘ toPlaneMap f) (fun z => (r : ℂ) * p z) 𝔻)

/-- Transport by a biholomorphic chart preserves the group and compact-open
topology and identifies the two expressions for a map in chart coordinates. -/
def chart_conjugacy_type : Prop :=
  ∀ {A B : Set ℂ} {p q : ℂ → ℂ}, BiholomorphicPair A B p q →
    ∃ E : Aut A ≃* Aut B, Continuous E ∧ Continuous E.symm ∧
      ∀ (f : Aut A) (F : ℂ → ℂ),
        EqOn (p ∘ toPlaneMap f) (F ∘ p) A ↔ EqOn (toPlaneMap (E f)) F B

def elliptic_centralizer_type : Prop :=
  ∀ (D T : Aut 𝔻) (u : ℂ), ‖u‖ = 1 → u ≠ 1 →
    EqOn (toPlaneMap D) (fun z => u * z) 𝔻 →
    (Commute T D ↔ ∃ v : ℂ, ‖v‖ = 1 ∧ EqOn (toPlaneMap T) (fun z => v * z) 𝔻)

def parabolic_centralizer_type : Prop :=
  ∀ (D T : Aut ℍ) (b : ℝ), b ≠ 0 →
    EqOn (toPlaneMap D) (fun z => z + (b : ℂ)) ℍ →
    (Commute T D ↔ ∃ a : ℝ, EqOn (toPlaneMap T) (fun z => z + (a : ℂ)) ℍ)

def hyperbolic_centralizer_type : Prop :=
  ∀ (D T : Aut ℍ) (r : ℝ), 0 < r → r ≠ 1 →
    EqOn (toPlaneMap D) (fun z => (r : ℂ) * z) ℍ →
    (Commute T D ↔ ∃ a : ℝ, 0 < a ∧ EqOn (toPlaneMap T) (fun z => (a : ℂ) * z) ℍ)

/-- On the real projective boundary of the half-plane, zero and infinity have
homogeneous coordinates [0:1] and [1:0]. The two alternatives say that
the two columns of the projective matrix preserve or exchange these lines. -/
def PreservesAxisEndpoints (T : Aut ℍ) : Prop :=
  ∃ M : RealCoefficients, 0 < M.det ∧ EqOn (toPlaneMap T) (realFraction M) ℍ ∧
    ((M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0))

abbrev PreservesAxisEndpoints_type := Aut ℍ → Prop

def axis_endpoint_stabilizer_type : Prop :=
  ∀ T : Aut ℍ, PreservesAxisEndpoints T ↔
    (∃ a : ℝ, 0 < a ∧ EqOn (toPlaneMap T) (fun z => (a : ℂ) * z) ℍ) ∨
    (∃ a : ℝ, 0 < a ∧ EqOn (toPlaneMap T) (fun z => -(a : ℂ) / z) ℍ)

def hyperbolic_cyclic_normalizer_type : Prop :=
  ∀ (D T : Aut ℍ) (r : ℝ), 0 < r → r ≠ 1 →
    EqOn (toPlaneMap D) (fun z => (r : ℂ) * z) ℍ →
    (∀ G ∈ Subgroup.zpowers D, T⁻¹ * G * T ∈ Subgroup.zpowers D) →
    PreservesAxisEndpoints T ∧ (T⁻¹ * D * T = D ∨ T⁻¹ * D * T = D⁻¹)

def discrete_translation_subgroup_cyclic_type : Prop :=
  ∀ H : Subgroup (Aut ℍ), DiscreteTopology H →
    (∀ T ∈ H, ∃ a : ℝ, EqOn (toPlaneMap T) (fun z => z + (a : ℂ)) ℍ) →
    IsCyclic H ∧ (H ≠ ⊥ → Nonempty (H ≃* Multiplicative ℤ))

def discrete_dilation_subgroup_cyclic_type : Prop :=
  ∀ H : Subgroup (Aut ℍ), DiscreteTopology H →
    (∀ T ∈ H, ∃ a : ℝ, 0 < a ∧ EqOn (toPlaneMap T) (fun z => (a : ℂ) * z) ℍ) →
    IsCyclic H ∧ (H ≠ ⊥ → Nonempty (H ≃* Multiplicative ℤ))

end Specs.YeChenExp.MAutomorphism
