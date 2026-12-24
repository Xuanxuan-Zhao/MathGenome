import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnergyDefs

open MeasureTheory

noncomputable section

namespace YeChenII.EnergyTestSpec

open DiskSpec (S)
open EnergySpec (HasSphereCharge HasFiniteDirichletEnergy dirichletPairing)

def finiteEnergy_of_charge_type : Prop :=
  ∀ {u : S → ℝ} {ν : SignedMeasure S}, Continuous u → HasSphereCharge u ν →
    HasFiniteDirichletEnergy u

def dirichletPairing_charge_type : Prop :=
  ∀ {u v : S → ℝ} {ν : SignedMeasure S}, Continuous u → HasSphereCharge u ν →
    HasFiniteDirichletEnergy v → dirichletPairing u v = ∫ᵛ p, v p ∂<•ν

def finiteEnergy_add_type : Prop :=
  ∀ {u v : S → ℝ}, HasFiniteDirichletEnergy u → HasFiniteDirichletEnergy v →
    HasFiniteDirichletEnergy (u + v)

def finiteEnergy_smul_type : Prop :=
  ∀ (a : ℝ) {u : S → ℝ}, HasFiniteDirichletEnergy u →
    HasFiniteDirichletEnergy (a • u)

def dirichletPairing_add_left_type : Prop :=
  ∀ {u v w : S → ℝ}, HasFiniteDirichletEnergy u → HasFiniteDirichletEnergy v →
    HasFiniteDirichletEnergy w →
    dirichletPairing (u + v) w = dirichletPairing u w + dirichletPairing v w

def dirichletPairing_smul_left_type : Prop :=
  ∀ (a : ℝ) {u v : S → ℝ}, HasFiniteDirichletEnergy u → HasFiniteDirichletEnergy v →
    dirichletPairing (a • u) v = a * dirichletPairing u v

def dirichletPairing_comm_type : Prop :=
  ∀ u v : S → ℝ, dirichletPairing u v = dirichletPairing v u

def dirichletPairing_sq_le_type : Prop :=
  ∀ {u v : S → ℝ}, HasFiniteDirichletEnergy u → HasFiniteDirichletEnergy v →
    dirichletPairing u v ^ 2 ≤ dirichletPairing u u * dirichletPairing v v

end YeChenII.EnergyTestSpec
