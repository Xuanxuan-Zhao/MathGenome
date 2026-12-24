import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.ClCentralizer
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Lift
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace YeChenII.ClDeckSpec

open Set Filter Function DiskSpec CoverdefsSpec D12Complex
open scoped Topology

local notation "D" => DiskSpec.unitDisk

/-- Total representatives of holomorphic deck transformations of the disk cover. -/
def IsDiskDeck (p : ℂ → DiskSpec.S) (d : ℂ → ℂ) : Prop :=
  IsBiholomorphism D D d ∧ EqOn (p ∘ d) p D

/-- A biholomorphic pair on the spherical domain. -/
def SphereAutomorphismPair (U : Set DiskSpec.S) (G K : DiskSpec.S → DiskSpec.S) : Prop :=
  DiskSpec.SphereHolomorphicOn U G ∧ DiskSpec.SphereHolomorphicOn U K ∧
    MapsTo G U U ∧ MapsTo K U U ∧ LeftInvOn K G U ∧ RightInvOn K G U

/-- A lift of an automorphism and its inverse conjugates the deck group onto itself. -/
def NormalizesDiskDeck (p : ℂ → DiskSpec.S) (L M : ℂ → ℂ) : Prop :=
  ∀ d, IsDiskDeck p d →
    IsDiskDeck p (L ∘ d ∘ M) ∧ IsDiskDeck p (M ∘ d ∘ L)

def diskDeck_free_discrete_type : Prop :=
  ∀ {U : Set DiskSpec.S} {p : ℂ → DiskSpec.S},
    IsPlaneSphereHolomorphicCover D U p →
    (∀ d e, IsDiskDeck p d → IsDiskDeck p e → ∀ z ∈ D, d z = e z → EqOn d e D) ∧
    (∀ d, IsDiskDeck p d → ∃ W : Set ℂ, IsOpen W ∧ d 0 ∈ W ∧
      ∀ e, IsDiskDeck p e → e 0 ∈ W → EqOn e d D)

def diskDeck_torsionFree_type : Prop :=
  ∀ {U : Set DiskSpec.S} {p : ℂ → DiskSpec.S},
    IsPlaneSphereHolomorphicCover D U p →
    ∀ d, IsDiskDeck p d → ∀ m : ℕ, 0 < m → EqOn (d^[m]) id D → EqOn d id D

/-- The product-filter limit of the powers at each point of the open spherical
domain expresses local uniform convergence to the identity. -/
def diskDeck_recurrent_lifts_type : Prop :=
  ∀ {U : Set DiskSpec.S} {p : ℂ → DiskSpec.S} {G K : DiskSpec.S → DiskSpec.S}
    {n : ℕ → ℕ},
    IsPlaneSphereHolomorphicCover D U p → SphereAutomorphismPair U G K →
    (∀ j, 0 < n j) →
    (∀ x ∈ U, Tendsto (fun q : ℕ × DiskSpec.S => G^[n q.1] q.2)
      (atTop ×ˢ 𝓝 x) (𝓝 x)) →
    ∃ L M : ℕ → ℂ → ℂ, (∀ j, BiholomorphicPair D D (L j) (M j) ∧
      EqOn (p ∘ L j) (G^[n j] ∘ p) D ∧ NormalizesDiskDeck p (L j) (M j)) ∧
      TendstoLocallyUniformlyOn L id atTop D ∧
      ∀ d, IsDiskDeck p d → ∀ᶠ j in atTop, EqOn (L j ∘ d) (d ∘ L j) D

def diskDeck_abelian_type : Prop :=
  ∀ {U : Set DiskSpec.S} {p : ℂ → DiskSpec.S} {G K : DiskSpec.S → DiskSpec.S}
    {n : ℕ → ℕ},
    IsPlaneSphereHolomorphicCover D U p → SphereAutomorphismPair U G K →
    (∀ j, 0 < n j) →
    (∀ x ∈ U, Tendsto (fun q : ℕ × DiskSpec.S => G^[n q.1] q.2)
      (atTop ×ˢ 𝓝 x) (𝓝 x)) →
    (∀ m : ℕ, 0 < m → ¬ EqOn (G^[m]) id U) →
    ∀ d e, IsDiskDeck p d → IsDiskDeck p e → EqOn (d ∘ e) (e ∘ d) D

abbrev IsDiskDeck_type := (ℂ → DiskSpec.S) → (ℂ → ℂ) → Prop

abbrev SphereAutomorphismPair_type := Set DiskSpec.S → (DiskSpec.S → DiskSpec.S) → (DiskSpec.S → DiskSpec.S) → Prop

abbrev NormalizesDiskDeck_type := (ℂ → DiskSpec.S) → (ℂ → ℂ) → (ℂ → ℂ) → Prop

end YeChenII.ClDeckSpec
