import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace YeChenII.HiReflectionSpec

open YeChenII.DiskSpec
open D12Complex (BiholomorphicPair)

/-- The angular window is given by an ambient open set of directions. For a
single open arc one takes a window whose intersection with the circle is that arc. -/
def annularSector (r : ℝ) (A : Set ℂ) : Set ℂ :=
  {z | r < ‖z‖ ∧ ‖z‖ < 1 ∧ z / (‖z‖ : ℂ) ∈ A}

/-- Angular Lebesgue nullity, with angles in radians. Using all lifts in
ℝ is equivalent to using any one full period. -/
def angularNull (E : Set ℂ) : Prop :=
  volume ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ⁻¹' E) = 0

/-- Limits taken within every fixed Stolz region at the point, restricted
to the indicated domain. -/
def nontangentialLimit {Y : Type*} [TopologicalSpace Y]
    (f : ℂ → Y) (U : Set ℂ) (a : ℂ) (y : Y) : Prop :=
  ∀ M : ℝ, 1 < M →
    Tendsto f (𝓝[U ∩ {z | ‖z - a‖ < M * (1 - ‖z‖)}] a) (𝓝 y)

/-- Local reflection at a point where the domain agrees with the disk on
some ambient neighborhood. The reflected function preserves both sides. -/
def local_disk_reflection_type : Prop :=
  ∀ (Ω : Set ℂ) (g v : ℂ → ℂ), BiholomorphicPair Ω unitDisk g v →
    ∀ a ∈ unitCircle, ∀ O : Set ℂ, IsOpen O → a ∈ O →
      O ∩ Ω = O ∩ unitDisk →
      ∃ W F, IsOpen W ∧ a ∈ W ∧ W ⊆ O ∧
        HolomorphicOn W F ∧ EqOn F g (W ∩ Ω) ∧ deriv F a ≠ 0 ∧
        (∀ z ∈ W, (‖F z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖F z‖ = 1 ↔ ‖z‖ = 1))

/-- One boundary correspondence on the entire open outer arc, assembled
from the local conformal extensions of the original inverse. -/
def sector_boundary_reflection_type : Prop :=
  ∀ (r : ℝ) (A : Set ℂ) (v g : ℂ → ℂ), 0 ≤ r → r < 1 → IsOpen A →
    BiholomorphicPair unitDisk (annularSector r A) v g →
    let U := annularSector r A
    let E := unitCircle ∩ A
    ∃ b : ℂ → ℂ, MapsTo b E unitCircle ∧ InjOn b E ∧
      (∀ a ∈ E, ∃ (W V : Set ℂ) (F G : ℂ → ℂ) (L K : NNReal),
        a ∈ W ∧ V ∩ unitCircle ⊆ b '' E ∧
        BiholomorphicPair W V F G ∧ EqOn F g (W ∩ U) ∧
        EqOn G v (V ∩ unitDisk) ∧ EqOn F b (W ∩ E) ∧
        LipschitzOnWith L F W ∧ LipschitzOnWith K G V) ∧
      (∀ B ⊆ E, angularNull (b '' B) ↔ angularNull B) ∧
      (∀ {Y : Type} [TopologicalSpace Y] (h : ℂ → Y) (a : ℂ), a ∈ E → ∀ y : Y,
        nontangentialLimit (h ∘ v) unitDisk (b a) y ↔ nontangentialLimit h U a y) ∧
      (∀ {Y : Type} [TopologicalSpace Y] (h : ℂ → Y) (a : ℂ), a ∈ E → ∀ y : Y,
        nontangentialLimit (h ∘ g) U a y ↔ nontangentialLimit h unitDisk (b a) y)

end YeChenII.HiReflectionSpec
