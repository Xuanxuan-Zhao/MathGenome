import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Standing
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits

noncomputable section

open Filter Function Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.MCompactSetup

/-- Positive return times to each neighborhood are arbitrarily large. -/
def RecurrentAt (h : ℂ → ℂ) (x : ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ (h^[m]) x ∈ Metric.ball x r

/-- The ordinary density-one limit for planar area at positive radii. -/
def IsPlanarDensityPoint (K : Set ℂ) (x : ℂ) : Prop :=
  Tendsto (fun r : ℝ =>
    Base.planeArea (K ∩ Metric.ball x r) / Base.planeArea (Metric.ball x r))
    (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ≥0∞))

/-- The compact invariant set, its inverse branch and the marked point of §12.4. -/
structure CompactData (c : ℂ) (μ : ℂ → ℂ) where
  standing : Standing.Standing_value c μ
  K : Set ℂ
  isCompact_K : IsCompact K
  interior_K : interior K = ∅
  connected_compl_K : IsConnected Kᶜ
  image_K : Exp.f c '' K = K
  no_periodic : ∀ p z, z ∈ K → ¬ Exp.PeriodicPoint c p z
  U : Set ℂ
  bounded_U : Bornology.IsBounded U
  K_subset_U : K ⊆ U
  g : ℂ → ℂ
  inversePair : D12Complex.BiholomorphicPair U (Exp.f c '' U) (Exp.f c) g
  x : ℂ
  x_mem_K : x ∈ K
  forward_recurrent : RecurrentAt (Exp.f c) x
  backward_recurrent : RecurrentAt g x
  density_point : IsPlanarDensityPoint K x
  lebesgue_point : Field.IsLebesguePoint μ x
  norm_coefficient : ‖μ x‖ = 1

/-- The complex scale factors along the free ultrafilter fixed in §12.4. -/
structure Rescaling (ultra : Limits.FreeUltrafilter) where
  eta : ℕ → ℂ
  eta_ne_zero : ∀ n, eta n ≠ 0
  tendsto_norm : Tendsto (fun n => ‖eta n‖) (Limits.freeFilter ultra) (𝓝 0)

/-- The positive real scale e. -/
def scale {ultra : Limits.FreeUltrafilter} (s : Rescaling ultra) (n : ℕ) : ℝ := ‖s.eta n‖

/-- The affine chart τ at the marked point. -/
def tau (x : ℂ) {ultra : Limits.FreeUltrafilter} (s : Rescaling ultra) (n : ℕ) (z : ℂ) :
    ℂ := x + s.eta n * z

/-- The inverse of τ at the same index. -/
def tauInv (x : ℂ) {ultra : Limits.FreeUltrafilter} (s : Rescaling ultra) (n : ℕ) (w : ℂ) :
    ℂ := (w - x) / s.eta n

/-- The signed iterate, with positive times following g and negative times following f. -/
def signedIterate (f g : ℂ → ℂ) (j : ℤ) : ℂ → ℂ :=
  if 0 ≤ j then g^[j.toNat] else f^[(-j).toNat]

/-- The signed intermediate times, including time zero and the endpoint. -/
def intermediateTimes (j : ℤ) : Set ℤ := Icc (min 0 j) (max 0 j)

/-- The map Φ from normalized coordinates to the dynamical plane. -/
def phi {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ)
    {ultra : Limits.FreeUltrafilter} (s : Rescaling ultra) (n : ℕ) (j : ℤ) :
    ℂ → ℂ :=
  signedIterate (Exp.f c) d.g j ∘ tau d.x s n

/-- The common neighborhood on which forward and backward steps can be canceled. -/
def stepDomain {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ) : Set ℂ :=
  d.U ∩ Exp.f c '' d.U

/-- The domain in normalized coordinates for the full signed orbit segment. -/
def orbitDomain {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ)
    {ultra : Limits.FreeUltrafilter} (s : Rescaling ultra) (n : ℕ) (j : ℤ) : Set ℂ :=
  {z | ∀ k ∈ intermediateTimes j, phi d s n k z ∈ stepDomain d}

/-- The normalized return map F of §12.4. -/
def normalizedReturn {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ)
    {ultra : Limits.FreeUltrafilter} (s : Rescaling ultra) (n : ℕ) (j : ℤ) :
    ℂ → ℂ :=
  tauInv d.x s n ∘ phi d s n j

/-- The distance from K is o(1) uniformly over intermediate times and each closed disk. -/
def IntermediateNear {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ)
    {ultra : Limits.FreeUltrafilter} (s : Rescaling ultra) (j : ℕ → ℤ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in Limits.freeFilter ultra,
      ∀ k ∈ intermediateTimes (j n), ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        Metric.infDist (phi d s n k z) d.K < ε

/-- Eventual definition of all steps and compact convergence of the normalized maps. -/
def NormalizedConverges {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ)
    {ultra : Limits.FreeUltrafilter} (s : Rescaling ultra) (j : ℕ → ℤ) (H : ℂ → ℂ) : Prop :=
  Limits.CompactConvergesOn (Limits.freeFilter ultra) (fun n => orbitDomain d s n (j n)) univ
    (fun n => normalizedReturn d s n (j n)) H

/-- The affine limit relation, including the conditions on the entire orbit segment. -/
def HasAffineLimit {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ)
    {ultra : Limits.FreeUltrafilter} (s : Rescaling ultra) (j : ℕ → ℤ)
    (slope offset : ℂ) : Prop :=
  slope ≠ 0 ∧ IntermediateNear d s j ∧
    NormalizedConverges d s j (fun z => slope * z + offset)

/-- The set 𝒯ₓ of signed times, with sequences identified by eventual equality. -/
def affineTimes {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ)
    {ultra : Limits.FreeUltrafilter} (s : Rescaling ultra) :
    Set (Limits.Time (Limits.freeFilter ultra) ℤ) :=
  Filter.Germ.ofFun '' {j : ℕ → ℤ | ∃ slope offset, HasAffineLimit d s j slope offset}

abbrev RecurrentAt_type := (ℂ → ℂ) → ℂ → Prop
abbrev IsPlanarDensityPoint_type := Set ℂ → ℂ → Prop
abbrev CompactData_type := ℂ → (ℂ → ℂ) → Type
abbrev Rescaling_type := Limits.FreeUltrafilter → Type

abbrev CompactData_value : CompactData_type := CompactData
abbrev Rescaling_value : Rescaling_type := Rescaling

abbrev scale_type := {ultra : Limits.FreeUltrafilter} → Rescaling ultra → ℕ → ℝ
abbrev tau_type := ℂ → {ultra : Limits.FreeUltrafilter} → Rescaling ultra → ℕ → ℂ → ℂ
abbrev tauInv_type := tau_type
abbrev signedIterate_type := (ℂ → ℂ) → (ℂ → ℂ) → ℤ → ℂ → ℂ
abbrev intermediateTimes_type := ℤ → Set ℤ

abbrev phi_type := {c : ℂ} → {μ : ℂ → ℂ} → CompactData c μ →
  {ultra : Limits.FreeUltrafilter} → Rescaling ultra → ℕ → ℤ → ℂ → ℂ

abbrev stepDomain_type := {c : ℂ} → {μ : ℂ → ℂ} → CompactData c μ → Set ℂ

abbrev orbitDomain_type := {c : ℂ} → {μ : ℂ → ℂ} → CompactData c μ →
  {ultra : Limits.FreeUltrafilter} → Rescaling ultra → ℕ → ℤ → Set ℂ

abbrev normalizedReturn_type := phi_type

abbrev IntermediateNear_type := {c : ℂ} → {μ : ℂ → ℂ} → CompactData c μ →
  {ultra : Limits.FreeUltrafilter} → Rescaling ultra → (ℕ → ℤ) → Prop

abbrev NormalizedConverges_type := {c : ℂ} → {μ : ℂ → ℂ} → CompactData c μ →
  {ultra : Limits.FreeUltrafilter} → Rescaling ultra → (ℕ → ℤ) → (ℂ → ℂ) → Prop

abbrev HasAffineLimit_type := {c : ℂ} → {μ : ℂ → ℂ} → CompactData c μ →
  {ultra : Limits.FreeUltrafilter} → Rescaling ultra → (ℕ → ℤ) → ℂ → ℂ → Prop

abbrev affineTimes_type := {c : ℂ} → {μ : ℂ → ℂ} → CompactData c μ →
  {ultra : Limits.FreeUltrafilter} → Rescaling ultra → Set (Limits.Time (Limits.freeFilter ultra) ℤ)

end Specs.YeChenExp.MCompactSetup
