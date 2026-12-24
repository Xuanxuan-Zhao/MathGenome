import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTargetDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Kerneldefs

open Filter Set
open D12Complex (SphereCoordinate sphereCoordinate)
open scoped Topology

noncomputable section

namespace YeChenII.HiRescaledSpec

open DiskSpec (S UnitPhase A sphereFinite sphericalDist disk HolomorphicOn UnivalentOn)
open CoefficientSpec (SphereCoefficient CoefficientTendstoLocallyL1 planeSphereBeltramiPull)
open DegreeDefsSpec (criticalSet)
open FieldsSpec (NormalizedJuliaField)
open HiLevelSequenceSpec (LevelHistorySequence HasTransferCutoffs)
open HiTargetDefsSpec (HasTransferTarget HasEarlyCriticalDiskExclusion HasEarlyCriticalPointAvoidance)
open HistorySpec (HistoryCutoffs HistoryUnits HistoryCriticalPoint)
open KerneldefsSpec (scaledComplement pointedKernel TendstoSphericalHausdorff)
open LimitSpec (FreeUltrafilter freeFilter ScaleIsLittleO TendstoLocallyUniformlyOn chartInverse)
open RatdefsSpec (Rat ratIterate)

abbrev RescaledTerminal_type := Type

/-- The terminal chart is either the reference chart at `q` or a smaller chart
at the centers `yₙ`. The latter also records the start of the past test. -/
inductive RescaledTerminal where
  | positiveScale
  | smallerScale (coord : SphereCoordinate) (phase : UnitPhase) (center : ℕ → S)
      (scale : ℕ → ℝ) (startTime : ℕ)

abbrev RescaledTerminal_value : RescaledTerminal_type := RescaledTerminal

abbrev RescaledHistory_type := {d : ℕ} → Rat d → FreeUltrafilter → Type

/-- Common §14 data for a fixed map and a fixed free ultrafilter. The fields of
this structure specify the objects, with the hypotheses imposed by the predicates below. -/
structure RescaledHistory {d : ℕ} (f : Rat d) (u : FreeUltrafilter) where
  levels : LevelHistorySequence f u
  field : SphereCoefficient univ
  units : ℕ → HistoryUnits f
  cutoffs : ℕ → HistoryCutoffs f
  sourceCoord : SphereCoordinate
  sourcePhase : UnitPhase
  targetCoord : SphereCoordinate
  targetPhase : UnitPhase
  q : S
  r : ℕ → ℝ
  α₀ : ℝ
  terminal : RescaledTerminal
  complementLimit : Set S
  F : ℂ → ℂ
  ω : UnitPhase

abbrev RescaledHistory_value : RescaledHistory_type := @RescaledHistory

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter}

abbrev RescaledHistory_typeFor (α : Type) := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  RescaledHistory f u → α

/-- The final covering radius at the source mark. -/
def RescaledHistory.sourceScale : RescaledHistory_typeFor (ℕ → ℝ) :=
  fun h n =>
    let history := h.levels.history n
    history.radius ⟨history.length, Nat.lt_succ_self _⟩

/-- The source chart `Sₙ = A(xₙ, ρₙ)`. -/
def RescaledHistory.sourceChart : RescaledHistory_typeFor (ℕ → ℂ → S) :=
  fun h n => A h.sourceCoord h.sourcePhase (h.levels.history n).source (h.sourceScale n)

/-- The reference chart `A(q, rₙ)`, also the terminal chart in the positive case. -/
def RescaledHistory.referenceChart : RescaledHistory_typeFor (ℕ → ℂ → S) :=
  fun h n => A h.targetCoord h.targetPhase h.q (h.r n)

/-- The chart denoted by `ℳ` in the rescaled histories. -/
def RescaledHistory.terminalChart : RescaledHistory_typeFor (ℕ → ℂ → S) :=
  fun h => match h.terminal with
  | .positiveScale => h.referenceChart
  | .smallerScale coord phase center scale _ => fun n => A coord phase (center n) (scale n)

/-- The lower endpoint `h₀` of the past clearance test. -/
def RescaledHistory.startTime : RescaledHistory_typeFor ℕ :=
  fun h => match h.terminal with
  | .positiveScale => 0
  | .smallerScale _ _ _ _ startTime => startTime

/-- The component through zero in the finite complement of the spherical Hausdorff limit. -/
def RescaledHistory.kernel : RescaledHistory_typeFor (Set ℂ) :=
  fun h => pointedKernel h.complementLimit

/-- The actual physical prefix before applying the inverse terminal chart. -/
def RescaledHistory.physicalPrefix : RescaledHistory_typeFor (ℕ → ℕ → ℂ → S) :=
  fun {_ f _} h j n => ratIterate f ((h.levels.history n).length - j) ∘ h.sourceChart n

/-- Where the inverse terminal chart may be applied to the physical prefix. -/
def RescaledHistory.prefixDomain : RescaledHistory_typeFor (ℕ → ℕ → Set ℂ) :=
  fun h j n => h.physicalPrefix j n ⁻¹' range (h.terminalChart n)

/-- The prefix `F_{j,n}`, used on `prefixDomain j n` with `j ≤ Nₙ`. -/
def RescaledHistory.prefix : RescaledHistory_typeFor (ℕ → ℕ → ℂ → ℂ) :=
  fun h j n => chartInverse univ (h.terminalChart n) ∘ h.physicalPrefix j n

/-- Index sequences for prefixes, bounded by the history length along the common filter. -/
abbrev RescaledLagSequence (h : RescaledHistory f u) :=
  {j : ℕ → ℕ // ∀ᶠ n in freeFilter u, j n ≤ (h.levels.history n).length}

def RescaledLagSequence.setoid (h : RescaledHistory f u) : Setoid (RescaledLagSequence h) where
  r j k := j.val =ᶠ[freeFilter u] k.val
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl, fun hjk => hjk.symm, fun hjk hkl => hjk.trans hkl⟩

/-- Lags with sequences identified when they agree on a member of the ultrafilter. -/
def RescaledLag (h : RescaledHistory f u) : Type :=
  Quotient (RescaledLagSequence.setoid h)

/-- The lag of the full iterate. -/
def RescaledLag.zero (h : RescaledHistory f u) : RescaledLag h :=
  Quotient.mk _ ⟨fun _ => 0, Eventually.of_forall fun _ => Nat.zero_le _⟩

/-- A positive lag has an eventually strictly positive representative. -/
def IsPositiveRescaledLag {h : RescaledHistory f u} (j : RescaledLag h) : Prop :=
  ∃ k : RescaledLagSequence h, Quotient.mk _ k = j ∧ ∀ᶠ n in freeFilter u, 0 < k.val n

/-- A finite limit on a patch uses the actual prefixes of the indicated lag and
requires eventual compact containment in the domains of the inverse charts. -/
def HasRescaledPrefixLimitOn {h : RescaledHistory f u} (j : RescaledLag h)
    (V : Set ℂ) (G : ℂ → ℂ) : Prop :=
  HolomorphicOn V G ∧ ∃ k : RescaledLagSequence h, Quotient.mk _ k = j ∧
    TendstoLocallyUniformlyOn (freeFilter u) dist
      (fun n => h.prefixDomain (k.val n) n) (fun n => h.prefix (k.val n) n) V G

/-- A finite prefix limit on all of the source kernel. -/
def HasRescaledPrefixLimit {h : RescaledHistory f u} (j : RescaledLag h) (G : ℂ → ℂ) : Prop :=
  HasRescaledPrefixLimitOn j h.kernel G

/-- The limit of the spherical complements of the actual rescaled source domains. -/
def HasRescaledKernel (h : RescaledHistory f u) : Prop :=
  IsClosed h.complementLimit ∧ sphereFinite 0 ∉ h.complementLimit ∧
    TendstoSphericalHausdorff (freeFilter u) (fun n =>
      let history := h.levels.history n
      scaledComplement h.sourceCoord h.sourcePhase history.source (h.sourceScale n)
        (history.level history.length)) h.complementLimit

/-- The past test at a regular point of `F`, which may differ from zero. -/
def HasRescaledPastClearance (h : RescaledHistory f u) : Prop :=
  ∃ z ∈ h.kernel, deriv h.F z ≠ 0 ∧ ∃ γ : ℝ, 0 < γ ∧
    ∀ᶠ n in freeFilter u, ∀ (l : ℕ), h.startTime ≤ l → l < (h.levels.history n).length →
      ∀ c : HistoryCriticalPoint f,
        γ * (h.units n c).val ≤ sphericalDist (ratIterate f l (h.sourceChart n z)) c.val

/-- Hypotheses shared by the two scale propositions. -/
def HasRescaledHistory (h : RescaledHistory f u) : Prop :=
  NormalizedJuliaField (h.levels.history 0).admissible.1 f h.field ∧
    HasTransferCutoffs h.levels h.cutoffs h.units ∧
    (∃ x ∈ (sphereCoordinate h.sourceCoord).source,
      Tendsto (fun n => (h.levels.history n).source) (freeFilter u) (𝓝 x) ∧
      ∀ᶠ n in freeFilter u,
        (h.levels.history n).source ∈ (sphereCoordinate h.sourceCoord).source ∧
        0 < h.sourceScale n) ∧
    HasRescaledKernel h ∧
    CoefficientTendstoLocallyL1 (freeFilter u) (fun _ => univ)
      (fun n => planeSphereBeltramiPull (h.sourceChart n) h.field) univ (fun _ => h.ω.val) ∧
    HasTransferTarget h.levels h.targetCoord h.targetPhase h.q h.r h.α₀ ∧
    HasRescaledPrefixLimit (RescaledLag.zero h) h.F ∧
    (∃ z ∈ h.kernel, ∃ w ∈ h.kernel, h.F z ≠ h.F w) ∧
    HasRescaledPastClearance h

/-- The positive scale setting. The early disk test includes times beyond `N`. -/
def IsPositiveRescaledHistory (h : RescaledHistory f u) : Prop :=
  HasRescaledHistory h ∧ h.terminal = .positiveScale ∧ ‖h.F 0‖ < h.α₀ ∧
    HasEarlyCriticalDiskExclusion u h.cutoffs h.terminalChart h.α₀

/-- The component `C` in the positive case for `‖F 0‖ < α < α₀`. In the
smaller case the source domain used in its place is the entire kernel. -/
def RescaledHistory.positiveComponent : RescaledHistory_typeFor (ℝ → Set ℂ) :=
  fun h α => connectedComponentIn (h.kernel ∩ h.F ⁻¹' disk 0 α) 0

/-- The smaller terminal scale setting. The early point test ends at `N - h₀`. -/
def IsSmallerRescaledHistory (h : RescaledHistory f u) : Prop :=
  HasRescaledHistory h ∧
  match h.terminal with
  | .positiveScale => False
  | .smallerScale coord _ y t h₀ =>
    h.q ∈ (sphereCoordinate coord).source ∧
    (∀ᶠ n in freeFilter u, y n ∈ (sphereCoordinate coord).source ∧
      y n ∈ h.referenceChart n '' Metric.closedBall (0 : ℂ) h.α₀ ∧ 0 < t n) ∧
    ScaleIsLittleO (freeFilter u) t h.r ∧
    (h₀ = 0 ∨ (h₀ = 1 ∧ ∀ᶠ n in freeFilter u, h₀ ≤ (h.levels.history n).length ∧
      (h.levels.history n).source ∈ criticalSet univ f.val)) ∧
    HasEarlyCriticalPointAvoidance u h.cutoffs (fun n => (h.levels.history n).length) (fun _ => h₀) y h.r

/-- On an open disk `V ⊆ B`, a local relation identifies a prefix limit
with `F ∘ T`, where `T` is conformal into the regular locus of `F`. -/
def IsRescaledLocalRelation {h : RescaledHistory f u} (j : RescaledLag h)
    (V : Set ℂ) (T : ℂ → ℂ) : Prop :=
  (∃ z r, 0 < r ∧ V = disk z r) ∧ V ⊆ h.kernel ∧
    UnivalentOn V T ∧ MapsTo T V {z ∈ h.kernel | deriv h.F z ≠ 0} ∧
    ∃ G, HasRescaledPrefixLimit j G ∧ EqOn G (h.F ∘ T) V

/-- Uniform separation from the identity for all positive-lag affine relations
whose source disk and image lie in `O`. -/
def HasRescaledRelationGap (h : RescaledHistory f u) (O : Set ℂ) : Prop :=
  O ⊆ h.kernel ∧ ∃ σ : ℝ, 0 < σ ∧
    ∀ (j : RescaledLag h) (V : Set ℂ) (a : ℝ) (b : ℂ),
      IsPositiveRescaledLag j → a ≠ 0 → V ⊆ O →
      MapsTo (fun z : ℂ => (a : ℂ) * z + b) V O →
      IsRescaledLocalRelation j V (fun z => (a : ℂ) * z + b) →
      σ ≤ |a - 1| + ‖b‖

abbrev RescaledTerminal_positiveScale_type := RescaledTerminal

abbrev RescaledTerminal_positiveScale_value : RescaledTerminal_positiveScale_type :=
  .positiveScale

abbrev RescaledTerminal_smallerScale_type :=
  SphereCoordinate → UnitPhase → (ℕ → S) → (ℕ → ℝ) → ℕ → RescaledTerminal

abbrev RescaledTerminal_smallerScale_value : RescaledTerminal_smallerScale_type :=
  RescaledTerminal.smallerScale

abbrev RescaledHistory_sourceScale_type := RescaledHistory_typeFor (ℕ → ℝ)

abbrev RescaledHistory_sourceChart_type := RescaledHistory_typeFor (ℕ → ℂ → S)

abbrev RescaledHistory_referenceChart_type := RescaledHistory_typeFor (ℕ → ℂ → S)

abbrev RescaledHistory_terminalChart_type := RescaledHistory_typeFor (ℕ → ℂ → S)

abbrev RescaledHistory_startTime_type := RescaledHistory_typeFor ℕ

abbrev RescaledHistory_kernel_type := RescaledHistory_typeFor (Set ℂ)

abbrev RescaledHistory_physicalPrefix_type := RescaledHistory_typeFor (ℕ → ℕ → ℂ → S)

abbrev RescaledHistory_prefixDomain_type := RescaledHistory_typeFor (ℕ → ℕ → Set ℂ)

abbrev RescaledHistory_prefix_type := RescaledHistory_typeFor (ℕ → ℕ → ℂ → ℂ)

abbrev RescaledHistory_positiveComponent_type := RescaledHistory_typeFor (ℝ → Set ℂ)

abbrev RescaledLagSequence_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  RescaledHistory f u → Type

abbrev RescaledLagSequence_setoid_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  (h : RescaledHistory f u) → Setoid (RescaledLagSequence h)

abbrev RescaledLag_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  RescaledHistory f u → Type

abbrev RescaledLag_zero_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  (h : RescaledHistory f u) → RescaledLag h

abbrev IsPositiveRescaledLag_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  {h : RescaledHistory f u} → RescaledLag h → Prop

abbrev HasRescaledPrefixLimitOn_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  {h : RescaledHistory f u} → RescaledLag h → Set ℂ → (ℂ → ℂ) → Prop

abbrev HasRescaledPrefixLimit_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  {h : RescaledHistory f u} → RescaledLag h → (ℂ → ℂ) → Prop

abbrev HasRescaledKernel_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  RescaledHistory f u → Prop

abbrev HasRescaledPastClearance_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  RescaledHistory f u → Prop

abbrev HasRescaledHistory_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  RescaledHistory f u → Prop

abbrev IsPositiveRescaledHistory_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  RescaledHistory f u → Prop

abbrev IsSmallerRescaledHistory_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  RescaledHistory f u → Prop

abbrev IsRescaledLocalRelation_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  {h : RescaledHistory f u} → RescaledLag h → Set ℂ → (ℂ → ℂ) → Prop

abbrev HasRescaledRelationGap_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  RescaledHistory f u → (Set ℂ → Prop)

end YeChenII.HiRescaledSpec
