import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.History

noncomputable section

namespace YeChenII.HiLiftsSpec

open Set Function DiskSpec CoverdefsSpec RatdefsSpec HistorySpec

/-- The disk-coordinate representation of a marked iterate. -/
def IsSegmentLift {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (_h : BackwardHistory f U N) (p : Fin (N + 1) → ℂ → S)
    (i j : Fin (N + 1)) (g : ℂ → ℂ) : Prop :=
  HolomorphicOn unitDisk g ∧ MapsTo g unitDisk unitDisk ∧ g 0 = 0 ∧
    EqOn (p j ∘ g) (ratIterate f (i.val - j.val) ∘ p i) unitDisk

/-- The covers and the lifts of all marked segments share a univalence disk. -/
def historyDiskLifts_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε : ℝ, 0 < η → 0 < ε →
      ∃ r : ℝ, r ∈ Ioo 0 1 ∧
        ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N),
          range U ⊆ 𝒰 →
          ∀ m s, HasHistoryClearance h η ε m s →
            ∃ p : Fin (N + 1) → ℂ → S,
              (∀ i, IsPointedDiskCover (U i.val) (h.mark i) (p i) ∧
                PlaneSphereUnivalentOn (disk 0 r) (p i)) ∧
              ∀ i j, j ≤ i → ∃ g : ℂ → ℂ, IsSegmentLift h p i j g ∧
                UnivalentOn (disk 0 r) g ∧ MapsTo g (disk 0 r) (disk 0 r)

/-- Uniform bounded spherical derivative distortion and the two image radii.
Here b is the forward image scale corresponding to source scale a. -/
def HasDiskBounds (T : S → S) (x y : S) (a b κ c C M : ℝ) : Prop :=
  (∀ z ∈ sphericalDisk x (κ * a), ∀ w ∈ sphericalDisk x (κ * a),
    0 < sphereSphericalDeriv T w ∧
    sphereSphericalDeriv T z / sphereSphericalDeriv T w ≤ M) ∧
  sphericalDisk y (c * κ * b) ⊆ T '' sphericalDisk x (κ * a) ∧
  T '' sphericalDisk x (κ * a) ⊆ sphericalDisk y (C * κ * b)

/-- The forward and inverse estimates use a single physical radius factor. -/
def historySegmentDisks_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε : ℝ, 0 < η → 0 < ε →
      ∃ κ c C M : ℝ, κ ∈ Ioo 0 1 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ M ∧
        ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N),
          range U ⊆ 𝒰 →
          ∀ m s, HasHistoryClearance h η ε m s →
            ∀ i j, j ≤ i →
              let T := ratIterate f (i.val - j.val)
              let a := historyRadius h i
              let b := a * sphereSphericalDeriv T (h.mark i)
              let D := sphericalDisk (h.mark i) (κ * a)
              0 < a ∧ 0 < b ∧ D ⊆ U i.val ∧
              SphereUnivalentOn D T ∧ MapsTo T D (U j.val) ∧
              HasDiskBounds T (h.mark i) (h.mark j) a b κ c C M ∧
              ∃ I : S → S, IsHistoryInverseBranch h i j (κ * b) I ∧
                HasDiskBounds I (h.mark j) (h.mark i) b a κ c C M

end YeChenII.HiLiftsSpec
