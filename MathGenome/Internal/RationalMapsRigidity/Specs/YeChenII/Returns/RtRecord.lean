import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTranslations
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn

namespace YeChenII.RtRecordSpec

open Set DiskSpec RatdefsSpec DynSpec RtTranslationsSpec

/-- A nonnegative recorded time gives an identity on the entire overlap of
the two argument disks. -/
def recordedTranslation_full_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (R : ℝ) (Y : ℂ → S),
    PlaneSphereHolomorphicOn (disk 0 R) Y →
    ∀ (j : ℕ) (w : ℂ), RecordedTranslation f.val R Y (j : ℤ) w →
    ∀ z ∈ disk 0 R, z + w ∈ disk 0 R → ratIterate f j (Y z) = Y (z + w)

/-- A negative time denotes the reversed identity on the same overlap. -/
def recordedTranslation_reverse_full_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (R : ℝ) (Y : ℂ → S),
    PlaneSphereHolomorphicOn (disk 0 R) Y →
    ∀ (j : ℕ) (w : ℂ), RecordedTranslation f.val R Y (-(j : ℤ)) w →
    ∀ z ∈ disk 0 R, z + w ∈ disk 0 R → ratIterate f j (Y (z + w)) = Y z

def recordedTranslation_neg_type : Prop :=
  ∀ (f : S → S) (R : ℝ) (Y : ℂ → S) (t : ℤ) (w : ℂ),
    RecordedTranslation f R Y t w → RecordedTranslation f R Y (-t) (-w)

def recordedTranslation_zero_type : Prop :=
  ∀ (f : S → S) (R : ℝ) (Y : ℂ → S),
    0 < R → RecordedTranslation f R Y 0 0

/-- A uniform threshold ensures that points of the half disk and their first
two shifts by short recorded vectors lie in the chart. -/
def recordedTranslation_add_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (R : ℝ) (Y : ℂ → S),
    16 < R → PlaneSphereUnivalentOn (disk 0 R) Y →
    ∀ (t₁ t₂ : ℤ) (w₁ w₂ : ℂ),
    RecordedTranslation f.val R Y t₁ w₁ → RecordedTranslation f.val R Y t₂ w₂ →
    ‖w₁ + w₂‖ ≤ Real.sqrt R → RecordedTranslation f.val R Y (t₁ + t₂) (w₁ + w₂)

def recordedTranslation_sub_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (R : ℝ) (Y : ℂ → S),
    16 < R → PlaneSphereUnivalentOn (disk 0 R) Y →
    ∀ (t₁ t₂ : ℤ) (w₁ w₂ : ℂ),
    RecordedTranslation f.val R Y t₁ w₁ → RecordedTranslation f.val R Y t₂ w₂ →
    ‖w₁ - w₂‖ ≤ Real.sqrt R → RecordedTranslation f.val R Y (t₁ - t₂) (w₁ - w₂)

def recordedTranslation_timeDeterminesVector_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (R : ℝ) (Y : ℂ → S),
    16 < R → PlaneSphereUnivalentOn (disk 0 R) Y →
    ∀ (t : ℤ) (w₁ w₂ : ℂ),
    RecordedTranslation f.val R Y t w₁ → RecordedTranslation f.val R Y t w₂ → w₁ = w₂

def recordedTranslation_vectorDeterminesTime_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ (R : ℝ) (Y : ℂ → S),
    16 < R → PlaneSphereUnivalentOn (disk 0 R) Y →
    ∀ (t₁ t₂ : ℤ) (w : ℂ),
    RecordedTranslation f.val R Y t₁ w → RecordedTranslation f.val R Y t₂ w → t₁ = t₂

def recordedTranslation_finite_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ (R : ℝ) (Y : ℂ → S),
    16 < R → PlaneSphereUnivalentOn (disk 0 R) Y →
    ((Y '' disk 0 (R / 2)) ∩ juliaSet f).Nonempty →
    Set.Finite {p : ℤ × ℂ | RecordedTranslation f.val R Y p.1 p.2}

end YeChenII.RtRecordSpec
