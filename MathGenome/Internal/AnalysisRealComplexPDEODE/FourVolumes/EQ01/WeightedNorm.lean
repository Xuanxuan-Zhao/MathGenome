import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.WeightedNorm

noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace FourVolumes.EQ01.Weighted

universe u

def a : Params → ℝ :=
  fun q => q.p * (1 - q.μ)

def theta : Params → ℝ :=
  fun q => (1 + a q) / q.p

def lpPower : Params → {E : Type u} → [NormedAddCommGroup E] → (ℝ → E) → ℝ≥0∞ :=
  fun q {_} [_] v =>
    ∫⁻ t in Ioo 0 q.b, (ENNReal.ofReal t) ^ (a q) * ‖v t‖ₑ ^ q.p

def semiPower : Params → {E : Type u} → [NormedAddCommGroup E] → (ℝ → E) → ℝ≥0∞ :=
  fun q {_} [_] v =>
    ∫⁻ t in Ioo 0 q.b, ∫⁻ s in Ioo 0 t,
      (ENNReal.ofReal s) ^ (a q) *
        (‖v t - v s‖ₑ ^ q.p / (ENNReal.ofReal (t - s)) ^ (1 + q.k * q.p))

def Mem : Params → {E : Type u} → [NormedAddCommGroup E] → (ℝ → E) → Prop :=
  fun q {_} [_] v =>
    AEStronglyMeasurable v (volume.restrict (Ioo 0 q.b)) ∧
      lpPower q v < ⊤ ∧ semiPower q v < ⊤

/- Real values are used on Mem. Finiteness is tested before conversion. -/

def lpNorm : Params → {E : Type u} → [NormedAddCommGroup E] → (ℝ → E) → ℝ :=
  fun q {_} [_] v => (lpPower q v ^ (1 / q.p)).toReal

def seminorm : Params → {E : Type u} → [NormedAddCommGroup E] → (ℝ → E) → ℝ :=
  fun q {_} [_] v => (semiPower q v ^ (1 / q.p)).toReal

def weightedNorm : Params → {E : Type u} → [NormedAddCommGroup E] → (ℝ → E) → ℝ :=
  fun q {_} [_] v => lpNorm q v + seminorm q v

def SameAE : Params → {E : Type u} → (ℝ → E) → (ℝ → E) → Prop :=
  fun q {_} v w => v =ᵐ[volume.restrict (Ioo 0 q.b)] w

/-- Agreement at zero for a trace on finite representatives, including
representatives whose own assigned value at zero is arbitrary. -/
def AgreesOnSmooth : (q : Params) → {E : Type u} → [NormedAddCommGroup E] →
    [NormedSpace ℝ E] → [CompleteSpace E] → ({v : ℝ → E // Mem q v} → E) → Prop :=
  fun q {E} [_] [_] [_] T =>
    ∀ (v : {v : ℝ → E // Mem q v}) (f : ℝ → E),
      ContDiffOn ℝ ∞ f (Icc 0 q.b) → SameAE q v.val f → T v = f 0

variable {q : Params} {E : Type u} [NormedAddCommGroup E] {v w : ℝ → E}

theorem SameAE.lpPower_eq (h : SameAE q v w) : lpPower q v = lpPower q w := by
  unfold SameAE at h
  apply lintegral_congr_ae
  filter_upwards [h] with t ht
  simp only [ht]

theorem SameAE.semiPower_eq (h : SameAE q v w) : semiPower q v = semiPower q w := by
  unfold SameAE at h
  apply lintegral_congr_ae
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht htb
  have hs : v =ᵐ[volume.restrict (Ioo 0 t)] w :=
    h.filter_mono (ae_mono (Measure.restrict_mono_set volume
      (Ioo_subset_Ioo le_rfl htb.2.le)))
  apply lintegral_congr_ae
  filter_upwards [hs] with s he
  simp only [ht, he]

theorem SameAE.mem_iff (h : SameAE q v w) : Mem q v ↔ Mem q w := by
  unfold Mem
  rw [aestronglyMeasurable_congr h, h.lpPower_eq, h.semiPower_eq]

theorem SameAE.weightedNorm_eq (h : SameAE q v w) :
    weightedNorm q v = weightedNorm q w := by
  unfold weightedNorm lpNorm seminorm
  rw [h.lpPower_eq, h.semiPower_eq]

end FourVolumes.EQ01.Weighted
