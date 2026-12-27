import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_01
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.Cofinite

open Filter Topology
namespace JointAnalysis.Loeb

variable {V : Ultrafilter ℕ} {x y : StarReal V}

private theorem part_iff {f : ℕ → ℝ} {a : ℝ} :
    IsStandardPart (starMk V f) a ↔ Tendsto f (V : Filter ℕ) (𝓝 a) := by
  unfold IsStandardPart
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq, Germ.abs_def]
  exact forall_congr' fun ε => forall_congr' fun _ => Germ.coe_lt

private theorem finite_limit {f : ℕ → ℝ} (h : IsFiniteReal (starMk V f)) :
    ∃ a, Tendsto f (V : Filter ℕ) (𝓝 a) := by
  obtain ⟨R, hR⟩ := h
  rw [Germ.abs_def] at hR
  change ∀ᶠ i in (V : Filter ℕ), |f i| ≤ R at hR
  have hm : Set.Icc (-R) R ∈ V.map f := hR.mono fun i hi => abs_le.mp hi
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (V.map f) hm
  exact ⟨a, ha⟩

theorem stUnique (h : IsFiniteReal x) :
    IsStandardPart x (st x) ∧ ∀ a : ℝ, IsStandardPart x a → a = st x := by
  obtain ⟨f, rfl⟩ := representative V ℝ x
  have hs : IsStandardPart (starMk V f) (st (starMk V f)) :=
    Classical.epsilon_spec (by simpa only [part_iff] using finite_limit h)
  exact ⟨hs, fun a ha => tendsto_nhds_unique (part_iff.mp ha) (part_iff.mp hs)⟩

theorem tendsto_st {f : ℕ → ℝ} (h : IsFiniteReal (starMk V f)) :
    Tendsto f (V : Filter ℕ) (𝓝 (st (starMk V f))) :=
  part_iff.mp (stUnique h).1

theorem finite_and_st_of_tendsto {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto f (V : Filter ℕ) (𝓝 a)) :
    IsFiniteReal (starMk V f) ∧ st (starMk V f) = a := by
  have hf : IsFiniteReal (starMk V f) := by
    obtain ⟨R, hR⟩ := exists_gt |a|
    refine ⟨R, ?_⟩
    rw [Germ.abs_def]
    exact (h.abs.eventually (gt_mem_nhds hR)).mono fun _ hi => hi.le
  exact ⟨hf, ((stUnique hf).2 a (part_iff.mpr h)).symm⟩

theorem stMono (hx : IsFiniteReal x) (hy : IsFiniteReal y) (h : x ≤ y) :
    st x ≤ st y := by
  obtain ⟨f, rfl⟩ := representative V ℝ x
  obtain ⟨g, rfl⟩ := representative V ℝ y
  exact le_of_tendsto_of_tendsto (tendsto_st hx) (tendsto_st hy) h

theorem stAdd (hx : IsFiniteReal x) (hy : IsFiniteReal y) :
    IsFiniteReal (x + y) ∧ st (x + y) = st x + st y := by
  obtain ⟨f, rfl⟩ := representative V ℝ x
  obtain ⟨g, rfl⟩ := representative V ℝ y
  exact finite_and_st_of_tendsto ((tendsto_st hx).add (tendsto_st hy))

theorem stMul (hx : IsFiniteReal x) (hy : IsFiniteReal y) :
    IsFiniteReal (x * y) ∧ st (x * y) = st x * st y := by
  obtain ⟨f, rfl⟩ := representative V ℝ x
  obtain ⟨g, rfl⟩ := representative V ℝ y
  exact finite_and_st_of_tendsto ((tendsto_st hx).mul (tendsto_st hy))

theorem stAbs (hx : IsFiniteReal x) :
    IsFiniteReal |x| ∧ st |x| = |st x| := by
  obtain ⟨f, rfl⟩ := representative V ℝ x
  rw [Germ.abs_def]
  exact finite_and_st_of_tendsto (tendsto_st hx).abs

theorem infiniteSucc (h : IsFree V) (n : ℕ) :
    standard V n < starMk V (fun i => i + 1) := by
  unfold IsFree at h
  rw [Nat.cofinite_eq_atTop] at h
  exact Germ.coe_lt.mpr ((eventually_ge_atTop n).filter_mono h |>.mono
    fun i hi => Nat.lt_succ_of_le hi)

end JointAnalysis.Loeb
