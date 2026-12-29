import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTLipMax
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology
namespace A056.OT
open TopologicalSpace

variable {X : Type*} [MetricSpace X]

private lemma unitBound {f : X → ℝ} (hf : LipschitzWith 1 f) (x y : X) :
    dist (f x) (f y) ≤ dist x y := by
  simpa using hf.dist_le_mul x y

private lemma centerBound {f : X → ℝ} (hf : LipschitzWith 1 f) {o : X} (ho : f o = 0)
    (x : X) : ‖f x‖ ≤ dist o x := by
  simpa [ho] using unitBound hf o x

private lemma extractLip [SeparableSpace X] (o : X) (f : ℕ → X → ℝ)
    (hf : ∀ n, LipschitzWith 1 (f n)) (hz : ∀ n, f n o = 0) :
    ∃ (h : X → ℝ) (φ : ℕ → ℕ), LipschitzWith 1 h ∧ h o = 0 ∧ StrictMono φ ∧
      ∀ x, Tendsto (fun n => f (φ n) x) atTop (𝓝 (h x)) := by
  let : Nonempty X := ⟨o⟩
  let d := denseSeq X
  let K := fun i => Set.Icc (-dist o (d i)) (dist o (d i))
  have hK : IsCompact (Set.univ.pi K) := isCompact_univ_pi fun _ => isCompact_Icc
  have hm (n : ℕ) : (fun i => f n (d i)) ∈ Set.univ.pi K := by
    intro i _
    exact abs_le.mp (centerBound (hf n) (hz n) (d i))
  obtain ⟨a, _, φ, hφ, ht⟩ := hK.tendsto_subseq hm
  have hc (x : X) : CauchySeq (fun n => f (φ n) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have he : 0 < ε / 3 := by positivity
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq X) x _ he
    change dist x (d i) < ε / 3 at hi
    have ha : Tendsto (fun n => f (φ n) (d i)) atTop (𝓝 (a i)) :=
      tendsto_pi_nhds.mp ht i
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq _ he
    refine ⟨N, fun m hm' n hn => ?_⟩
    apply lt_of_le_of_lt (dist_triangle4 _ (f (φ m) (d i)) (f (φ n) (d i)) _)
    have h₁ := unitBound (hf (φ m)) x (d i)
    have h₂ := unitBound (hf (φ n)) (d i) x
    rw [dist_comm (d i) x] at h₂
    linarith [hN m hm' n hn]
  choose h hh using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨h, φ, LipschitzWith.of_dist_le_mul fun x y => ?_, ?_, hφ, hh⟩
  · exact le_of_tendsto ((hh x).dist (hh y)) (Eventually.of_forall fun n =>
      (hf (φ n)).dist_le_mul x y)
  · exact tendsto_nhds_unique (hh o) (by simp [hz])

variable [MeasurableSpace X] [BorelSpace X]

private lemma firstDist (ρ : Pp X 1 le_rfl) (o : X) :
    Integrable (fun x => dist o x) (ρ.law : Measure X) := by
  simpa using (momentAtIff (p := 1) le_rfl ρ.law o).mp ρ.2

theorem integrableUnitLip (ρ : Pp X 1 le_rfl) {g : X → ℝ} (hg : LipschitzWith 1 g) :
    Integrable g (ρ.law : Measure X) := by
  obtain ⟨o, _⟩ := ρ.2
  refine ((integrable_const ‖g o‖).add (firstDist ρ o)).mono'
    hg.continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simpa using (dist_triangle (0 : ℝ) (g o) (g x)).trans
    (add_le_add le_rfl (unitBound hg o x))

theorem lipMax : Spec.lipMax := by
  unfold Spec.lipMax
  intro X _ _ _ _ μ ν
  obtain ⟨o, _⟩ := μ.2
  let J := fun g : X → ℝ =>
    (∫ x, g x ∂(μ.law : Measure X)) - (∫ x, g x ∂(ν.law : Measure X))
  let S : Set ℝ := {r | ∃ g : X → ℝ, LipschitzWith 1 g ∧ g o = 0 ∧ J g = r}
  have hS : IsCompact S := by
    apply isCompact_iff_isSeqCompact.mpr
    intro u hu
    change ∀ n, ∃ g : X → ℝ, LipschitzWith 1 g ∧ g o = 0 ∧ J g = u n at hu
    choose f hf hz he using hu
    obtain ⟨h, φ, hh, ho, hφ, ht⟩ := extractLip o f hf hz
    refine ⟨J h, ⟨h, hh, ho, rfl⟩, φ, hφ, ?_⟩
    have conv (ρ : Pp X 1 le_rfl) :
        Tendsto (fun n => ∫ x, f (φ n) x ∂(ρ.law : Measure X)) atTop
          (𝓝 (∫ x, h x ∂(ρ.law : Measure X))) :=
      tendsto_integral_of_dominated_convergence (fun x => dist o x)
        (fun n => (hf (φ n)).continuous.aestronglyMeasurable) (firstDist ρ o)
        (fun n => Eventually.of_forall (centerBound (hf (φ n)) (hz (φ n))))
        (Eventually.of_forall ht)
    exact ((conv μ).sub (conv ν)).congr' (Eventually.of_forall fun n => he (φ n))
  have mem (g : X → ℝ) (hg : LipschitzWith 1 g) : J g ∈ S := by
    refine ⟨fun x => g x - g o, LipschitzWith.of_dist_le_mul fun x y => ?_, sub_self _, ?_⟩
    · simpa [Real.dist_eq] using hg.dist_le_mul x y
    · unfold J
      rw [integral_sub (integrableUnitLip μ hg) (integrable_const _),
          integral_sub (integrableUnitLip ν hg) (integrable_const _)]
      simp
  have ne : S.Nonempty :=
    ⟨_, mem (fun _ => 0) (LipschitzWith.of_dist_le_mul fun x y => by simp)⟩
  obtain ⟨r, ⟨h, hh, _, rfl⟩, hr⟩ := hS.exists_isMaxOn ne continuous_id.continuousOn
  exact ⟨h, hh, fun g hg => hr (mem g hg)⟩

end A056.OT
