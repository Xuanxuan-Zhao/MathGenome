import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.GridLaw
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.BoundedSum
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_08
import Mathlib.Analysis.Normed.Group.Bounded

open Filter MeasureTheory MeasurableSpace JointAnalysis.Loeb JointAnalysis.Loeb.Grid
open scoped unitInterval Topology

namespace JointAnalysis.AN03.D05_10
open UnitVolume
variable {U : Ultrafilter ℕ}

/-- On each finite grid the coordinate used by samples is exactly j/n. -/
theorem gridCoordinate {j n : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    (Set.projIcc 0 1 zero_le_one ((j : ℝ) / (n : ℝ)) : ℝ) = (j : ℝ) / (n : ℝ) := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (h₁.trans h₂)
  have hr : (j : ℝ) / (n : ℝ) ∈ I :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_one hn).mpr (Nat.cast_le.mpr h₂)⟩
  exact congrArg Subtype.val (Set.projIcc_val (h := zero_le_one) (⟨_, hr⟩ : I))

private theorem samplePart (N : StarNat U) (h : I → ℝ) (hc : Continuous h) :
    standardPartOn (H N) (samples N h) = h ∘ UniformGrid.unitMap N := by
  obtain ⟨n, rfl⟩ := representative U _ N
  funext j
  rcases j with ⟨j, hj⟩
  obtain ⟨x, rfl⟩ := representative U _ j
  let p : realize (H (starMk U n)) := ⟨starMk U x, hj⟩
  let r := fun i => (x i : ℝ) / (n i : ℝ)
  let t : I := UniformGrid.unitMap (starMk U n) p
  have hf : IsFiniteReal (starMk U r) := (UniformGrid.ratio _ p).1
  have ht : Tendsto r (U : Filter ℕ) (𝓝 (t : ℝ)) := tendsto_st hf
  have hp : Tendsto (fun i => Set.projIcc 0 1 zero_le_one (r i)) (U : Filter ℕ) (𝓝 t) := by
    simpa only [Set.projIcc_val, Function.comp_def] using
      ((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).tendsto (t : ℝ)).comp ht
  have hs : IsFiniteReal (evalFun (samples (starMk U n) h) p.val) ∧
      st (evalFun (samples (starMk U n) h) p.val) = h t :=
    finite_and_st_of_tendsto ((hc.tendsto t).comp hp)
  exact (ite_eq_left hs.1).trans hs.2

private theorem sampleBound (N : StarNat U) (h : I → ℝ) (hc : Continuous h) :
    ∃ C : ℝ, ∀ j ∈ realize (H N), |evalFun (samples N h) j| ≤ standard U C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun j _ => ?_⟩
  obtain ⟨n,rfl⟩ := representative U _ N
  obtain ⟨x,rfl⟩ := representative U _ j
  rw [Germ.abs_def]
  change ∀ᶠ i in (U : Filter ℕ),
    |h (Set.projIcc 0 1 zero_le_one ((x i : ℝ) / (n i : ℝ)))| ≤ C
  exact Eventually.of_forall fun i => by
    rw [← Real.norm_eq_abs]
    exact hC _ (Set.mem_univ _)

private theorem factorWeight (N : StarNat U) (F : InternalFun U ℕ ℝ) :
    hfSum (H N) (weight N * F) = 1 / toReal N * hfSum (H N) F := by
  obtain ⟨n,rfl⟩ := representative U _ N
  obtain ⟨f,rfl⟩ := representative U _ F
  let s := fun i => Finset.Icc 1 (n i)
  change hfSum (starMk U (fun i => (↑(s i) : Set ℕ)))
      (starMk U (fun i j => 1 / (n i : ℝ) * f i j)) =
    starMk U (fun i => 1 / (n i : ℝ)) *
      hfSum (starMk U (fun i => (↑(s i) : Set ℕ))) (starMk U f)
  rw [Hyperfinite.sumMk, Hyperfinite.sumMk]
  simp only [← Finset.mul_sum]
  rfl

private theorem transport {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → Completed} (hp : MeasurePreserving f μ lebesgueVolume)
    {h : Completed → ℝ} (hh : AEStronglyMeasurable h lebesgueVolume) :
    (∫ j, (h ∘ f) j ∂μ) = ∫ t, h t ∂lebesgueVolume := by
  rw [← hp.map_eq] at hh ⊢
  exact (integral_map hp.measurable.aemeasurable hh).symm

theorem gridIntegration : Specs.JointAnalysis.AN03.D05_10.gridIntegration := by
  intro U N hu hn M hm he ν ha
  let : MeasurableSpace (realize (H N)) :=
    eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
  let f : realize (H N) → Completed := UniformGrid.unitMap N
  have hp : MeasurePreserving f ν.completion lebesgueVolume :=
    GridLaw.gridLaw N hn M hm he ν ha f (fun _ => rfl)
  obtain ⟨_,hh,hw,ht,_⟩ := UniformGrid.gridData N hn
  have hf : IsFiniteReal (hfSum (H N) (weight N)) := by
    rw [show hfSum (H N) (weight N) = 1 from ht]
    exact (finite_and_st_of_tendsto (V := U) (f := fun _ => (1 : ℝ)) tendsto_const_nhds).1
  refine ⟨f, fun _ => rfl, hp, ?_, ?_⟩
  · intro h hc
    obtain ⟨C,hC⟩ := sampleBound N h hc
    obtain ⟨hs,_,hi⟩ := boundedSum (H N) (weight N) (samples N h) hh
      (fun j hj => (hw j hj).2) hf C hC M hm he ν ha
    have hmeas : Measurable (show Completed → ℝ from h) :=
      hc.measurable.mono extends_borel.1 le_rfl
    rw [← factorWeight]
    rw [samplePart N h hc] at hi
    exact ⟨hs, hi.symm.trans (transport hp hmeas.aestronglyMeasurable)⟩
  · intro h hi
    have hc := hp.integrable_comp_of_integrable hi
    obtain ⟨F,hs,hpart,heq⟩ := internalLift (H N) (weight N) hu hh
      (fun j hj => (hw j hj).2) hf M hm he ν ha (h ∘ f) hc
    exact ⟨hc,F,hs,hpart,heq.symm.trans (transport hp hi.aestronglyMeasurable)⟩

end JointAnalysis.AN03.D05_10
