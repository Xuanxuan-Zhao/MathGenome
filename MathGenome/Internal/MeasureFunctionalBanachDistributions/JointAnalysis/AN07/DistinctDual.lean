import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.DistinctDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestOrder
import Batteries.Tactic.OpenPrivate

open TopologicalSpace Topology Bornology Filter Metric
namespace JointAnalysis.AN07.DistinctDual
open private scalarContinuous from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestStages

/-- Rescale each term into the corresponding member of a decreasing basis at zero. -/
private theorem scaleSequence (𝕜 E : Type) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [FirstCountableTopology E] (f : ℕ → E) :
    ∃ c : ℕ → 𝕜, (∀ i, c i ≠ 0) ∧ IsVonNBounded 𝕜 (Set.range fun i => c i • f i) := by
  obtain ⟨U, hU⟩ := (𝓝 (0 : E)).exists_antitone_basis
  have h (i : ℕ) : ∃ c : 𝕜, c ≠ 0 ∧ c • f i ∈ U i := by
    have ht : Tendsto (fun c : 𝕜 => c • f i) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun c : 𝕜 => c • f i) := continuous_id.smul continuous_const
      simpa only [zero_smul] using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have he : ∀ᶠ c : 𝕜 in 𝓝[≠] 0, c ≠ 0 := self_mem_nhdsWithin
    exact (he.and (ht.eventually (hU.mem i))).exists
  choose c hc hc' using h
  exact ⟨c, hc, (hU.tendsto hc').isVonNBounded_range 𝕜⟩

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Opens (Space d)}

private theorem bump (K : Compacts (Space d)) {n : ℕ} (x : Fin n → Space d)
    (hx : Function.Injective x) (hi : ∀ i, x i ∈ interior (K : Set (Space d))) (i : Fin n) :
    ∃ f : FixedSupport d 𝕜 K, f (x i) = 1 ∧ ∀ j, j ≠ i → f (x j) = 0 := by
  let s := x '' ({i}ᶜ : Set (Fin n))
  have hs : sᶜ ∈ 𝓝 (x i) := by
    apply (Set.toFinite s).isClosed.isOpen_compl.mem_nhds
    rintro ⟨j, hj, h⟩
    exact hj (hx h)
  obtain ⟨f, hf, _, hc, _, he⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (inter_mem (mem_interior_iff_mem_nhds.mp (hi i)) hs)
  let g : FixedSupport d 𝕜 K :=
    ⟨fun y => (f y : 𝕜), (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp hc, by
      intro y hy
      have hz : f y = 0 := by
        by_contra h
        exact hy (hf (subset_closure (show y ∈ Function.support f from h))).1
      simp [hz]⟩
  refine ⟨g, ?_, fun j hj => ?_⟩
  · change (f (x i) : 𝕜) = 1
    simp [he]
  · have hz : f (x j) = 0 := by
      by_contra h
      exact (hf (subset_closure (show x j ∈ Function.support f from h))).2 ⟨j, hj, rfl⟩
    change (f (x j) : 𝕜) = 0
    simp [hz]

private theorem finiteKernel {E : Type} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (s : Finset E) (L : Fin (s.card + 1) → StrongDual 𝕜 E) :
    ∃ a : Fin (s.card + 1) → 𝕜, a ≠ 0 ∧
      ∀ y ∈ s, (∑ i, a i • L i) y = 0 := by
  classical
  let T : (Fin (s.card + 1) → 𝕜) →ₗ[𝕜] (↥s → 𝕜) :=
    { toFun := fun a y => (∑ i, a i • L i) y.val
      map_add' := by
        intro a b
        ext y
        simp only [Pi.add_apply, sum_apply, smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        ext y
        simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum,
          smul_apply, RingHom.id_apply] }
  have hn : ¬ Function.Injective T := by
    intro hinj
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    simp at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨a, ha, hne⟩ := hn
  exact ⟨a, hne, fun y hy => congrFun ha ⟨y, hy⟩⟩

/-- Row n consists of n+1 bumps interpolating the first n+1 points. Scale all rows
together in one compact stage. For n weak constraints, a combination of the n+1
point evaluations annihilates them, and a bump detects a nonzero coefficient. -/
private theorem boundedDetectors (hd : 1 ≤ d) (ho : (Ω : Set (Space d)).Nonempty) :
    ∃ B : Set (TestSpace 𝕜 Ω), IsVonNBounded 𝕜 B ∧ B.Nonempty ∧
      ∀ s : Finset (TestSpace 𝕜 Ω), ∃ u : StrongDual 𝕜 (TestSpace 𝕜 Ω),
        (∀ y ∈ s, u y = 0) ∧ ∃ y ∈ B, u y ≠ 0 := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨z, hz⟩ := ho
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hz)
  let K : Compacts (Space d) := ⟨closedBall z r, isCompact_closedBall _ _⟩
  have hK : (K : Set (Space d)) ⊆ Ω := hsub
  have hi := infinite_of_mem_nhds z (isOpen_interior.mem_nhds
    (mem_interior_iff_mem_nhds.mpr (show (K : Set (Space d)) ∈ 𝓝 z from closedBall_mem_nhds z hr)))
  let e := hi.natEmbedding _
  let x (n : ℕ) (i : Fin (n+1)) : Space d := (e i.val).val
  have hx (n : ℕ) : Function.Injective (x n) := fun _ _ h =>
    Fin.ext (e.injective (Subtype.ext h))
  choose f hf hg using fun n i => bump (𝕜 := 𝕜) K (x n) (hx n) (fun j => (e j.val).property) i
  obtain ⟨p, hp⟩ := exists_surjective_nat (Σ n : ℕ, Fin (n+1))
  let := (P102.U4.fixedSupportFrechet d 𝕜 K).2.1
  let := (TestStages.stages d 𝕜 K).2.2.continuousSMul
  obtain ⟨c, hc, hb⟩ := scaleSequence 𝕜 (FixedSupport d 𝕜 K) (fun m => f (p m).1 (p m).2)
  let J := stageInclusion 𝕜 hK
  refine ⟨_, hb.image J, (Set.range_nonempty _).image J, fun s => ?_⟩
  let L : Fin (s.card + 1) → StrongDual 𝕜 (TestSpace 𝕜 Ω) := fun i =>
    (BoundedContinuousFunction.evalCLM 𝕜 (x s.card i)).comp
      (TestFunction.toBoundedContinuousFunctionCLM 𝕜)
  obtain ⟨a, ha, hu⟩ := finiteKernel s L
  obtain ⟨i, hai⟩ := Function.ne_iff.mp ha
  obtain ⟨m, hm⟩ := hp ⟨s.card, i⟩
  refine ⟨_, hu, J (c m • f s.card i), ⟨_, ⟨m, ?_⟩, rfl⟩, ?_⟩
  · exact congrArg (fun t : Σ n : ℕ, Fin (n+1) => c m • f t.1 t.2) hm
  rw [map_smul, map_smul, smul_eq_mul]
  apply mul_ne_zero (hc m)
  rw [sum_apply, Finset.sum_eq_single i]
  · change a i * f s.card i (x s.card i) ≠ 0
    rw [hf, mul_one]
    exact hai
  · intro j _ hji
    change a j * f s.card i (x s.card j) = 0
    rw [hg _ _ _ hji, mul_zero]
  · simp

theorem separatingBall : Spec.SeparatingBall := by
  intro d 𝕜 _ Ω hd ho
  let _ := scalarContinuous 𝕜 Ω
  obtain ⟨B, hb, hne, hdet⟩ := boundedDetectors (𝕜 := 𝕜) hd ho
  obtain ⟨hw, _, hq, hs, _⟩ := D04_01.topologies 𝕜 (TestSpace 𝕜 Ω)
  refine ⟨B, hb, hne, ?_, ?_⟩
  · have hc := WithSeminorms.continuous_seminorm hs ⟨B, hb, hne⟩
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by
      rw [map_zero]
      exact zero_lt_one))
  · intro hn
    obtain ⟨s, r, hr, hsub⟩ := (hw.mem_nhds_iff 0 _).mp hn
    obtain ⟨u, hu, y, hy, hyu⟩ := hdet s
    let v := (u y)⁻¹ • u
    have hv : v y = 1 := inv_mul_cancel₀ hyu
    have hlt : StrongDualSpec.qValue 𝕜 _ B v < 1 := by
      apply hsub (a := StrongDual.toWeakDual v)
      rw [Seminorm.mem_ball_zero]
      apply Seminorm.finset_sup_apply_lt hr
      intro i hi
      change ‖(u y)⁻¹ * u i‖ < r
      simpa [hu i hi] using hr
    obtain ⟨hbd, heq⟩ := hq B hb v
    rw [heq] at hlt
    have hle := le_ciSup hbd (⟨y, hy⟩ : B)
    have : ‖v y‖ < 1 := hle.trans_lt hlt
    simp [hv] at this

end JointAnalysis.AN07.DistinctDual
