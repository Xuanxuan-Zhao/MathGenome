import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BidualEmbedding
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.StrongDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BarrelUB
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_01
import Mathlib.Topology.Algebra.Group.Neighborhood

open Filter Topology Bornology Set ExpandedFA.P1
namespace JointAnalysis.AN07.BidualEmbedding

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E]

private theorem forward [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    (h : LCS 𝕜 E) (hb : IsBarrelled 𝕜 E) :
    Tendsto (StrongDual.J 𝕜 E) (𝓝 0) (𝓝 0) := by
  apply (ContinuousLinearMap.hasBasis_nhds_zero_of_basis
    (σ := RingHom.id 𝕜) (E := StrongDual 𝕜 E)
    (Metric.nhds_basis_ball (x := (0 : 𝕜)))).tendsto_right_iff.mpr
  rintro ⟨M, ε⟩ ⟨hM, hε⟩
  have hp (x : E) : Bounded (range fun f : M => f.val x) := by
    apply (BoundedSets.bounded_iff_isVonNBounded 𝕜 _).mpr
    apply (hM.image (StrongDual.J 𝕜 E x)).subset
    rintro _ ⟨f, rfl⟩
    exact ⟨f.val, f.property, rfl⟩
  obtain ⟨U, hU, hu⟩ := BarrelUB.uniformBoundedness 𝕜 E 𝕜 M h
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hb (fun f => f.val) hp _
    (Metric.ball_mem_nhds (0 : 𝕜) hε)
  filter_upwards [hU] with x hx
  intro f hf
  exact hu ⟨f, hf⟩ ⟨x, hx, rfl⟩

private theorem dominated_bounded (h : LCS 𝕜 E) (p : Seminorm 𝕜 E) (hp : Continuous p) :
    IsVonNBounded 𝕜 {f : StrongDual 𝕜 E | ∀ y, ‖f y‖ ≤ p y} := by
  apply WithSeminorms.isVonNBounded_iff_seminorm_bounded
    (StrongDual.generates 𝕜 E) |>.mpr
  intro B
  obtain ⟨r, hr, hbound⟩ := (C02_01.converse 𝕜 E h).1.isVonNBounded_iff_seminorm_bounded.mp
    B.property.1 ⟨p, hp⟩
  refine ⟨r + 1, by positivity, fun f hf => ?_⟩
  have : Nonempty B.val := B.property.2.to_subtype
  rw [(StrongDual.formula 𝕜 E _ B.property.1 f).2]
  exact lt_of_le_of_lt (ciSup_le fun x => (hf x.val).trans
    (hbound x.val x.property).le) (lt_add_one r)

/-- Every continuous seminorm is the restriction of a strong bidual seminorm. -/
private theorem recover [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    (h : LCS 𝕜 E) (p : Seminorm 𝕜 E) (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 (StrongDual.Bidual 𝕜 E), Continuous q ∧
      ∀ x, q (StrongDual.J 𝕜 E x) = p x := by
  let M := {f : StrongDual 𝕜 E | ∀ y, ‖f y‖ ≤ p y}
  have hb : IsVonNBounded 𝕜 M := dominated_bounded 𝕜 E h p hp
  have hn : M.Nonempty := ⟨0, fun y => by simp⟩
  refine ⟨StrongDual.q 𝕜 (StrongDual 𝕜 E) M,
    WithSeminorms.continuous_seminorm (StrongDual.generates 𝕜 (StrongDual 𝕜 E))
      ⟨M, hb, hn⟩, ?_⟩
  intro x
  have : Nonempty M := hn.to_subtype
  obtain ⟨hbd, he⟩ := StrongDual.formula 𝕜 _ M hb (StrongDual.J 𝕜 E x)
  refine he.trans (le_antisymm (ciSup_le fun f => f.property x) ?_)
  obtain ⟨f, hf, hdom⟩ := C04_01.normingTest 𝕜 E p hp x
  refine le_trans ?_ (le_ciSup hbd (⟨f, hdom⟩ : M))
  change p x ≤ ‖f x‖
  rw [hf, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg p x)]

theorem isEmbedding : BidualEmbeddingSpec.Embedding := by
  intro 𝕜 E _ _ _ _ _ _ _ h hb
  let := h.1.1
  let := h.1.2
  let J := StrongDual.J 𝕜 E
  change IsEmbedding J
  refine ⟨IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
    (le_antisymm (tendsto_iff_comap.mp (forward 𝕜 E h hb)) ?_), ?_⟩
  · rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp (C02_01.converse 𝕜 E h).1]
    refine le_iInf fun p => tendsto_iff_comap.mp ?_
    obtain ⟨q, hq, he⟩ := recover 𝕜 E h p.val p.property
    have ht : Tendsto q (𝓝 0) (𝓝 0) := by
      simpa using hq.tendsto (0 : StrongDual.Bidual 𝕜 E)
    exact Tendsto.congr' (Eventually.of_forall he) (ht.comp (tendsto_comap (f := ⇑J) (x := 𝓝 0)))
  · intro x y he
    by_contra hne
    obtain ⟨f, hf⟩ := C04_01.separatesPoints 𝕜 E h x y hne
    exact hf (congrArg (fun g : StrongDual.Bidual 𝕜 E => g f) he)

end JointAnalysis.AN07.BidualEmbedding
