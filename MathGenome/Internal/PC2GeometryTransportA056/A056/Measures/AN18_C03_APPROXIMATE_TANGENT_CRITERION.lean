import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_APPROXIMATE_TANGENT_CRITERION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_RECTIFIABLE_STRUCTURE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_FLAT_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_CONICAL_ESTIMATE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ConeStrata
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.FlatConsequences

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace A056
variable {m n : ℕ} {S : Set (E n)}

private lemma tangentCompleted
    (hs : MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] S)
    (hl : IsLocallyFiniteMeasure ((H m).restrict S)) : NullMeasurableSet S (H m) := by
  obtain ⟨B, sub, hb, hz, -⟩ := RadonRestriction.representative hs hl
  exact ⟨B, hb, ((ae_le_set.mpr hz).antisymm (Eventually.of_forall sub)).symm⟩

theorem hasApproxTangent_of_flat : ApproximateTangentSpec.ofFlat := by
  intro m n hm hn S hs hl x P c hc hf h
  obtain ⟨hd, hcone, -⟩ := flatConsequences hm hn _ x P c hc hf h
  have ht : Tendsto (setDensityRatio m S x) (𝓝[>] 0) (𝓝 c) := by
    apply hd.congr'
    filter_upwards with r
    rw [densityRatio, setDensityRatio, Measure.restrict_apply measurableSet_ball, inter_comm]
  refine ⟨by rwa [setUpperDensity, ht.limsup_eq], ?_⟩
  intro a ha
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcone a ha)
    (fun _ => bot_le)
  intro r
  dsimp only
  rw [Measure.restrict_apply₀' (tangentCompleted hs hl)]
  refine mul_le_mul_right ?_ _
  apply measure_mono
  exact fun y hy => ⟨⟨hy.1.2, fun hxy => hy.2 (.inl hxy)⟩, hy.1.1⟩

private lemma pureTangentNull (hm : 1 ≤ m) (hn : m < n)
    (hs : MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] S)
    (hl : IsLocallyFiniteMeasure ((H m).restrict S))
    (ht : ∀ᵐ x ∂(H m).restrict S, ∃ P : G n m, HasApproxTangent S x P)
    {A : Set (E n)} (sub : A ⊆ S) (ha : NullMeasurableSet A (H m))
    (hf : H m A < ∞) (hp : PurelyUnrectifiable m A) : H m A = 0 := by
  have hA : MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A :=
    (OuterMeasure.isCaratheodory_iff _).mpr fun t => (measure_inter_add_sdiff₀ t ha).symm
  obtain ⟨δ, hd, small⟩ := conicalEstimate_null m
  obtain ⟨ε, he, hlt⟩ := exists_between hd
  obtain ⟨F, fin, B, hB, cover⟩ := coneStrata hm hn hs hl sub hA hf ε he
  have avoid : ∀ᵐ x ∂H m, ∀ W ∈ F, ∀ q : ℚ, 0 < (q : ℝ) → x ∉ B W q := by
    refine (ae_ball_iff fin.countable).mpr fun W hw => ae_all_iff.mpr fun q => ?_
    by_cases hq : 0 < (q : ℝ)
    · obtain ⟨hb, mb, V, bound⟩ := hB W hw q hq
      have pureB : PurelyUnrectifiable m (B W q) := fun T hT =>
        measure_mono_null (inter_subset_inter hb Subset.rfl) (hp T hT)
      have hz : H m (B W q) = 0 := by
        refine small V (s := 1/4) hm hn mb pureB ((measure_mono hb).trans_lt hf)
          (by norm_num) (by norm_num) hq he.le ?_ hlt
        intro x hx r hr hrq
        refine (measure_mono (inter_subset_inter (inter_subset_inter hb Subset.rfl)
          Subset.rfl)).trans ?_
        rw [mul_one_div, ENNReal.ofReal_mul he.le, ENNReal.ofReal_pow (by positivity)]
        exact bound x hx r hr hrq
      exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (hq h).elim
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [avoid, ae_imp_of_ae_restrict ht] with x hx hg
  intro hxa
  obtain ⟨P, -, hc⟩ := hg (sub hxa)
  obtain ⟨W, hw, q, hq, hxb⟩ := cover x hxa ⟨P, hc⟩
  exact hx W hw q hq hxb

private lemma rectifiableWindows
    (h : ∀ k : ℕ, CountablyRectifiable m (ball (0 : E n) k ∩ S)) :
    CountablyRectifiable m S := by
  unfold CountablyRectifiable at h
  choose D f lip null using h
  let p := Nat.pairEquiv.symm
  refine ⟨fun i => D (p i).1 (p i).2, fun i => f (p i).1 (p i).2,
    fun i => lip _ _, ?_⟩
  apply measure_mono_null _ (measure_iUnion_null null)
  rintro x ⟨hx, hout⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp (show x ∈ ⋃ k : ℕ, ball (0 : E n) k by simp [iUnion_ball_nat])
  refine mem_iUnion.mpr ⟨k, ⟨hk, hx⟩, ?_⟩
  intro hi
  obtain ⟨j, hj⟩ := mem_iUnion.mp hi
  apply hout
  refine mem_iUnion.mpr ⟨Nat.pairEquiv (k,j), ?_⟩
  simpa only [p, Equiv.symm_apply_apply] using hj

theorem approximateTangentCriterion : ApproximateTangentSpec.criterion := by
  intro m n hm hn S hs hl
  have hS := tangentCompleted hs hl
  constructor
  · intro hr
    obtain ⟨T, -, ht, -⟩ := flatBlowup hm hn hS hr hl
    exact ht.mono fun x hx => ⟨T x, hx.2.2.2.1⟩
  intro ht
  rcases hn.eq_or_lt with rfl | hmn
  · exact ⟨fun _ => S, fun _ => id, fun _ => ⟨1, LipschitzWith.id.lipschitzOnWith⟩,
      by rw [sdiff_eq_empty.mpr (show S ⊆ ⋃ _ : ℕ, id '' S from
        fun x hx => mem_iUnion.mpr ⟨0, x, hx, rfl⟩), measure_empty]⟩
  apply rectifiableWindows
  intro k
  have hf : H m (ball (0 : E n) k ∩ S) < ∞ := by
    rw [← Measure.restrict_apply measurableSet_ball]
    exact measure_ball_lt_top
  obtain ⟨R, U, -, hu, -, he, hr, hp⟩ :=
    RectifiableStructure.decomposition hm hn (measurableSet_ball.nullMeasurableSet.inter hS) hf
  have sub : U ⊆ ball (0 : E n) k ∩ S := he ▸ (show U ⊆ R ∪ U from subset_union_right)
  have hz := pureTangentNull hm hmn hs hl ht (sub.trans inter_subset_right) hu
    ((measure_mono sub).trans_lt hf) hp
  obtain ⟨D, f, lip, null⟩ := hr
  refine ⟨D, f, lip, ?_⟩
  rw [← he]
  apply measure_mono_null _ (measure_union_null null hz)
  rintro x ⟨hx | hx, ho⟩
  · exact .inl ⟨hx, ho⟩
  · exact .inr hx

end A056
