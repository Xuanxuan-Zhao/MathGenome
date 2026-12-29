import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPathExtension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.Linarith

open scoped unitInterval NNReal
open TopologicalSpace Filter Topology
universe u

namespace A056.Transport.OTPathExtension

theorem countableTimes : Countable DyadicTime := by
  have h := (Set.countable_range (fun p : ℕ × ℕ => (p.2 : ℝ) / 2^p.1)).preimage
    (Subtype.val_injective (p := fun t : ℝ => t ∈ Set.Icc (0 : ℝ) 1))
  suffices dyadicTimes.Countable from this
  apply h.mono
  rintro t ⟨n,k,hk⟩
  exact ⟨(n,k), hk.symm⟩

attribute [local instance] countableTimes

theorem denseTimes : Dense dyadicTimes := by
  rw [Metric.dense_iff]
  intro t r hr
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1/r) (show (1:ℝ) < 2 by norm_num)
  have hp : 0 < (2:ℝ)^n := pow_pos (by norm_num) _
  let k := ⌊(t : ℝ) * 2^n⌋₊
  have hk : (k : ℝ) / 2^n ≤ t := (div_le_iff₀ hp).2 (Nat.floor_le (mul_nonneg t.2.1 hp.le))
  let q : I := ⟨(k : ℝ) / 2^n, div_nonneg (Nat.cast_nonneg _) hp.le, hk.trans t.2.2⟩
  refine ⟨q, ?_, n, k, rfl⟩
  change dist ((k : ℝ) / 2^n) (t : ℝ) < r
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hk), neg_sub, sub_lt_comm, lt_div_iff₀ hp]
  have h : (t : ℝ) * 2^n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith [(div_lt_iff₀ hr).mp hn]

theorem measurablePaths (X : Type u) [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] : MeasurableSet (dyadicPaths X) := by
  apply IsClosed.measurableSet
  unfold dyadicPaths
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_eq ((continuous_apply s).dist (continuous_apply t))
      (continuous_const.mul ((continuous_apply 0).dist (continuous_apply 1)))

theorem uniformDistance {X : Type u} [MetricSpace X] (γ η : C(I, X)) :
    dist γ η = ⨆ q : DyadicTime, dist (γ q.val) (η q.val) := by
  let f := fun q : DyadicTime => dist (γ q.val) (η q.val)
  have h : ∀ q, f q ≤ dist γ η := fun q => ContinuousMap.dist_apply_le_dist q.val
  have hb : BddAbove (Set.range f) := ⟨dist γ η, Set.forall_mem_range.mpr h⟩
  apply le_antisymm _ (ciSup_le h)
  apply (ContinuousMap.dist_le (dist_nonneg.trans (le_ciSup hb 0))).2
  intro t
  exact denseTimes.denseRange_val.induction_on (p := fun s => dist (γ s) (η s) ≤ iSup f) t
    (isClosed_le (γ.continuous.dist η.continuous) continuous_const) (le_ciSup hb)

private theorem extendOne {X : Type u} [MetricSpace X] [CompleteSpace X]
    (x : ↥(dyadicPaths X)) :
    ∃ γ : Geo X, ∀ q : DyadicTime, Geo.eval q.val γ = x.val q := by
  have hl : LipschitzWith ⟨dist (x.val 0) (x.val 1), dist_nonneg⟩ x.val := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    rw [x.property s t, mul_comm]
    exact le_rfl
  have hu := hl.uniformContinuous
  let γ : C(I, X) := ⟨denseTimes.extend x.val, (denseTimes.uniformContinuous_extend hu).continuous⟩
  have he : ∀ q : DyadicTime, γ q.val = x.val q := denseTimes.extend_of_ind hu
  refine ⟨⟨γ, ?_⟩, he⟩
  unfold IsGeo
  refine denseTimes.denseRange_val.induction_on₂ (p := fun s t => dist (γ s) (γ t) =
    |(s : ℝ) - (t : ℝ)| * dist (γ 0) (γ 1)) ?_ ?_
  · apply isClosed_eq
    · exact (γ.continuous.comp continuous_fst).dist (γ.continuous.comp continuous_snd)
    · fun_prop
  · intro s t
    have h0 : γ 0 = x.val 0 := he 0
    have h1 : γ 1 = x.val 1 := he 1
    rw [he s, he t, h0, h1]
    exact x.property s t

theorem extension (X : Type u) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ F : ↥(dyadicPaths X) → Geo X, Measurable F ∧
      ∀ x, (∀ q : DyadicTime, Geo.eval q.val (F x) = x.val q) ∧
        ∀ γ : Geo X, (∀ q : DyadicTime, Geo.eval q.val γ = x.val q) → γ = F x := by
  choose F hF using (fun x : ↥(dyadicPaths X) => extendOne x)
  refine ⟨F, ?_, fun x => ⟨hF x, ?_⟩⟩
  · suffices hm : Measurable (fun x => (F x).val) from hm.subtype_mk
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    obtain ⟨q, hq, ht⟩ := mem_closure_iff_seq_limit.mp (denseTimes t)
    apply measurable_of_tendsto_metrizable
      (f := fun n (x : ↥(dyadicPaths X)) => x.val ⟨q n, hq n⟩)
    · intro n
      exact (measurable_pi_apply _).comp measurable_subtype_coe
    · apply tendsto_pi_nhds.mpr
      intro x
      exact (((F x).val.continuous.tendsto t).comp ht).congr
        (fun n => hF x ⟨q n, hq n⟩)
  · intro γ hγ
    apply Subtype.ext
    apply ContinuousMap.coe_injective
    exact denseTimes.denseRange_val.equalizer γ.val.continuous (F x).val.continuous
      (funext fun q => (hγ q).trans (hF x q).symm)

end A056.Transport.OTPathExtension
