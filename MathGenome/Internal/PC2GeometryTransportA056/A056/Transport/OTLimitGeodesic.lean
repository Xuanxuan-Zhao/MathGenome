import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTLimitGeodesic
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEmbeddingEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEntropyLSC
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory Filter Topology
open scoped unitInterval
noncomputable section
namespace A056.OT

theorem compactW2Topology : Spec.compactW2Topology := by
  intro Z _ _ _ _ a b
  haveI := b.law.nonempty
  let o : Z := Classical.arbitrary _
  obtain ⟨h, g, k⟩ := wassersteinTopology a b o
  refine ⟨fun t => (h t).1, fun t => k (g ⟨t, ?_⟩)⟩
  let f : C(Z, ℝ) := ⟨fun x => dist o x ^ (2 : ℝ), by fun_prop⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp t
    (BoundedContinuousFunction.mkOfCompact f)

namespace LimitGeo
variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

def liftLaw (μ : ProbabilityMeasure Z) : Pp Z 2 (by norm_num) :=
  ⟨μ, Classical.choice μ.nonempty, Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (HasCompactSupport.of_compactSpace _)⟩

lemma continuous_lift [Nonempty Z] : Continuous (liftLaw (Z := Z)) := by
  apply continuous_iff_seqContinuous.mpr
  intro a b h
  exact tendsto_iff_dist_tendsto_zero.mpr ((compactW2Topology
    (liftLaw ∘ a) (liftLaw b)).mpr h)

lemma bound_limit {l : Filter ℕ} {a b : EReal} {u v : ℕ → EReal}
    {d : ℕ → ℝ} {D : ℝ} (ha : a ≠ ⊤) (ha' : a ≠ ⊥) (hb : b ≠ ⊤) (hb' : b ≠ ⊥)
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (hd : Tendsto d l (𝓝 D))
    (s t c : ℝ) :
    Tendsto (fun j => (s : EReal) * u j + (t : EReal) * v j - ↑(c * d j ^ 2))
      l (𝓝 ((s : EReal) * a + (t : EReal) * b - ↑(c * D ^ 2))) ∧
    (s : EReal) * a + (t : EReal) * b - ↑(c * D ^ 2) ≠ ⊤ := by
  rw [← EReal.coe_toReal ha ha'] at hu ⊢
  rw [← EReal.coe_toReal hb hb'] at hv ⊢
  simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
  refine ⟨?_, EReal.coe_ne_top _⟩
  have h₁ := EReal.Tendsto.const_mul (a := (s : EReal)) hu
    (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
  have h₂ := EReal.Tendsto.const_mul (a := (t : EReal)) hv
    (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
  rw [← EReal.coe_mul] at h₁ h₂
  have h₃ := (EReal.continuousAt_add_coe_coe _ _).tendsto.comp (h₁.prodMk_nhds h₂)
  simp only [Function.comp_def, ← EReal.coe_add] at h₃
  have h₄ := EReal.tendsto_coe.mpr ((hd.pow 2).const_mul c).neg
  rw [sub_eq_add_neg, EReal.coe_add]
  simp only [sub_eq_add_neg, ← EReal.coe_neg]
  exact (EReal.continuousAt_add_coe_coe _ _).tendsto.comp (h₃.prodMk_nhds h₄)

lemma mapped_distance {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {i : X → Z} (hi : Isometry i) (a b : Pp X 2 (by norm_num)) :
    Wp (liftLaw (a.law.map i)) (liftLaw (b.law.map i)) = Wp a b := by
  obtain ⟨F, hf, hd, _⟩ := entropyGeodesicEmbedding hi a.law
  have h (c : Pp X 2 (by norm_num)) : F c = liftLaw (c.law.map i) :=
    Subtype.ext (hf c)
  rw [← h, ← h, hd]

lemma supported {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {i : X → Z} (hi : Isometry i) (m : ProbabilityMeasure X)
    (μ : ProbabilityMeasure Z) (hμ : relativeEntropy μ (m.map i) ≠ ⊤) :
    μ.toMeasure (Set.range i) = 1 := by
  have ac : μ.toMeasure ≪ (m.map i).toMeasure := by
    by_contra hn
    exact hμ (by simp only [relativeEntropy, entropyAgainst, if_neg hn])
  have hs := hi.isClosedEmbedding.isClosed_range.measurableSet
  apply (prob_compl_eq_zero_iff hs).mp
  apply ac
  apply (prob_compl_eq_zero_iff hs).mpr
  rw [ProbabilityMeasure.map_apply' _ hi.continuous.measurable.aemeasurable hs]
  simp

lemma limit_le {l : Filter ℕ} [l.NeBot] {μ m : ProbabilityMeasure Z}
    {u v : ℕ → ProbabilityMeasure Z} {r : ℕ → EReal} {R : EReal}
    (hu : Tendsto u l (𝓝 μ)) (hv : Tendsto v l (𝓝 m)) (hr : Tendsto r l (𝓝 R))
    (h : ∀ j, relativeEntropy (u j) (v j) ≤ r j) :
    relativeEntropy μ m ≤ R := by
  by_contra! hn
  obtain ⟨b, hb, hb'⟩ := exists_between hn
  have he := (hu.prodMk_nhds hv).eventually
    (lowerSemicontinuous_relativeEntropy (μ, m) b hb')
  obtain ⟨j, hj, hj'⟩ := (he.and (hr.eventually (gt_mem_nhds hb))).exists
  exact (not_lt_of_ge (h j)) (lt_trans hj' hj)

lemma extract (u : ℕ → I → ProbabilityMeasure Z) :
    ∃ (p : I → ProbabilityMeasure Z) (l : Filter ℕ), l.NeBot ∧ l ≤ atTop ∧
      ∀ t, Tendsto (fun j => u j t) l (𝓝 (p t)) := by
  obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (Filter.map u atTop)
  obtain ⟨U, hU, h⟩ := mapClusterPt_iff_ultrafilter.mp
    (show MapClusterPt p atTop u from hp)
  exact ⟨p, U, inferInstance, hU, tendsto_pi_nhds.mp h⟩

end LimitGeo
open LimitGeo

theorem limitGeodesic : Spec.limitGeodesic := by
  intro Z X Y _ _ _ _ _ _ _ _ _ _ _ _ i e hi he m n K a b γ hm hγ h0 h1 fa fb ha hb
  haveI := m.nonempty
  haveI := (m.map i).nonempty
  let u : ℕ → I → ProbabilityMeasure Z := fun j t => (γ j t).law.map (e j)
  obtain ⟨p, l, hl, hl', hp⟩ := extract u
  have p0 : p 0 = a.law.map i := tendsto_nhds_unique (hp 0) (h0.mono_left hl')
  have p1 : p 1 = b.law.map i := tendsto_nhds_unique (hp 1) (h1.mono_left hl')
  have hd (s t : I) : Tendsto (fun j => Wp (γ j s) (γ j t)) l
      (𝓝 (Wp (liftLaw (p s)) (liftLaw (p t)))) := by
    have h (r : I) := (continuous_lift.tendsto (p r)).comp (hp r)
    apply ((h s).dist (h t)).congr'
    exact Eventually.of_forall fun j => mapped_distance (he j) (γ j s) (γ j t)
  have hD := hd 0 1
  rw [p0, p1, mapped_distance hi] at hD
  have geo (s t : I) :
      Wp (liftLaw (p s)) (liftLaw (p t)) = |(s : ℝ) - t| * Wp a b :=
    tendsto_nhds_unique (hd s t) ((hD.const_mul _).congr'
      (Eventually.of_forall fun j => ((hγ j).1 s t).symm))
  have bound (t : I) :
      relativeEntropy (p t) (m.map i) ≤
        ↑(1 - (t : ℝ)) * relativeEntropy a.law m + ↑(t : ℝ) * relativeEntropy b.law m -
        ((K / 2 * (t : ℝ) * (1 - (t : ℝ)) * Wp a b ^ 2 : ℝ) : EReal) ∧
      relativeEntropy (p t) (m.map i) ≠ ⊤ := by
    obtain ⟨ht, hf⟩ := bound_limit fa (ne_bot_of_le_ne_bot (by simp) (relativeEntropy_nonneg _ _))
      fb (ne_bot_of_le_ne_bot (by simp) (relativeEntropy_nonneg _ _))
      (ha.mono_left hl') (hb.mono_left hl') hD (1 - (t : ℝ)) t (K / 2 * t * (1 - (t : ℝ)))
    have hle := limit_le (hp t) (hm.mono_left hl') ht (by
      intro j
      dsimp only [u]
      rw [relativeEntropy_map_isometry (he j)]
      exact (hγ j).2 t)
    exact ⟨hle, (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hf)).ne⟩
  obtain ⟨_, _, F, hF, inj, ran, _, _⟩ := wpEmbedding hi 2 (by norm_num)
  have mem (t : I) : liftLaw (p t) ∈ Set.range F := by
    rw [ran]
    exact supported hi m (p t) (bound t).2
  choose δ hδ using fun t => show ∃ c, F c = liftLaw (p t) from mem t
  have hmap (t : I) : (δ t).law.map i = p t := by
    rw [← hF, hδ]
    rfl
  have d0 : δ 0 = a := inj (Subtype.ext (by
    change (F (δ 0)).law = (F a).law
    rw [hF, hF, hmap, p0]))
  have d1 : δ 1 = b := inj (Subtype.ext (by
    change (F (δ 1)).law = (F b).law
    rw [hF, hF, hmap, p1]))
  refine ⟨δ, d0, d1, ?_, ?_⟩
  · intro s t
    rw [d0, d1, ← mapped_distance hi (δ s) (δ t), hmap, hmap]
    exact geo s t
  · intro t
    rw [d0, d1, ← relativeEntropy_map_isometry hi (δ t).law m, hmap]
    exact (bound t).1

end A056.OT
