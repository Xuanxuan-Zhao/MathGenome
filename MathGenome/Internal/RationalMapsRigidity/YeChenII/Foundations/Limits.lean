import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Sequences

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace YeChenII

open LimitSpec LimitsSpec

theorem freeUltrafilterExists_conditional : FreeUltrafilterExists :=
  ⟨⟨hyperfilter ℕ, Nat.hyperfilter_le_atTop⟩⟩

theorem eventuallyJoint_conditional : EventuallyJoint :=
  fun _ _ _ => eventually_curry_iff

theorem innerTendstoJoint_conditional : InnerTendstoJoint := by
  intro ι κ Y _ outer inner f y h
  exact Tendsto.curry h

theorem iteratedTendstoJoint_conditional : IteratedTendstoJoint := by
  intro ι κ Y _ outer inner f y
  rintro ⟨g, hinner, houter⟩
  apply tendsto_def.2
  intro s hs
  rcases mem_nhds_iff.1 hs with ⟨t, hts, ht, hyt⟩
  have hgt : ∀ᶠ i in outer, g i ∈ t := houter.eventually (ht.mem_nhds hyt)
  apply eventually_curry_iff.2
  filter_upwards [hinner, hgt] with i hi hit
  exact (hi.eventually (ht.mem_nhds hit)).mono fun _ hj => hts hj

theorem compactUltralimit_conditional : CompactUltralimit := by
  intro ι Y _ u K f hK hf
  exact hK.ultrafilter_le_nhds' (u.map f) hf

theorem compactJointUltralimit_conditional : CompactJointUltralimit := by
  intro ι κ Y _ u v K f hK hf
  let w := u.bind fun i => v.map (fun j => (i, j))
  exact compactUltralimit_conditional w K (fun p => f p.1 p.2) hK hf

theorem compactSubsequence_conditional : CompactSubsequence := by
  intro Y _ _ K f hK hf
  obtain ⟨τ, hτ, hmem⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.1 hf)
  obtain ⟨y, hy, σ, hσ, ht⟩ := hK.tendsto_subseq (x := f ∘ τ) hmem
  exact ⟨y, hy, τ ∘ σ, hτ.comp hσ, fun k => hmem (σ k), ht⟩

theorem continuousOperation_conditional : ContinuousOperation := by
  intro ι X Y Z _ _ _ l f g x y op hf hg hop
  exact (show Tendsto op (𝓝 (x, y)) (𝓝 (op (x, y))) from hop).comp (hf.prodMk_nhds hg)

theorem finiteLabelSelection_conditional : FiniteLabelSelection := by
  intro ι A _ u P hp
  exact Ultrafilter.eventually_exists_iff.1 hp

theorem uniformOfSelections_conditional : UniformOfSelections := by
  classical
  intro ι A l choices P hnonempty
  refine ⟨fun h a ha => h.mono (fun i hi => hi (a i) (ha i)), ?_⟩
  intro h
  have hw (i : ι) : ∃ a ∈ choices i, P i a → ∀ b ∈ choices i, P i b := by
    by_cases hall : ∀ b ∈ choices i, P i b
    · obtain ⟨a, ha⟩ := hnonempty i
      exact ⟨a, ha, fun _ => hall⟩
    · push Not at hall
      obtain ⟨a, ha, hbad⟩ := hall
      exact ⟨a, ha, fun hp => (hbad hp).elim⟩
  choose a ha hdetect using hw
  exact (h a ha).mono hdetect

theorem eventuallyOfUltrafilterTests_conditional : EventuallyOfUltrafilterTests := by
  classical
  intro ι l _ u P
  let : NeBot (freeFilter u) := inferInstanceAs (NeBot u.val.toFilter)
  refine ⟨fun h s hs => u.property (hs.eventually h), ?_⟩
  intro h
  by_contra hfail
  have hfreq : ∃ᶠ i in l, ¬ P i := not_eventually.1 hfail
  obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently hfreq
  obtain ⟨n, hn⟩ := (h s hs).exists
  exact hbad n hn

theorem increasingTestDepth_conditional : IncreasingTestDepth := by
  classical
  intro u P h
  let depths (n : ℕ) := (Finset.range (n + 1)).filter fun k => ∀ j < k, P j n
  have hnonempty (n : ℕ) : (depths n).Nonempty := ⟨0, by simp [depths]⟩
  let d (n : ℕ) := (depths n).max' (hnonempty n)
  have hd (n : ℕ) : d n ≤ n ∧ ∀ j < d n, P j n := by
    have hm : d n ∈ depths n := (depths n).max'_mem (hnonempty n)
    change d n ∈ (Finset.range (n + 1)).filter (fun k => ∀ j < k, P j n) at hm
    simpa only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] using hm
  refine ⟨d, tendsto_atTop.2 ?_, fun n => (hd n).1, fun n => (hd n).2⟩
  intro k
  have htests : ∀ᶠ n in freeFilter u, ∀ j < k, P j n := by
    simpa only [Finset.mem_range] using
      (Finset.eventually_all (Finset.range k)).2 (fun j _ => h j)
  filter_upwards [u.property (eventually_ge_atTop k), htests] with n hn ht
  apply (depths n).le_max'
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hn), ht⟩

/-- Choose one index from each large set, increasing at every step. -/
private theorem subsequenceOfEventually (u : FreeUltrafilter) (P : ℕ → ℕ → Prop)
    (h : ∀ k, ∀ᶠ n in freeFilter u, P k n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, P k (σ k) := by
  let : NeBot (freeFilter u) := inferInstanceAs (NeBot u.val.toFilter)
  have hw (k N : ℕ) : ∃ n, N < n ∧ P k n := by
    have hlate : ∀ᶠ n in freeFilter u, N < n := u.property (eventually_gt_atTop N)
    exact (hlate.and (h k)).exists
  choose next hnext hpass using hw
  let σ : ℕ → ℕ := Nat.rec (next 0 0) fun k n => next (k + 1) n
  refine ⟨σ, strictMono_nat_of_lt_succ (fun k => hnext (k + 1) (σ k)), ?_⟩
  intro k
  cases k with
  | zero => exact hpass 0 0
  | succ k => exact hpass (k + 1) (σ k)

theorem subsequenceTests_conditional : SubsequenceTests := by
  intro u P h
  refine subsequenceOfEventually u (fun k n => ∀ j ≤ k, P j n) ?_
  intro k
  simpa only [Finset.mem_range, Nat.lt_succ_iff] using
    (Finset.eventually_all (Finset.range (k + 1))).2 (fun j _ => h j)

private theorem reciprocal_pos (k : ℕ) : 0 < (1 : ℝ) / ((k : ℝ) + 1) :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)

theorem subsequenceErrors_conditional : SubsequenceErrors := by
  intro u error h
  refine subsequenceOfEventually u (fun k n => ∀ j ≤ k, error j n < 1 / ((k : ℝ) + 1)) ?_
  intro k
  simpa only [Finset.mem_range, Nat.lt_succ_iff] using
    (Finset.eventually_all (Finset.range (k + 1))).2
      (fun j _ => h j _ (reciprocal_pos k))

theorem cofinalCompactExhaustion_conditional : CofinalCompactExhaustion := by
  intro X _ _ _ U hU
  let := hU.locallyCompactSpace
  let L := CompactExhaustion.choice U
  let K (j : ℕ) : Set X := Subtype.val '' L j
  refine ⟨K, fun _ _ h => image_mono (L.subset h), fun j => ?_, ?_⟩
  · exact ⟨(L.isCompact j).image continuous_subtype_val, fun _ ⟨x, _, hx⟩ => hx ▸ x.property⟩
  · intro C hC hCU
    have hsub : IsCompact (Subtype.val ⁻¹' C : Set U) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hC (by simpa using hCU)
    obtain ⟨j, hj⟩ := L.exists_superset_of_isCompact hsub
    exact ⟨j, fun x hx => ⟨⟨x, hCU hx⟩, hj hx, rfl⟩⟩

private theorem eventually_reciprocal_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in ordinaryFilter, (1 : ℝ) / ((k : ℝ) + 1) < ε :=
  (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 ε hε

theorem subsequenceLocallyUniformlyOn_conditional : SubsequenceLocallyUniformlyOn := by
  intro X Y _ _ _ u distance domains f U g hU h
  obtain ⟨K, hmono, hK, hcofinal⟩ := cofinalCompactExhaustion_conditional U hU
  have htests (k : ℕ) : ∀ᶠ n in freeFilter u,
      K k ⊆ domains n ∧ ∀ x ∈ K k, distance (f n x) (g x) < 1 / ((k : ℝ) + 1) :=
    (h.1 (K k) (hK k).1 (hK k).2).and
      (h.2 (K k) (hK k).1 (hK k).2 _ (reciprocal_pos k))
  obtain ⟨σ, hσ, hpass⟩ := subsequenceOfEventually u _ htests
  refine ⟨σ, hσ, ?_, ?_⟩
  · intro C hC hCU
    obtain ⟨j, hj⟩ := hcofinal C hC hCU
    exact (eventually_ge_atTop j).mono fun k hk => hj.trans ((hmono hk).trans (hpass k).1)
  · intro C hC hCU ε hε
    obtain ⟨j, hj⟩ := hcofinal C hC hCU
    filter_upwards [eventually_ge_atTop j, eventually_reciprocal_lt hε] with k hk hprec x hx
    exact ((hpass k).2 x (hmono hk (hj hx))).trans hprec

theorem subsequenceLocalL1_conditional : SubsequenceLocalL1 := by
  intro X E _ _ _ _ _ u μ U f g hU h
  obtain ⟨K, hmono, hK, hcofinal⟩ := cofinalCompactExhaustion_conditional U hU
  have htests (k : ℕ) : ∀ᶠ n in freeFilter u,
      (∫⁻ x in K k, ‖f n x - g x‖ₑ ∂μ) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    h (K k) (hK k).1 (hK k).2 _ (reciprocal_pos k)
  obtain ⟨σ, hσ, hpass⟩ := subsequenceOfEventually u _ htests
  refine ⟨σ, hσ, ?_⟩
  intro C hC hCU ε hε
  obtain ⟨j, hj⟩ := hcofinal C hC hCU
  filter_upwards [eventually_ge_atTop j, eventually_reciprocal_lt hε] with k hk hprec
  exact ((lintegral_mono_set (hj.trans (hmono hk))).trans_lt (hpass k)).trans_le
    (ENNReal.ofReal_le_ofReal hprec.le)

end YeChenII

theorem _root_.«YeChenII».«cofinalCompactExhaustion» : _root_.«YeChenII».«LimitsSpec».«CofinalCompactExhaustion» :=
  @_root_.«YeChenII».«cofinalCompactExhaustion_conditional»
theorem _root_.«YeChenII».«compactJointUltralimit» : _root_.«YeChenII».«LimitsSpec».«CompactJointUltralimit» :=
  @_root_.«YeChenII».«compactJointUltralimit_conditional»
theorem _root_.«YeChenII».«compactSubsequence» : _root_.«YeChenII».«LimitsSpec».«CompactSubsequence» :=
  @_root_.«YeChenII».«compactSubsequence_conditional»
theorem _root_.«YeChenII».«compactUltralimit» : _root_.«YeChenII».«LimitsSpec».«CompactUltralimit» :=
  @_root_.«YeChenII».«compactUltralimit_conditional»
theorem _root_.«YeChenII».«continuousOperation» : _root_.«YeChenII».«LimitsSpec».«ContinuousOperation» :=
  @_root_.«YeChenII».«continuousOperation_conditional»
theorem _root_.«YeChenII».«eventuallyJoint» : _root_.«YeChenII».«LimitsSpec».«EventuallyJoint» :=
  @_root_.«YeChenII».«eventuallyJoint_conditional»
theorem _root_.«YeChenII».«eventuallyOfUltrafilterTests» : _root_.«YeChenII».«LimitsSpec».«EventuallyOfUltrafilterTests» :=
  @_root_.«YeChenII».«eventuallyOfUltrafilterTests_conditional»
theorem _root_.«YeChenII».«finiteLabelSelection» : _root_.«YeChenII».«LimitsSpec».«FiniteLabelSelection» :=
  @_root_.«YeChenII».«finiteLabelSelection_conditional»
theorem _root_.«YeChenII».«freeUltrafilterExists» : _root_.«YeChenII».«LimitsSpec».«FreeUltrafilterExists» :=
  @_root_.«YeChenII».«freeUltrafilterExists_conditional»
theorem _root_.«YeChenII».«increasingTestDepth» : _root_.«YeChenII».«LimitsSpec».«IncreasingTestDepth» :=
  @_root_.«YeChenII».«increasingTestDepth_conditional»
theorem _root_.«YeChenII».«innerTendstoJoint» : _root_.«YeChenII».«LimitsSpec».«InnerTendstoJoint» :=
  @_root_.«YeChenII».«innerTendstoJoint_conditional»
theorem _root_.«YeChenII».«iteratedTendstoJoint» : _root_.«YeChenII».«LimitsSpec».«IteratedTendstoJoint» :=
  @_root_.«YeChenII».«iteratedTendstoJoint_conditional»
theorem _root_.«YeChenII».«subsequenceErrors» : _root_.«YeChenII».«LimitsSpec».«SubsequenceErrors» :=
  @_root_.«YeChenII».«subsequenceErrors_conditional»
theorem _root_.«YeChenII».«subsequenceLocalL1» : _root_.«YeChenII».«LimitsSpec».«SubsequenceLocalL1» :=
  @_root_.«YeChenII».«subsequenceLocalL1_conditional»
theorem _root_.«YeChenII».«subsequenceLocallyUniformlyOn» : _root_.«YeChenII».«LimitsSpec».«SubsequenceLocallyUniformlyOn» :=
  @_root_.«YeChenII».«subsequenceLocallyUniformlyOn_conditional»
theorem _root_.«YeChenII».«subsequenceTests» : _root_.«YeChenII».«LimitsSpec».«SubsequenceTests» :=
  @_root_.«YeChenII».«subsequenceTests_conditional»
theorem _root_.«YeChenII».«uniformOfSelections» : _root_.«YeChenII».«LimitsSpec».«UniformOfSelections» :=
  @_root_.«YeChenII».«uniformOfSelections_conditional»
