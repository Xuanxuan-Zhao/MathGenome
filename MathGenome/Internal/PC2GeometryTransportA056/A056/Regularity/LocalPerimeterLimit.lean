import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.LocalPerimeterLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterBallGlue
import Mathlib.Topology.UrysohnsLemma

noncomputable section
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal CompactlySupported
namespace A056.LocalLimit
variable {n : ℕ} {μ : ℕ → Measure (E n)} {ν : Measure (E n)}

lemma sandwich [IsLocallyFiniteMeasure ν]
    (hb : ∀ K, IsCompact K → ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ j in atTop, μ j K ≤ C)
    (hv : VaguelyConverges atTop μ ν)
    {K W : Set (E n)} (hc : IsCompact K) (ho : IsOpen W) (hs : K ⊆ W) :
    liminf (fun j => μ j K) atTop ≤ ν W ∧
    ν K ≤ liminf (fun j => μ j W) atTop := by
  obtain ⟨f, h1, h0, hf, hr⟩ := exists_continuous_one_zero_of_isCompact hc
    ho.isClosed_compl (disjoint_compl_right_iff_subset.mpr hs)
  let I := fun ρ : Measure (E n) => ENNReal.ofReal (∫ x, f x ∂ρ)
  have ht : liminf (fun j => I (μ j)) atTop = I ν :=
    (ENNReal.tendsto_ofReal (hv ⟨f, hf⟩)).liminf_eq
  have up (ρ : Measure (E n)) : I ρ ≤ ρ W :=
    integral_le_measure (fun x _ => (hr x).2) (fun x hx => (h0 hx).le)
  have low (ρ : Measure (E n)) (hi : Integrable f ρ) : ρ K ≤ I ρ :=
    hi.measure_le_integral (Eventually.of_forall fun x => (hr x).1)
      (fun x hx => (h1 hx).ge)
  constructor
  · refine le_trans ?_ (up ν)
    rw [← ht]
    obtain ⟨C, hC, h⟩ := hb _ hf
    refine liminf_le_liminf ?_
    filter_upwards [h] with j hj
    apply low
    apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
    have : IsFiniteMeasure ((μ j).restrict (tsupport f)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hj.trans_lt hC⟩
    exact Integrable.of_mem_Icc 0 1 f.continuous.aemeasurable (Eventually.of_forall hr)
  · refine le_trans (low ν (f.continuous.integrable_of_hasCompactSupport hf)) ?_
    rw [← ht]
    exact liminf_le_liminf (Eventually.of_forall fun j => up (μ j))

lemma represent {G : Set (E n)} (hg : IsBVLoc univ (characteristic G)) :
    ∃ ρ : Measure (univ : Set (E n)), IsPerimeterMeasure G ρ ∧
      ∀ W, IsOpen W → ρ.map Subtype.val W = perimeter G W := by
  obtain ⟨h, h', _⟩ := bvVariation_theorem isOpen_univ hg.1
  obtain ⟨D, hd⟩ := h.mp hg
  refine ⟨D.variation, ⟨D, hd, rfl⟩, fun W ho => ?_⟩
  rw [Measure.map_apply measurable_subtype_coe ho.measurableSet]
  exact ((h' D hd).2.2 W ho (subset_univ _)).symm

variable {m : ℕ} {s U : ℕ → Set (E (m+1))} {F G K : Set (E (m+1))}

def slice (s G : Set (E (m+1))) (r : ℝ) :=
  ∫⁻ x in sphere (0 : E (m+1)) r,
    ENNReal.ofReal |characteristic s x - characteristic G x| ∂H (m : ℝ)

lemma goodSlices (hs : ∀ j, MinimizesPerimeter (U j) (s j))
    (hl : TendstoL1Loc univ (fun j => characteristic (s j)) (characteristic F))
    (hg : NullMeasurableSet G (euclideanVolume (m+1)))
    (he : ∀ᵐ x ∂euclideanVolume (m+1), x ∉ K → (x ∈ F ↔ x ∈ G))
    {a b : ℝ} (hk : K ⊆ ball 0 a) :
    ∀ᵐ r ∂volume.restrict (Ioo a b), liminf (fun j => slice (s j) G r) atTop = 0 := by
  let B := closedBall (0 : E (m+1)) b
  have hc : IsCompact B := isCompact_closedBall _ _
  have hm : ∀ j, AEMeasurable (slice (s j) G) (volume.restrict (Ioo a b)) :=
    fun j => (ballGlueCoarea (hs j).2.1 hg 0).1.restrict
  apply (lintegral_eq_zero_iff' (AEMeasurable.liminf hm)).mp
  apply le_bot_iff.mp
  refine (lintegral_liminf_le' hm).trans ?_
  have ht := (ENNReal.tendsto_ofReal (hl.2.2 B hc (subset_univ _))).liminf_eq
  rw [ENNReal.ofReal_zero] at ht
  refine le_trans ?_ ht.le
  refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
  have hi : IntegrableOn (fun x => ‖characteristic (s j) x - characteristic F x‖)
      B (euclideanVolume (m+1)) :=
    ((hl.1 j B hc (subset_univ _)).sub (hl.2.1 B hc (subset_univ _))).norm
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _)]
  let w := (Ioo a b).indicator (fun _ => (1 : ℝ≥0∞))
  have hw : Measurable w := measurable_const.indicator measurableSet_Ioo
  have hco := (ballGlueCoarea (hs j).2.1 hg 0).2.2.2 w hw
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hc.measurableSet]
  refine le_trans (le_of_eq ?_) (hco.symm.le.trans ?_)
  · apply lintegral_congr
    intro r
    by_cases h : r ∈ Ioo a b <;> simp [w, h, slice]
  · apply lintegral_mono_ae
    filter_upwards [he] with x hx
    by_cases h : dist x 0 ∈ Ioo a b
    · have hB : x ∈ B := mem_closedBall.mpr h.2.le
      have eq := hx (fun h' => h.1.not_ge (mem_ball.mp (hk h')).le)
      simp only [w, indicator_of_mem h, indicator_of_mem hB, one_mul, Real.norm_eq_abs]
      by_cases hF : x ∈ F
      · simp [characteristic, hF, eq.mp hF]
      · simp [characteristic, hF, mt eq.mpr hF]
    · simp only [w, indicator_of_notMem h, zero_mul, zero_le]

lemma ballCompact (x : E n) (r : ℝ) : IsCompact (closure (ball x r)) :=
  (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
    (closure_minimal ball_subset_closedBall isClosed_closedBall)

variable {μ' : ℕ → Measure (E (m+1))} {ν' : Measure (E (m+1))}

lemma compareBall [IsLocallyFiniteMeasure ν']
    (hs : ∀ j, MinimizesPerimeter (U j) (s j))
    (hu : ∀ L, IsCompact L → ∀ᶠ j in atTop, L ⊆ U j)
    (hl : TendstoL1Loc univ (fun j => characteristic (s j)) (characteristic F))
    (hp : ∀ W, IsOpen W → IsCompact (closure W) →
      ∀ᶠ j in atTop, μ' j W = perimeter (s j) W)
    (hb : ∀ L, IsCompact L → ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ j in atTop, μ' j L ≤ C)
    (hv : VaguelyConverges atTop μ' ν')
    (hg : NullMeasurableSet G (euclideanVolume (m+1)))
    (bg : IsBVLoc univ (characteristic G)) (hc : IsCompact K)
    (he : ∀ᵐ x ∂euclideanVolume (m+1), x ∉ K → (x ∈ F ↔ x ∈ G)) :
    ∃ r : ℝ, K ⊆ ball 0 r ∧ ν' (ball 0 r) ≤ perimeter G (ball 0 r) := by
  obtain ⟨a, ha, hk⟩ := hc.isBounded.subset_ball_lt 0 0
  have hglue (j : ℕ) : ∀ᵐ r : ℝ ∂volume, 0 < r → closedBall 0 r ⊆ U j →
      perimeter (s j) (ball 0 r) ≤ perimeter G (ball 0 r) + slice (s j) G r :=
    perimeterBallGlue (hs j) hg
      ⟨fun L hL _ => bg.1 L hL (subset_univ _),
       fun W ho hW _ => bg.2 W ho hW (subset_univ _)⟩ 0
  have hpos : volume (Ioo a (a+1)) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (lt_add_one a))).ne'
  obtain ⟨r, hr, hz, hg'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    ((goodSlices hs hl hg he hk).and (ae_restrict_of_ae (ae_all_iff.mpr hglue)))
  refine ⟨r, hk.trans (ball_subset_ball hr.1.le), ?_⟩
  rw [isOpen_ball.measure_eq_iSup_isCompact ν']
  refine iSup_le fun L => iSup_le fun hL => iSup_le fun hLc =>
    (sandwich hb hv hLc isOpen_ball hL).2.trans ?_
  have hadd := liminf_const_add atTop (fun j => slice (s j) G r)
    (perimeter G (ball 0 r)) (by isBoundedDefault) (by isBoundedDefault)
  rw [hz, add_zero] at hadd
  refine le_trans (liminf_le_liminf ?_) hadd.le
  filter_upwards [hp _ isOpen_ball (ballCompact 0 r), hu _ (isCompact_closedBall 0 r)]
    with j hj hj'
  rw [hj]
  exact hg' j (ha.trans hr.1) hj'

lemma domination [IsLocallyFiniteMeasure ν']
    (hl : TendstoL1Loc univ (fun j => characteristic (s j)) (characteristic F))
    (hp : ∀ W, IsOpen W → IsCompact (closure W) →
      ∀ᶠ j in atTop, μ' j W = perimeter (s j) W)
    (hb : ∀ L, IsCompact L → ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ j in atTop, μ' j L ≤ C)
    (hv : VaguelyConverges atTop μ' ν') (W : Set (E (m+1))) (ho : IsOpen W) :
    perimeter F W ≤ ν' W := by
  refine iSup_le fun X => iSup_le fun hX => iSup_le fun b => ?_
  obtain ⟨V, hV, hi, hw, hc⟩ :=
    exists_open_between_and_isCompact_closure hX.2.1 ho hX.2.2
  rw [BV.action_eq _ hX.2.2]
  refine (GlueVar.actLe ⟨hX.1, hX.2.1, hi⟩ b).trans
    ((BV.lsc hl (subset_univ V)).trans (le_trans ?_ (sandwich hb hv hc ho hw).1))
  refine liminf_le_liminf ?_
  filter_upwards [hp V hV hc] with j hj
  exact hj.ge.trans (measure_mono subset_closure)

lemma agree {B : Set (E (m+1))} (ho : IsOpen B)
    (he : ∀ᵐ x ∂euclideanVolume (m+1), x ∈ B → (x ∈ F ↔ x ∈ G)) :
    perimeter F B = perimeter G B := by
  unfold perimeter bvVariation
  refine iSup_congr fun X => iSup_congr fun _ => iSup_congr fun _ => ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mpr he] with x hx
  by_cases h : x ∈ F
  · simp [characteristic, h, hx.mp h]
  · simp [characteristic, h, mt hx.mpr h]

lemma cancel {ρG : Measure (E (m+1))} [IsLocallyFiniteMeasure ν']
    (hd : ∀ W, IsOpen W → perimeter F W ≤ ν' W)
    (hg : ∀ W, IsOpen W → ρG W = perimeter G W)
    (hc : IsCompact K)
    (he : ∀ᵐ x ∂euclideanVolume (m+1), x ∉ K → (x ∈ F ↔ x ∈ G))
    {r : ℝ} (hk : K ⊆ ball 0 r) (hle : ν' (ball 0 r) ≤ perimeter G (ball 0 r)) :
    ν' K ≤ ρG K := by
  let B := ball (0 : E (m+1)) r
  have ho : IsOpen (B \ K) := isOpen_ball.sdiff hc.isClosed
  have h : ρG (B \ K) ≤ ν' (B \ K) := by
    rw [hg _ ho, ← agree (F := F) ho (he.mono fun _ hx h => hx h.2)]
    exact hd _ ho
  have hf : ν' (B \ K) < ∞ :=
    (measure_mono (sdiff_subset.trans ball_subset_closedBall)).trans_lt
      (isCompact_closedBall 0 r).measure_lt_top
  have eq (ρ : Measure (E (m+1))) : ρ (B \ K) + ρ K = ρ B := by
    simpa only [inter_eq_self_of_subset_right (show K ⊆ B from hk)] using
      measure_sdiff_add_inter (μ := ρ) B hc.measurableSet
  apply ENNReal.le_of_add_le_add_left hf.ne
  rw [eq]
  exact hle.trans (((hg _ isOpen_ball).symm.trans (eq _).symm).le.trans
    (add_le_add_left h _))

end A056.LocalLimit

namespace A056
open LocalLimit

theorem localPerimeterLimit : LocalPerimeterLimitSpec.statement := by
  intro m U s F μ ν hs hu hl hp hb hν hv
  have hd := domination hl hp hb hv
  have bf : IsBVLoc univ (characteristic F) := by
    refine ⟨hl.2.1, fun W ho hc _ => ?_⟩
    exact (hd W ho).trans_lt ((measure_mono subset_closure).trans_lt hc.measure_lt_top)
  have hf : NullMeasurableSet F (euclideanVolume (m+1)) := by
    have hi : LocallyIntegrable (characteristic F) (euclideanVolume (m+1)) :=
      locallyIntegrable_iff.mpr fun L hL => bf.1 L hL (subset_univ _)
    exact (aemeasurable_indicator_const_iff (1 : ℝ)).mp hi.aestronglyMeasurable.aemeasurable
  have comp (W : Set (E (m+1))) (ho : IsOpen W) (G : Set (E (m+1)))
      (hg : NullMeasurableSet G (euclideanVolume (m+1)))
      (bg : IsBVLoc univ (characteristic G)) (he : CompactChange W F G) :
      ν W ≤ perimeter G W := by
    obtain ⟨K, hc, hk, he⟩ := he
    obtain ⟨ρ, _, hρ⟩ := represent bg
    rw [← hρ W ho, ho.measure_eq_iSup_isCompact ν]
    refine iSup_le fun L => iSup_le fun hL => iSup_le fun hLc => ?_
    have he' : ∀ᵐ x ∂euclideanVolume (m+1), x ∉ K ∪ L → (x ∈ F ↔ x ∈ G) :=
      he.mono fun _ hx hy => hx (fun h => hy (Or.inl h))
    obtain ⟨r, hr, hle⟩ := compareBall hs hu hl hp hb hv hg bg (hc.union hLc) he'
    exact (measure_mono subset_union_right).trans
      ((cancel hd hρ (hc.union hLc) he' hr hle).trans (measure_mono (union_subset hk hL)))
  refine ⟨⟨isOpen_univ, hf, bf, fun W ho _ _ G hg bg he =>
    (hd W ho).trans (comp W ho G hg bg he)⟩, ?_⟩
  obtain ⟨ρ, hρ, hW⟩ := represent bf
  refine ⟨ρ, hρ, ?_⟩
  have : IsLocallyFiniteMeasure (ρ.map Subtype.val) := by
    refine ⟨fun x => ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩⟩
    rw [hW _ isOpen_ball]
    exact bf.2 _ isOpen_ball (ballCompact x 1) (subset_univ _)
  apply Measure.OuterRegular.ext_isOpen
  intro W ho
  rw [hW W ho]
  exact le_antisymm (comp W ho F hf bf
    ⟨∅, isCompact_empty, empty_subset _, Eventually.of_forall fun _ _ => Iff.rfl⟩) (hd W ho)

end A056
