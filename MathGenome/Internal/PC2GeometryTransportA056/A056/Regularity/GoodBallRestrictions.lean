import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GoodBallRestrictions
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_SLICE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonCompactness
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace Filter Metric Set Topology
open scoped ENNReal NNReal
namespace A056.GoodBallRestrictions
variable {N : ℕ} {U : Opens (E N)} {m : ℤ}
open private compactPre from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure
open private polar from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothSlice
open private restrictZero from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalSlice

lemma enlarge {x : E N} {r : ℝ} (hr : 0 < r) (hs : closedBall x r ⊆ U) :
    ∃ q : ℚ, r < q ∧ closedBall x (q : ℝ) ⊆ U := by
  obtain ⟨δ,hd,h⟩ := (isCompact_closedBall x r).exists_cthickening_subset_open U.isOpen hs
  rw [cthickening_closedBall hd.le hr.le] at h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show r < δ+r by linarith)
  exact ⟨q,hq,(closedBall_subset_closedBall hq'.le).trans h⟩

def radial (U : Opens (E N)) (x : E N) (y : U) := dist (y : E N) x

lemma lip (U : Opens (E N)) (x : E N) : LipschitzWith 1 (radial U x) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa [radial, Subtype.dist_eq] using dist_dist_dist_le_left (a : E N) (b : E N) x

lemma sub_eq (x : E N) {r : ℝ} (hs : closedBall x r ⊆ U) :
    sliceSublevel (radial U x) r = ball x r := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz
  · exact fun hy => ⟨⟨y,hs (ball_subset_closedBall hy)⟩,hy,rfl⟩

lemma radial_bound (T : Current U m) (h : IsLocallyNormal T) (x : E N)
    (I : Set ℝ) (hi : IsOpen I) :
    (∫⁻ t in I, sliceMassOn T h (radial U x) (lip U x) t U) ≤
      currentMeasure T h.1 (radial U x ⁻¹' I) := by
  by_cases hm : 1 ≤ m
  · refine (NormalSlice.bound hm T h _ (lip U x) U le_rfl I hi).trans ?_
    simpa using measure_mono (μ := currentMeasure T h.1)
      (inter_subset_right (s := Subtype.val ⁻¹' (U : Set (E N))) (t := radial U x ⁻¹' I))
  · haveI := current_outside (U := U) (m := m-1) (.inl (by omega))
    simp [sliceMassOn, Subsingleton.elim (currentSlice T h (radial U x) (lip U x) _) 0,
      currentMassOn]

private lemma derivative_bound (F g : ℝ → ℝ≥0∞) (q : ℝ) (hg : Measurable g)
    (hfin : (∫⁻ t in Iio q, g t) < ∞)
    (hmono : Monotone F) (hf : ∀ a < q, F a < ∞)
    (h : ∀ a b, a ≤ b → b < q → (∫⁻ t in Ioo a b, g t) ≤ F b - F a) :
    ∀ᵐ r ∂(volume : Measure ℝ), r < q →
      ∃ d, HasDerivAt (fun s => (F s).toReal) d r ∧ g r ≤ ENNReal.ofReal d := by
  let G := (Iio q).indicator g
  have hm : Measurable G := hg.indicator measurableSet_Iio
  have ht : (∫⁻ t, G t) < ∞ := by rwa [show G = _ from rfl, lintegral_indicator measurableSet_Iio]
  have ha := ae_lt_top hm ht.ne
  let f := fun t => (G t).toReal
  have hi : Integrable f := integrable_toReal_of_lintegral_ne_top hm.aemeasurable ht.ne
  let H := fun b => (F b).toReal - ∫ t in (0:ℝ)..b, f t
  have mono : MonotoneOn H (Iio q) := by
    intro a h'a b h'b hab
    have hle : (∫⁻ t in Ioo a b, G t) ≤ F b - F a :=
      (lintegral_mono (show G ≤ g from fun t => by by_cases ht : t ∈ Iio q <;> simp [G,ht])).trans (h a b hab h'b)
    have hle' := ENNReal.toReal_mono (ne_top_of_le_ne_top (hf b h'b).ne tsub_le_self) hle
    rw [ENNReal.toReal_sub_of_le] at hle'
    · have e : (∫ t in (0:ℝ)..b, f t) - (∫ t in (0:ℝ)..a, f t) =
          (∫⁻ t in Ioo a b, G t).toReal := by
        rw [intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable,
          intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
        exact integral_toReal hm.aemeasurable (ae_restrict_of_ae ha)
      unfold H
      linarith
    · exact hmono hab
    · exact (hf b h'b).ne
  filter_upwards [mono.ae_differentiableWithinAt_of_mem, LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable,
    ha] with r hr hd hr'
  intro hq
  have hn := Iio_mem_nhds hq
  have dh := (hr hq).differentiableAt hn
  have nn : 0 ≤ deriv H r := by
    rw [← derivWithin_of_mem_nhds hn]
    exact mono.derivWithin_nonneg
  refine ⟨deriv H r + f r, ?_, ?_⟩
  · simpa [H] using dh.hasDerivAt.fun_add (hd 0)
  · have he : G r = g r := indicator_of_mem (show r ∈ Iio q from hq) g
    rw [← he, ← ENNReal.ofReal_toReal hr'.ne]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left nn)

lemma slice_eq (T : Current U m) (h : IsLocallyNormal T) (x : E N)
    {r : ℝ} (hs : closedBall x r ⊆ U) :
    currentSlice T h (radial U x) (lip U x) r =
      currentBoundary (cut T h.1 x r) - cut (currentBoundary T) h.2 x r := by
  unfold currentSlice cut
  simp only [sub_eq x hs]

theorem cycle : cycleSpec := by
  intro N U m T h hz x
  let F := fun r => currentMeasure T h.1 (Subtype.val ⁻¹' ball x r)
  let g := fun t => sliceMassOn T h (radial U x) (lip U x) t U
  have mon : Monotone F := fun _ _ hab => measure_mono (preimage_mono (ball_subset_ball hab))
  have a : ∀ q : ℚ, ∀ᵐ r ∂(volume : Measure ℝ), closedBall x (q:ℝ) ⊆ U → r < (q:ℝ) →
      ∃ d, HasDerivAt (fun s => (F s).toReal) d r ∧ g r ≤ ENNReal.ofReal d := by
    intro q
    by_cases hq : closedBall x (q:ℝ) ⊆ U
    · have := (polar T h.1).1
      have fin : F q < ∞ :=
        (measure_mono (preimage_mono ball_subset_closedBall)).trans_lt
          (compactPre (isCompact_closedBall x _) hq).measure_lt_top
      have hf : ∀ a < (q:ℝ), F a < ∞ := fun _ ha => (mon ha.le).trans_lt fin
      have hb : (∫⁻ t in Iio (q:ℝ), g t) < ∞ :=
        (radial_bound T h x _ isOpen_Iio).trans_lt fin
      suffices ∀ᵐ r ∂(volume : Measure ℝ), r < (q:ℝ) →
          ∃ d, HasDerivAt (fun s => (F s).toReal) d r ∧ g r ≤ ENNReal.ofReal d from
        this.mono fun _ hr _ => hr
      apply derivative_bound F g q (NormalSlice.measurableMass T h _ (lip U x) U) hb mon hf
      intro a b hab hbq
      refine (radial_bound T h x _ isOpen_Ioo).trans ?_
      unfold F
      rw [← measure_sdiff (preimage_mono (ball_subset_ball hab))
        (measurableSet_ball.preimage measurable_subtype_coe).nullMeasurableSet (hf a (hab.trans_lt hbq)).ne]
      exact measure_mono fun y hy => ⟨hy.2,not_lt.mpr hy.1.le⟩
    · exact Eventually.of_forall fun _ hq' => (hq hq').elim
  filter_upwards [ae_all_iff.mpr a] with r hr
  intro hp hs
  obtain ⟨q,hl,hq⟩ := enlarge hp hs
  obtain ⟨d,hd,hg⟩ := hr q hq hl
  refine ⟨d,hd,?_⟩
  have he : cut (currentBoundary T) h.2 x r = 0 := restrictZero _ _ hz _
  unfold g sliceMassOn at hg
  rw [slice_eq T h x hs, he, sub_zero] at hg
  exact hg

lemma cut_mass (T : Current U m) (h : HasLocallyFiniteMass T) (x : E N) (r : ℝ) :
    currentMass (cut T h x r) = currentMeasure T h (Subtype.val ⁻¹' ball x r) := by
  obtain ⟨hs,he⟩ := (CurrentMeasure.restriction T h (ball x r) measurableSet_ball).2
  unfold cut currentMass
  rw [(CurrentMeasure.representation _ hs).2.2,he,
    Measure.restrict_apply (U.isOpen.measurableSet.preimage measurable_subtype_coe),
    inter_eq_self_of_subset_right (fun y _ => y.property)]

lemma bound_ball (S : ℕ → Current U m) (h : ∀ i, HasLocallyFiniteMass (S i))
    (hb : bounded S) (x : E N) {r : ℝ} (hs : closedBall x r ⊆ U) :
    (⨆ i, currentMeasure (S i) (h i) (Subtype.val ⁻¹' ball x r)) < ∞ := by
  let V : Opens (E N) := ⟨ball x r,isOpen_ball⟩
  have hcl : closure (V : Set (E N)) ⊆ closedBall x r := closure_ball_subset_closedBall
  refine lt_of_le_of_lt (iSup_le fun i => ?_) (hb V
    ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure hcl) (hcl.trans hs))
  exact le_iSup_of_le i ((CurrentMeasure.representation _ (h i)).2.2 V).ge

lemma uniform_cuts (S : ℕ → Current U m) (h : ∀ i, HasLocallyFiniteMass (S i))
    (hb : bounded S) (x : E N) {r : ℝ} (hs : closedBall x r ⊆ U) :
    (⨆ i, currentMass (cut (S i) (h i) x r)) < ∞ := by
  simp_rw [cut_mass]
  exact bound_ball S h hb x hs

lemma cut_support (T : Current U m) (h : HasLocallyFiniteMass T) (x : E N) (r : ℝ) :
    currentSupport (cut T h x r) ⊆ closedBall x r := by
  intro y hy
  by_contra hn
  apply hy.2 ⟨_,isClosed_closedBall.isOpen_compl⟩ hn
  intro α ha
  refine (CurrentMeasure.restriction_congr h measurableSet_ball (β := 0) ?_).trans (map_zero _)
  intro z hz
  exact image_eq_zero_of_notMem_tsupport fun ht => ha ht (ball_subset_closedBall hz)

lemma mass_add (T S : Current U m) : currentMass (T+S) ≤ currentMass T + currentMass S := by
  unfold currentMass currentMassOn
  refine iSup_le fun α => iSup_le fun ha => iSup_le fun hu => ?_
  exact (ENNReal.ofReal_add_le (p := T α) (q := S α)).trans (add_le_add
    (le_iSup_of_le α (le_iSup_of_le ha (le_iSup_of_le hu le_rfl)))
    (le_iSup_of_le α (le_iSup_of_le ha (le_iSup_of_le hu le_rfl))))

lemma boundary_subsequence (S : ℕ → Current U m) (h : ∀ i, IsLocallyNormal (S i))
    (hb : bounded S) (hd : bounded (fun i => currentBoundary (S i))) (x : E N) :
    ∀ᵐ r ∂(volume : Measure ℝ), 0 < r → closedBall x r ⊆ U →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (⨆ i, currentMass (currentBoundary (cut (S (ψ i)) (h (ψ i)).1 x r))) < ∞ := by
  let g := fun i t => sliceMassOn (S i) (h i) (radial U x) (lip U x) t U
  have hm : ∀ i, Measurable (g i) := fun i => NormalSlice.measurableMass _ _ _ _ _
  have a : ∀ q : ℚ, ∀ᵐ r ∂(volume : Measure ℝ), closedBall x (q:ℝ) ⊆ U → r < (q:ℝ) →
      liminf (fun i => g i r) atTop < ∞ := by
    intro q
    by_cases hq : closedBall x (q:ℝ) ⊆ U
    · have hf : (∫⁻ t in Iio (q:ℝ), liminf (fun i => g i t) atTop) < ∞ := by
        refine (lintegral_liminf_le hm).trans_lt (lt_of_le_of_lt ?_
          (bound_ball S (fun i => (h i).1) hb x hq))
        refine liminf_le_of_le (h := ?_)
        intro b hb'
        obtain ⟨i,hi⟩ := hb'.exists
        exact hi.trans (le_iSup_of_le i (radial_bound _ (h i) x _ isOpen_Iio))
      exact ((ae_restrict_iff' measurableSet_Iio).mp
        (ae_lt_top (Measurable.liminf hm) hf.ne)).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ hs => (hq hs).elim
  filter_upwards [ae_all_iff.mpr a] with r hr
  intro hp hs
  obtain ⟨q,hl,hq⟩ := enlarge hp hs
  obtain ⟨b,hb',hfin⟩ := exists_between (hr q hq hl)
  obtain ⟨ψ,hψ,hg⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hb'))
  refine ⟨ψ,hψ,lt_of_le_of_lt (iSup_le fun i => ?_) (ENNReal.add_lt_top.mpr
    ⟨hfin,uniform_cuts _ (fun i => (h i).2) hd x hs⟩)⟩
  rw [← sub_add_cancel (currentBoundary _) (cut (currentBoundary (S (ψ i))) (h (ψ i)).2 x r),
    ← slice_eq _ (h (ψ i)) x hs]
  exact (mass_add _ _).trans (add_le_add (hg i).le (le_iSup_of_le (ψ i) le_rfl))

lemma local_bound (S : ℕ → Current U m) (h : ∀ i, HasLocallyFiniteMass (S i))
    (hb : bounded S) (K : Set ↥U) (hc : IsCompact K) :
    (⨆ i, currentMeasure (S i) (h i) K) < ∞ := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between (hc.image continuous_subtype_val)
    U.isOpen (show Subtype.val '' K ⊆ U from by rintro _ ⟨y,_,rfl⟩; exact y.property)
  let V : Opens (E N) := ⟨interior L,isOpen_interior⟩
  have hs := closure_minimal (interior_subset (s := L)) hL.isClosed
  refine lt_of_le_of_lt (iSup_le fun i => ?_)
    (hb V (hL.of_isClosed_subset isClosed_closure hs) (hs.trans hLU))
  refine le_iSup_of_le i ?_
  rw [(CurrentMeasure.representation _ (h i)).2.2]
  exact measure_mono (image_subset_iff.mp hKL)

lemma radon (T : Current U m) (h : HasLocallyFiniteMass T) : IsRadon (currentMeasure T h) := by
  obtain ⟨ν,hν⟩ := (CurrentMeasure.representation T h).1.exists
  rw [(CurrentMeasure.representation T h).2.1 ν hν]
  exact hν.1

lemma domination (S : ℕ → Current U m) (T : Current U m)
    (h : ∀ i, HasLocallyFiniteMass (S i)) (ht : HasLocallyFiniteMass T)
    (hw : currentWeaklyConverges atTop S T) (ν : Measure ↥U) (hr : IsRadon ν)
    (hc : ∀ K : Set ↥U, IsCompact K →
      limsup (fun i => currentMeasure (S i) (h i) K) atTop ≤ ν K) :
    currentMeasure T ht ≤ ν := by
  have := hr.2.2.1
  apply Measure.le_iff'.mpr
  intro A
  by_contra! ha
  obtain ⟨O,haO,hO,hlt⟩ := A.exists_isOpen_lt_of_lt _ ha
  let V : Opens (E N) := ⟨_,U.isOpen.isOpenMap_subtype_val _ hO⟩
  have e : Subtype.val ⁻¹' (V : Set (E N)) = O :=
    preimage_image_eq _ Subtype.val_injective
  apply hlt.not_ge
  refine (measure_mono haO).trans ?_
  rw [← e, ← (CurrentMeasure.representation T ht).2.2]
  unfold currentMassOn
  refine iSup_le fun α => iSup_le fun hs => iSup_le fun hu => ?_
  obtain ⟨K,hK,hα,hKV⟩ := exists_compact_between α.hasCompactSupport V.isOpen hs
  have hk : K ⊆ U := hKV.trans (by rintro _ ⟨z,_,rfl⟩; exact z.property)
  let W : Opens (E N) := ⟨interior K,isOpen_interior⟩
  refine (ENNReal.tendsto_ofReal (hw α)).limsup_eq.ge.trans
    ((limsup_le_limsup (Eventually.of_forall fun i => ?_)).trans
      ((hc _ (compactPre hK hk)).trans (measure_mono (preimage_mono hKV))))
  refine le_trans (b := currentMassOn (S i) W)
    (le_iSup_of_le α (le_iSup_of_le hα (le_iSup_of_le hu le_rfl))) ?_
  rw [(CurrentMeasure.representation _ (h i)).2.2]
  exact measure_mono (preimage_mono interior_subset)

open scoped ContDiff
lemma shell_error (T : Current U m) (h : HasLocallyFiniteMass T) (x : E N) (r : ℝ)
    (α β : TestForm U m) (K : Set ↥U) (hk : IsCompact K)
    (he : ∀ y : U, y ∉ K → (ball x r).indicator (⇑α) y = β y)
    (C : ℝ) (hc : ∀ y, ‖α y‖ ≤ C) (hb : ∀ y, ‖β y‖ ≤ C) :
    dist (cut T h x r α) (T β) ≤ (C+C) * (currentMeasure T h).real K := by
  obtain ⟨hl,τ,hn,hτ⟩ := polar T h
  let g := fun y : U => (Subtype.val ⁻¹' ball x r).indicator (fun z : U => τ z (α z)) y - τ y (β y)
  have hi := ((hτ α).2.1.indicator (s := Subtype.val ⁻¹' ball x r) (measurableSet_ball.preimage measurable_subtype_coe))
  rw [dist_eq_norm, cut, (hτ α).2.2.2, (hτ β).2.2.1, ← integral_indicator
    (measurableSet_ball.preimage measurable_subtype_coe), ← integral_sub hi (hτ β).2.1]
  have eg : K.indicator g = g := by
    funext y
    by_cases hy : y ∈ K
    · exact indicator_of_mem hy _
    rw [indicator_of_notMem hy]
    unfold g
    rw [← he y hy]
    by_cases hz : (y : E N) ∈ ball x r <;> simp [hz]
  change ‖∫ y, g y ∂currentMeasure T h‖ ≤ _
  rw [← eg,integral_indicator hk.isClosed.measurableSet]
  apply norm_setIntegral_le_of_norm_le_const_ae hk.measure_lt_top
  filter_upwards [ae_restrict_of_ae hn] with y hy
  apply (norm_sub_le _ _).trans
  have aux (a : Covector N m) (ha : ‖a‖ ≤ C) : ‖τ y a‖ ≤ C :=
    (τ y).le_opNorm a |>.trans (by simpa [hy] using ha)
  refine add_le_add ?_ (aux _ (hb _))
  by_cases hz : y ∈ Subtype.val ⁻¹' ball x r
  · rw [indicator_of_mem hz]
    exact aux _ (hc _)
  · rw [indicator_of_notMem hz,norm_zero]
    exact (norm_nonneg _).trans (hc x)

set_option maxHeartbeats 400000 in
lemma shell (S : ℕ → Current U m) (T : Current U m)
    (h : ∀ i, HasLocallyFiniteMass (S i)) (ht : HasLocallyFiniteMass T)
    (hw : currentWeaklyConverges atTop S T) (ν : Measure ↥U) (hr : IsRadon ν)
    (hc : ∀ K : Set ↥U, IsCompact K →
      limsup (fun i => currentMeasure (S i) (h i) K) atTop ≤ ν K)
    (hd : currentMeasure T ht ≤ ν) (x : E N) (r : ℝ)
    (hs : closedBall x r ⊆ U) (hz : ν (Subtype.val ⁻¹' sphere x r) = 0) :
    currentWeaklyConverges atTop (fun i => cut (S i) (h i) x r) (cut T ht x r) := by
  have := hr.2.2.1
  intro α
  obtain ⟨C,hC⟩ := α.hasCompactSupport.exists_bound_of_continuous α.continuous
  have hn := (norm_nonneg _).trans (hC x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 3 / (C+C+1)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨O,hO,ho,ho'⟩ := Set.exists_isOpen_lt_of_lt _ _
    (hz.trans_lt (ENNReal.ofReal_pos.mpr hp))
  let L := closedBall x r \ (Subtype.val '' O)
  have hL : IsClosed L := isClosed_closedBall.sdiff (U.isOpen.isOpenMap_subtype_val _ ho)
  have hl : L ⊆ ball x r := by
    intro y hy
    refine lt_of_le_of_ne (mem_closedBall.mp hy.1) fun e => hy.2 ?_
    exact ⟨⟨y,hs hy.1⟩, hO e,rfl⟩
  obtain ⟨D,hD,hLD,hDb⟩ := exists_compact_between ((isCompact_closedBall x r).of_isClosed_subset hL sdiff_subset) isOpen_ball hl
  obtain ⟨f,hf,hb,hf',he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_ball hD.isClosed hDb
  let β : TestForm U m := ⟨f • ⇑α,hf.smul α.contDiff,
    α.hasCompactSupport.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right f α)),
    (tsupport_smul_subset_right f α).trans α.tsupport_subset⟩
  have hβ (y) : ‖β y‖ ≤ C := by
    change ‖f y • α y‖ ≤ C
    have b := hb (mem_range_self y)
    rw [norm_smul,Real.norm_eq_abs, abs_of_nonneg b.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.2).trans (hC y)
  let K := (Subtype.val ⁻¹' closedBall x r : Set ↥U) \ (Subtype.val ⁻¹' interior D)
  have hk : IsCompact K := (compactPre (isCompact_closedBall _ _) hs).diff
    (isOpen_interior.preimage continuous_subtype_val)
  have heq : ∀ y : U, y ∉ K → (ball x r).indicator (⇑α) y = β y := by
    intro y hy
    change _ = f y • α y
    by_cases hy' : (y : E N) ∈ ball x r
    · have yl : (y : E N) ∈ interior D := by
        by_contra hy''
        change ¬ ((y : E N) ∈ closedBall x r ∧ (y : E N) ∉ interior D) at hy
        exact hy ⟨mem_closedBall.mpr (mem_ball.mp hy').le,hy''⟩
      rw [indicator_of_mem hy',(he y).mp (interior_subset yl),one_smul]
    · have ef : f y = 0 := Function.notMem_support.mp (by rwa [hf'])
      rw [indicator_of_notMem hy',ef,zero_smul]
  have aux (R : Current U m) (hR : HasLocallyFiniteMass R)
      (hm : currentMeasure R hR K < ENNReal.ofReal δ) :
      dist (cut R hR x r α) (R β) < ε / 3 := by
    refine (shell_error R hR x r α β K hk heq C hC hβ).trans_lt ?_
    have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.le
    rw [ENNReal.toReal_ofReal hp.le] at hm'
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm' (add_nonneg hn hn))
    exact (mul_lt_mul_of_pos_right (lt_add_one (C+C)) hp).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hν : ν K < ENNReal.ofReal δ := by
    refine lt_of_le_of_lt (measure_mono ?_) ho'
    intro y hy
    by_contra hyO
    apply hy.2
    refine hLD ⟨hy.1,?_⟩
    rintro ⟨z,hz,ez⟩
    exact hyO ((Subtype.ext ez : z = y) ▸ hz)
  have hv := eventually_lt_of_limsup_lt ((hc K hk).trans_lt hν)
  filter_upwards [hv,Metric.tendsto_nhds.mp (hw β) (ε/3) (by positivity)] with i hi hβ'
  have h1 := aux _ (h i) hi
  have h2 := aux T ht ((hd K).trans_lt hν)
  exact (dist_triangle4 _ (S i β) (T β) _).trans_lt (by rw [dist_comm (T β)]; linarith)

theorem extraction : extractionSpec := by
  intro N U m S T h ht hb hw
  have := U.isOpen.locallyCompactSpace
  obtain ⟨φ,ν,hφ,hr,hv,_,hc⟩ := positiveRadonCompactness
    (fun i => currentMeasure (S i) (h i)) (fun i => radon _ _) (local_bound S h hb)
  have hw' : currentWeaklyConverges atTop (S ∘ φ) T :=
    fun α => (hw α).comp hφ.tendsto_atTop
  have hd := domination (S ∘ φ) T (fun i => h (φ i)) ht hw' ν hr hc
  refine ⟨φ,ν,hφ,hr,hv,hd,fun x => ?_⟩
  have := hr.2.1
  have hz := (Measure.countable_meas_level_set_pos (μ := ν)
    (lip U x).continuous.measurable).measure_zero (volume : Measure ℝ)
  filter_upwards [show ∀ᵐ r ∂(volume : Measure ℝ), ¬ 0 < ν {y | radial U x y = r} from ae_iff.mpr (by simpa only [not_not] using hz)] with r hr'
  intro _ hs
  have he : ν (Subtype.val ⁻¹' sphere x r) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hr')
  exact ⟨he,shell _ _ _ _ hw' ν hr hc hd x r hs he⟩

open private rectSubset from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_TANGENT_COMPATIBILITY
lemma carrier_open {V : Opens (E N)} {W M : Set (E N)} {θ : E N → ℝ}
    {ξ : E N → ExteriorVector N m} (h : OrientedCarrier true U m M θ ξ)
    (hw : IsOpen W) (hc : IsCompact (closure W)) (hs : closure W ⊆ U) (hv : W ⊆ V) :
    OrientedCarrier true V m (M ∩ W) θ ξ := by
  obtain ⟨hm,hn,_,hM,hr,hi,hξ,hz,P,hP,hη⟩ := h
  have eq : (H (exteriorArity N m)).restrict (M ∩ W) =
      ((H (exteriorArity N m)).restrict M).restrict W := by
    rw [Measure.restrict_restrict hw.measurableSet,inter_comm]
  refine ⟨hm,hn,inter_subset_right.trans hv,hM.inter hw.measurableSet.nullMeasurableSet,
    rectSubset inter_subset_left hr,?_,?_,?_,P,?_,?_⟩
  · rw [eq]
    exact ((hi.integrableOn_compact_subset hs hc).mono_set subset_closure).locallyIntegrable.locallyIntegrableOn _
  · rw [eq]; exact hξ.restrict
  · intro _
    rw [eq]
    exact ae_restrict_of_ae (hz rfl)
  · simp only [ite_true,eq] at hP ⊢
    filter_upwards [ae_restrict_of_ae hP,ae_restrict_mem hw.measurableSet] with x hx hxW
    obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp hw x hxW
    have he : ∀ᶠ r : ℝ in 𝓝[>] 0, M ∩ W ∩ ball x r = M ∩ ball x r := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with r hr'
      rw [inter_assoc,inter_eq_self_of_subset_right ((ball_subset_ball (show r < δ from hr').le).trans hb)]
    refine ⟨?_,fun a ha => (hx.2 a ha).congr' ?_⟩
    · have ed : setDensityRatio (exteriorArity N m) (M ∩ W) x =ᶠ[𝓝[>] 0]
          setDensityRatio (exteriorArity N m) M x := by
        filter_upwards [he] with r er
        unfold setDensityRatio
        rw [er]
      unfold setUpperDensity
      rw [limsup_congr ed]
      exact hx.1
    · filter_upwards [he] with r er
      rw [er]
  · rw [eq]; exact ae_restrict_of_ae hη

def times (α : TestForm U m) (f : E N → ℝ) (hf : ContDiff ℝ ∞ f) : TestForm U m :=
  ⟨f • ⇑α,hf.smul α.contDiff,
    α.hasCompactSupport.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right f α)),
    (tsupport_smul_subset_right f α).trans α.tsupport_subset⟩

lemma smooth_cut_limit (T : Current U m) (h : HasLocallyFiniteMass T)
    (α : TestForm U m) {W : Set (E N)} (hw : IsOpen W)
    (g : ℕ → E N → ℝ) (hg : ∀ n, ContDiff ℝ ∞ (g n))
    (hb : ∀ n y, |g n y| ≤ 1)
    (hl : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (W.indicator (fun _ => (1:ℝ)) y))) :
    Tendsto (fun n => T (times α (g n) (hg n))) atTop
      (𝓝 (restrictCurrent T h W hw.measurableSet α)) := by
  obtain ⟨_,τ,_,hτ⟩ := polar T h
  simp_rw [(hτ α).2.2.2, fun n => (hτ (times α (g n) (hg n))).2.2.1]
  rw [← integral_indicator (hw.measurableSet.preimage measurable_subtype_coe)]
  apply tendsto_integral_of_dominated_convergence (fun y : U => ‖τ y (α y)‖)
    (fun n => (hτ _).2.1.aestronglyMeasurable) (hτ α).2.1.norm
  · intro n
    filter_upwards with y
    change ‖τ y (g n y • α y)‖ ≤ _
    rw [map_smul, norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n y)
  · filter_upwards with y
    change Tendsto (fun n => τ y (g n y • α y)) _ _
    simp_rw [map_smul,smul_eq_mul]
    by_cases hy : (y : E N) ∈ W <;> simpa [hy] using (hl y).mul_const (τ y (α y))

lemma transfer {V : Opens (E N)} {W : Set (E N)} (hw : IsOpen W)
    (T : Current U m) (h : HasLocallyFiniteMass T)
    (R : Current V m) (hr : HasLocallyFiniteMass R)
    (hs : ∀ᵐ y : V ∂currentMeasure R hr, (y : E N) ∈ W)
    (he : ∀ (α : TestForm U m) (β : TestForm V m),
      (∀ y, α y = β y) → (∀ y ∉ W, α y = 0) → T α = R β)
    (α : TestForm U m) (β : TestForm V m) (hab : EqOn α β W) :
    restrictCurrent T h W hw.measurableSet α = R β := by
  obtain ⟨f,hf,hb,hf',_⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hw
    isClosed_empty (empty_subset _)
  let g := fun (n : ℕ) (y : E N) => 1 - (1 - f y)^n
  have hg : ∀ n, ContDiff ℝ ∞ (g n) := fun n =>
    contDiff_const.sub ((contDiff_const.sub hf).pow n)
  have bound (n y) : |g n y| ≤ 1 := by
    have b := hb (mem_range_self y)
    have hc : (1 - f y)^n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr b.2) (sub_le_self _ b.1)
    exact abs_le.mpr ⟨by unfold g; linarith,sub_le_self _ (pow_nonneg (sub_nonneg.mpr b.2) _)⟩
  have out (n) (y) (hy : y ∉ W) : g n y = 0 := by
    have e : f y = 0 := Function.notMem_support.mp (by rwa [hf'])
    simp [g,e]
  have hl (y) : Tendsto (fun n => g n y) atTop (𝓝 (W.indicator (fun _ => (1:ℝ)) y)) := by
    by_cases hy : y ∈ W
    · have b := hb (mem_range_self y)
      have hn : f y ≠ 0 := Function.mem_support.mp (by rwa [hf'])
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr b.2)
        (sub_lt_self (1:ℝ) (lt_of_le_of_ne b.1 hn.symm))
      simpa [hy,g] using ht.const_sub (1:ℝ)
    · simpa [hy,out _ _ hy] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
  have a := smooth_cut_limit T h α hw g hg bound hl
  have b := smooth_cut_limit R hr β hw g hg bound hl
  obtain ⟨_,τ,_,hτ⟩ := polar R hr
  rw [(hτ β).2.2.2,Measure.restrict_eq_self_of_ae_mem (s := Subtype.val ⁻¹' W) hs,← (hτ β).2.2.1] at b
  apply tendsto_nhds_unique a
  refine b.congr' (Eventually.of_forall fun n => (he (times α (g n) (hg n)) (times β (g n) (hg n)) ?_ ?_).symm)
  · intro y
    change g n y • α y = g n y • β y
    by_cases hy : y ∈ W
    · rw [hab hy]
    · rw [out n y hy,zero_smul,zero_smul]
  · intro y hy
    change g n y • α y = 0
    rw [out n y hy,zero_smul]

lemma point_transfer {V : Opens (E N)} {W : Set (E N)} (hw : IsOpen W)
    (hc : IsCompact (closure W)) (hs : closure W ⊆ U) (hv : W ⊆ V)
    (T : Current U 0) (h : HasLocallyFiniteMass T) (hp : IsPointSum true T) :
    ∃ R : Current V 0, IsIntegerRectifiable R ∧
      ∀ (α : TestForm U 0) (β : TestForm V 0), EqOn α β W →
        restrictCurrent T h W hw.measurableSet α = R β := by
  classical
  obtain ⟨_,w,_,_,hw',he⟩ := hp
  simp only [ite_true] at hw'
  let v := W.indicator w
  have hfin : (Function.support v).Finite := (hw'.2 _ hc hs).subset (by
    intro y hy
    by_cases hyW : y ∈ W
    · exact ⟨subset_closure hyW,by simpa [v,hyW,Function.mem_support] using hy⟩
    · simp [v,hyW,Function.mem_support] at hy)
  let a := fun (i : ℕ) => if i = 0 then v else (0 : E N → ℝ)
  have ha (i) : Function.support (a i) ⊆ V ∧ (Function.support (a i)).Countable := by
    by_cases hi : i = 0
    · simp only [a,hi,ite_true]
      exact ⟨(show Function.support v ⊆ W from fun y hy => by
        by_contra hn; exact hy (indicator_of_notMem hn _)).trans hv,hfin.countable⟩
    · simp [a,hi]
  have hz : true = true → ∀ i y, ∃ z : ℤ, a i y = z := by
    intro _ i y
    by_cases hi : i = 0
    · by_cases hy : y ∈ W
      · simpa [a,hi,v,hy] using hw'.1 y
      · exact ⟨0,by simp [a,hi,v,hy]⟩
    · exact ⟨0,by simp [a,hi]⟩
  have hb (K : Set (E N)) (_ : IsCompact K) (_ : K ⊆ V) :
      (∑' i, ∑' x : K, ENNReal.ofReal |a i x|) < ⊤ := by
    rw [tsum_eq_single 0 (fun i hi => by simp [a,hi])]
    have hf := hfin.preimage (Subtype.val_injective.injOn (s := (Subtype.val : K → E N) ⁻¹' Function.support v))
    rw [tsum_eq_sum (s := hf.toFinset) (by
      intro x hx
      have hh : v x = 0 := by simpa [Function.mem_support] using hx
      simp [a,hh])]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  obtain ⟨u,R,hu,hR,hact,hr,hm⟩ := OrientedSuperposition.points a ha hz hb
  have eu (y) : u y = v y := by
    rw [← (hu y).tsum_eq,tsum_eq_single 0 (fun i hi => by simp [a,hi])]
    simp [a]
  refine ⟨R,.inr (.inl hR),transfer hw T h R hr ?_ ?_⟩
  · rw [ae_iff]
    change currentMeasure R hr (Subtype.val ⁻¹' Wᶜ) = 0
    rw [← Measure.map_apply measurable_subtype_coe hw.measurableSet.compl,hm,
      Measure.sum_apply _ hw.measurableSet.compl,ENNReal.tsum_eq_zero]
    intro y
    by_cases hy : y ∈ W <;> simp [Measure.smul_apply,Measure.dirac_apply' _ hw.measurableSet.compl,
      eu,v,hy]
  · intro α β e ha'
    refine (he α).unique ?_
    have hh := (hact β).1
    convert hh using 1
    funext y
    rw [eu,← e]
    by_cases hy : y ∈ W
    · simp [v,hy]
    · simp [v,hy,ha' y hy]

lemma integer_transfer {V : Opens (E N)} {W : Set (E N)} (hw : IsOpen W)
    (hc : IsCompact (closure W)) (hs : closure W ⊆ U) (hv : W ⊆ V)
    (T : Current U m) (h : HasLocallyFiniteMass T) (hp : IsIntegerRectifiable T) :
    ∃ R : Current V m, IsIntegerRectifiable R ∧
      ∀ (α : TestForm U m) (β : TestForm V m), EqOn α β W →
        restrictCurrent T h W hw.measurableSet α = R β := by
  rcases hp with hz | hp | ⟨M,θ,ξ,hcar,rfl⟩
  · exact ⟨0,.inl rfl,fun α _ _ => by rw [restrictZero T h hz]; rfl⟩
  · obtain rfl := hp.1
    exact point_transfer hw hc hs hv T h hp
  have hb := carrier_open hcar hw hc hs hv
  obtain ⟨hr,hm⟩ := OrientedSuperposition.mass hb
  refine ⟨_,.inr (.inr ⟨_,_,_,hb,rfl⟩),transfer hw _ h _ hr ?_ ?_⟩
  · rw [ae_iff]
    change currentMeasure _ hr (Subtype.val ⁻¹' Wᶜ) = 0
    rw [← Measure.map_apply measurable_subtype_coe hw.measurableSet.compl,hm,
      orientedMassMeasure,withDensity_apply _ hw.measurableSet.compl,
      Measure.restrict_restrict hw.measurableSet.compl,
      show Wᶜ ∩ (M ∩ W) = ∅ by ext; simp; tauto,Measure.restrict_empty,lintegral_zero_measure]
  · intro α β e ha
    rw [orientedCurrent_apply hcar,orientedCurrent_apply hb,inter_comm M W,
      ← Measure.restrict_restrict hw.measurableSet]
    simp_rw [← e]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [ha y hy]).symm

lemma integer_cut (T : Current U m) (h : HasLocallyFiniteMass T) (hp : IsIntegerRectifiable T)
    (x : E N) {r : ℝ} (hs : closedBall x r ⊆ U) : IsIntegerRectifiable (cut T h x r) := by
  obtain ⟨R,hr,he⟩ := integer_transfer isOpen_ball
    ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans hs) (ball_subset_closedBall.trans hs) T h hp
  rwa [show cut T h x r = R from ContinuousLinearMap.ext fun α => he α α (fun _ _ => rfl)]

lemma test_extension {W : Set (E N)} (hc : IsCompact (closure W)) (hs : closure W ⊆ U)
    (β : TestForm (⊤ : Opens (E N)) m) :
    ∃ α : TestForm U m, EqOn α β W ∧ ∀ y, comass (α y) ≤ comass (β y) := by
  obtain ⟨L,hL,hWL,hLU⟩ := exists_compact_between hc U.isOpen hs
  obtain ⟨f,hf,hb,hs',he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hc.isClosed hWL
  have sub : tsupport f ⊆ U := by
    rw [tsupport,hs']
    exact (closure_minimal interior_subset hL.isClosed).trans hLU
  refine ⟨⟨f • ⇑β,hf.smul β.contDiff,β.hasCompactSupport.mono'
    ((subset_tsupport _).trans (tsupport_smul_subset_right f β)),
    (tsupport_smul_subset_left f β).trans sub⟩,?_,?_⟩
  · intro y hy
    change f y • β y = _
    rw [(he y).mp (subset_closure hy),one_smul]
  · intro y
    have b := hb (mem_range_self y)
    rw [comass_eq_norm,comass_eq_norm]
    change ‖f y • β y‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.1]
    exact mul_le_of_le_one_left (norm_nonneg _) b.2

lemma mass_transfer {W : Set (E N)} (hc : IsCompact (closure W)) (hs : closure W ⊆ U)
    (T : Current U m) (R : Current (⊤ : Opens (E N)) m)
    (he : ∀ (α : TestForm U m) (β : TestForm (⊤ : Opens (E N)) m), EqOn α β W → T α = R β) :
    currentMass R = currentMass T := by
  unfold currentMass currentMassOn
  apply le_antisymm
  · refine iSup_le fun β => iSup_le fun _ => iSup_le fun hb => ?_
    obtain ⟨α,ha,hu⟩ := test_extension hc hs β
    rw [← he α β ha]
    exact le_iSup_of_le α (le_iSup_of_le α.tsupport_subset
      (le_iSup_of_le (fun y => (hu y).trans (hb y)) le_rfl))
  · refine iSup_le fun α => iSup_le fun _ => iSup_le fun ha => ?_
    let β : TestForm (⊤ : Opens (E N)) m :=
      ⟨α,α.contDiff,α.hasCompactSupport,subset_univ _⟩
    rw [he α β (fun _ _ => rfl)]
    exact le_iSup_of_le β (le_iSup_of_le β.tsupport_subset (le_iSup_of_le ha le_rfl))

lemma finite_local (T : Current U m) (h : currentMass T < ⊤) : HasLocallyFiniteMass T := by
  intro V _ _
  refine lt_of_le_of_lt ?_ h
  unfold currentMass currentMassOn
  exact iSup_le fun α => iSup_le fun _ => iSup_le fun ha => le_iSup_of_le α
    (le_iSup_of_le α.tsupport_subset (le_iSup_of_le ha le_rfl))

lemma derivative_agree {V : Opens (E N)} {W : Set (E N)} (hw : IsOpen W)
    {i j : ℤ} (e : i+1 = j) (α : TestForm U i) (β : TestForm V i) (he : EqOn α β W) :
    EqOn ((Eq.mp (congrArg (fun k => TestForm U i →L[ℝ] TestForm U k) e) (formD U i)) α)
      ((Eq.mp (congrArg (fun k => TestForm V i →L[ℝ] TestForm V k) e) (formD V i)) β) W := by
  subst j
  intro y hy
  change formD U i α y = formD V i β y
  cases i with
  | negSucc _ => rfl
  | ofNat n =>
    have eq : (⇑α) =ᶠ[𝓝 y] ⇑β := Filter.mem_of_superset (hw.mem_nhds hy) fun _ hz => he hz
    change formD U (n:ℤ) α y = formD V (n:ℤ) β y
    rw [formD_apply,formD_apply]
    unfold extDeriv
    exact congrArg (ContinuousAlternatingMap.alternatizeUncurryFin (n := n)) (eq.fderiv_eq (𝕜 := ℝ))

lemma restriction_full (T : Current U m) (h : HasLocallyFiniteMass T)
    {W : Set (E N)} (hw : MeasurableSet W) (hs : currentSupport T ⊆ W) :
    restrictCurrent T h W hw = T := by
  rw [CurrentMeasure.support T h] at hs
  have ha : ∀ᵐ y ∂currentMeasure T h, y ∈ Subtype.val ⁻¹' W :=
    (show ∀ᵐ y ∂currentMeasure T h, y ∈ (currentMeasure T h).support from Measure.support_mem_ae).mono
      fun _ hy => hs (mem_image_of_mem _ hy)
  obtain ⟨_,_,_,hτ⟩ := polar T h
  apply ContinuousLinearMap.ext
  intro α
  rw [(hτ α).2.2.2,Measure.restrict_eq_self_of_ae_mem ha,(hτ α).2.2.1]

theorem extension : extensionSpec := by
  intro N U m T K h hk hs ht
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hk U.isOpen hs
  let W := interior L
  have hw : IsOpen W := isOpen_interior
  have sub : closure W ⊆ L := closure_minimal interior_subset hL.isClosed
  have hc := hL.of_isClosed_subset isClosed_closure sub
  have hu := sub.trans hLU
  have hv : W ⊆ ((⊤ : Opens (E N)) : Set (E N)) := subset_univ _
  obtain ⟨R,hr,he⟩ := integer_transfer hw hc hu hv T h.1.1.1 h.1.2.1
  obtain ⟨B,hb,he'⟩ := integer_transfer hw hc hu hv _ h.1.1.2 h.1.2.2
  rw [restriction_full T _ _ (ht.trans hKL)] at he
  rw [restriction_full _ _ _ ((CurrentMeasure.boundarySupport T).trans (ht.trans hKL))] at he'
  have eq : B = currentBoundary R := by
    apply ContinuousLinearMap.ext
    intro β
    obtain ⟨α,ha,_⟩ := test_extension hc hu β
    rw [← he' α β ha]
    exact he _ _ (derivative_agree hw (sub_add_cancel m 1) α β ha)
  subst B
  have a := mass_transfer hc hu T R he
  have b := mass_transfer hc hu _ _ he'
  have hm : IsNormalCurrent R := ⟨a.trans_lt h.2.1,b.trans_lt h.2.2⟩
  refine ⟨R,⟨⟨⟨finite_local _ hm.1,finite_local _ hm.2⟩,hr,hb⟩,hm⟩,?_,a,b,
    fun α β e => (he α β fun y _ => e y).symm⟩
  intro y hy
  by_contra hn
  apply hy.2 ⟨_,hk.isClosed.isOpen_compl⟩ hn
  intro β hβ
  obtain ⟨α,ha,_⟩ := test_extension hc hu β
  rw [← he α β ha,← restriction_full T h.1.1.1 hk.measurableSet ht]
  refine (CurrentMeasure.restriction_congr _ _ (β := 0) ?_).trans (map_zero _)
  intro z hz
  rw [ha (hKL hz)]
  exact image_eq_zero_of_notMem_tsupport fun h' => hβ h' hz

lemma point_add (T R : Current U m) (h : IsPointSum true T) (g : IsPointSum true R) :
    IsPointSum true (T+R) := by
  obtain ⟨hm,v,hv,hvc,hz,he⟩ := h
  obtain ⟨_,w,hw,hwc,hy,hf⟩ := g
  simp only [ite_true] at hz hy
  have hs : Function.support (v+w) ⊆ Function.support v ∪ Function.support w := by
    intro x hx
    by_contra! hn
    simp only [mem_union,not_or] at hn
    exact hx (by simp [Function.notMem_support.mp hn.1,Function.notMem_support.mp hn.2])
  refine ⟨hm,v+w,hs.trans (union_subset hv hw),(hvc.union hwc).mono hs,?_,?_⟩
  · simp only [ite_true]
    refine ⟨fun x => ?_,fun K hK hKU => ?_⟩
    · obtain ⟨i,hi⟩ := hz.1 x
      obtain ⟨j,hj⟩ := hy.1 x
      exact ⟨i+j,by simp [hi,hj]⟩
    · refine ((hz.2 K hK hKU).union (hy.2 K hK hKU)).subset ?_
      rw [← inter_union_distrib_left]
      exact inter_subset_inter_right K hs
  · intro α
    simpa only [Pi.add_apply,add_mul,ContinuousLinearMap.add_apply] using (he α).add (hf α)

set_option maxHeartbeats 600000 in
lemma carrier_add {A B : Set (E N)} {v w : E N → ℝ} {ξ η : E N → ExteriorVector N m}
    (h : OrientedCarrier true U m A v ξ) (g : OrientedCarrier true U m B w η) :
    IsIntegerRectifiable (orientedCurrent U m A v ξ + orientedCurrent U m B w η) := by
  classical
  let M := fun i : ℕ => if i = 0 then A else if i = 1 then B else ∅
  let θ := fun i : ℕ => if i = 1 then w else v
  let ζ := fun i : ℕ => if i = 1 then η else ξ
  have hc (i) : OrientedCarrier true U m (M i) (θ i) (ζ i) := by
    by_cases hi : i = 0
    · simpa [M,θ,ζ,hi] using h
    by_cases hj : i = 1
    · simpa [M,θ,ζ,hj] using g
    simpa [M,θ,ζ,hi,hj] using carrier_open (V := U) h isOpen_empty
      (by simp) (by simp) (empty_subset _)
  have hf (K : Set (E N)) (hk : IsCompact K) (hu : K ⊆ U) :
      (∑' i, orientedMassMeasure (exteriorArity N m) (M i) (θ i) K) < ⊤ := by
    rw [tsum_eq_sum (s := {0,1}) (by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [M,hi.1,hi.2,orientedMassMeasure])]
    refine ENNReal.sum_lt_top.mpr fun i _ => ?_
    obtain ⟨ht,he⟩ := OrientedSuperposition.mass (hc i)
    have := (radon _ ht).2.1
    rw [← he,Measure.map_apply measurable_subtype_coe hk.measurableSet]
    exact (compactPre hk hu).measure_lt_top
  obtain ⟨C,u,σ,hu,_,_,_,he⟩ := OrientedSuperposition.superposition M θ ζ hc hf
  refine .inr (.inr ⟨C,u,σ,hu,ContinuousLinearMap.ext fun α => ?_⟩)
  rw [← (he α).tsum_eq,tsum_eq_sum (s := {0,1}) (by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    rw [orientedCurrent_apply (hc i)]
    simp [M,hi.1,hi.2])]
  simp [M,θ,ζ]

lemma integer_add (T R : Current U m) (h : IsIntegerRectifiable T) (g : IsIntegerRectifiable R) :
    IsIntegerRectifiable (T+R) := by
  rcases h with rfl | hp | ⟨A,v,ξ,ha,rfl⟩
  · simpa using g
  · rcases g with rfl | hq | ⟨B,w,η,hb,rfl⟩
    · simpa using (show IsIntegerRectifiable T from .inr (.inl hp))
    · exact .inr (.inl (point_add _ _ hp hq))
    · have := hp.1
      have := hb.1
      omega
  · rcases g with rfl | hq | ⟨B,w,η,hb,rfl⟩
    · rw [add_zero]; exact .inr (.inr ⟨_,_,_,ha,rfl⟩)
    · have := hq.1
      have := ha.1
      omega
    · exact carrier_add ha hb

lemma compact_mass (T : Current U m) (h : HasLocallyFiniteMass T) {K : Set (E N)}
    (hc : IsCompact K) (hu : K ⊆ U) (hs : currentSupport T ⊆ K) :
    currentMass T < ⊤ := by
  have := (radon T h).2.1
  rw [currentMass,(CurrentMeasure.representation T h).2.2]
  rw [CurrentMeasure.support T h] at hs
  have ha : ∀ᵐ y ∂currentMeasure T h, y ∈ Subtype.val ⁻¹' K :=
    (show ∀ᵐ y ∂currentMeasure T h, y ∈ (currentMeasure T h).support from Measure.support_mem_ae).mono
      fun _ hy => hs (mem_image_of_mem _ hy)
  exact (measure_mono_ae (ha.mono fun _ hy _ => hy)).trans_lt (compactPre hc hu).measure_lt_top

lemma integral_ae (T : Current U m) (h : IsLocallyIntegral T) (x : E N) :
    ∀ᵐ r ∂(volume : Measure ℝ), closedBall x r ⊆ U → IsIntegralCurrent (cut T h.1.1 x r) := by
  have a : ∀ᵐ r ∂(volume : Measure ℝ), closedBall x r ⊆ U →
      HasLocallyFiniteMass (currentBoundary (cut T h.1.1 x r)) ∧
      IsIntegerRectifiable (currentBoundary (cut T h.1.1 x r)) := by
    by_cases hm : 1 ≤ m
    · filter_upwards [NormalSlice.normal hm T h.1 _ (lip U x),
        IntegerSlice.integer hm T h.1 _ (lip U x) h.2.1] with r hn hi
      intro hs
      rw [slice_eq _ _ _ hs] at hi
      have hn' := hn.2
      simp only [sub_eq x hs] at hn'
      refine ⟨hn'.2,?_⟩
      have hb := integer_cut _ h.1.2 h.2.2 x hs
      simpa only [sub_add_cancel] using integer_add _ _ hi hb
    · have := current_outside (U := U) (m := m-1) (.inl (by omega))
      refine Eventually.of_forall fun r _ => ?_
      rw [Subsingleton.elim (currentBoundary _) 0]
      exact ⟨finite_local _ (by simp [currentMass,currentMassOn]),.inl rfl⟩
  filter_upwards [a] with r hr
  intro hs
  have hf := (CurrentMeasure.restriction T h.1.1 (ball x r) measurableSet_ball).2.choose
  have hu := cut_support T h.1.1 x r
  exact ⟨⟨⟨hf,(hr hs).1⟩,integer_cut T h.1.1 h.2.1 x hs,(hr hs).2⟩,
    compact_mass _ hf (isCompact_closedBall _ _) hs hu,
    compact_mass _ (hr hs).1 (isCompact_closedBall _ _) hs
      ((CurrentMeasure.boundarySupport _).trans hu)⟩

theorem integral : integralSpec := by
  intro N U m S h hb hd x
  filter_upwards [ae_all_iff.mpr (fun i => integral_ae (S i) (h i) x),
    boundary_subsequence S (fun i => (h i).1) hb hd x] with r hr ha
  intro hp hs
  exact ⟨fun i => ⟨hr i hs,cut_support _ _ _ _⟩,uniform_cuts _ _ hb x hs,ha hp hs⟩

end A056.GoodBallRestrictions
