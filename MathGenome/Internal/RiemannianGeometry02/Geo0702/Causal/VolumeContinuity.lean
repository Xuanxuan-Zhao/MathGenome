import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.VolumeContinuity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ClosedOrder
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.PushUp
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Flowout
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.VolumeContinuity

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
open SmoothManifolds.PathIntegrationData (Subdivision SmoothOnInterval sideAt)
open SmoothManifolds.InteriorInverse (ambientChart ambientChart_apply)
open SmoothManifolds.Flowout (ambient_euclidean_source)
open P202.MetricData (tangentStructure)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Specs.Geo0702.Causal.GlobalHyperbolicity Specs.Geo0702.Causal.VolumeContinuity
open Set MeasureTheory Filter
open MeasureTheory.Measure (IsAddHaarMeasure addHaarScalarFactor isAddLeftInvariant_eq_smul)
open scoped Topology ContDiff

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem positive_on_open [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : HasSmoothPositiveDensity S μ) {O : Set M} (ho : IsOpen O) (hne : O.Nonempty) :
    0 < μ O := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨ρ, hρ, _, hpos, hformula⟩ := hμ e he
  let A := O ∩ e.source
  let B := ambientChart e '' A
  have hA : IsOpen A := ho.inter e.open_source
  have hB : IsOpen B := (ambientChart e).isOpen_image_of_subset_source hA
    (by simpa only [ambient_euclidean_source] using (inter_subset_right : A ⊆ e.source))
  have hBne : B.Nonempty := ⟨ambientChart e p, ⟨p, ⟨hp, hpe⟩, rfl⟩⟩
  have hBpos : 0 < (volume : Measure (Euclidean n)) B := hB.measure_pos _ hBne
  have hBsupport : B ⊆ Function.support (fun x => ENNReal.ofReal (ρ x)) := by
    rintro x ⟨q, hq, rfl⟩
    exact (ENNReal.ofReal_pos.mpr (hpos _ ⟨e q, e.map_source hq.2, rfl⟩)).ne'
  apply lt_of_lt_of_le _ (measure_mono (inter_subset_left : A ⊆ O))
  rw [hformula A hA.measurableSet inter_subset_right]
  change 0 < ∫⁻ x in B, ENNReal.ofReal (ρ x)
  apply (setLIntegral_pos_iff hρ.ennreal_ofReal).2
  exact hBpos.trans_le (measure_mono (fun x hx => ⟨hBsupport hx, hx⟩))

private theorem section_volume_continuous [MeasurableSpace M] [BorelSpace M]
    [FirstCountableTopology M] (μ : Measure M) [IsFiniteMeasure μ]
    {R J : Set (M × M)} (hR : IsOpen R) (hJ : IsClosed J) (hsub : R ⊆ J)
    (hnull : ∀ p : M, μ {q | (p, q) ∈ J \ R} = 0) :
    Continuous (fun p => (μ {q | (p, q) ∈ R}).toReal) := by
  classical
  apply continuous_iff_seqContinuous.mpr
  intro ps p hps
  let A (x : M) : Set M := {q | (x, q) ∈ R}
  have hA (x : M) : MeasurableSet (A x) :=
    (hR.preimage (Continuous.prodMk_right x)).measurableSet
  let f (x : M) := (A x).indicator (fun _ => (1 : ℝ))
  have hmeas (x : M) : AEStronglyMeasurable (f x) μ :=
    (measurable_const.indicator (hA x)).aestronglyMeasurable
  have hlim : ∀ᵐ q ∂μ, Tendsto (fun i => f (ps i) q) atTop (𝓝 (f p q)) := by
    have hgood : ∀ᵐ q ∂μ, q ∉ {q | (p, q) ∈ J \ R} := ae_iff.mpr (by simpa using hnull p)
    filter_upwards [hgood] with q hq
    have hpair : Tendsto (fun i => (ps i, q)) atTop (𝓝 (p, q)) :=
      hps.prodMk_nhds tendsto_const_nhds
    apply tendsto_const_nhds.congr'
    by_cases h : (p, q) ∈ R
    · filter_upwards [hpair.eventually (hR.mem_nhds h)] with i hi
      have hi' : q ∈ A (ps i) := hi
      have h' : q ∈ A p := h
      simp [f, hi', h']
    · have hout : (p, q) ∈ Jᶜ := fun hj => hq ⟨hj, h⟩
      filter_upwards [hpair.eventually (hJ.isOpen_compl.mem_nhds hout)] with i hi
      have hi' : q ∉ A (ps i) := fun hr => hi (hsub hr)
      have h' : q ∉ A p := h
      simp [f, hi', h']
  have hbound (i : ℕ) : ∀ᵐ q ∂μ, ‖f (ps i) q‖ ≤ (fun _ : M => (1 : ℝ)) q := by
    filter_upwards [] with q
    by_cases hq : q ∈ A (ps i) <;> simp [f, hq]
  have h := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun i => hmeas (ps i)) (integrable_const _) hbound hlim
  have hint (x : M) : (∫ q, f x q ∂μ) = (μ (A x)).toReal :=
    integral_indicator_one (hA x)
  simp only [hint] at h
  exact h

open private chronological_iff_arc represents_velocity from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Chronology
open private singleSubdivision from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base

/-- A smooth line in a chart is chronologically increasing when its coordinate
velocity pulls back to the future timelike cone throughout the segment. -/
private theorem chronological_of_coordinate_curve (X : Spacetime S)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    {a b : ℝ} (hab : a < b) (l : ℝ → Euclidean n) (hl : ContDiff ℝ (⊤ : ℕ∞) l)
    (hder : ∀ t : ℝ, HasDerivAt l (deriv l t) t)
    (hmap : MapsTo l (Icc a b) (ambientChart e).target)
    (hfuture : ∀ t ∈ Icc a b,
      ∀ h : (ambientChart e).symm (l t) ∈ e.source,
        ((tangentStructure S).fiberCoordinates.equiv e he _ h).symm (deriv l t) ∈
          X.timeOrientation.future ((ambientChart e).symm (l t))) :
    Chronological X ((ambientChart e).symm (l a)) ((ambientChart e).symm (l b)) := by
  let E := ambientChart e
  let c : ℝ → M := fun t => E.symm (l t)
  have hsource (t : ℝ) (ht : t ∈ Icc a b) : c t ∈ e.source := by
    rw [← ambient_euclidean_source]
    exact E.map_target (hmap ht)
  have hcont (t : ℝ) (ht : t ∈ Icc a b) : ContinuousAt c t :=
    (E.symm.continuousAt (hmap ht)).comp hl.continuous.continuousAt
  let v (t : ℝ) (ht : t ∈ Icc a b) : TangentSpace S (c t) :=
    ((tangentStructure S).fiberCoordinates.equiv e he (c t) (hsource t ht)).symm (deriv l t)
  have hv (t : ℝ) (ht : t ∈ Icc a b) : P202.CurveData.HasVelocityAt S c t (v t ht) := by
    refine ⟨hcont t ht, e, he, hsource t ht, ?_⟩
    change HasDerivAt (fun s => E (c s))
      ((tangentStructure S).fiberCoordinates.equiv e he (c t) (hsource t ht) (v t ht)) t
    simp only [v, LinearEquiv.apply_symm_apply]
    apply (hder t).congr_of_eventuallyEq
    filter_upwards [hl.continuous.continuousAt.eventually (E.open_target.mem_nhds (hmap ht))]
      with s hs
    exact E.right_inv hs
  have hs (t : ℝ) (ht : t ∈ Icc a b) :
      CurveSmoothAt S (c t) .twoSided (fun h => c (t + h)) := by
    let k : ℝ → ℝ := fun h => t + h
    have hk : k 0 = t := add_zero t
    have hkSmooth : ContDiff ℝ (⊤ : ℕ∞) k := contDiff_const.add contDiff_id
    have hkLim : Tendsto k (𝓝 0) (𝓝 t) := by
      rw [← hk]
      exact hkSmooth.continuous.continuousAt
    refine ⟨congrArg c hk, ?_, ?_⟩
    · change ContinuousWithinAt (c ∘ k) _ 0
      apply ContinuousAt.continuousWithinAt
      change Tendsto (c ∘ k) (𝓝 0) (𝓝 (c (k 0)))
      rw [hk]
      exact (hcont t ht).tendsto.comp hkLim
    · intro d hd hcd
      let D := ambientChart d
      let j := E.symm.trans D
      have hj : ContDiffOn ℝ (⊤ : ℕ∞) j j.source :=
        SmoothManifolds.Flowout.ambient_transition_contDiff S e d he hd
      have hlt : l t ∈ j.source := by
        refine ⟨hmap ht, ?_⟩
        change c t ∈ (ambientChart d).source
        rwa [ambient_euclidean_source]
      have hopen : IsOpen ((l ∘ k) ⁻¹' j.source) :=
        j.open_source.preimage (hl.continuous.comp hkSmooth.continuous)
      refine ⟨(l ∘ k) ⁻¹' j.source, hopen, ?_, j ∘ l ∘ k,
        hj.comp (hl.comp hkSmooth).contDiffOn (fun _ hh => hh), ?_⟩
      · simpa only [mem_preimage, Function.comp_apply, hk] using hlt
      · exact Eventually.of_forall (fun _ => rfl)
  have hc : ContinuousOn c (Icc a b) := fun t ht => (hcont t ht).continuousWithinAt
  apply chronological_iff_arc.mpr
  refine ⟨a, b, c, ⟨hab, hc, singleSubdivision hab, ?_⟩, rfl, rfl⟩
  intro i hi
  have hi0 : i = 0 := by change i < 1 at hi; omega
  subst i
  change SmoothOnInterval S c a b ∧ _
  exact ⟨⟨hab.le, hc, fun t ht _ => (represents_velocity (hs t ht) (hv t ht) _).1⟩,
    fun t ht => ⟨v t ht, hfuture t ht (hsource t ht), represents_velocity (hs t ht) (hv t ht) _⟩⟩

/-- One coordinate box around each point admits timelike vertical segments.
The change of linear coordinates is kept explicit for the Fubini argument. -/
private theorem timelike_coordinate_box {m : ℕ} {S : SmoothManifold (m + 1) .euclidean M}
    (X : Spacetime S) (p : M) :
    ∃ (e : ModelChart (m + 1) .euclidean M), e ∈ S.smoothStructure.val ∧
      ∃ (L : (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] Euclidean (m + 1))
        (I : Set ℝ) (V : Set (EuclideanSpace ℝ (Fin m))),
        IsOpen I ∧ OrdConnected I ∧ IsOpen V ∧
        p ∈ (ambientChart e).source ∧ L.symm (ambientChart e p) ∈ I ×ˢ V ∧
        MapsTo L (I ×ˢ V) (ambientChart e).target ∧
        ∀ y ∈ V, ∀ a ∈ I, ∀ b ∈ I, a < b →
          Chronological X ((ambientChart e).symm (L (a, y))) ((ambientChart e).symm (L (b, y))) := by
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  let E := ambientChart e
  let K := (tangentStructure S).fiberCoordinates
  obtain ⟨T, hT⟩ := SmoothManifolds.TangentBundle.locallyTrivial S (tangentStructure S) e he
  obtain ⟨W, _, hW, _, _, _⟩ := ConeAlgebra.adaptedCoordinates X.timeOrientation p
  let L : (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] Euclidean (m + 1) :=
    (W.symm.trans (K.equiv e he p hp)).toContinuousLinearEquiv
  let w := L (1, 0)
  let : TopologicalSpace (TotalSpace S) := (tangentStructure S).topology
  let F (q : e.source) : TotalSpace S := (T.symm (q, w)).val
  have hF : Continuous F := continuous_subtype_val.comp
    (T.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hdecode (q : e.source) :
      F q = ⟨q.val, (K.equiv e he q.val q.property).symm w⟩ := by
    let z : projection S ⁻¹' e.source := ⟨⟨q.val, (K.equiv e he q.val q.property).symm w⟩, q.property⟩
    have hz : T z = (q, w) :=
      Prod.ext (Subtype.ext (hT z).1) ((hT z).2.trans (LinearEquiv.apply_symm_apply _ _))
    change (T.symm (q, w)).val = z.val
    rw [← hz, T.symm_apply_apply]
  let U : Set e.source := {q | (F q).2 ∈ X.timeOrientation.future (F q).1}
  have hU : IsOpen U := X.timeOrientation.open_future.preimage hF
  have hpU : (⟨p, hp⟩ : e.source) ∈ U := by
    change (F ⟨p, hp⟩).2 ∈ X.timeOrientation.future (F ⟨p, hp⟩).1
    rw [hdecode]
    apply (hW _).mpr
    change ‖(W ((K.equiv e he p hp).symm ((K.equiv e he p hp) (W.symm (1, 0))))).2‖ <
      (W ((K.equiv e he p hp).symm ((K.equiv e he p hp) (W.symm (1, 0))))).1
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    simp
  let O : Set M := Subtype.val '' U
  have hO : IsOpen O := e.open_source.isOpenMap_subtype_val _ hU
  have hOE : O ⊆ E.source := by
    rw [ambient_euclidean_source]
    exact fun _ h => by obtain ⟨q, _, rfl⟩ := h; exact q.property
  have hpO : p ∈ O := ⟨⟨p, hp⟩, hpU, rfl⟩
  have hpE := hOE hpO
  have hboxOpen : IsOpen (L ⁻¹' (E '' O)) :=
    ((ambientChart e).isOpen_image_of_subset_source hO hOE).preimage L.continuous
  have hpBox : L.symm (E p) ∈ L ⁻¹' (E '' O) := by
    change L (L.symm (E p)) ∈ E '' O
    rw [L.apply_symm_apply]
    exact mem_image_of_mem E hpO
  obtain ⟨J, V, hJ, haJ, hV, hpV, hJV⟩ := mem_nhds_prod_iff'.mp (hboxOpen.mem_nhds hpBox)
  obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.mp hJ _ haJ
  let I := Metric.ball (L.symm (E p)).1 r
  have hI : OrdConnected I := (convex_ball _ _).ordConnected
  have hIV : I ×ˢ V ⊆ L ⁻¹' (E '' O) := fun _ hx => hJV ⟨hrJ hx.1, hx.2⟩
  have hmap : MapsTo L (I ×ˢ V) E.target := by
    intro z hz
    obtain ⟨q, hq, heq⟩ := hIV hz
    rw [← heq]
    exact E.map_source (hOE hq)
  refine ⟨e, he, L, I, V, Metric.isOpen_ball, hI, hV, hpE,
    ⟨Metric.mem_ball_self hr, hpV⟩, hmap, ?_⟩
  intro y hy a ha b hb hab
  let l (t : ℝ) := L (t, y)
  have hline : ∀ t : ℝ, HasDerivAt l w t := by
    intro t
    have h := ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  have hder (t : ℝ) : deriv l t = w := (hline t).deriv
  have hl : ContDiff ℝ (⊤ : ℕ∞) l :=
    L.toContinuousLinearMap.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hparam (t : ℝ) (ht : t ∈ Icc a b) : (t, y) ∈ I ×ˢ V := ⟨hI.out ha hb ht, hy⟩
  apply chronological_of_coordinate_curve X e he hab l hl
    (fun t => hder t ▸ hline t) (fun t ht => hmap (hparam t ht))
  intro t ht h
  rw [hder]
  obtain ⟨q, hq, heq⟩ := hIV (hparam t ht)
  have hf : E.symm (l t) = q := by
    change E.symm (L (t, y)) = q
    rw [← heq, E.left_inv (hOE hq)]
  have hqe : q ∈ e.source := by
    rw [← ambient_euclidean_source]
    exact hOE hq
  have hqU : (⟨q, hqe⟩ : e.source) ∈ U := by
    obtain ⟨z, hz, rfl⟩ := hq
    exact hz
  change (F _).2 ∈ X.timeOrientation.future (F _).1 at hqU
  rw [hdecode] at hqU
  revert h
  rw [hf]
  exact fun _ => hqU

/-- Fubini for a measurable set with at most one point on each real fiber. -/
private theorem null_of_subsingleton_vertical {m : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin m))} (hD : MeasurableSet D)
    (hf : ∀ y, ( (fun t : ℝ => (t, y)) ⁻¹' D).Subsingleton) :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin m))) D = 0 := by
  rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_apply_symm hD]
  have hz (y : EuclideanSpace ℝ (Fin m)) :
      (volume : Measure ℝ) ((fun t => (t, y)) ⁻¹' D) = 0 := by
    by_cases h : ((fun t : ℝ => (t, y)) ⁻¹' D).Nonempty
    · obtain ⟨t, ht⟩ := h
      exact measure_mono_null (fun s hs => (hf y hs ht : s = t)) (measure_singleton t)
    · rw [not_nonempty_iff_eq_empty.mp h, measure_empty]
  simp [hz]

/-- A measurable achronal set has zero measure in a smooth density. -/
private theorem achronal_null [MeasurableSpace M] [BorelSpace M]
    (X : Spacetime S) {μ : Measure M} (hμ : HasSmoothPositiveDensity S μ)
    {A : Set M} (hA : MeasurableSet A) (ha : Achronal X A) : μ A = 0 := by
  classical
  cases n with
  | zero => have := X.metric.dimension; omega
  | succ m =>
    let : SecondCountableTopology M := S.topologicalManifold.secondCountable
    choose e he L I V hI hIc hV hpE hpB hmap hline using timelike_coordinate_box X
    let E (p : M) := ambientChart (e p)
    let U (p : M) := (E p).source ∩ E p ⁻¹' ((L p).symm ⁻¹' (I p ×ˢ V p))
    have hU (p : M) : IsOpen (U p) :=
      (E p).isOpen_inter_preimage (((hI p).prod (hV p)).preimage (L p).symm.continuous)
    have hpU (p : M) : p ∈ U p := ⟨hpE p, hpB p⟩
    have hlocal (p : M) : μ (A ∩ U p) = 0 := by
      obtain ⟨ρ, _, _, _, hformula⟩ := hμ (e p) (he p)
      let B := E p '' (A ∩ U p)
      let D := L p ⁻¹' B
      have hAs : A ∩ U p ⊆ (E p).source := fun _ hx => hx.2.1
      have hAm : MeasurableSet (A ∩ U p) := hA.inter (hU p).measurableSet
      have hBm : MeasurableSet B := by
        change MeasurableSet (E p '' (A ∩ U p))
        rw [(E p).image_eq_target_inter_inv_preimage hAs]
        have hpre : MeasurableSet ((fun q : (E p).target => (E p).symm q.val) ⁻¹' (A ∩ U p)) :=
          ((E p).symm.continuousOn.domRestrict.measurable hAm)
        change MeasurableSet (Subtype.val ⁻¹' ((E p).symm ⁻¹' (A ∩ U p))) at hpre
        simpa only [Subtype.image_preimage_coe] using
          (E p).open_target.measurableSet.subtype_image hpre
      have hD : MeasurableSet D := (L p).continuous.measurable hBm
      have hDnull : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin m))) D = 0 := by
        apply null_of_subsingleton_vertical hD
        intro y a haD b hbD
        suffices hlt : ∀ s t : ℝ, (s, y) ∈ D → (t, y) ∈ D → ¬ s < t by
          exact le_antisymm (not_lt.mp (hlt b a hbD haD)) (not_lt.mp (hlt a b haD hbD))
        intro s t hs ht hst
        obtain ⟨x, hx, eqx⟩ := hs
        obtain ⟨z, hz, eqz⟩ := ht
        have hsV : (s, y) ∈ I p ×ˢ V p := by
          have hh := hx.2.2
          change (L p).symm (E p x) ∈ I p ×ˢ V p at hh
          rwa [eqx, (L p).symm_apply_apply] at hh
        have htV : (t, y) ∈ I p ×ˢ V p := by
          have hh := hz.2.2
          change (L p).symm (E p z) ∈ I p ×ˢ V p at hh
          rwa [eqz, (L p).symm_apply_apply] at hh
        have hr := hline p y hsV.2 s hsV.1 t htV.1 hst
        rw [← eqx, ← eqz, (E p).left_inv (hAs hx), (E p).left_inv (hAs hz)] at hr
        exact ha hx.1 hz.1 hr
      let ambientVolume : Measure (Euclidean (m + 1)) := volume
      let productVolume : Measure (ℝ × EuclideanSpace ℝ (Fin m)) := volume
      let : IsAddHaarMeasure productVolume := by
        dsimp only [productVolume]
        rw [Measure.volume_eq_prod]
        infer_instance
      let ν := ambientVolume.map (L p).symm
      let : IsAddHaarMeasure ν := (L p).symm.isAddHaarMeasure_map ambientVolume
      have hν : ν = addHaarScalarFactor ν productVolume • productVolume := isAddLeftInvariant_eq_smul ν productVolume
      have hBnull : ambientVolume B = 0 := by
        have heq : (L p).symm ⁻¹' D = B := by
          ext x
          change L p ((L p).symm x) ∈ B ↔ x ∈ B
          rw [(L p).apply_symm_apply]
        have hh : ν D = ambientVolume B := by
          change ambientVolume.map (L p).symm D = _
          rw [Measure.map_apply (L p).symm.continuous.measurable hD, heq]
        rw [← hh, hν, Measure.smul_apply]
        simp [productVolume, hDnull]
      have hsrc : A ∩ U p ⊆ (e p).source := by
        simpa only [E, ambient_euclidean_source] using hAs
      rw [hformula _ hAm hsrc]
      change ∫⁻ x in B, ENNReal.ofReal (ρ x) = 0
      rw [Measure.restrict_eq_zero.mpr hBnull, lintegral_zero_measure]
    obtain ⟨r, hr, hcover⟩ := (isLindelof_univ : IsLindelof (univ : Set M)).elim_countable_subcover
      U hU (fun p _ => mem_iUnion.mpr ⟨p, hpU p⟩)
    have hsubset : A ⊆ ⋃ p ∈ r, A ∩ U p := by
      intro x hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover (mem_univ x))
      obtain ⟨hpr, hpx⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hpr, hx, hpx⟩⟩
    exact measure_mono_null hsubset ((measure_biUnion_null_iff hr).mpr (fun p _ => hlocal p))

theorem futureFringeNull : FutureFringeNull.{u} := by
  intro n M _ _ _ S X hX μ hμ p
  have ho : IsOpen (chronologicalFuture X p) :=
    (Chronology.chronological_open X).preimage (Continuous.prodMk_right p)
  have hm := (ClosedOrder.causalFutureClosed X hX p).measurableSet.diff ho.measurableSet
  have ha : Achronal X (causalFuture X p \ chronologicalFuture X p) := by
    intro a b ha hb h
    exact hb.2 (PushUp.causal_then_chronological X ha.1 h)
  exact ⟨hm, ha, achronal_null X hμ hm ha⟩

theorem pastFringeNull : PastFringeNull.{u} := by
  intro n M _ _ _ S X hX μ hμ p
  have ho : IsOpen (chronologicalPast X p) :=
    (Chronology.chronological_open X).preimage (Continuous.prodMk_left p)
  have hm := (ClosedOrder.causalPastClosed X hX p).measurableSet.diff ho.measurableSet
  have ha : Achronal X (causalPast X p \ chronologicalPast X p) := by
    intro a b ha hb h
    exact ha.2 (PushUp.chronological_then_causal X h hb.1)
  exact ⟨hm, ha, achronal_null X hμ hm ha⟩

theorem chronologicalVolumesContinuous : ChronologicalVolumesContinuous.{u} := by
  intro n M _ _ _ S X hX μ _ hμ
  let : SecondCountableTopology M := S.topologicalManifold.secondCountable
  have ho := Chronology.chronological_open X
  have hc := ClosedOrder.causalRelationClosed X hX
  have hsub : {z : M × M | Chronological X z.1 z.2} ⊆ causalRelation X :=
    fun _ hz => Chronology.chronological_causal X hz
  refine ⟨?_, ?_, ?_⟩
  · intro p
    obtain ⟨hp, hf⟩ := Chronology.nearby_timelike X p
    exact ⟨positive_on_open hμ (ho.preimage (Continuous.prodMk_right p))
        ((closure_nonempty_iff.mp ⟨p, hf⟩).mono sdiff_subset), measure_lt_top _ _,
      positive_on_open hμ (ho.preimage (Continuous.prodMk_left p))
        ((closure_nonempty_iff.mp ⟨p, hp⟩).mono sdiff_subset), measure_lt_top _ _⟩
  · exact section_volume_continuous μ ho hc hsub (fun p => (futureFringeNull X hX μ hμ p).2.2)
  · exact section_volume_continuous μ (ho.preimage continuous_swap) (hc.preimage continuous_swap)
      (fun _ h => hsub h) (fun p => (pastFringeNull X hX μ hμ p).2.2)

end Geo0702.Causal.VolumeContinuity
