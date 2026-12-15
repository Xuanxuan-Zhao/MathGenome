import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ArcLength
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KRectifiableLift
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Rectifiable path lifting through isometric ball charts. -/

open Set Filter Function
open scoped Topology

namespace Geo05

universe u v

/-- The map has same-radius isometric ball charts at every source point. -/
def IsBallLocalIsometry : Specs.Geo05.KRectifiableLift.BallLocalIsometryType.{u, v} :=
  Specs.Geo05.KRectifiableLift.ballLocalIsometryValue

variable {L : Type u} {X : Type v} [MetricSpace L] [MetricSpace X] {e : L → X}

/-- Isometric ball charts are local homeomorphism charts. -/
theorem IsBallLocalIsometry.isLocalHomeomorph (he : IsBallLocalIsometry e) :
    IsLocalHomeomorph e := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨r, hr, hi, hs⟩ := he x
  have hx := Metric.mem_ball_self (x := x) hr
  refine ⟨_, Metric.isOpen_ball.mem_nhds hx, ⟨hi.isEmbedding, ?_⟩⟩
  rw [show range ((Metric.ball x r).domRestrict e) = Metric.ball (e x) r by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      have h := hi.dist_eq z ⟨x, hx⟩
      change dist (e z) (e x) = dist (z : L) x at h
      change dist (e (z : L)) (e x) < r
      rw [h]
      exact z.property
    · intro hy
      obtain ⟨z, hz, hez⟩ := hs hy
      exact ⟨⟨z, hz⟩, hez⟩]
  exact Metric.isOpen_ball

theorem IsBallLocalIsometry.eqOn_of_lift (he : IsBallLocalIsometry e)
    {η ζ : ℝ → L} {a b : ℝ} (hab : a ≤ b)
    (hη : ContinuousOn η (Icc a b)) (hζ : ContinuousOn ζ (Icc a b))
    (hproj : EqOn (e ∘ η) (e ∘ ζ) (Icc a b)) (hstart : η a = ζ a) :
    EqOn η ζ (Icc a b) :=
  (T2Space.isSeparatedMap e).eqOn_of_comp_eqOn he.isLocalHomeomorph.isLocallyInjective
    isPreconnected_Icc hη hζ hproj (left_mem_Icc.mpr hab) hstart

private theorem exists_right_interval_mapsTo {Y : Type*} [MetricSpace Y]
    {f : ℝ → Y} {a b t r : ℝ} (hc : ContinuousOn f (Icc a b))
    (ht : t ∈ Ico a b) (hr : 0 < r) :
    ∃ d ∈ Ioc t b, MapsTo f (Icc t d) (Metric.ball (f t) r) := by
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousWithinAt_iff.mp (hc t ⟨ht.1, ht.2.le⟩) r hr
  let d := min b (t + δ / 2)
  have hd : d ∈ Ioc t b := ⟨lt_min ht.2 (by linarith), min_le_left _ _⟩
  refine ⟨d, hd, fun y hy => hclose ⟨ht.1.trans hy.1, hy.2.trans hd.2⟩ ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
  have h := hy.2.trans (min_le_right b (t + δ / 2))
  linarith

open private curveLength_ne_top_of_subinterval arcLengthParam_sub_eq from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ArcLength

/-- The distance travelled by a lift between two times is bounded by the
length of the base path on that subinterval. -/
theorem edist_le_curveLength_of_lift (he : IsBallLocalIsometry e)
    {γ : ℝ → X} {η : ℝ → L} {a b : ℝ}
    (hη : IsCurve η a b) (hproj : EqOn (e ∘ η) γ (Icc a b)) :
    edist (η a) (η b) ≤ curveLength γ a b := by
  by_cases htop : curveLength γ a b = ⊤
  · rw [htop]
    exact le_top
  have hfin : Rectifiable γ a b := lt_top_iff_ne_top.mpr htop
  have hγ : IsCurve γ a b :=
    ⟨hη.1, (he.isLocalHomeomorph.continuous.comp_continuousOn hη.2).congr hproj.symm⟩
  let σ := arcLengthParam γ a
  have hσ : ContinuousOn σ (Icc a b) := (arcLengthParam_spec hγ hfin).1
  let S := {t | dist (η a) (η t) ≤ σ t}
  have hclosed : IsClosed (S ∩ Icc a b) := by
    have hc : ContinuousOn (fun t => dist (η a) (η t) - σ t) (Icc a b) :=
      (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hη.2)).sub hσ
    rw [inter_comm]
    convert hc.preimage_isClosed_of_isClosed isClosed_Icc (t := Iic 0) isClosed_Iic using 1
    ext t
    simp [S]
  have ha : a ∈ S := by simp [S, σ, arcLengthParam]
  have hall : Icc a b ⊆ S := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsWithin ha
    rintro t ⟨htS, ht⟩
    obtain ⟨r, hr, hi, _⟩ := he (η t)
    obtain ⟨d, hd, hmaps⟩ := exists_right_interval_mapsTo hη.2 ht hr
    apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
    refine ⟨d, hd.1, ?_⟩
    intro y hy
    have hty : t ≤ y := hy.1.le
    have hyb : y ≤ b := hy.2.le.trans hd.2
    have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    have hy' : y ∈ Icc a b := ⟨ht.1.trans hty, hyb⟩
    have hlocal : dist (η t) (η y) = dist (γ t) (γ y) := by
      have h := hi.dist_eq ⟨η t, Metric.mem_ball_self hr⟩ ⟨η y, hmaps ⟨hty, hy.2.le⟩⟩
      change dist (e (η t)) (e (η y)) = dist (η t) (η y) at h
      have hproj_t := hproj ht'
      have hproj_y := hproj hy'
      change e (η t) = γ t at hproj_t
      change e (η y) = γ y at hproj_y
      rw [← h, hproj_t, hproj_y]
    have hbound : dist (η t) (η y) ≤ σ y - σ t := by
      rw [hlocal, dist_edist, arcLengthParam_sub_eq hfin ht' hy' hty]
      exact ENNReal.toReal_mono (curveLength_ne_top_of_subinterval hfin ht.1 hyb)
        (edist_le_curveLength γ hty)
    change dist (η a) (η y) ≤ σ y
    change dist (η a) (η t) ≤ σ t at htS
    linarith [dist_triangle (η a) (η t) (η y)]
  have h := hall (right_mem_Icc.mpr hη.1)
  change dist (η a) (η b) ≤ (curveLength γ a b).toReal at h
  rw [dist_edist] at h
  exact (ENNReal.toReal_le_toReal (edist_ne_top _ _) htop).mp h

private theorem extend_lift_to_right (he : IsLocalHomeomorph e)
    {γ : ℝ → X} {η : ℝ → L} {a b t : ℝ} (hγ : ContinuousOn γ (Icc a b))
    (ht : t ∈ Ico a b) (hη : ContinuousOn η (Icc a t))
    (hproj : EqOn (e ∘ η) γ (Icc a t)) :
    ∃ d ∈ Ioc t b, ∃ ζ : ℝ → L, ContinuousOn ζ (Icc a d) ∧
      ζ a = η a ∧ EqOn (e ∘ ζ) γ (Icc a d) := by
  obtain ⟨U, hU, hfun⟩ := he (η t)
  have hpt : γ t = U (η t) := by
    rw [← hfun]
    exact (hproj (right_mem_Icc.mpr ht.1)).symm
  have htarget : γ t ∈ U.target := hpt ▸ U.map_source hU
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (U.open_target.mem_nhds htarget)
  obtain ⟨d, hd, hmaps⟩ := exists_right_interval_mapsTo hγ ht hr
  have hmaps' : MapsTo γ (Icc t d) U.target := fun _ hz => hrsub (hmaps hz)
  let τ := U.symm ∘ γ
  have hτ : ContinuousOn τ (Icc t d) :=
    U.continuousOn_symm.comp (hγ.mono (Icc_subset_Icc ht.1 hd.2)) hmaps'
  have hjoin : τ t = η t := by
    change U.symm (γ t) = η t
    rw [hpt, U.left_inv hU]
  let ζ (s : ℝ) := if s ≤ t then η s else τ s
  have hleft : EqOn ζ η (Icc a t) := fun _ hs => ite_eq_left hs.2
  have hright : EqOn ζ τ (Icc t d) := by
    intro s hs
    obtain rfl | hl := hs.1.eq_or_lt
    · simpa [ζ] using hjoin.symm
    · exact ite_eq_right hl.not_ge
  refine ⟨d, hd, ζ, ?_, hleft (left_mem_Icc.mpr ht.1), ?_⟩
  · rw [← Icc_union_Icc_eq_Icc ht.1 hd.1.le]
    exact (hη.congr hleft).union_of_isClosed (hτ.congr hright) isClosed_Icc isClosed_Icc
  · rw [← Icc_union_Icc_eq_Icc ht.1 hd.1.le]
    rintro s (hs | hs)
    · change e (ζ s) = γ s
      rw [hleft hs]
      exact hproj hs
    · change e (ζ s) = γ s
      rw [hright hs, hfun]
      exact U.right_inv (hmaps' hs)

private theorem exists_tendsto_of_uniformContinuousOn [CompleteSpace L]
    {A : Set ℝ} {f : ℝ → L} (hf : UniformContinuousOn f A) {t : ℝ} (ht : t ∈ closure A) :
    ∃ l, Tendsto f (𝓝[A] t) (𝓝 l) := by
  have : NeBot (𝓝[A] t) := mem_closure_iff_nhdsWithin_neBot.mp ht
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hf ε hε
  have hmem : Metric.ball t (δ / 2) ∩ A ∈ 𝓝[A] t :=
    Metric.mem_nhdsWithin_iff.mpr ⟨δ / 2, by positivity, Subset.rfl⟩
  refine ⟨_, image_mem_map hmem, ?_⟩
  rintro _ ⟨s, ⟨hs, hsA⟩, rfl⟩ _ ⟨v, ⟨hv, hvA⟩, rfl⟩
  apply hclose s hsA v hvA
  rw [Metric.mem_ball] at hs hv
  linarith [dist_triangle_right s v t]

/-- A rectifiable path on a compact interval has a unique continuous lift
on that interval through any prescribed point over its initial point. -/
theorem exists_rectifiable_lift [CompleteSpace L] {e : L → X} (he : IsBallLocalIsometry e)
    {γ : ℝ → X} {a b : ℝ} (hγ : IsCurve γ a b) (hfin : Rectifiable γ a b)
    (x : L) (hx : e x = γ a) :
    ∃ η : ℝ → L, ContinuousOn η (Icc a b) ∧ η a = x ∧ EqOn (e ∘ η) γ (Icc a b) ∧
      ∀ ζ : ℝ → L, ContinuousOn ζ (Icc a b) → ζ a = x →
        EqOn (e ∘ ζ) γ (Icc a b) → EqOn ζ η (Icc a b) := by
  classical
  -- Uniqueness lets the lifts over all initial subintervals agree.
  let A := {t ∈ Icc a b | ∃ η : ℝ → L, ContinuousOn η (Icc a t) ∧
    η a = x ∧ EqOn (e ∘ η) γ (Icc a t)}
  have ha : a ∈ A := by
    refine ⟨left_mem_Icc.mpr hγ.1, fun _ => x, continuousOn_const, rfl, ?_⟩
    simpa [Icc_self] using hx
  have hdown {s t : ℝ} (ht : t ∈ A) (hs : s ∈ Icc a t) : s ∈ A := by
    obtain ⟨ht', η, hc, hstart, hp⟩ := ht
    have hsub := Icc_subset_Icc (a₁ := a) le_rfl hs.2
    exact ⟨⟨hs.1, hs.2.trans ht'.2⟩, η, hc.mono hsub, hstart, hp.mono hsub⟩
  let lift (t : ℝ) (ht : t ∈ A) := (show ∃ η : ℝ → L, ContinuousOn η (Icc a t) ∧
    η a = x ∧ EqOn (e ∘ η) γ (Icc a t) from ht.2).choose
  have lift_spec (t : ℝ) (ht : t ∈ A) :
      ContinuousOn (lift t ht) (Icc a t) ∧ (lift t ht) a = x ∧
        EqOn (e ∘ lift t ht) γ (Icc a t) := ht.2.choose_spec
  let f (t : ℝ) : L := if ht : t ∈ A then lift t ht t else x
  have hagree {s t : ℝ} (ht : t ∈ A) (hs : s ∈ Icc a t) : f s = lift t ht s := by
    have hsA := hdown ht hs
    rw [show f s = lift s hsA s by simp [f, hsA]]
    obtain ⟨hc₁, hx₁, hp₁⟩ := lift_spec s hsA
    obtain ⟨hc₂, hx₂, hp₂⟩ := lift_spec t ht
    have hsub := Icc_subset_Icc (a₁ := a) le_rfl hs.2
    exact he.eqOn_of_lift hs.1 hc₁ (hc₂.mono hsub) (hp₁.trans (hp₂.mono hsub).symm)
      (hx₁.trans hx₂.symm) (right_mem_Icc.mpr hs.1)
  have hfa : f a = x :=
    (hagree ha (left_mem_Icc.mpr le_rfl)).trans (lift_spec a ha).2.1
  have hfp : EqOn (e ∘ f) γ A := by
    intro t ht
    have hmem := right_mem_Icc.mpr ht.1.1
    change e (f t) = γ t
    rw [hagree ht hmem]
    exact (lift_spec t ht).2.2 hmem
  let σ := arcLengthParam γ a
  obtain ⟨hcσ, hmσ, _⟩ := arcLengthParam_spec hγ hfin
  have hordered {s t : ℝ} (hs : s ∈ A) (ht : t ∈ A) (hst : s ≤ t) :
      dist (f s) (f t) ≤ dist (σ s) (σ t) := by
    rw [hagree ht ⟨hs.1.1, hst⟩, hagree ht (right_mem_Icc.mpr ht.1.1)]
    obtain ⟨hc, _, hp⟩ := lift_spec t ht
    have hsub : Icc s t ⊆ Icc a t := Icc_subset_Icc hs.1.1 le_rfl
    have hbound := edist_le_curveLength_of_lift he ⟨hst, hc.mono hsub⟩ (hp.mono hsub)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hmσ hs.1 ht.1 hst)), neg_sub,
      arcLengthParam_sub_eq hfin hs.1 ht.1 hst, dist_edist]
    exact ENNReal.toReal_mono (curveLength_ne_top_of_subinterval hfin hs.1.1 ht.1.2) hbound
  have hcontrol {s t : ℝ} (hs : s ∈ A) (ht : t ∈ A) :
      dist (f s) (f t) ≤ dist (σ s) (σ t) := by
    obtain h | h := le_total s t
    · exact hordered hs ht h
    · simpa only [dist_comm (f t) (f s), dist_comm (σ t) (σ s)] using hordered ht hs h
  have hu : UniformContinuousOn f A := by
    apply Metric.uniformContinuousOn_iff.mpr
    intro ε hε
    have huσ : UniformContinuousOn σ (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcσ
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huσ ε hε
    exact ⟨δ, hδ, fun s hs t ht hst => (hcontrol hs ht).trans_lt (hclose s hs.1 t ht.1 hst)⟩
  -- The length bound gives limits at all times in the closure, including its supremum.
  let η := extendFrom A f
  have hη : ContinuousOn η (closure A) :=
    continuousOn_extendFrom Subset.rfl (fun _ ht => exists_tendsto_of_uniformContinuousOn hu ht)
  have hηf : EqOn η f A := extendFrom_extends hu.continuousOn
  have hηa : η a = x := (hηf ha).trans hfa
  have hcl : closure A ⊆ Icc a b := closure_minimal (fun _ ht => ht.1) isClosed_Icc
  have hηp : EqOn (e ∘ η) γ (closure A) := by
    apply (show EqOn (e ∘ η) γ A from fun t ht =>
      (congrArg e (hηf ht)).trans (hfp ht)).of_subset_closure
    · exact he.isLocalHomeomorph.continuous.comp_continuousOn hη
    · exact hγ.2.mono hcl
    · exact subset_closure
    · exact Subset.rfl
  have hne : A.Nonempty := ⟨a, ha⟩
  have hbd : BddAbove A := ⟨b, fun _ ht => ht.1.2⟩
  let c := sSup A
  have hccl : c ∈ closure A := csSup_mem_closure hne hbd
  have hc : c ∈ Icc a b := hcl hccl
  have hsub : Icc a c ⊆ closure A := by
    intro t ht
    obtain rfl | hlt := ht.2.eq_or_lt
    · exact hccl
    · obtain ⟨s, hs, hts⟩ := (lt_csSup_iff hbd hne).mp hlt
      exact subset_closure (hdown hs ⟨ht.1, hts.le⟩)
  have hcb : c = b := by
    by_contra hne'
    obtain ⟨d, hd, ζ, hζ, hζa, hζp⟩ := extend_lift_to_right he.isLocalHomeomorph hγ.2
      ⟨hc.1, lt_of_le_of_ne hc.2 hne'⟩ (hη.mono hsub) (hηp.mono hsub)
    have hdA : d ∈ A :=
      ⟨⟨hc.1.trans hd.1.le, hd.2⟩, ζ, hζ, hζa.trans hηa, hζp⟩
    exact hd.1.not_ge (le_csSup hbd hdA)
  rw [hcb] at hsub
  refine ⟨η, hη.mono hsub, hηa, hηp.mono hsub, ?_⟩
  intro ζ hζ hζa hζp
  exact he.eqOn_of_lift hγ.1 hζ (hη.mono hsub)
    (hζp.trans (hηp.mono hsub).symm) (hζa.trans hηa.symm)

end Geo05
