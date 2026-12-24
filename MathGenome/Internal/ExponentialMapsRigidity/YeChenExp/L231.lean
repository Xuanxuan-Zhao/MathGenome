import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L231
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L181
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L191
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L202
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L205
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L221
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L181
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L191
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L202
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L205
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L221
open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open LReturns LRotationEntry

open private exists_orbit_tendsto_of_mem_singularSet from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet

private theorem cutoff_subset_candidates {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    (hc : Recurs c) (hr : IsScale U r) {δ : ℝ} (hδ : 0 < δ) :
    cutoffSingularSet c U r δ ⊆ singularCandidateSet c U r := by
  intro z hz
  obtain ⟨j, hj, hlim⟩ := exists_orbit_tendsto_of_mem_singularSet hz
  have heff := (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r j hc hr).mpr
    ⟨δ, hδ, hj.mono fun _ hn => hn.2⟩
  rw [singularCandidateSet_eq_effectiveLimits c U r hc hr]
  exact mem_insert_of_mem _ ⟨j, heff, hj.mono fun _ hn => hn.1, hlim⟩

private theorem uniform_first_entry_lower_bound {c : ℂ} {Γ E : Set ℂ}
    {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ}
    (hc : c ≠ 0) (hE : FirstEntrySource c Γ μ E) (hr : IsScale U r)
    (hα : IsEntryRadius c U r α) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in freeFilter U, ∀ x ∈ E, ∀ j ≤ orbitFirstEntryTime c r α n x,
      α - η ≤ ‖(Exp.f c)^[j] x‖ / r n := by
  have ht : Tendsto (fun ε : ℝ => α * Real.exp (-ε)) (𝓝[>] 0) (𝓝 α) := by
    have hcont : Continuous (fun ε : ℝ => α * Real.exp (-ε)) :=
      continuous_const.mul (Real.continuous_exp.comp continuous_neg)
    simpa using (hcont.continuousAt (x := 0)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hev := ht.eventually (lt_mem_nhds (sub_lt_self α hη))
  let : NeBot (𝓝[>] (0 : ℝ)) := inferInstance
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨ε, hε, hsmall⟩ := (hpos.and hev).exists
  obtain ⟨δ, hδ, hrecord⟩ := firstEntryRecordBounds hc hE hα ε hε
  filter_upwards [hr.2.eventually (gt_mem_nhds hδ)] with n hn
  intro x hx j hj
  obtain ⟨hprev, hentry, _⟩ := hrecord n (hr.1 n) hn x hx
  rcases hj.lt_or_eq with hlt | rfl
  · exact (sub_lt_self α hη).le.trans
      ((lt_div_iff₀ (hr.1 n)).mpr (hprev j hlt)).le
  · change α * Real.exp (-ε) ≤ ‖(Exp.f c)^[orbitFirstEntryTime c r α n x] x / (r n : ℂ)‖
      at hentry
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 n)] at hentry
    exact hsmall.le.trans hentry

private theorem source_liftLebesgueSet {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ}
    (hE : FirstEntrySource c Γ μ E) : LLiftData.LiftLebesgueSet μ E := by
  obtain ⟨hbounded, _, _, _, hpoints, ⟨hbdd, hlim⟩, _⟩ := hE
  refine ⟨hbounded, fun x hx => ⟨(hpoints x hx).1, (hpoints x hx).2.1⟩, ?_⟩
  intro ε hε
  have hev := hbdd.and (hlim.eventually (gt_mem_nhds hε))
  obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨δ, hδ, fun t ht x hx => ?_⟩
  have hn : 0 ≤ Field.meanNormError μ x t := by
    unfold Field.meanNormError
    exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  rw [abs_of_nonneg hn]
  exact (le_csSup (hδsub ht).1 ⟨x, hx, rfl⟩).trans_lt (hδsub ht).2

theorem entrySupport_subset_closedSingularSet_conditional
    (hComponent : Specs.YeChenExp.L181.returnDomain_component_type)
    (hInverse : Specs.YeChenExp.L191.commonInverseRadius_type)
    (hRotation : Specs.YeChenExp.L202.exclusion_of_rotations_type)
    (hParabolic : Specs.YeChenExp.L205.limiting_automorphisms_parabolic_type)
    (hArea : Specs.YeChenExp.L221.fixed_disk_vanishing_area_type) :
    Specs.YeChenExp.L231.entrySupport_subset_closedSingularSet_type := by
  intro c Γ E μ U r α ν hreg hΓ hE hr hα hν
  let : NeBot (freeFilter U) := U.1.neBot
  have hc := hreg.1.1
  have hcircle := (entrySupportCircle hc hE hr hα hν).2.2.2
  have havoid : ∀ w ∈ entrySupport ν, w ∉ singularCandidateSet c U r := by
    intro w hw hsing
    exact hα.2 ⟨w, Or.inr hsing, hcircle hw⟩
  have hsubset : entrySupport ν ⊆ closedSingularSet c U r := by
    intro w hw
    by_contra hout
    have hwα : ‖w‖ = α := hcircle hw
    have hαpos : 0 < α := zero_lt_one.trans hα.1.1
    have hw₀ : w ≠ 0 := by
      intro hz
      simp [hz] at hwα
      linarith
    obtain ⟨hpositive, x, hx, hxlim⟩ := entrySupportApproximation hE.2.1 hν w hw
    let q (n : ℕ) := orbitFirstEntryTime c r α n (x n)
    have hq : ∀ᶠ n in freeFilter U, 1 ≤ q n :=
      Eventually.of_forall fun n => (firstEntryTime hE hr hα n (x n) (hx n)).1
    have hrecord (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ n in freeFilter U, ∀ j ≤ q n, ‖w‖ - ε ≤ ‖normalizedOrbit c r x n j‖ := by
      filter_upwards [uniform_first_entry_lower_bound hc hE hr hα hε] with n hn
      intro j hj
      rw [normalizedOrbit, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hr.1 n), hwα]
      exact hn (x n) (hx n) j hj
    obtain ⟨hbounded, hpoints, hmean⟩ := source_liftLebesgueSet hE
    obtain ⟨b, hb⟩ := hbounded.exists_norm_le
    obtain ⟨a, ha, haball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 hE.2.2.2.1
    have hlower (v : ℂ) (hv : v ∈ E) : a ≤ ‖v‖ := by
      apply le_of_not_gt
      intro h
      apply haball (show v ∈ Metric.ball (0 : ℂ) a by simpa [Metric.mem_ball] using h)
      exact subset_closure hv
    have hxUniform : ∃ a b : ℝ, 0 < a ∧ (∀ n, a ≤ ‖x n‖ ∧ ‖x n‖ ≤ b) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ n s, 0 < s → s < δ → |Field.meanNormError μ (x n) s| < ε := by
      refine ⟨a, b, ha, fun n => ⟨hlower _ (hx n), hb _ (hx n)⟩, ?_⟩
      intro ε hε
      obtain ⟨δ, hδ, hestimate⟩ := hmean ε hε
      exact ⟨δ, hδ, fun n s hs hsδ => hestimate s ⟨hs, hsδ⟩ _ (hx n)⟩
    have hlag : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in freeFilter U, ∀ i, 1 ≤ i → i ≤ q n →
        κ * r n ≤ ‖CPuzzleDef.lagPoint c (x n) (q n) i‖ := by
      refine ⟨α / 2, by positivity, ?_⟩
      filter_upwards [uniform_first_entry_lower_bound hc hE hr hα (show 0 < α / 2 by positivity)]
        with n hn
      intro i _ _
      apply (le_div_iff₀ (hr.1 n)).mp
      have hj := hn (x n) (hx n) (q n - i) (Nat.sub_le _ _)
      change α / 2 ≤ ‖(Exp.f c)^[q n - i] (x n)‖ / r n
      linarith
    have hterminal : Tendsto (fun n => CPuzzleDef.lagPoint c (x n) (q n) 0 / (r n : ℂ))
        (freeFilter U) (𝓝 w) := by
      simp only [CPuzzleDef.lagPoint, Nat.sub_zero]
      exact hxlim
    have hwidth := hInverse c μ Γ U r x q 0 w hreg hΓ hr
      (fun n => ⟨(hpoints _ (hx n)).2, (hpoints _ (hx n)).1⟩)
      (Or.inr hxUniform) hq hw₀ hterminal hlag
    obtain ⟨D, s, hs, hD, _, hDlim, hDlower, _⟩ := hwidth.2.2 (hwidth.1.mp hout)
    have hwD : w ∈ identityConvergenceSet c U r D :=
      mem_sUnion.mpr ⟨Metric.ball w s, ⟨w, s, hs, rfl, hDlim⟩, Metric.mem_ball_self hs⟩
    obtain ⟨d, _, _, hwd, _, _, _, _, _, _, _, _, _, hdata⟩ :=
      hComponent hreg hΓ hr hw₀ (hD.mono fun _ hn => hn.1) hwD hDlower
    let A := returnComponent c U r d w
    have hwA : w ∈ A := mem_connectedComponentIn hwd
    have hrotation := hRotation hdata
      ⟨E, hbounded, hx, fun v hv => ⟨(hpoints v hv).2, (hpoints v hv).1⟩,
        fun ε hε => by
          obtain ⟨δ, hδ, hest⟩ := hmean ε hε
          exact ⟨δ, hδ, fun v hv t ht htδ => (le_abs_self _).trans_lt (hest t ⟨ht, htδ⟩ v hv)⟩⟩
      hwA hxlim hrecord
    obtain ⟨T, equiv, P, Q, β, _, _, hPQ, _, _, _, htrans, _⟩ :=
      hParabolic hdata (Or.inl hrotation)
    have hpar : ∀ g : returnGroup c U r A, g ≠ 1 → L221.IsParabolic (g : LAut.Aut A) := by
      intro g hg
      obtain ⟨t, ht, htranslation⟩ := htrans g hg
      refine ⟨P, Q, t, ht, hPQ, fun z hz => ?_⟩
      have hPz : P z ∈ A := hPQ.2.2.1 hz
      have hgz : LAut.toPlaneMap (g : LAut.Aut A) (P z) ∈ A := by
        unfold LAut.toPlaneMap LAut.planeMap
        rw [dite_eq_left hPz]
        exact ((g : LAut.Aut A).val ⟨P z, hPz⟩).property
      exact (hPQ.2.2.2.2.2 hgz).symm.trans (congrArg P (htranslation hz))
    have hball : E ⊆ Base.disk 0 (b + 1) := fun v hv => by
      change v ∈ Metric.ball (0 : ℂ) (b + 1)
      rw [Metric.mem_ball, dist_zero_right]
      exact (hb v hv).trans_lt (lt_add_one b)
    obtain ⟨V, η, hV, hwV, _, _, hη, _, _, hlim⟩ :=
      hArea hdata hΓ hpar hball hE.2.1.nullMeasurableSet ⟨hbounded, hpoints, hmean⟩ w hwA
    obtain ⟨hpos, hprop⟩ := hpositive V hV hwV
    let hits (n : ℕ) := {v ∈ E | rescaledFirstEntry c r α n v ∈ V}
    let visits (n : ℕ) := {v | ∃ k, LFixedLift.QualifyingVisit c E V (r n) w η v k}
    have hle : ∀ᶠ n in freeFilter U, Base.planeArea (hits n) / Base.planeArea E ≤
        Base.planeArea (visits n) / Base.planeArea E := by
      filter_upwards [uniform_first_entry_lower_bound hc hE hr hα hη] with n hn
      apply ENNReal.div_le_div_right
      apply measure_mono
      rintro v ⟨hv, hvV⟩
      refine ⟨orbitFirstEntryTime c r α n v, hv, hvV, ?_⟩
      rw [hwα]
      exact hn v hv
    have hnormalized : Tendsto (fun n => Base.planeArea (visits n) / Base.planeArea E)
        (freeFilter U) (𝓝 0) := by
      simpa only [ENNReal.zero_div] using
        ENNReal.Tendsto.div_const hlim (Or.inr hE.2.2.1.ne')
    exact hpos.not_ge (hprop.trans ((liminf_le_liminf hle).trans_eq hnormalized.liminf_eq))
  refine ⟨hsubset, fun w hw => ⟨hsubset hw, havoid w hw⟩, ?_⟩
  intro δ hδ
  exact disjoint_left.mpr fun _ hw hcut => havoid _ hw (cutoff_subset_candidates hreg.2 hr hδ hcut)

end YeChenExp

theorem _root_.«YeChenExp».«entrySupport_subset_closedSingularSet» : _root_.«Specs».«YeChenExp».«L231».«entrySupport_subset_closedSingularSet_type» :=
  @_root_.«YeChenExp».«entrySupport_subset_closedSingularSet_conditional» (@_root_.«YeChenExp».«returnDomain_component») (@_root_.«YeChenExp».«commonInverseRadius») (@_root_.«YeChenExp».«exclusion_of_rotations») (@_root_.«YeChenExp».«limiting_automorphisms_parabolic») (@_root_.«YeChenExp».«fixed_disk_vanishing_area»)
