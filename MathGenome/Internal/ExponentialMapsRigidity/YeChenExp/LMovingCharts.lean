import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LMovingCharts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCompetition
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.LMovingCharts

abbrev competitionOrientation := @Specs.YeChenExp.LMovingCharts.competitionOrientation

private theorem orientation_cases {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {α : ℝ} {E : Set ℂ} {ν : MeasureTheory.ProbabilityMeasure ℂ} {h m : ℕ}
    {Γ : Set ℂ} (F : CompetitionFamily c U r α E ν h Γ m) (j : Fin F.M) :
    competitionOrientation F j = 1 ∨ competitionOrientation F j = -1 := by
  unfold competitionOrientation Specs.YeChenExp.LMovingCharts.competitionOrientation
  split <;> simp

private theorem direction_eq {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {α : ℝ} {E : Set ℂ} {ν : MeasureTheory.ProbabilityMeasure ℂ} {h m : ℕ}
    {Γ : Set ℂ} (F : CompetitionFamily c U r α E ν h Γ m) (j : Fin F.M) :
    F.ξ j = competitionOrientation F j * (F.w j / (α : ℂ)) := by
  have hsign := (F.row j).2.2.2.2.2.2.1
  unfold competitionOrientation Specs.YeChenExp.LMovingCharts.competitionOrientation
  split
  · rename_i he
    simpa using he
  · rename_i he
    simpa using hsign.resolve_left he

theorem competitionIndex_stabilizes : competitionIndex_stabilizes_type := by
  intro c U r α E ν Γ m h F i
  have hchoice : ∃ j : Fin F.M, ∀ᶠ n in freeFilter U, i n = j :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨i n, rfl⟩)
  obtain ⟨j, hj⟩ := hchoice
  have hmin : ∀ j, competitionMinScale F ≤ F.s j := fun j =>
    Finset.inf'_le _ (Finset.mem_univ j)
  have hpos : 0 < competitionMinScale F := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
      (s := Finset.univ) ⟨⟨0, F.positive⟩, Finset.mem_univ _⟩ F.s
    have hEq : competitionMinScale F = F.s j := hj
    exact hEq ▸ (show 0 < F.s j from (F.row j).2.2.2.2.2.1)
  refine ⟨hpos, j, (F.row j).2.2.1.1, hj.mono (fun n hn => ⟨hn, hmin (i n)⟩), ?_⟩
  exact (mem_effectiveTimes_congr c U r _ _ (hj.mono fun n hn => by rw [hn])).mpr
    (F.row j).2.2.2.2.2.2.2.2.2.1

theorem competition_eventually_forall : competition_eventually_forall_type := by
  classical
  intro c U r α E ν Γ m A V F P
  dsimp only
  refine ⟨fun h i => h.mono fun k hk => hk (i k), fun h => ?_⟩
  let i : (k : ℕ × ℕ) → Fin (F k.1).M := fun k =>
    if hex : ∃ j, ¬ P k j then Classical.choose hex else ⟨0, (F k.1).positive⟩
  filter_upwards [h i] with k hk j
  by_contra hj
  have hex : ∃ j, ¬ P k j := ⟨j, hj⟩
  exact Classical.choose_spec hex (by simpa only [i, dite_eq_left hex] using hk)

private theorem tendsto_of_mem_compact {ι X : Type*} [TopologicalSpace X]
    (L : Ultrafilter ι) {f : ι → X} {K : Set X} (hK : IsCompact K)
    (hf : ∀ k, f k ∈ K) : ∃ x ∈ K, Tendsto f L.toFilter (𝓝 x) :=
  hK.ultrafilter_le_nhds' (L.map f) (show f ⁻¹' K ∈ L.toFilter from Eventually.of_forall hf)

theorem competitionChart_limits : competitionChart_limits_type := by
  intro c U r α E ν Γ m A V F i
  dsimp only
  let L := jointUltrafilter V.1 U.1
  change ∃ w : ℂ, ∃ β : ℝ, ∃ e : ℂ, _ ∧ _ ∧ _ ∧ _ ∧
    Tendsto _ L.toFilter (𝓝 w) ∧ Tendsto _ L.toFilter (𝓝 β) ∧
    (∀ᶠ k in L.toFilter, _) ∧ Tendsto _ L.toFilter (𝓝 (e * (w / (α : ℂ))))
  have hK : IsCompact (Specs.YeChenExp.LEntries.entrySupport ν ∩ Metric.sphere (0 : ℂ) α) :=
    (isCompact_sphere _ _).inter_left MeasureTheory.Measure.isClosed_support
  obtain ⟨w, hw, hlimw⟩ := tendsto_of_mem_compact L
    (f := fun k => (F k.1).w (i k)) hK (fun k =>
      ⟨((F k.1).row (i k)).2.2.1.1,
        Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact ((F k.1).row (i k)).2.2.2.2.1)⟩)
  obtain ⟨β, hβ, hlimβ⟩ := tendsto_of_mem_compact L
    (f := fun k => (F k.1).β (i k)) isCompact_Icc
    (fun k => ((F k.1).row (i k)).2.2.2.2.2.2.2.1)
  have hevent : (∀ᶠ k in L.toFilter, competitionOrientation (F k.1) (i k) = 1) ∨
      (∀ᶠ k in L.toFilter, competitionOrientation (F k.1) (i k) = -1) :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun k => orientation_cases (F k.1) (i k))
  have ⟨e, he, helim⟩ : ∃ e : ℂ, (e = 1 ∨ e = -1) ∧
      ∀ᶠ k in L.toFilter, competitionOrientation (F k.1) (i k) = e :=
    hevent.elim (fun h => ⟨1, Or.inl rfl, h⟩) (fun h => ⟨-1, Or.inr rfl, h⟩)
  refine ⟨w, β, e, hw.1, ?_, hβ, he, hlimw, hlimβ, helim, ?_⟩
  · simpa [Metric.mem_sphere, dist_zero_right] using hw.2
  · apply ((hlimw.div_const (α : ℂ)).const_mul e).congr'
    filter_upwards [helim] with k hk
    rw [direction_eq (F k.1) (i k), hk]

private theorem eventually_moving {V U : FreeUltrafilter} {M : ℕ → ℕ}
    (i : (k : ℕ × ℕ) → Fin (M k.1)) {P : (h n : ℕ) → Fin (M h) → Prop}
    (hP : ∀ h j, ∀ᶠ n in freeFilter U, P h n j) :
    ∀ᶠ k in jointFilter (freeFilter V) (freeFilter U), P k.1 k.2 (i k) :=
  eventually_curry_iff.mpr <| Eventually.of_forall fun h =>
    (eventually_all.mpr (hP h)).mono fun n hn => hn (i (h, n))

private theorem accuracy_tendsto {V U : FreeUltrafilter} {A : ℕ → ℕ}
    (hA : Tendsto A (freeFilter V) atTop) :
    Tendsto (fun k : ℕ × ℕ => (A k.1 : ℝ))
      (jointFilter (freeFilter V) (freeFilter U)) atTop := by
  refine tendsto_atTop.mpr fun R => eventually_curry_iff.mpr ?_
  exact ((tendsto_natCast_atTop_atTop.comp hA).eventually_ge_atTop R).mono
    fun _ hh => Eventually.of_forall fun _ => hh

private theorem locallyUniform_translation {ι : Type*} {l : Filter ι}
    {G : ι → ℂ → ℂ} {d : ι → ℂ} {v : ℂ} {err : ι → ℝ}
    (hd : Tendsto d l (𝓝 v)) (herror : Tendsto err l (𝓝 0))
    (hG : ∀ R : ℝ, ∀ᶠ k in l, ∀ Z : ℂ, ‖Z‖ ≤ R → ‖G k Z - (Z + d k)‖ ≤ err k) :
    TendstoLocallyUniformly G (fun Z => Z + v) l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hG R, herror.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp hd (ε / 2) (half_pos hε)] with k htest herr hdist Z hZ
  have h₁ := (htest Z (hR Z hZ)).trans_lt herr
  have h₂ : ‖d k - v‖ < ε / 2 := by simpa [dist_eq_norm] using hdist
  rw [dist_comm, dist_eq_norm, show G k Z - (Z + v) =
    (G k Z - (Z + d k)) + (d k - v) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem competitionRecordChart : competitionRecordChart_type := by
  intro c U r α E ν Γ m A V F i hA
  dsimp only
  intro β hβ
  let l := jointFilter (freeFilter V) (freeFilter U)
  let H := fun k : ℕ × ℕ => (A k.1 : ℝ)
  let err := fun k => 1 / H k
  have hH : Tendsto H l atTop := accuracy_tendsto hA
  have herr : Tendsto err l (𝓝 0) := by
    simpa [err, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hH
  have hstatic := fun k : ℕ × ℕ => (F k.1).row (i k)
  have hα : 0 < α := (hstatic (0, 0)).2.2.2.1
  have hscale : IsScale U r := (hstatic (0, 0)).2.1
  have hr : Tendsto (fun k : ℕ × ℕ => r k.2) l (𝓝 0) :=
    tendsto_joint_of_iterated _ _ _ (fun _ => 0) _
      (Eventually.of_forall fun _ => hscale.2) tendsto_const_nhds
  have hs₀ : ∀ k, 0 < (F k.1).s (i k) := fun k => (hstatic k).2.2.2.2.2.1
  have hβset : ∀ k, (F k.1).β (i k) ∈ Icc (0 : ℝ) 1 := fun k =>
    (hstatic k).2.2.2.2.2.2.2.1
  have : NeBot l := by
    change NeBot (jointUltrafilter V.1 U.1).toFilter
    infer_instance
  have hβlim := isClosed_Icc.mem_of_tendsto hβ (Eventually.of_forall hβset)
  have hslt : ∀ k, (F k.1).s (i k) < err k := by
    intro k
    have hH₁ : 1 ≤ H k := by
      change (1 : ℝ) ≤ (A k.1 : ℝ)
      exact_mod_cast (hstatic k).1
    have hsmall := (hstatic k).2.2.2.2.2.2.2.2.1
    exact lt_of_le_of_lt (le_mul_of_one_le_left (hs₀ k).le hH₁) hsmall
  have hs : Tendsto (fun k => (F k.1).s (i k)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr
      (fun k => (hs₀ k).le) (fun k => (hslt k).le)
  have hrow := eventually_moving (V := V) i (fun h j =>
    ((F h).row j).2.2.2.2.2.2.2.2.2.2)
  have hd : Tendsto (fun k => Complex.I * ((F k.1).β (i k) : ℂ)) l
      (𝓝 (Complex.I * (β : ℂ))) := (tendsto_ofReal_iff.mpr hβ).const_mul _
  refine ⟨⟨hα, hβlim, hβ, hr, hs, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [hrow] with k hk
    exact ⟨hscale.1 _, hs₀ k, (hstatic k).2.2.2.2.1, (hstatic k).2.2.2.2.2.2.1,
      hβset k, hk.1, hk.2.1⟩
  · apply locallyUniform_translation (d := fun _ => Complex.I) tendsto_const_nhds herr
    intro R
    filter_upwards [hrow, hH.eventually_ge_atTop R] with k hk hR Z hZ
    exact (hk.2.2.2.2.2.2.2 Z (hZ.trans hR)).1
  · simp only [sub_eq_add_neg]
    apply locallyUniform_translation hd.neg herr
    intro R
    filter_upwards [hrow, hH.eventually_ge_atTop R] with k hk hR Z hZ
    simpa only [sub_eq_add_neg] using (hk.2.2.2.2.2.2.2 Z (hZ.trans hR)).2.1
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hrow, herr.eventually (gt_mem_nhds (half_pos hε)),
      Metric.tendsto_nhds.mp hd (ε / 2) (half_pos hε)] with k hk he hd'
    have hmark := hk.2.2.2.2.2.1
    refine (dist_triangle _ (Complex.I * ((F k.1).β (i k) : ℂ)) _).trans_lt ?_
    rw [dist_eq_norm, dist_eq_norm]
    rw [dist_eq_norm] at hd'
    have hm := (show _ ≤ err k from hmark).trans_lt he
    linarith
  · intro ε hε
    filter_upwards [hrow, herr.eventually (gt_mem_nhds hε)] with k hk he
    obtain ⟨hdist, hmod⟩ := hk.2.2.2.2.2.2.1
    have hm := mul_le_mul_of_nonneg_right he.le (hs₀ k).le
    exact ⟨fun j hj hjT => (by linarith [hdist j hj hjT]),
      fun j hj => ⟨by linarith [(hmod j hj).1], by linarith [(hmod j hj).2]⟩⟩
  · refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
      by_cases he : ε = ⊤
      · exact ⟨1, zero_lt_one, he ▸ le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' he, (ENNReal.ofReal_toReal he).le⟩
    filter_upwards [hrow, herr.eventually (gt_mem_nhds hδ)] with k hk he
    exact hk.2.2.2.1.le.trans ((ENNReal.ofReal_le_ofReal he.le).trans hδε)

theorem competitionInverse_estimate : competitionInverse_estimate_type := by
  intro c U r α E ν Γ m h F
  have hrow := eventually_all.mpr (fun j : Fin F.M =>
    (F.row j).2.2.2.2.2.2.2.2.2.2)
  filter_upwards [hrow] with n hn j Z hZ
  dsimp only
  have hsign := (F.row j).2.2.2.2.2.2.1
  let w := F.w j
  let s := F.s j
  let u := w / (α : ℂ)
  let γ := rescaledHistoryBranch (r n) (rescaledFirstEntry c r α n (F.x j n))
    (F.g j n) (F.T j n)
  let Iβ := Complex.I * (F.β j : ℂ)
  by_cases he : F.ξ j = u
  · have hchart : Specs.YeChenExp.LRecordChart.recordChart (r n) (F.s j) (F.w j) (F.ξ j) Z =
        Specs.YeChenExp.LCompetition.competitionChart F j n Z := by rw [he]; rfl
    have ht := (hn j).2.2.2.2.2.2.2 Z hZ
    have horient : Specs.YeChenExp.LMovingCharts.competitionOrientation F j = 1 :=
      ite_eq_left he
    refine ⟨?_, ?_, ?_⟩
    · rw [← hchart]
      exact ht.2.2.1
    · rw [horient, one_mul]
      change ‖recordChartInv (r n) s w u
        ((r n : ℂ) * γ (Specs.YeChenExp.LCompetition.competitionChart F j n Z / (r n : ℂ))) - (Z + Iβ)‖ ≤ _
      rw [← hchart]
      simpa only [he] using ht.2.2.2.1
    · rw [← hchart]
      exact ht.2.2.2.2
  · have hneg : F.ξ j = -u := hsign.resolve_left he
    have hchart : Specs.YeChenExp.LRecordChart.recordChart (r n) (F.s j) (F.w j) (F.ξ j) (-Z) = Specs.YeChenExp.LCompetition.competitionChart F j n Z := by
      change (r n : ℂ) * (w + (s : ℂ) * F.ξ j * (-Z)) =
        (r n : ℂ) * (w + (s : ℂ) * u * Z)
      rw [hneg]
      ring
    have hinv (z : ℂ) :
        recordChartInv (r n) s w (F.ξ j) z = -recordChartInv (r n) s w u z := by
      change (z / (r n : ℂ) - w) / ((s : ℂ) * F.ξ j) =
        -((z / (r n : ℂ) - w) / ((s : ℂ) * u))
      rw [hneg, mul_neg, div_neg]
    have ht := (hn j).2.2.2.2.2.2.2 (-Z) (by simpa using hZ)
    have htest : ‖recordChartInv (r n) s w (F.ξ j)
        ((r n : ℂ) * γ (Specs.YeChenExp.LRecordChart.recordChart (r n) (F.s j) (F.w j) (F.ξ j) (-Z) / (r n : ℂ))) -
        (-Z + Iβ)‖ ≤ 1 / (h : ℝ) := ht.2.2.2.1
    rw [hchart, hinv] at htest
    have horient : Specs.YeChenExp.LMovingCharts.competitionOrientation F j = -1 :=
      ite_eq_right he
    refine ⟨?_, ?_, ?_⟩
    · rw [← hchart]
      exact ht.2.2.1
    · rw [horient, neg_one_mul]
      change ‖recordChartInv (r n) s w u
        ((r n : ℂ) * γ (Specs.YeChenExp.LCompetition.competitionChart F j n Z / (r n : ℂ))) - (Z + -Iβ)‖ ≤ _
      rw [← norm_neg]
      convert htest using 2
      abel
    · rw [← hchart]
      exact ht.2.2.2.2

theorem competitionInverse_converges : competitionInverse_converges_type := by
  intro c U r α E ν Γ m A V F i hA
  dsimp only
  intro β e hβ he
  have hH : Tendsto (fun k : ℕ × ℕ => (A k.1 : ℝ))
      (jointFilter (freeFilter V) (freeFilter U)) atTop := accuracy_tendsto hA
  have hd := ((tendsto_ofReal_iff.mpr hβ).const_mul Complex.I).const_mul e
  apply locallyUniform_translation hd
    (by simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hH)
  intro R
  have hrow := eventually_moving (V := V) i (fun h j => (competitionInverse_estimate (F h)).mono
    fun n hn => hn j)
  filter_upwards [hrow, hH.eventually_ge_atTop R, he] with k hk hR he' Z hZ
  simpa only [he', one_div] using (hk Z (hZ.trans hR)).2.1

end YeChenExp
