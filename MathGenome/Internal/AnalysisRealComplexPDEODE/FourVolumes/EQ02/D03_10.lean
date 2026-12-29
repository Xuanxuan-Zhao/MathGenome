import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D03_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PathCompactness
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_02

open Set MeasureTheory Filter Metric
open scoped NNReal Topology
noncomputable section
namespace FourVolumes.EQ02.D03_10
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : E → Set E} {c T : ℝ} {x : ℝ → E}

private theorem growth (hc : 0 ≤ c) (hg : ∀ z, ∀ v ∈ F z, ‖v‖ ≤ c * (1 + ‖z‖))
    (hT : 0 ≤ T) (hx : InclusionPath univ F (Icc 0 T) x) :
    ∀ t ∈ Icc 0 T, 1 + ‖x t‖ ≤ (1 + ‖x 0‖) * Real.exp (c * t) := by
  have ha := hx.2.2.2.1 0 T (by rw [uIcc_of_le hT])
  have hu : ContinuousOn (fun t => 1 + ‖x t‖) (Icc 0 T) :=
    continuousOn_const.add (by simpa [uIcc_of_le hT] using ha.continuousOn.norm)
  have hh : ∀ r ∈ Icc 0 T, 1 + ‖x r‖ ≤ 1 + ‖x 0‖ +
      ∫ t in (0 : ℝ)..r, c * (1 + ‖x t‖) + 0 := by
    intro r hr
    obtain ⟨v, hd, hp⟩ := ACVector.ac_recovery ha
    rw [uIcc_of_le hT] at hd hp
    have he := (hp 0 ⟨le_rfl,hT⟩ r hr).2
    have hi : IntervalIntegrable (fun t => c * (1 + ‖x t‖) + 0) volume 0 r :=
      ((continuousOn_const.mul hu).add continuousOn_const |>.mono
        (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2)).intervalIntegrable
    have hb := intervalIntegral.norm_integral_le_of_norm_le (f := v) hr.1 (by
      rw [← ae_restrict_iff' measurableSet_Ioc]
      apply ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hr.2))
      filter_upwards [hd, hx.2.2.2.2] with t ht hv
      obtain ⟨w, hw, hdw⟩ := hv
      simpa [ht.unique hdw] using hg _ w hw) hi
    have hn := norm_add_le (x 0) (∫ t in (0 : ℝ)..r, v t)
    rw [← he] at hn
    linarith
  intro t ht
  have h := gronwallSourceForward (b := fun _ => c) (c := fun _ => 0)
    hu (integrableOn_const measure_Icc_lt_top.ne) (integrableOn_const measure_Icc_lt_top.ne) (Eventually.of_forall fun _ => hc) hh t ht
  simpa [mul_comm t c] using h

private theorem speed (hc : 0 ≤ c) (hg : ∀ z, ∀ v ∈ F z, ‖v‖ ≤ c * (1 + ‖z‖))
    (B : ℝ) {r : ℝ} (hr : r ∈ Icc 0 T) (hx : InclusionPath univ F (Icc 0 r) x)
    (hb : ‖x 0‖ ≤ B) :
    ∀ᵐ t ∂volume.restrict (Icc 0 r),
      ‖deriv x t‖ ≤ (⟨c * (1 + |B|) * Real.exp (c * T), by positivity⟩ : ℝ≥0).val := by
  filter_upwards [hx.2.2.2.2, ae_restrict_mem measurableSet_Icc] with t h ht
  obtain ⟨v, hv, hd⟩ := h
  rw [hd.deriv]
  rw [mul_assoc]
  apply (hg _ _ hv).trans
  apply mul_le_mul_of_nonneg_left _ hc
  apply (growth hc hg hr.1 hx t ht).trans
  have := hb.trans (le_abs_self B)
  have := ht.2.trans hr.2
  gcongr

private theorem prefixLip (hc : 0 ≤ c) (hg : ∀ z, ∀ v ∈ F z, ‖v‖ ≤ c * (1 + ‖z‖))
    {I : Set ℝ} (h0 : 0 ∈ I) (hI : I ⊆ Icc 0 T) (hx : InclusionPath univ F I x) :
    ∃ L, LipschitzOnWith L x I := by
  let B := ‖x 0‖
  refine ⟨⟨c * (1 + |B|) * Real.exp (c * T), by positivity⟩, ?_⟩
  intro a ha b hb
  have hm : max a b ∈ I := by rcases max_choice a b with h|h <;> simp [h,ha,hb]
  have hs := hx.1.out h0 hm
  have hp : InclusionPath univ F (Icc 0 (max a b)) x :=
    ⟨inferInstance, ⟨_, left_mem_Icc.mpr (hI hm).1⟩, fun _ _ => trivial,
      fun s t h => hx.2.2.2.1 s t (h.trans hs),
      ae_restrict_of_ae_restrict_of_subset hs hx.2.2.2.2⟩
  exact PathCompactness.lipschitz_of_speed hp (speed hc hg B (hI hm) hp le_rfl)
    ⟨(hI ha).1, le_max_left _ _⟩ ⟨(hI hb).1, le_max_right _ _⟩

private theorem closePath (hc : 0 ≤ c) (hg : ∀ z, ∀ v ∈ F z, ‖v‖ ≤ c * (1 + ‖z‖))
    {I : Set ℝ} (h0 : 0 ∈ I) (hi : I ⊆ Ici 0) (hb : BddAbove I)
    (hx : InclusionPath univ F I x) :
    ∃ y, InclusionPath univ F (Icc 0 (sSup I)) y ∧ EqOn y x I := by
  have hs : I ⊆ Icc 0 (sSup I) := fun _ ht => ⟨hi ht, le_csSup hb ht⟩
  have ho : Ioo 0 (sSup I) ⊆ I := by
    intro t ht
    obtain ⟨r,hr,htr⟩ := exists_lt_of_lt_csSup hx.2.1 ht.2
    exact hx.1.out h0 hr ⟨ht.1.le,htr.le⟩
  obtain ⟨L,hl⟩ := prefixLip hc hg h0 hs hx
  obtain ⟨y,hy,he⟩ := hl.extend_finite_dimension
  refine ⟨y, ⟨inferInstance, ⟨0,hs h0⟩, fun _ _ => trivial,
    fun _ _ _ => hy.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩, he.symm⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset ho hx.2.2.2.2] with t ht hd
  obtain ⟨v,hv,hdv⟩ := hd
  refine ⟨v, by rwa [← he (ho ht)], hdv.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using (he (ho hr)).symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem joinLip {d : ℝ} {L : ℝ≥0} {z : ℝ → E}
    (hT : 0 ≤ T) (hd : 0 ≤ d)
    (hl : LipschitzOnWith L z (Icc 0 T)) (hr : LipschitzOnWith L z (Icc T (T+d))) :
    LipschitzOnWith L z (Icc 0 (T+d)) := by
  have aux : ∀ a ∈ Icc 0 (T+d), ∀ b ∈ Icc 0 (T+d), a ≤ b →
      dist (z a) (z b) ≤ L * dist a b := by
    intro a ha b hb hab
    by_cases h : b ≤ T
    · exact hl.dist_le_mul a ⟨ha.1,hab.trans h⟩ b ⟨hb.1,h⟩
    by_cases k : T ≤ a
    · exact hr.dist_le_mul a ⟨k,ha.2⟩ b ⟨k.trans hab,hb.2⟩
    push Not at h k
    apply (dist_triangle _ (z T) _).trans
    apply (add_le_add (hl.dist_le_mul a ⟨ha.1,k.le⟩ T ⟨hT,le_rfl⟩)
      (hr.dist_le_mul T ⟨le_rfl,by linarith⟩ b ⟨h.le,hb.2⟩)).trans
    rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr k.le), abs_of_nonpos (sub_nonpos.mpr h.le),
      abs_of_nonpos (sub_nonpos.mpr hab)]
    exact le_of_eq (by ring)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  rcases le_total a b with h|h
  · exact aux a ha b hb h
  rw [dist_comm, dist_comm a]
  exact aux b hb a ha h

omit [FiniteDimensional ℝ E] in
private theorem joinPath {d : ℝ} {L M : ℝ≥0} {y : ℝ → E}
    (hT : 0 ≤ T) (hd : 0 ≤ d) (hx : InclusionPath univ F (Icc 0 T) x)
    (hy : InclusionPath univ F (Icc 0 d) y) (he : y 0 = x T)
    (hl : LipschitzOnWith L x (Icc 0 T)) (hr : LipschitzOnWith M y (Icc 0 d)) :
    ∃ z, InclusionPath univ F (Icc 0 (T+d)) z ∧ EqOn z x (Icc 0 T) := by
  let z := fun t => if t ≤ T then x t else y (t-T)
  have hleft : EqOn z x (Icc 0 T) := fun _ ht => ite_eq_left ht.2
  have hright : ∀ t ≥ T, z t = y (t-T) := by
    intro t ht
    rcases ht.eq_or_lt with h|h
    · subst t
      simp [z,he]
    exact ite_eq_right h.not_ge
  have hz : LipschitzOnWith (max L M) z (Icc 0 (T+d)) := by
    apply joinLip hT hd
    · apply LipschitzOnWith.weaken _ (le_max_left L M)
      intro a ha b hb
      rw [hleft ha,hleft hb]
      exact hl ha hb
    · apply LipschitzOnWith.weaken _ (le_max_right L M)
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro a ha b hb
      rw [hright a ha.1,hright b hb.1, ← dist_sub_right a b T]
      exact hr.dist_le_mul _ ⟨sub_nonneg.mpr ha.1,by linarith [ha.2]⟩
        _ ⟨sub_nonneg.mpr hb.1,by linarith [hb.2]⟩
  refine ⟨z, ⟨inferInstance, ⟨0,le_rfl,by linarith⟩, fun _ _ => trivial,
    fun _ _ h => (hz.mono h).absolutelyContinuousOnInterval, ?_⟩, hleft⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  have hs := (measurePreserving_sub_right (volume : Measure ℝ) T).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Icc).mp hy.2.2.2.2)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx.2.2.2.2, hs,
    volume.ae_ne T] with t ht ht' hn
  intro h
  rcases hn.lt_or_gt with hlt|hgt
  · obtain ⟨v,hv,hv'⟩ := ht ⟨h.1,hlt.le⟩
    refine ⟨v, by rwa [hleft ⟨h.1,hlt.le⟩], hv'.congr_of_eventuallyEq ?_⟩
    filter_upwards [gt_mem_nhds hlt] with s hs using ite_eq_left (le_of_lt hs)
  · obtain ⟨v,hv,hv'⟩ := ht' ⟨sub_nonneg.mpr hgt.le,by linarith [h.2]⟩
    refine ⟨v, by rw [hright t hgt.le]; exact hv,
      (HasDerivAt.comp_sub_const t T hv').congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds hgt] with s hs using hright s (le_of_lt hs)

/-- Scaling the ball with the datum makes the duration independent of the datum. -/
private theorem uniformStep (hk : CompactValuesOn univ F) (hv : ConvexValuesOn univ F)
    (hu : InclusionUSCOn univ F) (hc : 0 ≤ c)
    (hg : ∀ z, ∀ v ∈ F z, ‖v‖ ≤ c * (1 + ‖z‖)) :
    ∃ d : ℝ, 0 < d ∧ ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → E, InclusionPath univ F (Icc 0 T) x →
      ∃ z, InclusionPath univ F (Icc 0 (T+d)) z ∧ EqOn z x (Icc 0 T) := by
  let d := 1 / (2*c + 2)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d, hd, ?_⟩
  intro T hT x hx
  let R := 1 + ‖x T‖
  let M : ℝ≥0 := ⟨2*c*R, by unfold R; positivity⟩
  have hm : ∀ y ∈ closedBall (x T) R, ∀ v ∈ F y, ‖v‖ ≤ (M : ℝ) := by
    intro y hy v hv'
    apply (hg _ _ hv').trans
    change c * (1 + ‖y‖) ≤ 2*c*R
    have h : 1 + ‖y‖ ≤ 2*R := by
      rw [mem_closedBall,dist_eq_norm] at hy
      unfold R at *
      linarith [norm_sub_norm_le y (x T)]
    nlinarith [mul_le_mul_of_nonneg_left h hc]
  have ht : d < R / ((M : ℝ) + 1) := by
    unfold d
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    change 1 * (2*c*R + 1) < R * (2*c + 2)
    unfold R
    linarith [norm_nonneg (x T)]
  obtain ⟨y,he,_,hr,hy⟩ := D03_09.solutionInBall hk hv hu (subset_univ _) hm hd ht
  obtain ⟨L,hl⟩ := prefixLip hc hg (left_mem_Icc.mpr hT) (Subset.refl _) hx
  exact joinPath hT hd.le hx hy he hl hr

omit [FiniteDimensional ℝ E] in
private theorem iteratePath {d : ℝ} (hd : 0 < d)
    (step : ∀ r : ℝ, 0 ≤ r → ∀ y : ℝ → E, InclusionPath univ F (Icc 0 r) y →
      ∃ z, InclusionPath univ F (Icc 0 (r+d)) z ∧ EqOn z y (Icc 0 r))
    (hT : 0 ≤ T) (hx : InclusionPath univ F (Icc 0 T) x) :
    ∃ y, InclusionPath univ F (Ici 0) y ∧ EqOn y x (Icc 0 T) := by
  let R := fun n : ℕ => T + n*d
  have hn : ∀ n, 0 ≤ R n := by intro n; unfold R; positivity
  have hm : Monotone R := by intro i j hij; unfold R; gcongr
  have cover : ∀ t : ℝ, ∃ n, t < R n := by
    intro t
    obtain ⟨n,h⟩ := exists_nat_gt ((t-T)/d)
    exact ⟨n, by unfold R; linarith [(div_lt_iff₀ hd).mp h]⟩
  let P := fun n => {z : ℝ → E // InclusionPath univ F (Icc 0 (R n)) z}
  have hs : ∀ n, ∀ z : P n, ∃ w : P (n+1), EqOn w.val z.val (Icc 0 (R n)) := by
    intro n z
    obtain ⟨w,hw,he⟩ := step _ (hn n) _ z.property
    have e : R (n+1) = R n + d := by unfold R; push_cast; ring
    exact ⟨⟨w,by rw [e]; exact hw⟩,he⟩
  choose advance hnext using hs
  let p : ∀ n, P n := Nat.rec (motive := P) ⟨x,by simpa [R] using hx⟩ advance
  have agree : ∀ i j, i ≤ j → EqOn (p j).val (p i).val (Icc 0 (R i)) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j h ih =>
      exact ((hnext j (p j)).mono (Icc_subset_Icc le_rfl (hm h))).trans ih
  choose N hN using cover
  let y := fun t => (p (N t)).val t
  have eq : ∀ n, EqOn y (p n).val (Icc 0 (R n)) := by
    intro n t ht
    rcases le_total n (N t) with h|h
    · exact agree _ _ h ht
    exact (agree _ _ h ⟨ht.1,(hN t).le⟩).symm
  refine ⟨y, ⟨inferInstance, ⟨0,mem_Ici.mpr le_rfl⟩, fun _ _ => trivial, ?_, ?_⟩, ?_⟩
  · intro a b hab
    obtain ⟨n,hn'⟩ : ∃ n, max a b < R n := ⟨_, hN (max a b)⟩
    have sub : uIcc a b ⊆ Icc 0 (R n) := fun t ht => ⟨hab ht, ht.2.trans hn'.le⟩
    exact ((p n).property.2.2.2.1 a b sub).congr ((eq n).symm.mono sub)
  · have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n, t ∈ Icc 0 (R n) →
        ∃ v ∈ F ((p n).val t), HasDerivAt (p n).val v t :=
      ae_all_iff.mpr fun n => (ae_restrict_iff' measurableSet_Icc).mp (p n).property.2.2.2.2
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [hall,volume.ae_ne (0 : ℝ)] with t ht ht0
    intro ht'
    obtain ⟨n,h⟩ : ∃ n, t < R n := ⟨_, hN t⟩
    have hi : t ∈ Icc 0 (R n) := ⟨ht',h.le⟩
    obtain ⟨v,hv,hdv⟩ := ht n hi
    refine ⟨v, by rwa [eq n hi], hdv.congr_of_eventuallyEq ?_⟩
    filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hi.1 ht0.symm) h] with s hs using eq n hs
  · change EqOn y (p 0).val (Icc 0 T)
    exact (eq 0).mono (by simp [R])

theorem wholePaths : Specs.FourVolumes.EQ02.D03_10.wholePaths.{u} := by
  intro E _ _ _ F c hk hv hu hc hg
  constructor
  · intro I x h0 hi hx
    by_cases hb : BddAbove I
    · obtain ⟨y,hy,he⟩ := closePath hc hg h0 hi hb hx
      obtain ⟨d,hd,step⟩ := uniformStep hk hv hu hc hg
      obtain ⟨z,hz,hez⟩ := iteratePath hd step (le_csSup hb h0) hy
      have hsub : I ⊆ Icc 0 (sSup I) := fun _ ht => ⟨hi ht,le_csSup hb ht⟩
      exact ⟨z,hz,(hez.mono hsub).trans he⟩
    have e : I = Ici 0 := by
      refine Subset.antisymm hi ?_
      intro t ht
      obtain ⟨r,hr,htr⟩ := not_bddAbove_iff.mp hb t
      exact hx.1.out h0 hr ⟨ht,htr.le⟩
    exact ⟨x, e ▸ hx, fun _ _ => rfl⟩
  intro T hT
  have hs : ∀ A : Set E, IsCompact A → ∃ L : ℝ≥0, ∀ x : ℝ → E,
      InclusionPath univ F (Icc 0 T) x → x 0 ∈ A →
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖deriv x t‖ ≤ (L : ℝ) := by
    intro A hA
    obtain ⟨B,hB⟩ := hA.exists_bound_of_continuousOn (f := id) continuousOn_id
    exact ⟨⟨c * (1 + |B|) * Real.exp (c * T), by positivity⟩,
      fun x hx hi => speed hc hg B ⟨hT,le_rfl⟩ hx (hB _ hi)⟩
  exact ⟨fun _ hx => growth hc hg hT hx, hs,
    PathCompactness.pathCompactness hT isClosed_univ hk hv hu (fun A ha _ => hs A ha)⟩

end FourVolumes.EQ02.D03_10
