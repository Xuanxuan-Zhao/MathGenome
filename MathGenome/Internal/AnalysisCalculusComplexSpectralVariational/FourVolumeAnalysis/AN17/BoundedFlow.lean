import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LocalFlow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

open Set Metric Filter Topology

namespace FourVolumeAnalysis.AN17

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

-- A uniform restart time near each possible limit rules out finite endpoints.
omit [NormedSpace ℝ X] in
private lemma continueTimes (S : Set ℝ) (f : ℝ → X) (h0 : 0 ∈ S)
    (hl : LipschitzOnWith 1 f S)
    (step : ∀ z : X, ∃ r T : ℝ, 0 < r ∧ 0 < T ∧
      ∀ s ∈ S, f s ∈ ball z r → Ico s (s + T) ⊆ S) :
    Ici 0 ⊆ S := by
  intro b hb
  let A := S ∩ Icc 0 b
  have hn : A.Nonempty := ⟨0, h0, le_rfl, hb⟩
  have hu : BddAbove A := ⟨b, fun _ h => h.2.2⟩
  obtain ⟨u, _, ht, hm⟩ := exists_seq_tendsto_sSup hn hu
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (hl.cauchySeq_comp ht.cauchySeq (range_subset_iff.mpr fun n => (hm n).1))
  obtain ⟨r,T,hr,hT,hstep⟩ := step z
  obtain ⟨n,hz',ht'⟩ := ((hz.eventually (ball_mem_nhds z hr)).and
    (ht.eventually (lt_mem_nhds (show sSup A - T < sSup A by linarith)))).exists
  have h := hstep (u n) (hm n).1 hz'
  have hlt : sSup A < u n + T := sub_lt_iff_lt_add.mp ht'
  by_cases hbt : b < u n + T
  · exact h ⟨(hm n).2.2,hbt⟩
  · obtain ⟨a,ha,ha'⟩ := exists_between hlt
    have hua := (le_csSup hu (hm n)).trans ha.le
    exact (ha.not_ge (le_csSup hu (show a ∈ A from
      ⟨h ⟨hua,ha'⟩, (hm n).2.1.trans hua, ha'.le.trans (le_of_not_gt hbt)⟩))).elim

private def Sol (W : X → X) (f : ℝ → X) (s : Set ℝ) :=
  ∀ t ∈ s, HasDerivAt f (-W (f t)) t

variable {W : X → X} {f g : ℝ → X} {s t : ℝ}

omit [CompleteSpace X] in
private lemma speed (hb : ∀ x, ‖W x‖ ≤ 1) {D : Set ℝ} (hc : Convex ℝ D)
    (hf : Sol W f D) : LipschitzOnWith 1 f D := by
  apply hc.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun t => -W (f t)) (fun t ht => (hf t ht).hasDerivWithinAt)
  intro t _
  change ‖-W (f t)‖ ≤ (1 : ℝ)
  rw [norm_neg]
  exact hb _

omit [CompleteSpace X] in
private lemma glue (hf : Sol W f (Icc 0 s)) (hs : 0 ≤ s)
    (hg : Sol W g (Icc s t)) (ht : s ≤ t) (he : g s = f s) :
    ∃ k, k 0 = f 0 ∧ Sol W k (Icc 0 t) := by
  let k := fun u => if u ≤ s then f u else g u
  have left : EqOn k f (Iic s) := fun u hu => ite_eq_left hu
  have right : EqOn k g (Ici s) := by
    intro u hu
    rcases (show s ≤ u from hu).eq_or_lt with h|h
    · subst u
      exact (left (mem_Iic.mpr le_rfl)).trans he.symm
    exact ite_eq_right h.not_ge
  refine ⟨k,left hs,?_⟩
  intro u hu
  rcases lt_trichotomy u s with h|h|h
  · rw [left h.le]
    exact (hf u ⟨hu.1,h.le⟩).congr_of_eventuallyEq (left.eventuallyEq_of_mem (Iic_mem_nhds h))
  · subst u
    have l : HasDerivWithinAt k (-W (k s)) (Iic s) s := by
      rw [left (mem_Iic.mpr le_rfl)]
      exact (hf s ⟨hs,le_rfl⟩).hasDerivWithinAt.congr left (left (mem_Iic.mpr le_rfl))
    have r : HasDerivWithinAt k (-W (k s)) (Ici s) s := by
      rw [right (mem_Ici.mpr le_rfl)]
      exact (hg s ⟨le_rfl,ht⟩).hasDerivWithinAt.congr right (right (mem_Ici.mpr le_rfl))
    exact (l.union r).hasDerivAt (by simp)
  · rw [right h.le]
    exact (hg u ⟨h.le,hu.2⟩).congr_of_eventuallyEq (right.eventuallyEq_of_mem (Ici_mem_nhds h))

omit [CompleteSpace X] in
private lemma shift {T : ℝ} (ht : t ∈ Ico s (s+T))
    (hg : Sol W g (Ioo (-T) T)) :
    Sol W (fun u => g (u-s)) (Icc s t) := by
  intro u hu
  exact (hg (u-s) ⟨by linarith [ht.1,ht.2,hu.1],by linarith [ht.2,hu.2]⟩).comp_sub_const u s

private lemma globalTrajectory (hW : LocallyLipschitz W) (hb : ∀ x, ‖W x‖ ≤ 1)
    (x : X) : ∃ f : ℝ → X, f 0 = x ∧ Sol W f (Ici 0) := by
  let S := {t : ℝ | 0 ≤ t ∧ ∃ g : ℝ → X, g 0 = x ∧ Sol W g (Icc 0 t)}
  have zero : (0 : ℝ) ∈ S := by
    obtain ⟨r,T,hr,hT,G,hG,_⟩ := localFlow W hW hb x
    obtain ⟨e,d⟩ := hG x (mem_closedBall_self hr.le)
    exact ⟨le_rfl,G x,e,fun u hu => d u ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  have hex : ∀ t ∈ S, ∃ g : ℝ → X, g 0 = x ∧ Sol W g (Icc 0 t) :=
    fun _ ht => ht.2
  choose! g hg hd using hex
  let f := fun t => g t t
  have agree : ∀ t ∈ S, EqOn f (g t) (Icc 0 t) := by
    intro t ht s hs
    have hst : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hsm : s ∈ S := ⟨hs.1,g t,hg t ht,fun u hu => hd t ht u (hst hu)⟩
    exact flowUnique W hW ordConnected_Icc (left_mem_Icc.mpr hs.1)
      (hd s hsm) (fun u hu => hd t ht u (hst hu))
      ((hg s hsm).trans (hg t ht).symm) (right_mem_Icc.mpr hs.1)
  have lip : LipschitzOnWith 1 f S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have hm : max s t ∈ S := by rcases max_choice s t with h|h <;> rw [h] <;> assumption
    have h1 : s ∈ Icc 0 (max s t) := ⟨hs.1,le_max_left _ _⟩
    have h2 : t ∈ Icc 0 (max s t) := ⟨ht.1,le_max_right _ _⟩
    rw [agree _ hm h1, agree _ hm h2]
    exact (speed hb (convex_Icc _ _) (hd _ hm)).dist_le_mul _ h1 _ h2
  have all : Ici 0 ⊆ S := by
    apply continueTimes S f zero lip
    intro z
    obtain ⟨r,T,hr,hT,G,hG,_⟩ := localFlow W hW hb z
    refine ⟨r,T,hr,hT,?_⟩
    intro s hs hball t ht
    obtain ⟨e,d⟩ := hG (f s) (ball_subset_closedBall hball)
    obtain ⟨k,hk,dk⟩ := glue (hd s hs) hs.1 (shift ht d) ht.1 (by simpa using e)
    exact ⟨hs.1.trans ht.1,k,hk.trans (hg s hs),dk⟩
  have one := all (show (1 : ℝ) ∈ Ici 0 from mem_Ici.mpr zero_le_one)
  let F := fun u => if 0 < u then f u else g 1 u
  refine ⟨F, by simpa [F] using hg 1 one, ?_⟩
  intro t ht
  have aux : ∃ b ∈ S, t ≤ b ∧ F =ᶠ[𝓝 t] g b := by
    rcases (show 0 ≤ t from ht).eq_or_lt with h|h
    · subst t
      refine ⟨1,one,zero_le_one,?_⟩
      filter_upwards [Iic_mem_nhds zero_lt_one] with u hu
      dsimp [F]
      split
      · next h => exact agree 1 one ⟨h.le,hu⟩
      · rfl
    · have hl : t < t+1 := by linarith
      have hm := all (show t+1 ∈ Ici 0 from h.le.trans hl.le)
      refine ⟨t+1,hm,hl.le,?_⟩
      filter_upwards [Ioo_mem_nhds h hl] with u hu
      simp only [F, ite_eq_left hu.1]
      exact agree _ hm ⟨hu.1.le,hu.2.le⟩
  obtain ⟨b,hb',hle,he⟩ := aux
  rw [he.eq_of_nhds]
  exact (hd b hb' t ⟨ht,hle⟩).congr_of_eventuallyEq he

private lemma dependence (hW : LocallyLipschitz W) (hb : ∀ x, ‖W x‖ ≤ 1)
    (F : X → ℝ → X) (h0 : ∀ x, F x 0 = x) (hd : ∀ x, Sol W (F x) (Ici 0))
    (x : X) (t : ℝ) (ht : 0 ≤ t) : ContinuousAt (fun y => F y t) x := by
  let S := {s : ℝ | 0 ≤ s ∧ ContinuousAt (fun y => F y s) x}
  have zero : (0 : ℝ) ∈ S := ⟨le_rfl,by simp only [h0]; exact continuousAt_id⟩
  suffices Ici 0 ⊆ S from (this ht).2
  apply continueTimes S (F x) zero
    ((speed hb (convex_Ici _) (hd x)).mono (fun _ h => h.1))
  intro z
  obtain ⟨r,T,hr,hT,G,hG,_,C,hC⟩ := localFlow W hW hb z
  refine ⟨r,T,hr,hT,?_⟩
  intro s hs hball b hbt
  refine ⟨hs.1.trans hbt.1,?_⟩
  have hdif : b-s ∈ Ioo (-T) T := ⟨by linarith [hbt.1],by linarith [hbt.2]⟩
  have hc : ContinuousAt (fun v => G v (b-s)) (F x s) :=
    (hC _ hdif).continuousOn.continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hball) ball_subset_closedBall)
  have hs' : ContinuousAt (fun y => F y s) x := hs.2
  apply (hc.comp (f := fun y => F y s) hs').congr
  filter_upwards [hs' (isOpen_ball.mem_nhds hball)] with y hy
  obtain ⟨e,d⟩ := hG (F y s) (ball_subset_closedBall hy)
  exact flowUnique W hW ordConnected_Icc (left_mem_Icc.mpr hbt.1)
    (shift hbt d) (fun u hu => hd y u (hs.1.trans hu.1))
    (by simpa using e) (right_mem_Icc.mpr hbt.1)

theorem boundedFlow :
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (W : X → X), LocallyLipschitz W → (∀ x, ‖W x‖ ≤ 1) →
    ∃ F : X → ℝ → X,
      ContinuousOn (Function.uncurry F) (univ ×ˢ Ici 0) ∧
      ∀ x, F x 0 = x ∧ ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (F x) (-W (F x t)) t ∧
        ‖F x t - x‖ ≤ t ∧ (W x = 0 → F x t = x) := by
  intro X _ _ _ W hW hb
  choose F h0 hd using globalTrajectory hW hb
  have lip := fun x => speed hb (convex_Ici _) (hd x)
  refine ⟨F,?_,?_⟩
  · apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ 1 (fun x _ => lip x)
    exact fun t ht x _ => (dependence hW hb F h0 hd x t ht).continuousWithinAt
  intro x
  refine ⟨h0 x,fun t ht => ⟨hd x t ht,?_,?_⟩⟩
  · have h := (lip x).dist_le_mul t ht 0 (mem_Ici.mpr le_rfl)
    simpa [h0,dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg ht] using h
  · intro he
    have hc : Sol W (fun _ => x) (Ici 0) := by
      intro u _
      simpa [he] using (hasDerivAt_const u x)
    exact flowUnique W hW ordConnected_Ici (mem_Ici.mpr le_rfl)
      (hd x) hc (h0 x) ht

end FourVolumeAnalysis.AN17
