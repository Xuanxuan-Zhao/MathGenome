import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HigherHolder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalSchauder

noncomputable section
open Set Filter Topology
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.Localization.Higher
open Sobolev Parabolic.Systems Flat
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
variable {G : Background E} {α B : ℝ} {D : Set (X M)} {I : Set ℝ} {m : ℕ} {v : Fn M K}

theorem inclusion_of_charts (ho : expected_outer) (hi : expected_inner) :
    expected_inclusion := by
  intro M K _ E G m l hl α T ha ha' hT
  obtain ⟨P⟩ := exists_schauderCover G
  obtain ⟨A,hA,out⟩ := ho P m α T ha ha' hT
  obtain ⟨C,hC,inn⟩ := hi P l α T ha ha' hT
  obtain ⟨F,hF,toJ⟩ := controlled_to_jets M K m α T ha ha' hT
  obtain ⟨L,hL,ofJ⟩ := jets_to_controlled M K l α T ha ha' hT
  refine ⟨C * (L * (F * A)),by positivity,?_⟩
  intro a b hab ht I v hv
  let B := (holderNorm G.atlas I m α v).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have eq : ENNReal.ofReal B = holderNorm G.atlas I m α v :=
    ENNReal.ofReal_toReal hv.2.2.2.1.ne
  have aux (j : Fin P.count) (i : Fin E.rank) :=
    toJ _ _ a b (A*B) hab ht (by positivity) _
      (out a b hab ht v hv B hB eq.ge j i)
  have h := inn a b hab ht v (L*(F*(A*B))) (by positivity) (fun j i =>
    ofJ _ _ a b _ hab ht (by positivity) _
      (((aux j i).lower hl le_rfl).restrict Metric.isOpen_ball (uniqueDiffOn_Icc hab)
        (Metric.ball_subset_ball (P.margin j).le) Subset.rfl (fun _ _ => rfl)))
  refine ⟨h.1,h.2.trans ?_⟩
  rw [← eq,← ENNReal.ofReal_mul (by positivity)]
  simp only [mul_assoc,le_refl]

theorem limit_mem_of_charts (ho : expected_outer) (hi : expected_inner) :
    expected_limit_mem := by
  intro M K _ E G m α a b B ha ha' hab hB I ι L _ u v hu hv
  obtain ⟨P⟩ := exists_schauderCover G
  have ht := sub_pos.mpr hab
  obtain ⟨A,hA,out⟩ := ho P m α (b-a) ha ha' ht
  obtain ⟨C,_,inn⟩ := hi P m α (b-a) ha ha' ht
  obtain ⟨F,hF,toJ⟩ := controlled_to_jets M K m α (b-a) ha ha' ht
  obtain ⟨H,hH,ofJ⟩ := jets_to_controlled M K m α (b-a) ha ha' ht
  refine (inn a b hab le_rfl v (H*(F*(A*B))) (by positivity) ?_).1
  intro j i
  apply ofJ _ _ a b _ hab le_rfl (by positivity)
  apply Jets.limit_ball (L := L) (u := fun n => rawComponents P (u n) j i) hab ha
  · filter_upwards [hu] with n hn
    exact (toJ _ _ a b _ hab le_rfl (by positivity) _
      (out a b hab le_rfl _ hn.1 B hB hn.2 j i)).restrict Metric.isOpen_ball
        (uniqueDiffOn_Icc hab) (Metric.ball_subset_ball (P.margin j).le)
        Subset.rfl (fun _ _ => rfl)
  intro p hp
  let c := G.atlas.center (P.index j)
  let x := (chart c).symm p.1
  let f := (E.coord x x).symm.trans (E.coord c x)
  have hc : Continuous (fun y => f y i) :=
    (continuous_apply i).comp f.toLinearMap.continuous_of_finiteDimensional
  simpa only [rawComponents,x,c,Function.comp_def,f,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using
    (hc.tendsto _).comp (hv p.2 hp.2 x)


lemma stationary_jets {z : X M} {R : ℝ} (hr : 0 < R) (ha : 0 < α) (ha' : α < 1)
    (k : ℕ) {w : X M → K} (hw : ContDiffOn ℝ ∞ w (Metric.closedBall z R)) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Set ℝ, UniqueDiffOn ℝ I →
      Jets M (Metric.ball z R) I k α C (fun p => w p.1) := by
  induction k generalizing w with
  | zero =>
    obtain ⟨A,hA,h⟩ := Charts.smooth_bound (M := M) ha ha' hw
    refine ⟨A,hA,fun I _ => ?_⟩
    rw [Jets]
    exact ⟨⟨hA.le,(h I).size,(h I).diff⟩,by omega,by omega⟩
  | succ k ih =>
    obtain ⟨A,hA,h⟩ := ih hw
    obtain ⟨B,hB,hb⟩ := Charts.uniform_finite (fun i =>
      ih (Charts.dir_smooth (M := M) hr hw i))
    let C : ℝ := A + Fintype.card (Ix M) * B
    have hc : A ≤ C := le_add_of_nonneg_right (by positivity)
    have hC := hA.trans_le hc
    refine ⟨C,hC,fun I hi => ?_⟩
    rw [Jets]
    refine ⟨(h I hi).val.mono Subset.rfl hc,fun _ => ⟨?_,?_,?_⟩,fun hk => ⟨?_,?_⟩⟩
    · intro x hx t ht u hu
      rw [sub_self,norm_zero]
      positivity
    · intro p hp
      exact (hw.contDiffAt (mem_of_superset (Metric.isOpen_ball.mem_nhds hp.1)
        Metric.ball_subset_closedBall)).differentiableAt (by simp)
    · intro e he
      let g (i : Ix M) : Fn M K := fun p =>
        e i • Charts.dirWithin (M := M) (Metric.closedBall z R) w i p.1
      have hg (i) : Jets M (Metric.ball z R) I k α B (g i) := by
        obtain ⟨c,hc',hh⟩ := hb i
        exact ((hh I hi).smul (e i) Metric.isOpen_ball hi).lower le_rfl
          ((mul_le_of_le_one_left (hh I hi).val.pos ((norm_le_pi_norm e i).trans he)).trans hc')
      apply ((jetsSum Metric.isOpen_ball hi hg).lower (show k+1-1 ≤ k by omega)
        (show _ ≤ C from le_add_of_nonneg_left hA.le)).restrict Metric.isOpen_ball hi
        Subset.rfl Subset.rfl
      intro p hp
      have hn : Metric.closedBall z R ∈ 𝓝 p.1 :=
        mem_of_superset (Metric.isOpen_ball.mem_nhds hp.1) Metric.ball_subset_closedBall
      simp only [dx,g,Charts.dirWithin,fderivWithin_of_mem_nhds hn,
        RCLike.real_smul_eq_coe_mul]
      exact Charts.expand_linear (M := M) _ _
    · intro p hp
      exact differentiableWithinAt_const (w p.1)
    · apply (((h I hi).smul (0:ℝ) Metric.isOpen_ball hi).lower
        (show k+1-2 ≤ k by omega) (show ‖(0:ℝ)‖*A ≤ C by simpa using hC.le)).restrict
        Metric.isOpen_ball hi Subset.rfl Subset.rfl
      intro p hp
      simp [dt]

theorem outer : expected_outer := by
  intro M K _ E G P m α T ha ha' ht
  obtain ⟨A,hA,toJ⟩ := controlled_to_jets M K m α T ha ha' ht
  obtain ⟨W,hW,hw⟩ := Charts.uniform_finite (fun j =>
    stationary_jets (M := M) ((P.pos j).trans (P.margin j)) ha ha' m (Charts.weight_smooth P j))
  obtain ⟨F,hF,ofJ⟩ := jets_to_controlled M K m α T ha ha' ht
  refine ⟨F * (2^(m+1)*W*A),by positivity,?_⟩
  intro a b hab hT I v hv B hB hn j i
  have hi := uniqueDiffOn_Icc hab
  obtain ⟨w,hw',h⟩ := hw j
  have hwJ := (h I hi).lower le_rfl hw'
  have hc := Charts.component_control (G := G) hv hn (P.index j) i
  have hs := controlled_restrict (Charts.domain_open G.closed _).uniqueDiffOn
    Metric.isOpen_ball.uniqueDiffOn hi hi (Metric.ball_subset_closedBall.trans (P.inside j))
    Subset.rfl hc (fun _ _ => rfl)
  have hj := hwJ.mul (toJ _ _ a b B hab hT hB _ hs) Metric.isOpen_ball hi
  rw [mul_assoc F,mul_assoc _ A]
  apply ofJ _ _ a b _ hab hT (by positivity)
  exact hj.restrict Metric.isOpen_ball hi Subset.rfl Subset.rfl
    (fun p hp => Charts.weight_eq P j v i p (Metric.ball_subset_closedBall hp.1))


lemma glue_jets {L : Set (X M)} {δ : ℝ} (hd : 0 < δ) (ha : 0 < α)
    (hB : 0 ≤ B) (hop : IsOpen D) (hc : IsClosed L)
    (hz : ∀ p ∈ D ×ˢ I, p.1 ∉ L → v p = 0)
    (hl : ∀ x ∈ L, Jets M (Metric.ball x δ) I m α B v) :
    Jets M D I m α ((1+2/δ^α)*B) v := by
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    have hn (x) (hx : x ∈ D) (hx' : x ∉ L) (t) (ht : t ∈ I) :
        (fun y => v (y,t)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hop.mem_nhds hx,hc.isOpen_compl.mem_nhds hx'] with y hy h
      exact hz (y,t) ⟨hy,ht⟩ h
    have hb (p) (hp : p ∈ D ×ˢ I) : ‖v p‖ ≤ B := by
      by_cases h : p.1 ∈ L
      · exact (hl _ h).val.norm p ⟨Metric.mem_ball_self hd,hp.2⟩
      rw [hz p hp h,norm_zero]
      exact hB
    have he : B ≤ (1+2/δ^α)*B :=
      le_mul_of_one_le_left hB (le_add_of_nonneg_right (by positivity))
    rw [Jets]
    refine ⟨⟨hB.trans he,fun p hp => (hb p hp).trans he,
      Charts.glue_diff (M := M) hd ha hB hz hb ?_⟩,fun h => ⟨?_,?_,?_⟩,fun h => ⟨?_,?_⟩⟩
    · intro p hp h q hq hdist
      exact (hl _ h).val.diff p ⟨Metric.mem_ball_self hd,hp.2⟩ q ⟨hdist,hq.2⟩
    · intro x hx t ht u hu
      by_cases hx' : x ∈ L
      · exact (((hl _ hx').space h).1 x (Metric.mem_ball_self hd) t ht u hu).trans
          (mul_le_mul_of_nonneg_right he (by positivity))
      rw [hz (x,t) ⟨hx,ht⟩ hx',hz (x,u) ⟨hx,hu⟩ hx',sub_self,norm_zero]
      positivity
    · intro p hp
      by_cases hx : p.1 ∈ L
      · exact ((hl _ hx).space h).2.1 p ⟨Metric.mem_ball_self hd,hp.2⟩
      exact (differentiableAt_const (0:K)).congr_of_eventuallyEq
        (hn _ hp.1 hx _ hp.2)
    · intro e he'
      refine ih (m-1) (by omega) ?_ (fun x hx => ((hl x hx).space h).2.2 e he')
      intro p hp hx
      unfold dx
      rw [(hn _ hp.1 hx _ hp.2).fderiv_eq]
      simp
    · intro p hp
      by_cases hx : p.1 ∈ L
      · exact ((hl _ hx).time h).1 p ⟨Metric.mem_ball_self hd,hp.2⟩
      exact (differentiableWithinAt_const (0:K)).congr
        (fun t ht => hz (p.1,t) ⟨hp.1,ht⟩ hx) (hz p hp hx)
    · refine ih (m-2) (by omega) ?_ (fun x hx => ((hl x hx).time h).2)
      intro p hp hx
      unfold dt
      rw [derivWithin_congr (f := fun _ => (0:K))
        (fun t ht => hz (p.1,t) ⟨hp.1,ht⟩ hx) (hz p hp hx)]
      simp


lemma jet_matrix {z : X M} {R : ℝ} (hr : 0 < R) (ha : 0 < α) (ha' : α < 1)
    (k : ℕ) {ι : Type} [Fintype ι] {w : ι → X M → K}
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) (Metric.closedBall z R)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ), UniqueDiffOn ℝ I →
    ∀ (B : ℝ), 0 ≤ B → ∀ f : ι → Fn M K,
    (∀ i, Jets M (Metric.ball z R) I k α B (f i)) →
    Jets M (Metric.ball z R) I k α (C*B) (fun p => ∑ i, w i p.1 * f i p) := by
  obtain ⟨A,hA,h⟩ := Charts.uniform_finite (fun i =>
    stationary_jets (M := M) hr ha ha' k (hw i))
  refine ⟨1+Fintype.card ι*(2^(k+1)*A),by positivity,fun I hi B hB f hf => ?_⟩
  have g (i : ι) : Jets M (Metric.ball z R) I k α (2^(k+1)*A*B)
      (fun p => w i p.1 * f i p) := by
    obtain ⟨a,ha,h⟩ := h i
    exact ((h I hi).lower le_rfl ha).mul (hf i) Metric.isOpen_ball hi
  apply (jetsSum Metric.isOpen_ball hi g).lower le_rfl
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hB

lemma jets_directions (hop : IsOpen D) (hi : UniqueDiffOn ℝ I)
    (hB : 0 ≤ B) (h : ∀ i, Jets M D I m α B (dx M (Charts.axisVec M i) v))
    (e : X M) (he : ‖e‖ ≤ 1) :
    Jets M D I m α (Fintype.card (Ix M)*B) (dx M e v) := by
  have g (i : Ix M) := ((h i).smul (e i) hop hi).lower le_rfl
    (mul_le_of_le_one_left hB ((norm_le_pi_norm e i).trans he))
  apply (jetsSum hop hi g).restrict hop hi Subset.rfl Subset.rfl
  intro p hp
  simp only [dx,RCLike.real_smul_eq_coe_mul]
  exact Charts.expand_linear (M := M) _ _


lemma jets_change {z : X M} {R : ℝ} {φ : X M → X M} (h : Charts.Change M D z R φ)
    (K : Type) [RCLike K] (ha : 0 < α) (ha' : α < 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Set ℝ, UniqueDiffOn ℝ I →
      ∀ (B : ℝ) (v : Fn M K), Jets M D I k α B v →
      Jets M (Metric.ball z R) I k α (C*B) (fun p => v (φ p.1,p.2)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      obtain ⟨L,hL,_,hl⟩ := h.bound
      have h0 := zero_lt_one.trans_le hL
      refine ⟨L^α,by positivity,fun I _ B v hv => ?_⟩
      have hB := hv.val.pos
      have hm (p : X M × ℝ) (hp : p ∈ Metric.ball z R ×ˢ I) :
          (φ p.1,p.2) ∈ D ×ˢ I := ⟨h.mem hp.1,hp.2⟩
      rw [Jets]
      refine ⟨⟨by positivity,fun p hp => (hv.val.norm _ (hm p hp)).trans
        (le_mul_of_one_le_left hB (Real.one_le_rpow hL ha.le)),?_⟩,by omega,by omega⟩
      intro p hp q hq
      have he : distance (M := M) (φ p.1,p.2) (φ q.1,q.2) ≤ L * distance (M := M) p q := by
        unfold distance
        rw [mul_add]
        exact add_le_add (hl _ hp.1 _ hq.1) (le_mul_of_one_le_left (Real.sqrt_nonneg _) hL)
      refine (hv.val.diff _ (hm p hp) _ (hm q hq)).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (distance_nonneg _ _) he ha.le) hB).trans_eq ?_
      rw [Real.mul_rpow h0.le (distance_nonneg _ _)]
      ring
    | succ k =>
      obtain ⟨A,hA,pa⟩ := ih k (by omega)
      obtain ⟨F,hF,pf⟩ := ih (k+1-2) (by omega)
      obtain ⟨W,hW,hw⟩ := Charts.uniform_finite (fun i =>
        jet_matrix (M := M) h.pos ha ha' k (h.factor K i))
      let C := max (max A F) (max 1 (Fintype.card (Ix M)*(W*A)))
      have hAC : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      have hFC : F ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      refine ⟨C,hA.trans_le hAC,fun I hi B v hv => ?_⟩
      have hB := hv.val.pos
      obtain ⟨ht,hs,hg⟩ := hv.space (by omega)
      rw [Jets]
      refine ⟨(pa I hi B v (hv.lower (by omega) le_rfl)).val.mono Subset.rfl
        (mul_le_mul_of_nonneg_right hAC hB),fun _ => ⟨?_,?_,?_⟩,fun hk => ?_⟩
      · intro x hx t ht' u hu
        exact (ht _ (h.mem hx) t ht' u hu).trans
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB hC) (by positivity))
      · intro p hp
        exact (hs (φ p.1,p.2) ⟨h.mem hp.1,hp.2⟩).comp p.1 (h.deriv hp.1)
      · intro e he
        apply Jets.lower (l := k+1-1) (k := k+1-1)
          (B := Fintype.card (Ix M)*(W*(A*B))) _ le_rfl
        · rw [← mul_assoc W,← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hB
        apply jets_directions Metric.isOpen_ball hi (by positivity) _ e he
        intro i
        obtain ⟨w,hw',pw⟩ := hw i
        have hj (j : Ix M) := pa I hi B _ (hg (Charts.axisVec M j)
          (by simp [Charts.axisVec,Pi.norm_single]))
        apply ((pw I hi _ (by positivity) _ hj).lower le_rfl
          (mul_le_mul_of_nonneg_right hw' (by positivity))).restrict
          Metric.isOpen_ball hi Subset.rfl Subset.rfl
        intro p hp
        let u := fun x => v (x,p.2)
        change fderiv ℝ (u ∘ φ) p.1 (Charts.axisVec M i) = _
        rw [fderiv_comp _ (show DifferentiableAt ℝ u (φ p.1) from
          hs (φ p.1,p.2) ⟨h.mem hp.1,hp.2⟩) (h.deriv hp.1),
          ContinuousLinearMap.comp_apply, Charts.expand_linear (M := M)]
        simp only [Charts.changeFactor,Charts.dirWithin,
          fderivWithin_of_mem_nhds (Metric.closedBall_mem_nhds_of_mem hp.1),dx,u]
      · obtain ⟨ht',hj⟩ := hv.time hk
        exact ⟨fun p hp => ht' (φ p.1,p.2) ⟨h.mem hp.1,hp.2⟩,
          (pf I hi B _ hj).lower le_rfl (mul_le_mul_of_nonneg_right hFC hB)⟩


lemma component_jets (P : SchauderCover G) (u : Fin G.atlas.count) (i : Fin E.rank)
    (k : ℕ) (ha : 0 < α) (ha' : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Set ℝ, UniqueDiffOn ℝ I → ∀ (v : Path E) (B : ℝ), 0 ≤ B →
      (∀ j l, Jets M (Metric.ball (P.center j) (P.r j)) I k α B (rawComponents P v j l)) →
      Jets M (domain E (G.atlas.center u) univ) I k α (C*B)
        (fun p => component G.atlas (v p.2) u i p.1) := by
  obtain ⟨d,hd,hs⟩ := Charts.overlap_number P u
  obtain ⟨n,j,z,R,hR,hsub,δ,hδ,hc⟩ := Charts.finite_balls (M := M)
    (Charts.core_compact G u) (Charts.overlap P u) (Charts.overlap_open P u) (by
      intro x hx
      obtain ⟨l,hl⟩ := hs x hx
      exact mem_iUnion.mpr ⟨l,hl (Metric.mem_ball_self hd)⟩)
  have ch (l : Fin n) : Charts.Change M (Metric.ball (P.center (j l)) (P.r (j l)))
      (z l) (R l) (Charts.changeChart P u (j l)) :=
    ⟨hR l,Metric.isOpen_ball,fun _ hy => (hsub l hy).2.2,
      (Charts.transition_smooth P u (j l)).1.mono (hsub l)⟩
  obtain ⟨A,hA,h⟩ := Charts.uniform_finite (fun l => jets_change (ch l) K ha ha' k)
  obtain ⟨W,hW,hw⟩ := Charts.uniform_finite (fun l =>
    jet_matrix (M := M) (hR l) ha ha' k (fun r =>
      ((Charts.transition_smooth P u (j l)).2 i r).mono (hsub l)))
  refine ⟨(1+2/δ^α)*(W*A),by positivity,fun I hi v B hB hv => ?_⟩
  rw [mul_assoc _ (W*A),mul_assoc W]
  apply glue_jets hδ ha (by positivity) (Charts.domain_open G.closed _)
    (Charts.core_compact G u).isClosed
  · exact fun p hp hn => Charts.component_off_core G u hp.1 hn _ i
  intro x hx
  obtain ⟨l,hl⟩ := hc x hx
  obtain ⟨a,ha,pa⟩ := h l
  obtain ⟨w,hw,pw⟩ := hw l
  have g (r) := (pa I hi B _ (hv (j l) r)).lower le_rfl
    (mul_le_mul_of_nonneg_right ha hB)
  have t := (pw I hi (A*B) (by positivity) _ g).lower le_rfl
    (mul_le_mul_of_nonneg_right hw (by positivity))
  apply t.restrict Metric.isOpen_ball hi hl Subset.rfl
  intro p hp
  exact Charts.transition_formula P u (j l)
    (hsub l (Metric.ball_subset_closedBall (hl hp.1))) v p.2 i

theorem inner : expected_inner := by
  intro M K _ E G P m α T ha ha' ht
  obtain ⟨A,hA,toJ⟩ := controlled_to_jets M K m α T ha ha' ht
  let J := Fin G.atlas.count × Fin E.rank
  obtain ⟨C,hC,hc⟩ := Charts.uniform_finite (fun p : J => component_jets P p.1 p.2 m ha ha')
  let F := ((m:ℝ)+1)^2*3*(C*A)
  have hF : 0 < F := by unfold F; positivity
  refine ⟨1+∑ _j : Fin G.atlas.count, ∑ _i : Fin E.rank, F,by positivity,?_⟩
  intro a b hab hT I v B hB hv
  have hi := uniqueDiffOn_Icc hab
  have g (j i) : Jets M (domain E (G.atlas.center j) univ) I m α (C*(A*B))
      (fun p => component G.atlas (v p.2) j i p.1) := by
    obtain ⟨c,hle,h⟩ := hc (j,i)
    exact (h I hi v (A*B) (by positivity) (fun l r =>
      toJ _ _ a b B hab hT hB _ (hv l r))).lower le_rfl
        (mul_le_mul_of_nonneg_right hle (by positivity))
  suffices ∀ H : ℝ, H = 1 + ∑ _j : Fin G.atlas.count, ∑ _i : Fin E.rank, F →
      holderNorm G.atlas I m α v ≤ ENNReal.ofReal (H*B) by
    have hn := this _ rfl
    exact ⟨⟨G.closed,ha,ha',hn.trans_lt ENNReal.ofReal_lt_top,
      fun j i => Comparison.jets_regular (Charts.domain_open G.closed _) hi ha (g j i)⟩,hn⟩
  rintro _ rfl
  unfold Parabolic.Systems.holderNorm
  have bound (j i) := Comparison.jets_cost (Charts.domain_open G.closed _) ha (g j i)
  apply le_trans (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum fun i _ => bound j i))
  apply le_trans _ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hB))
  simp only [Finset.sum_mul]
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg hF.le hB)]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hF.le hB)]
  simp only [F,mul_assoc]

theorem inclusion : expected_inclusion := inclusion_of_charts outer inner
theorem limit_mem : expected_limit_mem := limit_mem_of_charts outer inner


def jointLinear (M : Manifold) (I : Set ℝ) (v : Fn M K) (p : X M × ℝ) :
    X M × ℝ →L[ℝ] K :=
  (fderiv ℝ (fun x => v (x,p.2)) p.1).coprod
    ((1 : ℝ →L[ℝ] ℝ).smulRight (dt M I v p))

lemma joint_deriv (h : Jets M D I 2 α B v) (ha : 0 < α) (hi : Convex ℝ I)
    (p) (hp : p ∈ D ×ˢ I) :
    HasFDerivWithinAt v (jointLinear M I v p) (D ×ˢ I) p := by
  have hs := ((h.space (by decide)).2.1 p hp).hasFDerivAt
  obtain ⟨ht,hg⟩ := h.time (by decide)
  have hB := h.val.pos
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at hs
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have he := half_pos hε
  have hc : ContinuousAt (fun q => B * distance (M := M) q p ^ α) p := by
    unfold distance
    fun_prop (disch := positivity)
  have hh : ∀ᶠ q in 𝓝 p, B * distance (M := M) q p ^ α < ε/2 :=
    hc.eventually (gt_mem_nhds (by simpa [distance,Real.zero_rpow ha.ne'] using he))
  have hf : Tendsto Prod.fst (𝓝[D ×ˢ I] p) (𝓝 p.1) :=
    continuous_fst.continuousWithinAt
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,hf.eventually (hs he),
    eventually_mem_nhdsWithin] with q hq hs' hq'
  let S := I ∩ Metric.closedBall p.2 (dist q.2 p.2)
  let d := dt M I v p
  have hd (z) (hz : z ∈ S) :
      HasDerivWithinAt (fun t => v (q.1,t) - (t-p.2) • d) (dt M I v (q.1,z) - d) S z := by
    have hd' : HasDerivAt (fun t : ℝ => (t-p.2) • d) d z := by
      simpa using (((hasDerivAt_id' z).sub_const p.2).smul_const d)
    exact (((ht (q.1,z) ⟨hq'.1,hz.1⟩).hasDerivWithinAt).sub
      hd'.hasDerivWithinAt).mono inter_subset_left
  have hb (z) (hz : z ∈ S) : ‖dt M I v (q.1,z) - d‖ ≤ ε/2 := by
    have hle := Metric.mem_closedBall.mp hz.2
    simp only [Real.dist_eq] at hle
    have he' : distance (M := M) (q.1,z) p ≤ distance (M := M) q p :=
      add_le_add le_rfl (Real.sqrt_le_sqrt hle)
    exact (hg.val.diff (q.1,z) ⟨hq'.1,hz.1⟩ _ hp).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (distance_nonneg _ _) he' ha.le) hB).trans hq.le)
  have ht' := (hi.inter (convex_closedBall p.2 (dist q.2 p.2))).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb ⟨hp.2,Metric.mem_closedBall_self dist_nonneg⟩ ⟨hq'.2,Metric.mem_closedBall.mpr le_rfl⟩
  rw [sub_self,zero_smul,sub_zero,sub_right_comm] at ht'
  have ht'' := ht'.trans (mul_le_mul_of_nonneg_left (show ‖q.2-p.2‖ ≤ ‖q-p‖ from
    le_max_right _ _) he.le)
  have hs'' := le_trans hs' (mul_le_mul_of_nonneg_left (show ‖q.1-p.1‖ ≤ ‖q-p‖ from
    le_max_left _ _) he.le)
  have hr := (norm_add_le _ _).trans (add_le_add ht'' hs'')
  rw [← add_mul,add_halves] at hr
  refine le_trans (le_of_eq (congrArg norm ?_)) hr
  simp [jointLinear,d]
  <;> abel

lemma jets_joint_smooth (ho : IsOpen D) (hi : Convex ℝ I) (hu : UniqueDiffOn ℝ I)
    (ha : 0 < α) (h : ∀ k, ∃ B, Jets M D I k α B v) :
    ContDiffOn ℝ ∞ v (D ×ˢ I) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing v with
  | zero =>
    obtain ⟨B,hb⟩ := h 0
    simpa using Comparison.continuous_bound ha hb.val
  | succ n ih =>
    obtain ⟨B,hb⟩ := h 2
    have hj := joint_deriv hb ha hi
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderiv_apply (fun p hp => (hj p hp).differentiableWithinAt)
      (by simp) (fun e => ?_)
    have ht : ContDiffOn ℝ n (dt M I v) (D ×ˢ I) := by
      apply ih
      intro k
      obtain ⟨C,hc⟩ := h (k+2)
      exact ⟨C,(hc.time (by omega)).2⟩
    have hx (i : Ix M) : ContDiffOn ℝ n (dx M (Charts.axisVec M i) v) (D ×ˢ I) := by
      apply ih
      intro k
      obtain ⟨C,hc⟩ := h (k+1)
      exact ⟨C,(hc.space (by omega)).2.2 _ (by simp [Charts.axisVec,Pi.norm_single])⟩
    have hg : ContDiffOn ℝ n (fun p => ∑ i, (e.1 i : K) * dx M (Charts.axisVec M i) v p)
        (D ×ˢ I) := ContDiffOn.sum (fun i _ => contDiffOn_const.mul (hx i))
    apply (hg.add ((contDiffOn_const (c := e.2)).smul ht)).congr
    intro p hp
    rw [(hj p hp).fderivWithin ((ho.uniqueDiffOn.prod hu) p hp)]
    simp only [jointLinear,ContinuousLinearMap.coprod_apply,ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self,dx]
    rw [Charts.expand_linear (M := M)]
    rfl


lemma smooth_base {z : X M} {R a b : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hv : ContDiffOn ℝ ∞ v (Metric.closedBall z R ×ˢ Icc a b)) :
    ∃ A : ℝ, 0 < A ∧ BoundOn M (Metric.ball z R ×ˢ Icc a b) α A v ∧
      TimeBound M (Metric.ball z R) (Icc a b) α A v := by
  have hc := (isCompact_closedBall z R).prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨L,hL⟩ := hv.exists_lipschitzOnWith (by simp)
    ((convex_closedBall _ _).prod (convex_Icc _ _)) hc
  let A : ℝ := 1 + |C| + |C| + L
  have hA : 0 < A := by unfold A; positivity
  have sub : Metric.ball z R ×ˢ Icc a b ⊆ Metric.closedBall z R ×ˢ Icc a b :=
    prod_mono Metric.ball_subset_closedBall Subset.rfl
  have bound (p) (hp : p ∈ Metric.ball z R ×ˢ Icc a b) (q) (hq : q ∈ Metric.ball z R ×ˢ Icc a b)
      (d β : ℝ) (hd : 0 ≤ d) (hb : 0 < β) (hb' : β ≤ 1) (hs : d ≤ 1 → dist p q ≤ d) :
      ‖v p-v q‖ ≤ A*d^β := by
    by_cases h : d ≤ 1
    · rw [← dist_eq_norm]
      apply (hL.dist_le_mul _ (sub hp) _ (sub hq)).trans
      apply mul_le_mul _ _ dist_nonneg hA.le
      · exact le_add_of_nonneg_left (by positivity)
      · exact (hs h).trans (by simpa using Comparison.short_power hd h hb hb')
    apply (norm_sub_le _ _).trans
    refine (add_le_add (hC p (sub hp)) (hC q (sub hq))).trans
      (le_trans ?_ (le_mul_of_one_le_right hA.le (Real.one_le_rpow (le_of_not_ge h) hb.le)))
    unfold A
    linarith [le_abs_self C,L.coe_nonneg]
  refine ⟨A,hA,⟨hA.le,fun p hp => (hC _ (sub hp)).trans ?_,?_⟩,?_⟩
  · unfold A
    linarith [le_abs_self C,abs_nonneg C,L.coe_nonneg]
  · intro p hp q hq
    apply bound p hp q hq _ _ (distance_nonneg _ _) ha ha'.le
    intro h
    rw [Prod.dist_eq,Real.dist_eq]
    unfold distance at *
    refine max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ?_
    have hl : Real.sqrt |p.2-q.2| ≤ 1 := (le_add_of_nonneg_left dist_nonneg).trans h
    nlinarith [Real.sq_sqrt (abs_nonneg (p.2-q.2)),Real.sqrt_nonneg |p.2-q.2|,
      show 0 ≤ dist p.1 q.1 from dist_nonneg]
  intro x hx t ht u hu
  apply bound (x,t) ⟨hx,ht⟩ (x,u) ⟨hx,hu⟩ _ _ (abs_nonneg _) (by positivity) (by linarith)
  intro _
  simp [Prod.dist_eq,Real.dist_eq]


lemma smooth_jets {z : X M} {R a b : ℝ} (hr : 0 < R) (hab : a < b)
    (ha : 0 < α) (ha' : α < 1)
    (hv : ContDiffOn ℝ ∞ v (Metric.closedBall z R ×ˢ Icc a b)) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ Jets M (Metric.ball z R) (Icc a b) k α A v := by
  let U := Metric.closedBall z R
  let I := Icc a b
  have hi := uniqueDiffOn_Icc hab
  have hu : UniqueDiffOn ℝ U := uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨z,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    let d := fderivWithin ℝ v (U ×ˢ I)
    have hd (e : X M × ℝ) : ContDiffOn ℝ ∞ (fun p => d p e) (U ×ˢ I) :=
      (hv.fderivWithin (hu.prod hi) (by simp : (∞ : ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))).clm_apply contDiffOn_const
    have hx (p : X M × ℝ) (hp : p ∈ Metric.ball z R ×ˢ I) :
        HasFDerivAt (fun x => v (x,p.2))
          ((d p).comp (ContinuousLinearMap.inl ℝ (X M) ℝ)) p.1 := by
      have h := (hv.differentiableOn (by simp) p
        ⟨Metric.ball_subset_closedBall hp.1,hp.2⟩).hasFDerivWithinAt
      exact (h.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2).hasFDerivWithinAt
        (show MapsTo (fun x => (x,p.2)) U (U ×ˢ I) from fun _ hy => ⟨hy,hp.2⟩)).hasFDerivAt
          (Metric.closedBall_mem_nhds_of_mem hp.1)
    have ht (p : X M × ℝ) (hp : p ∈ Metric.ball z R ×ˢ I) :
        HasDerivWithinAt (fun t => v (p.1,t)) (d p (0,1)) I p.2 := by
      have h := (hv.differentiableOn (by simp) p
        ⟨Metric.ball_subset_closedBall hp.1,hp.2⟩).hasFDerivWithinAt
      exact h.comp_hasDerivWithinAt p.2
        (((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).hasDerivWithinAt)
        (show MapsTo (fun t => (p.1,t)) I (U ×ˢ I) from fun _ hy =>
          ⟨Metric.ball_subset_closedBall hp.1,hy⟩)
    obtain ⟨A,hA,hv',ht'⟩ := smooth_base ha ha' hv
    cases k with
    | zero =>
      refine ⟨A,hA,?_⟩
      rw [Jets]
      exact ⟨hv',by omega,by omega⟩
    | succ k =>
      obtain ⟨F,hF,hf⟩ := ih (k+1-2) (by omega) (hd (0,1))
      obtain ⟨W,hW,hw⟩ := Charts.uniform_finite (fun i : Ix M =>
        ih k (by omega) (hd (Charts.axisVec M i,0)))
      let C := A + F + Fintype.card (Ix M)*W
      have ac : A ≤ C := by unfold C; linarith [show 0 ≤ (Fintype.card (Ix M) : ℝ)*W by positivity]
      refine ⟨C,hA.trans_le ac,?_⟩
      rw [Jets]
      refine ⟨hv'.mono Subset.rfl ac,fun _ => ⟨fun x hx t ht u hu =>
        (ht' x hx t ht u hu).trans (mul_le_mul_of_nonneg_right ac (by positivity)),
        fun p hp => (hx p hp).differentiableAt,?_⟩,
        fun _ => ⟨fun p hp => (ht p hp).differentiableWithinAt,?_⟩⟩
      · intro e he
        refine (jets_directions (v := v) Metric.isOpen_ball hi hW.le ?_ e he).lower
          le_rfl (le_add_of_nonneg_left (add_nonneg hA.le hF.le))
        intro i
        obtain ⟨c,hle,h⟩ := hw i
        apply (h.lower le_rfl hle).restrict Metric.isOpen_ball hi Subset.rfl Subset.rfl
        intro p hp
        unfold dx
        rw [(hx p hp).fderiv]
        rfl
      · have fc : F ≤ C := (le_add_of_nonneg_left hA.le).trans (le_add_of_nonneg_right
          (show 0 ≤ (Fintype.card (Ix M) : ℝ)*W by positivity))
        exact (hf.lower le_rfl fc).restrict Metric.isOpen_ball hi Subset.rfl Subset.rfl
          (fun p hp => (ht p hp).derivWithin (hi _ hp.2))


lemma smooth_of_cover (P : SchauderCover G) {u : Path E}
    (h : ∀ j i, ContDiffOn ℝ ∞ (rawComponents P u j i)
      (Metric.ball (P.center j) (P.R j) ×ˢ I)) : SmoothPath I u := by
  intro a
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_of_locally_contDiffOn
  intro p hp
  obtain ⟨j,hj,hc⟩ := P.covers ((chart a).symm p.1)
  let b := G.atlas.center (P.index j)
  let φ := fun y => chart b ((chart a).symm y)
  let U := domain E a univ ∩ ((chart a).symm ⁻¹' patch E b ∩
    φ ⁻¹' Metric.ball (P.center j) (P.R j))
  have hn : U ∈ 𝓝 p.1 := by
    have hd := (Charts.domain_open (E := E) G.closed _).mem_nhds hp.1
    have hinv : ContinuousAt (chart a).symm p.1 :=
      ((continuousOn_extChartAt_symm (I := M.model) a).mono
        (fun y (hy : y ∈ domain E a univ) => (Charts.domain_target hy).1)).continuousAt hd
    exact inter_mem hd (inter_mem (hinv.preimage_mem_nhds
      (inter_mem (extChartAt_source_mem_nhds' hj.1) ((E.opened _).mem_nhds hj.2)))
      (((continuousAt_extChartAt' hj.1).comp hinv).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (P.margin j).le hc))))
  refine ⟨Prod.fst ⁻¹' interior U,isOpen_interior.preimage continuous_fst,
    mem_interior_iff_mem_nhds.mpr hn,?_⟩
  have hs := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono
    (fun y (hy : y ∈ U) => (Charts.domain_target hy.1).1)
  have hb : ContMDiffOn M.model (modelWithCornersSelf ℝ (X M)) ∞ (chart b)
      (chart b).source := by
    rw [show (chart b).source = _ from extChartAt_source (I := M.model) b]
    exact contMDiffOn_extChartAt
  have hφ : ContDiffOn ℝ ∞ φ U := (hb.comp hs (fun _ hy => hy.2.1.1)).contDiffOn
  let f (k : Fin E.rank) (y : X M) :=
    let x := (chart a).symm y
    E.coord a x ((E.coord b x).symm (Pi.single k 1)) i
  have hf (k) : ContDiffOn ℝ ∞ (f k) U :=
    ((E.transition a b (Pi.single k 1) i).comp hs
      (fun _ hy => ⟨(Charts.domain_target hy.1).2.2,hy.2.1.2⟩)).contDiffOn
  have hg : ContDiffOn ℝ ∞ (fun q : X M × ℝ =>
      ∑ k, f k q.1 * rawComponents P u j k (φ q.1,q.2)) (U ×ˢ I) := by
    refine ContDiffOn.sum fun k _ => ?_
    exact ((hf k).comp contDiffOn_fst (fun _ hq => hq.1)).mul
      ((h j k).comp ((hφ.comp contDiffOn_fst (fun _ hq => hq.1)).prodMk contDiffOn_snd)
        (fun _ hq => ⟨hq.1.2.2,hq.2⟩))
  apply (hg.mono (fun q hq => ⟨interior_subset hq.2,hq.1.2⟩)).congr
  intro q hq
  have hy : q.1 ∈ U := interior_subset hq.2
  have he : (chart (G.atlas.center (P.index j))).symm (φ q.1) = (chart a).symm q.1 := (chart b).left_inv hy.2.1.1
  refine (Charts.frame_expansion (E := E) a b ((chart a).symm q.1)
    (u q.2 ((chart a).symm q.1)) i).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (fun r => f k q.1 * r)
  exact congrArg (fun x => E.coord b x (u q.2 x) k) he.symm

theorem smooth_iff : expected_smooth_iff := by
  intro M K _ E G α a b ha ha' hab v
  obtain ⟨P⟩ := exists_schauderCover G
  have ht := sub_pos.mpr hab
  have hi := uniqueDiffOn_Icc hab
  constructor
  · intro hv m
    obtain ⟨C,hC,inn⟩ := inner P m α (b-a) ha ha' ht
    obtain ⟨F,hF,ofJ⟩ := jets_to_controlled M K m α (b-a) ha ha' ht
    have h (p : Fin P.count × Fin E.rank) :
        ContDiffOn ℝ ∞ (rawComponents P v p.1 p.2)
          (Metric.closedBall (P.center p.1) (P.R p.1) ×ˢ Icc a b) :=
      (contDiffOn_pi.mp (hv (G.atlas.center (P.index p.1))) p.2).mono
        (prod_mono (P.inside p.1) Subset.rfl)
    obtain ⟨B,hB,hb⟩ := Charts.uniform_finite (fun p : Fin P.count × Fin E.rank =>
      smooth_jets (M := M) ((P.pos p.1).trans (P.margin p.1)) hab ha ha' (h p) m)
    refine (inn a b hab le_rfl v (F*B) (by positivity) ?_).1
    intro j i
    obtain ⟨c,hle,hj⟩ := hb (j,i)
    exact ofJ _ _ a b B hab le_rfl hB.le _
      ((hj.lower le_rfl hle).restrict Metric.isOpen_ball hi (Metric.ball_subset_ball
        (P.margin j).le) Subset.rfl (fun _ _ => rfl))
  intro hv
  apply smooth_of_cover P
  intro j i
  apply jets_joint_smooth Metric.isOpen_ball (convex_Icc _ _) hi ha
  intro m
  obtain ⟨C,hC,out⟩ := outer P m α (b-a) ha ha' ht
  obtain ⟨F,hF,toJ⟩ := controlled_to_jets M K m α (b-a) ha ha' ht
  let B := (holderNorm G.atlas (Icc a b) m α v).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hn : holderNorm G.atlas (Icc a b) m α v ≤ ENNReal.ofReal B :=
    (ENNReal.ofReal_toReal (hv m).2.2.2.1.ne).ge
  exact ⟨_,toJ _ _ a b (C*B) hab le_rfl (by positivity) _
    (out a b hab le_rfl v (hv m) B hB hn j i)⟩

end IndexGeometry.GEO12.Localization.Higher

