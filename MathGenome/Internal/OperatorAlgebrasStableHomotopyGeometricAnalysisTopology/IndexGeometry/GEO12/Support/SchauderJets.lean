import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SchauderJets
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.FlatSchauder

noncomputable section
open Set
open scoped ENNReal ContDiff
open ContinuousMultilinearMap
namespace IndexGeometry.GEO12.Localization
open Sobolev Parabolic.Systems Flat
variable {M : Manifold} {K : Type} [RCLike K] {T α H B r : ℝ}
theorem BoundOn.mono {Q Q' : Set (X M × ℝ)} {g : Fn M K}
    (h : BoundOn M Q α B g) (hQ : Q' ⊆ Q) (hB : B ≤ H) :
    BoundOn M Q' α H g :=
  ⟨h.pos.trans hB,fun p hp => (h.norm p (hQ hp)).trans hB,fun p hp q hq =>
    (h.diff p (hQ hp) q (hQ hq)).trans
      (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (distance_nonneg p q) _))⟩
section
variable {v f : Fn M K} {Q : Set (X M × ℝ)} {F : ℝ}
theorem BoundOn.add (hv : BoundOn M Q α B v) (hf : BoundOn M Q α F f) :
    BoundOn M Q α (B+F) (fun p => v p + f p) := by
  refine ⟨add_nonneg hv.pos hf.pos,fun p hp => (norm_add_le _ _).trans
    (add_le_add (hv.norm p hp) (hf.norm p hp)),?_⟩
  intro p hp q hq
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hv.diff p hp q hq) (hf.diff p hp q hq))

theorem BoundOn.mul (hv : BoundOn M Q α B v) (hf : BoundOn M Q α F f) :
    BoundOn M Q α (2*B*F) (fun p => v p * f p) := by
  have hB := hv.pos
  have hF := hf.pos
  refine ⟨by positivity,fun p hp => ?_,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (hv.norm p hp) (hf.norm p hp) (norm_nonneg _) hB).trans (by nlinarith)
  intro p hp q hq
  rw [show v p * f p - v q * f q = v p * (f p - f q) + (v p - v q)*f q by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  refine (add_le_add
    (mul_le_mul (hv.norm p hp) (hf.diff p hp q hq) (norm_nonneg _) hB)
    (mul_le_mul (hv.diff p hp q hq) (hf.norm q hq) (norm_nonneg _)
      (mul_nonneg hB (Real.rpow_nonneg (distance_nonneg _ _) _)))).trans_eq ?_
  ring
end
open Filter Topology
namespace Higher
variable {M : Manifold} {K : Type} [RCLike K]
variable {k : ℕ} {α B H : ℝ} {D U : Set (X M)} {I J : Set ℝ} {v w : Fn M K}

theorem Jets.val (h : Jets M D I k α B v) : BoundOn M (D ×ˢ I) α B v := by
  rw [Jets] at h
  exact h.1

theorem Jets.space (h : Jets M D I k α B v) (hk : 1 ≤ k) :
    TimeBound M D I α B v ∧ Spatial M D I v ∧
    ∀ e : X M, ‖e‖ ≤ 1 → Jets M D I (k-1) α B (dx M e v) := by
  rw [Jets] at h
  exact h.2.1 hk

theorem Jets.time (h : Jets M D I k α B v) (hk : 2 ≤ k) :
    Temporal M D I v ∧ Jets M D I (k-2) α B (dt M I v) := by
  rw [Jets] at h
  exact h.2.2 hk

theorem Jets.lower {l : ℕ} (h : Jets M D I k α B v) (hl : l ≤ k) (hB : B ≤ H) :
    Jets M D I l α H v := by
  induction l using Nat.strong_induction_on generalizing k v with
  | h l ih =>
    rw [Jets]
    refine ⟨h.val.mono Subset.rfl hB,fun h1 => ?_,fun h2 => ?_⟩
    · obtain ⟨ht,hs,hg⟩ := h.space (h1.trans hl)
      refine ⟨fun x hx t hy u hu => (ht x hx t hy u hu).trans
        (mul_le_mul_of_nonneg_right hB (by positivity)),hs,?_⟩
      exact fun e he => ih _ (by omega) (hg e he) (by omega)
    obtain ⟨ht,hd⟩ := h.time (h2.trans hl)
    exact ⟨ht,ih _ (by omega) hd (by omega)⟩

theorem Jets.restrict (h : Jets M D I k α B v) (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J)
    (hs : U ⊆ D) (ht : J ⊆ I) (he : EqOn w v (U ×ˢ J)) :
    Jets M U J k α B w := by
  induction k using Nat.strong_induction_on generalizing v w with
  | h k ih =>
    have hv := h.val.mono (prod_mono hs ht) le_rfl
    rw [Jets]
    refine ⟨⟨hv.pos,fun p hp => ?_,fun p hp q hq => ?_⟩,fun h1 => ?_,fun h2 => ?_⟩
    · rw [he hp]; exact hv.norm p hp
    · rw [he hp,he hq]; exact hv.diff p hp q hq
    · obtain ⟨ht',hs',hg⟩ := h.space h1
      have e (p : X M × ℝ) (hp : p ∈ U ×ˢ J) :
          (fun x => w (x,p.2)) =ᶠ[𝓝 p.1] fun x => v (x,p.2) :=
        (eventually_mem_set.mpr (hU.mem_nhds hp.1)).mono fun x hx => he (show
          (x,p.2) ∈ U ×ˢ J from ⟨hx,hp.2⟩)
      refine ⟨?_,fun p hp => (hs' p (prod_mono hs ht hp)).congr_of_eventuallyEq (e p hp),?_⟩
      · intro x hx t hy u hu
        rw [he (show (x,t) ∈ U ×ˢ J from ⟨hx,hy⟩),he (show (x,u) ∈ U ×ˢ J from ⟨hx,hu⟩)]
        exact ht' x (hs hx) t (ht hy) u (ht hu)
      intro z hz
      apply ih _ (by omega) (hg z hz)
      intro p hp
      unfold dx
      rw [(e p hp).fderiv_eq]
    obtain ⟨hd,hg⟩ := h.time h2
    have e (p) (hp : p ∈ U ×ˢ J) :
        HasDerivWithinAt (fun t => w (p.1,t)) (dt M I v p) J p.2 :=
      ((hd p (prod_mono hs ht hp)).hasDerivWithinAt.mono ht).congr_of_mem
        (fun t hy => he (show (p.1,t) ∈ U ×ˢ J from ⟨hp.1,hy⟩)) hp.2
    exact ⟨fun p hp => (e p hp).differentiableWithinAt,
      ih _ (by omega) hg (fun p hp => (e p hp).derivWithin (hJ _ hp.2))⟩

variable {Q : Set (X M × ℝ)} {F : ℝ}

theorem Jets.add (hv : Jets M D I k α B v) (hw : Jets M D I k α F w)
    (hD : IsOpen D) (hI : UniqueDiffOn ℝ I) :
    Jets M D I k α (B+F) (fun p => v p + w p) := by
  induction k using Nat.strong_induction_on generalizing v w with
  | h k ih =>
    rw [Jets]
    refine ⟨hv.val.add hw.val,fun h1 => ?_,fun h2 => ?_⟩
    · obtain ⟨tv,sv,gv⟩ := hv.space h1
      obtain ⟨tw,sw,gw⟩ := hw.space h1
      refine ⟨?_,fun p hp => (sv p hp).add (sw p hp),fun e he => ?_⟩
      · intro x hx t ht u hu
        rw [add_sub_add_comm,add_mul]
        exact (norm_add_le _ _).trans (add_le_add (tv x hx t ht u hu) (tw x hx t ht u hu))
      apply (ih _ (by omega) (gv e he) (gw e he)).restrict hD hI Subset.rfl Subset.rfl
      intro p hp
      unfold dx
      rw [fderiv_fun_add (sv p hp) (sw p hp)]
      rfl
    obtain ⟨tv,gv⟩ := hv.time h2
    obtain ⟨tw,gw⟩ := hw.time h2
    refine ⟨fun p hp => (tv p hp).add (tw p hp),?_⟩
    apply (ih _ (by omega) gv gw).restrict hD hI Subset.rfl Subset.rfl
    exact fun p hp => ((tv p hp).hasDerivWithinAt.add
      (tw p hp).hasDerivWithinAt).derivWithin (hI _ hp.2)

theorem Jets.smul_field (hv : Jets M D I k α B v) (a : K)
    (hD : IsOpen D) (hI : UniqueDiffOn ℝ I) :
    Jets M D I k α (‖a‖*B) (fun p => a • v p) := by
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    rw [Jets]
    have hn {x y : K} {d : ℝ} (h : ‖x-y‖ ≤ B*d) :
        ‖a • x - a • y‖ ≤ ‖a‖*B*d := by
      rw [← smul_sub,norm_smul,mul_assoc]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    refine ⟨⟨mul_nonneg (norm_nonneg _) hv.val.pos,fun p hp => ?_,
      fun p hp q hq => hn (hv.val.diff p hp q hq)⟩,fun h1 => ?_,fun h2 => ?_⟩
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hv.val.norm p hp) (norm_nonneg _)
    · obtain ⟨tv,sv,gv⟩ := hv.space h1
      refine ⟨fun x hx t ht u hu => hn (tv x hx t ht u hu),
        fun p hp => (sv p hp).const_smul a,fun e he => ?_⟩
      apply (ih _ (by omega) (gv e he)).restrict hD hI Subset.rfl Subset.rfl
      intro p hp
      exact congrArg (fun L : X M →L[ℝ] K => L e)
        ((sv p hp).hasFDerivAt.const_smul a).fderiv
    obtain ⟨tv,gv⟩ := hv.time h2
    refine ⟨fun p hp => (tv p hp).const_smul a,?_⟩
    apply (ih _ (by omega) gv).restrict hD hI Subset.rfl Subset.rfl
    exact fun p hp => ((tv p hp).hasDerivWithinAt.const_smul a).derivWithin (hI _ hp.2)

theorem Jets.smul (hv : Jets M D I k α B v) (a : ℝ)
    (hD : IsOpen D) (hI : UniqueDiffOn ℝ I) :
    Jets M D I k α (‖a‖*B) (fun p => a • v p) := by
  simpa only [RCLike.norm_ofReal, Real.norm_eq_abs, RCLike.real_smul_eq_coe_mul,
    smul_eq_mul] using hv.smul_field (a : K) hD hI

theorem Jets.mul (hv : Jets M D I k α B v) (hw : Jets M D I k α F w)
    (hD : IsOpen D) (hI : UniqueDiffOn ℝ I) :
    Jets M D I k α (2^(k+1)*B*F) (fun p => v p * w p) := by
  induction k using Nat.strong_induction_on generalizing v w with
  | h k ih =>
    have hB := hv.val.pos
    have hF := hw.val.pos
    have hl : 2*B*F ≤ 2^(k+1)*B*F := by
      gcongr
      exact le_self_pow₀ (by norm_num) (by omega)
    have hsum {j : ℕ} (hj : j < k) :
        2^(j+1)*B*F + 2^(j+1)*B*F ≤ 2^(k+1)*B*F := by
      rw [← two_mul,← mul_assoc,← mul_assoc,← pow_succ']
      gcongr <;> norm_num ; omega
    rw [Jets]
    refine ⟨(hv.val.mul hw.val).mono Subset.rfl hl,fun h1 => ?_,fun h2 => ?_⟩
    · obtain ⟨tv,sv,gv⟩ := hv.space h1
      obtain ⟨tw,sw,gw⟩ := hw.space h1
      refine ⟨?_,fun p hp => (sv p hp).mul (sw p hp),fun e he => ?_⟩
      · intro x hx t ht u hu
        rw [show v (x,t)*w (x,t)-v (x,u)*w (x,u) =
          (v (x,t)-v (x,u))*w (x,t)+v (x,u)*(w (x,t)-w (x,u)) by ring]
        apply (norm_add_le _ _).trans
        rw [norm_mul,norm_mul]
        apply le_trans _ (mul_le_mul_of_nonneg_right hl (by positivity))
        refine (add_le_add (mul_le_mul (tv x hx t ht u hu) (hw.val.norm (x,t) ⟨hx,ht⟩)
          (norm_nonneg _) (by positivity)) (mul_le_mul (hv.val.norm (x,u) ⟨hx,hu⟩)
            (tw x hx t ht u hu) (norm_nonneg _) hB)).trans_eq ?_
        ring
      have h := (ih _ (by omega) (gv e he) (hw.lower (Nat.sub_le _ _) le_rfl)).add
        (ih _ (by omega) (hv.lower (Nat.sub_le _ _) le_rfl) (gw e he)) hD hI
      apply (h.lower le_rfl (hsum (by omega))).restrict hD hI Subset.rfl Subset.rfl
      intro p hp
      unfold dx
      rw [fderiv_fun_mul (sv p hp) (sw p hp)]
      simp [mul_comm,add_comm]
    obtain ⟨tv,gv⟩ := hv.time h2
    obtain ⟨tw,gw⟩ := hw.time h2
    refine ⟨fun p hp => (tv p hp).mul (tw p hp),?_⟩
    have h := (ih _ (by omega) gv (hw.lower (Nat.sub_le _ _) le_rfl)).add
      (ih _ (by omega) (hv.lower (Nat.sub_le _ _) le_rfl) gw) hD hI
    apply (h.lower le_rfl (hsum (by omega))).restrict hD hI Subset.rfl Subset.rfl
    exact fun p hp => ((tv p hp).hasDerivWithinAt.mul
      (tw p hp).hasDerivWithinAt).derivWithin (hI _ hp.2)

theorem distance_move (z : X M) (p q : X M × ℝ) :
    distance (M := M) (move M z p) (move M z q) = distance (M := M) p q := by
  simp [distance,move]

theorem dx_translate (z e : X M) (v : Fn M K) :
    dx M e (translate M z v) = translate M z (dx M e v) := by
  funext p
  unfold dx
  rw [show (fun x => translate M z v (x,p.2)) = (fun x => v (x+z,p.2)) from rfl,
    fderiv_comp_add_right (f := fun x => v (x,p.2)) z]
  rfl

theorem Jets.translate {z : X M} (hv : Jets M D I k α B v)
    (hs : ∀ x ∈ U, x+z ∈ D) : Jets M U I k α B (translate M z v) := by
  have hm (p) (hp : p ∈ U ×ˢ I) : move M z p ∈ D ×ˢ I := ⟨hs _ hp.1,hp.2⟩
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
    rw [Jets]
    refine ⟨⟨hv.val.pos,fun p hp => hv.val.norm _ (hm p hp),fun p hp q hq => ?_⟩,
      fun h1 => ?_,fun h2 => ?_⟩
    · have h := hv.val.diff _ (hm p hp) _ (hm q hq)
      rw [distance_move] at h
      exact h
    · obtain ⟨ht,hx,hg⟩ := hv.space h1
      refine ⟨fun x h t hy u hu => ht _ (hs x h) t hy u hu,fun p hp => ?_,fun e he => ?_⟩
      · exact (hx _ (hm p hp)).comp p.1 (g := fun y => v (y,p.2)) (f := fun x => x+z)
          (by fun_prop)
      rw [dx_translate]
      exact ih _ (by omega) (hg e he)
    obtain ⟨ht,hg⟩ := hv.time h2
    exact ⟨fun p hp => ht _ (hm p hp),ih _ (by omega) hg⟩

variable {h : ℝ} {e : X M}

theorem dx_delta (hv : Spatial M D I v) {p : X M × ℝ}
    (hp : p ∈ D ×ˢ I) (hp' : move M (h • e) p ∈ D ×ˢ I) (z : X M) :
    dx M z (diffQ M h e v) p = diffQ M h e (dx M z v) p := by
  have h1 := (hv _ hp').comp p.1 (g := fun y => v (y,p.2))
    (f := fun x => x+h • e) (by fun_prop)
  have h2 := hv p hp
  have heq := ((h1.hasFDerivAt.sub h2.hasFDerivAt).const_smul h⁻¹).fderiv
  refine (congrArg (fun f : X M →L[ℝ] K => f z) heq).trans ?_
  change h⁻¹ • (dx M z (translate M (h • e) v) p - dx M z v p) = _
  rw [dx_translate]
  rfl

theorem dt_delta (hv : Temporal M D I v) (hI : UniqueDiffOn ℝ I) {p : X M × ℝ}
    (hp : p ∈ D ×ˢ I) (hp' : move M (h • e) p ∈ D ×ˢ I) :
    dt M I (diffQ M h e v) p = diffQ M h e (dt M I v) p :=
  (((hv _ hp').hasDerivWithinAt.sub (hv _ hp).hasDerivWithinAt).const_smul h⁻¹).derivWithin
    (hI _ hp.2)

theorem diffQ_bound (hh : 0 < h) (hv : Spatial M D I v)
    (hs : ∀ x ∈ U, ∀ s ∈ Icc 0 h, x+s • e ∈ D)
    (hg : BoundOn M (D ×ˢ I) α B (dx M e v)) :
    BoundOn M (U ×ˢ I) α B (diffQ M h e v) ∧
    (TimeBound M D I α B (dx M e v) → TimeBound M U I α B (diffQ M h e v)) := by
  let f (p : X M × ℝ) (s : ℝ) := v (move M (s • e) p)
  let g (p : X M × ℝ) (s : ℝ) := dx M e v (move M (s • e) p)
  have hm (p) (hp : p ∈ U ×ˢ I) (s) (ht : s ∈ Icc 0 h) : move M (s • e) p ∈ D ×ˢ I :=
    ⟨hs _ hp.1 _ ht,hp.2⟩
  have hd (p) (hp : p ∈ U ×ˢ I) (s) (ht : s ∈ Icc 0 h) : HasDerivWithinAt (f p) (g p s) (Icc 0 h) s := by
    have he : HasDerivAt (fun r : ℝ => p.1 + r • e) e s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const e).const_add p.1
    exact ((hv _ (hm p hp s ht)).hasFDerivAt.comp_hasDerivAt s he).hasDerivWithinAt
  have hb {x : K} {C : ℝ} (hx : ‖x‖ ≤ C*h) : ‖h⁻¹ • x‖ ≤ C := by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hh,inv_mul_eq_div,div_le_iff₀ hh]
    exact hx
  have hdiff (p) (hp : p ∈ U ×ˢ I) (q) (hq : q ∈ U ×ˢ I) (C : ℝ)
      (hc : ∀ s ∈ Icc 0 h, ‖g p s - g q s‖ ≤ C) :
      ‖diffQ M h e v p - diffQ M h e v q‖ ≤ C := by
    have h' := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s ht => (hd p hp s ht).sub (hd q hq s ht))
      (fun s ht => hc s (Ico_subset_Icc_self ht)) h ⟨hh.le,le_rfl⟩
    unfold diffQ
    rw [← smul_sub,sub_sub_sub_comm]
    apply hb
    simpa only [f,move,Pi.sub_apply,zero_smul,add_zero,Prod.mk.eta,sub_zero] using h'
  refine ⟨⟨hg.pos,fun p hp => ?_,fun p hp q hq => ?_⟩,?_⟩
  · apply hb
    have h' := norm_image_sub_le_of_norm_deriv_le_segment' (hd p hp)
      (fun s ht => hg.norm _ (hm p hp s (Ico_subset_Icc_self ht))) h ⟨hh.le,le_rfl⟩
    simpa only [f,move,zero_smul,add_zero,Prod.mk.eta,sub_zero] using h'
  · apply hdiff p hp q hq
    intro s ht
    have h' := hg.diff _ (hm p hp s ht) _ (hm q hq s ht)
    rw [distance_move] at h'
    exact h'
  intro htime x hx t ht u hu
  exact hdiff (x,t) ⟨hx,ht⟩ (x,u) ⟨hx,hu⟩ _ (fun s hs' => htime _ (hs _ hx s hs') _ ht _ hu)

theorem Jets.diffQ {l : ℕ} (hv : Jets M D I k α B v) (hl : l+1 ≤ k)
    (hh : 0 < h) (he : ‖e‖ ≤ 1) (hU : IsOpen U) (hI : UniqueDiffOn ℝ I)
    (hs : ∀ x ∈ U, ∀ s ∈ Icc 0 h, x+s • e ∈ D) :
    Jets M U I l α B (diffQ M h e v) := by
  have hsub (p) (hp : p ∈ U ×ˢ I) : p ∈ D ×ˢ I :=
    ⟨by simpa using hs _ hp.1 0 ⟨le_rfl,hh.le⟩,hp.2⟩
  have hsub' (p) (hp : p ∈ U ×ˢ I) : move M (h • e) p ∈ D ×ˢ I :=
    ⟨hs _ hp.1 h ⟨hh.le,le_rfl⟩,hp.2⟩
  induction l using Nat.strong_induction_on generalizing k v with
  | h l ih =>
    obtain ⟨_,sv,gv⟩ := hv.space (by omega)
    have hb := diffQ_bound hh sv hs (gv e he).val
    rw [Jets]
    refine ⟨hb.1,fun h1 => ⟨hb.2 ((gv e he).space (by omega)).1,?_,?_⟩,fun h2 => ?_⟩
    · intro p hp
      have ht := (sv _ (hsub' p hp)).comp p.1 (g := fun y => v (y,p.2))
        (f := fun x => x+h • e) (by fun_prop)
      exact (ht.sub (sv p (hsub p hp))).const_smul h⁻¹
    · intro z hz
      apply (ih (l-1) (by omega) (gv z hz) (by omega)).restrict hU hI Subset.rfl Subset.rfl
      exact fun p hp => dx_delta sv (hsub p hp) (hsub' p hp) z
    obtain ⟨tv,dv⟩ := hv.time (by omega)
    refine ⟨fun p hp => ((tv _ (hsub' p hp)).sub (tv p (hsub p hp))).const_smul h⁻¹,?_⟩
    apply (ih (l-2) (by omega) dv (by omega)).restrict hU hI Subset.rfl Subset.rfl
    exact fun p hp => dt_delta tv hI (hsub p hp) (hsub' p hp)

section Limits
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Ultrafilter ι}

theorem compact_limit {Y : Type} [NormedAddCommGroup Y] [ProperSpace Y] {g : ι → Y}
    (hg : ∀ᶠ i in (l : Filter ι), ‖g i‖ ≤ B) :
    ∃ y, Tendsto g (l : Filter ι) (𝓝 y) := by
  have h : (↑(l.map g) : Filter Y) ≤ 𝓟 (Metric.closedBall (0:Y) B) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact hg.mono fun i hi => Metric.mem_closedBall.mpr (by simpa using hi)
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0:Y) B).ultrafilter_le_nhds _ h
  exact ⟨y,hy⟩

theorem space_limit [FiniteDimensional ℝ E] {S : Set E} (hc : Convex ℝ S) (ha : 0 < α)
    {f : ι → E → K} {g : E → K} {x : E} (hx : x ∈ S)
    (hf : ∀ᶠ i in (l : Filter ι), (∀ y ∈ S, DifferentiableAt ℝ (f i) y) ∧
      ‖fderiv ℝ (f i) x‖ ≤ B ∧
      ∀ y ∈ S, ‖fderiv ℝ (f i) y - fderiv ℝ (f i) x‖ ≤ B * dist y x ^ α)
    (hg : ∀ y ∈ S, Tendsto (fun i => f i y) (l : Filter ι) (𝓝 (g y)))
    (ho : IsOpen S) :
    DifferentiableAt ℝ g x ∧
    ∀ e : E, Tendsto (fun i => fderiv ℝ (f i) x e) (l : Filter ι) (𝓝 (fderiv ℝ g x e)) := by
  obtain ⟨L,hL⟩ := compact_limit (g := fun i => fderiv ℝ (f i) x) (hf.mono fun i hi => hi.2.1)
  have he (e : E) : Tendsto (fun i => fderiv ℝ (f i) x e) (l : Filter ι) (𝓝 (L e)) :=
    ((ContinuousLinearMap.apply ℝ K e).continuous.tendsto L).comp hL
  have h : HasFDerivAt g L x := by
    rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε hε
    have h0 : ContinuousAt (fun y => B * dist y x ^ α) x := by fun_prop (disch := positivity)
    have h1 : ∀ᶠ y in 𝓝 x, B * dist y x ^ α < ε :=
      h0.eventually (gt_mem_nhds (by simpa [Real.zero_rpow ha.ne'] using hε))
    filter_upwards [h1,eventually_mem_set.mpr (ho.mem_nhds hx)] with y hy hys
    apply le_of_tendsto (((hg y hys).sub (hg x hx)).sub (he (y-x))).norm
    filter_upwards [hf] with i hi
    have hB := (norm_nonneg _).trans hi.2.1
    apply (hc.inter (convex_closedBall x (dist y x))).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => hi.1 z hz.1) _ ⟨hx,Metric.mem_closedBall_self dist_nonneg⟩
      ⟨hys,Metric.mem_closedBall.mpr le_rfl⟩
    intro z hz
    exact (hi.2.2 z hz.1).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
      (Metric.mem_closedBall.mp hz.2) ha.le) hB).trans hy.le)
  rw [h.fderiv]
  exact ⟨h.differentiableAt,he⟩

theorem time_limit (hc : Convex ℝ I) (hI : UniqueDiffOn ℝ I) (ha : 0 < α)
    {f : ι → ℝ → K} {g : ℝ → K} {x : ℝ} (hx : x ∈ I)
    (hf : ∀ᶠ i in (l : Filter ι), DifferentiableOn ℝ (f i) I ∧
      ‖derivWithin (f i) I x‖ ≤ B ∧
      ∀ y ∈ I, ‖derivWithin (f i) I y - derivWithin (f i) I x‖ ≤ B * Real.sqrt |y-x| ^ α)
    (hg : ∀ y ∈ I, Tendsto (fun i => f i y) (l : Filter ι) (𝓝 (g y))) :
    DifferentiableWithinAt ℝ g I x ∧
    Tendsto (fun i => derivWithin (f i) I x) (l : Filter ι) (𝓝 (derivWithin g I x)) := by
  obtain ⟨L,hL⟩ := compact_limit (g := fun i => derivWithin (f i) I x)
    (hf.mono fun i hi => hi.2.1)
  have h : HasDerivWithinAt g L I x := by
    rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε hε
    have h0 : ContinuousAt (fun y => B * Real.sqrt |y-x| ^ α) x := by fun_prop (disch := positivity)
    have h1 : ∀ᶠ y in 𝓝[I] x, B * Real.sqrt |y-x| ^ α < ε :=
      (h0.eventually (gt_mem_nhds (by simpa [Real.zero_rpow ha.ne'] using hε))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [h1,eventually_mem_nhdsWithin] with y hy hys
    apply le_of_tendsto (((hg y hys).sub (hg x hx)).sub
      ((tendsto_const_nhds (x := y-x)).smul hL)).norm
    filter_upwards [hf] with i hi
    let d := derivWithin (f i) I x
    have hB := (norm_nonneg _).trans hi.2.1
    let S := I ∩ Metric.closedBall x (dist y x)
    have hd (z) (hz : z ∈ S) : HasDerivWithinAt (fun t => f i t - (t-x) • d)
        (derivWithin (f i) I z - d) S z := by
      have hd' : HasDerivAt (fun t : ℝ => (t-x) • d) d z := by
        simpa using (((hasDerivAt_id' z).sub_const x).smul_const d)
      exact ((hi.1 z hz.1).hasDerivWithinAt.sub hd'.hasDerivWithinAt).mono inter_subset_left
    have hb (z) (hz : z ∈ S) : ‖derivWithin (f i) I z - d‖ ≤ ε := by
      have hle := Metric.mem_closedBall.mp hz.2
      simp only [Real.dist_eq] at hle
      exact (hi.2.2 z hz.1).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hle) ha.le) hB).trans hy.le)
    have h' := (hc.inter (convex_closedBall x (dist y x))).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hb ⟨hx,Metric.mem_closedBall_self dist_nonneg⟩ ⟨hys,Metric.mem_closedBall.mpr le_rfl⟩
    rw [sub_self,zero_smul,sub_zero,sub_right_comm] at h'
    exact h'
  rw [h.derivWithin (hI _ hx)]
  exact ⟨h.differentiableWithinAt,hL⟩

private theorem jets_ultralimit {u : ι → Fn M K}
    (ho : IsOpen D) (hc : Convex ℝ D) (hi : Convex ℝ I) (hI : UniqueDiffOn ℝ I)
    (ha : 0 < α) (hu : ∀ᶠ i in (l : Filter ι), Jets M D I k α B (u i))
    (hv : ∀ p ∈ D ×ˢ I, Tendsto (fun i => u i p) (l : Filter ι) (𝓝 (v p))) :
    Jets M D I k α B v := by
  induction k using Nat.strong_induction_on generalizing u v with
  | h k ih =>
    have hB := hu.exists.choose_spec.val.pos
    rw [Jets]
    refine ⟨⟨hB, fun p hp => le_of_tendsto (hv p hp).norm
      (hu.mono fun i h => h.val.norm p hp), fun p hp q hq =>
      le_of_tendsto ((hv p hp).sub (hv q hq)).norm
        (hu.mono fun i h => h.val.diff p hp q hq)⟩, fun hk => ?_, fun hk => ?_⟩
    · have hs (p : X M × ℝ) (hp : p ∈ D ×ˢ I) :
          DifferentiableAt ℝ (fun y => v (y,p.2)) p.1 ∧
          ∀ e, Tendsto (fun i => dx M e (u i) p) (l : Filter ι) (𝓝 (dx M e v p)) := by
        refine space_limit (f := fun i y => u i (y,p.2)) (B := B) (l := l)
          hc ha hp.1 ?_ (fun y hy => hv (y,p.2) ⟨hy,hp.2⟩) ho
        filter_upwards [hu] with i h
        obtain ⟨_,sd,gd⟩ := h.space hk
        refine ⟨fun y hy => sd (y,p.2) ⟨hy,hp.2⟩,
          ContinuousLinearMap.opNorm_le_of_unit_norm hB
            (fun e he => (gd e he.le).val.norm p hp), fun y hy => ?_⟩
        apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
        intro e he
        simpa only [ContinuousLinearMap.sub_apply, dx, distance, sub_self,
          abs_zero, Real.sqrt_zero, add_zero] using
          (gd e he.le).val.diff (y,p.2) ⟨hy,hp.2⟩ p hp
      refine ⟨?_, fun p hp => (hs p hp).1, fun e he =>
        ih (k-1) (by omega) (u := fun i => dx M e (u i))
          (hu.mono fun i h => (h.space hk).2.2 e he) (fun p hp => (hs p hp).2 e)⟩
      intro x hx t ht s hst
      exact le_of_tendsto ((hv (x,t) ⟨hx,ht⟩).sub (hv (x,s) ⟨hx,hst⟩)).norm
        (hu.mono fun i h => (h.space hk).1 x hx t ht s hst)
    have ht (p : X M × ℝ) (hp : p ∈ D ×ˢ I) :
        DifferentiableWithinAt ℝ (fun s => v (p.1,s)) I p.2 ∧
        Tendsto (fun i => dt M I (u i) p) (l : Filter ι) (𝓝 (dt M I v p)) := by
      refine time_limit (f := fun i s => u i (p.1,s)) (B := B) (l := l)
        hi hI ha hp.2 ?_ (fun s hs => hv (p.1,s) ⟨hp.1,hs⟩)
      filter_upwards [hu] with i h
      obtain ⟨td,gd⟩ := h.time hk
      refine ⟨fun s hs => td (p.1,s) ⟨hp.1,hs⟩, gd.val.norm p hp, fun s hs => ?_⟩
      simpa only [dt,distance,dist_self,zero_add] using
        gd.val.diff (p.1,s) ⟨hp.1,hs⟩ p hp
    exact ⟨fun p hp => (ht p hp).1, ih (k-2) (by omega) (u := fun i => dt M I (u i))
      (hu.mono fun i h => (h.time hk).2) (fun p hp => (ht p hp).2)⟩

end Limits

theorem Jets.limit {ι : Type} {L : Filter ι} [L.NeBot] {u : ι → Fn M K}
    (ho : IsOpen D) (hc : Convex ℝ D) (hi : Convex ℝ I) (hI : UniqueDiffOn ℝ I)
    (ha : 0 < α) (hu : ∀ᶠ i in L, Jets M D I k α B (u i))
    (hv : ∀ p ∈ D ×ˢ I, Tendsto (fun i => u i p) L (𝓝 (v p))) :
    Jets M D I k α B v := by
  exact jets_ultralimit (l := Ultrafilter.of L) (u := u) ho hc hi hI ha
    (hu.filter_mono (Ultrafilter.of_le L))
    (fun p hp => (hv p hp).mono_left (Ultrafilter.of_le L))


/-- On a ball the two endpoint conditions suffice, with no loss as h tends to zero. -/
theorem Jets.diffQ_ball {c : X M} {r a b : ℝ}
    (hv : Jets M (Metric.ball c r) (Icc a b) (k+1) α B v)
    (hab : a < b) (hh : 0 < h) (he : ‖e‖ ≤ 1) (hU : IsOpen U)
    (hs : U ⊆ Metric.ball c r) (ht : ∀ x ∈ U, x + h • e ∈ Metric.ball c r) :
    Jets M U (Icc a b) k α B (Higher.diffQ M h e v) := by
  apply hv.diffQ le_rfl hh he hU (uniqueDiffOn_Icc hab)
  intro x hx s hsh
  have hm : s / h ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hsh.1 hh.le, (div_le_one hh).mpr hsh.2⟩
  simpa only [smul_smul, div_mul_cancel₀ _ hh.ne'] using
    (convex_ball c r).add_smul_mem (hs hx) (ht x hx) hm

/-- The closed time interval includes both one-sided endpoint derivatives. -/
theorem Jets.limit_ball {c : X M} {r a b : ℝ} {ι : Type} {L : Filter ι} [L.NeBot]
    {u : ι → Fn M K} (hab : a < b) (ha : 0 < α)
    (hu : ∀ᶠ i in L, Jets M (Metric.ball c r) (Icc a b) k α B (u i))
    (hv : ∀ p ∈ Metric.ball c r ×ˢ Icc a b, Tendsto (fun i => u i p) L (𝓝 (v p))) :
    Jets M (Metric.ball c r) (Icc a b) k α B v :=
  Jets.limit Metric.isOpen_ball (convex_ball c r) (convex_Icc _ _) (uniqueDiffOn_Icc hab)
    ha hu hv

end Higher
end IndexGeometry.GEO12.Localization
