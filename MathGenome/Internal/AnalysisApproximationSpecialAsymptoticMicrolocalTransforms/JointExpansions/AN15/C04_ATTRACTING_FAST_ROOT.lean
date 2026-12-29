import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C04_ATTRACTING_FAST_ROOT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.Continuation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.FastDeviation

namespace JointExpansions.AN15
open Set Real Fast Metric
open scoped Topology
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
open private compactRegion from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.FastDeviation

private theorem compactLip {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set V} {f : V → W}
    (hs : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  have hl : LocallyLipschitzOn S f := by
    intro x hx
    obtain ⟨K,t,ht,h⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,h⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact hs
  exact ⟨K,K.coe_nonneg,fun _ hx _ hy => hK.norm_sub_le hx hy⟩

/-- A decaying correction to the exponential comparison function accounts for the
initial fast transient while keeping the entire barrier of order ε. -/
private theorem slowBound {w dw : ℝ → E} {b T e c L Q P D : ℝ}
    (he : 0 < e) (hL : 0 ≤ L) (hp : 0 ≤ P) (hd : 0 ≤ D) (hq : Q < D)
    (hb : b ≤ T) (hi : ‖w 0‖ ≤ (D - P) * e)
    (hw : ∀ s ∈ Icc 0 b, HasDerivWithinAt w (dw s) (Icc 0 b) s)
    (h : ∀ s ∈ Icc 0 b, ‖dw s‖ ≤ L * ‖w s‖ + Q * e + P * c * exp (-c * s / e))
    (t : ℝ) (ht : t ∈ Icc 0 b) : ‖w t‖ ≤ D * exp ((L+1)*T) * e := by
  let B := fun s => D * e * exp ((L+1)*s) - P * e * exp (-c*s/e)
  let dB := fun s => D * e * exp ((L+1)*s) * (L+1) + P * c * exp (-c*s/e)
  have deriv : ∀ s, HasDerivAt B (dB s) s := by
    intro s
    have a := (((hasDerivAt_id' s).const_mul (L+1)).exp).const_mul (D*e)
    have b' := ((((hasDerivAt_id' s).const_mul (-c)).div_const e).exp).const_mul (P*e)
    unfold B dB
    convert a.sub b' using 1
    field_simp
    ring
  have H : ‖w t‖ ≤ B t := by
    refine image_le_of_liminf_slope_right_lt_deriv_boundary (f := fun s => ‖w s‖)
      (f' := fun s => ‖dw s‖) (fun s hs => (hw s hs).continuousWithinAt.norm)
      (fun s hs _ hr => ((hw s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)).liminf_right_slope_norm_le hr) ?_ deriv ?_ ht
    · simpa [B,sub_mul] using hi
    intro s hs eq
    apply (h s (Ico_subset_Icc_self hs)).trans_lt
    change ‖w s‖ = B s at eq
    rw [eq]
    have lt := (mul_lt_mul_of_pos_right hq he).trans_le
      (le_mul_of_one_le_right (mul_nonneg hd he.le)
        (one_le_exp_iff.mpr (mul_nonneg (by positivity : 0 ≤ L+1) hs.1)))
    unfold B dB
    linarith only [lt,show 0 ≤ L * (P * e * exp (-c*s/e)) by positivity]
  apply H.trans
  unfold B
  rw [mul_right_comm D (exp _)]
  exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hb) (by positivity))) (by positivity))

private def tube (X : ℝ → E) (m : E → ℝ) (T ρ R : ℝ) : Set (ℝ × E × ℝ) :=
  {p | p.1 ∈ Icc 0 T ∧ ‖p.2.1 - X p.1‖ < ρ ∧ |p.2.2 - m p.2.1| < R}

private theorem tubeField {X : ℝ → E} {m : E → ℝ} {T ρ R : ℝ}
    {F : E × ℝ → E × ℝ} (hT : 0 ≤ T) (hX : ContinuousOn X (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, ∀ x, ‖x - X t‖ < ρ → ContinuousAt m x)
    (hf : ∀ p ∈ tube X m T ρ R, ContDiffAt ℝ 1 F p.2) :
    ODE.RelativeField T (tube X m T ρ R) (fun _ => F) := by
  let Y := X ∘ (fun t => min T (max 0 t))
  have cy : Continuous Y := hX.comp_continuous
    (continuous_const.min (continuous_const.max continuous_id))
    (fun t => ⟨le_min hT (le_max_left _ _), min_le_left _ _⟩)
  have eq (t : ℝ) (ht : t ∈ Icc 0 T) : Y t = X t := by
    simp [Y,max_eq_right ht.1,min_eq_right ht.2]
  let V : Set (ℝ × E × ℝ) := {p | ‖p.2.1 - Y p.1‖ < ρ ∧ |p.2.2 - m p.2.1| < R}
  have vo : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have cm : ContinuousAt m p.2.1 :=
      hm _ ⟨le_min hT (le_max_left 0 p.1),min_le_left _ _⟩ _ hp.1
    have a : ContinuousAt (fun q : ℝ × E × ℝ => ‖q.2.1 - Y q.1‖) p :=
      ((continuous_fst.comp continuous_snd).sub (cy.comp continuous_fst)).norm.continuousAt
    have b : ContinuousAt (fun q : ℝ × E × ℝ => |q.2.2 - m q.2.1|) p :=
      ((continuous_snd.comp continuous_snd).continuousAt.sub
        (cm.comp (f := fun q : ℝ × E × ℝ => q.2.1) (continuous_fst.comp continuous_snd).continuousAt)).abs
    exact Filter.inter_mem (a (gt_mem_nhds hp.1)) (b (gt_mem_nhds hp.2))
  have mem (p : ℝ × E × ℝ) (ht : p.1 ∈ Icc 0 T) :
      p ∈ V ↔ p ∈ tube X m T ρ R := by simp [tube,V,eq _ ht,ht.1,ht.2]
  refine ⟨⟨V,vo,Set.ext fun p => ⟨fun hp => ⟨⟨hp.1,trivial⟩,(mem p hp.1).mpr hp⟩,
    fun hp => (mem p hp.1.1).mp hp.2⟩⟩,
    fun p hp => ((hf p hp).continuousAt.comp continuousAt_snd).continuousWithinAt,?_⟩
  intro s ξ hs
  obtain ⟨a,ha,hsub⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds ((mem _ hs.1).mpr hs))
  obtain ⟨L,S,hS,hL⟩ := (hf _ hs).exists_lipschitzOnWith
  obtain ⟨b,hb,hbS⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨a,min a b,L,ha,lt_min ha hb,L.coe_nonneg,?_,?_⟩
  · intro p hp
    apply (mem p hp.1.2).mp
    apply hsub
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hp.1.1 (lt_min_iff.mp hp.2).1
  intro t ht x hx y hy
  have sub : ball ξ (min a b) ⊆ S := (ball_subset_ball (min_le_right a b)).trans hbS
  exact hL.norm_sub_le (sub hx) (sub hy)

variable [FiniteDimensional ℝ E]

private theorem tubeCompact {X : ℝ → E} {m : E → ℝ} {T ρ R : ℝ}
    (hX : ContinuousOn X (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, ∀ x, ‖x - X t‖ < ρ → ContinuousAt m x)
    (hr : 0 < ρ) (hR : 0 < R) :
    ∃ S, IsCompact S ∧ S ⊆ tube X m T ρ R ∧
      ∀ t ∈ Icc 0 T, ∀ x y, ‖x - X t‖ ≤ ρ/2 → |y - m x| ≤ 3*R/4 → (t,x,y) ∈ S := by
  let A := Icc 0 T ×ˢ (closedBall (0 : E) (ρ/2) ×ˢ Icc (-(3*R/4)) (3*R/4))
  let x := fun p : ℝ × E × ℝ => X p.1 + p.2.1
  let P := fun p : ℝ × E × ℝ => (p.1,x p,m (x p) + p.2.2)
  have cx : ContinuousOn x A := (hX.comp continuousOn_fst (fun _ hp => hp.1)).add
    (continuous_fst.comp continuous_snd).continuousOn
  have close (p) (hp : p ∈ A) : ‖x p - X p.1‖ < ρ := by
    simpa [x,mem_closedBall] using
      (show ‖p.2.1‖ < ρ from lt_of_le_of_lt (by simpa [mem_closedBall] using hp.2.1) (half_lt_self hr))
  have cm : ContinuousOn (fun p => m (x p)) A :=
    fun p hp => (hm _ hp.1 _ (close p hp)).comp_continuousWithinAt (cx p hp)
  have cp : ContinuousOn P A := continuousOn_fst.prodMk (cx.prodMk
    (cm.add (continuous_snd.comp continuous_snd).continuousOn))
  refine ⟨P '' A,(isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    isCompact_Icc)).image_of_continuousOn cp,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    refine ⟨hp.1,close p hp,?_⟩
    simpa [P] using (show |p.2.2| < R from (abs_le.mpr hp.2.2).trans_lt (by linarith))
  intro t ht u v hu hv
  exact ⟨(t,u-X t,v-m u),⟨ht,by simpa [mem_closedBall] using hu,abs_le.mp hv⟩,by simp [P,x]⟩

private theorem projections {b : ℝ} {u du : ℝ → E × ℝ} (h : C1OnInterval 0 b u du) :
    C1OnInterval 0 b (fun t => (u t).1) (fun t => (du t).1) ∧
    C1OnInterval 0 b (fun t => (u t).2) (fun t => (du t).2) := by
  exact ⟨⟨h.1.fst,fun t ht => (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (h.2 t ht)⟩,⟨h.1.snd,fun t ht =>
    (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)⟩⟩

private theorem smallThreshold (A C C₀ ρ R e₀ : ℝ) (hr : 0 < ρ) (hR : 0 < R)
    (he₀ : 0 < e₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ →
      e ≤ e₀ ∧ C₀ * e < ρ ∧ A * e ≤ ρ/2 ∧ C * e ≤ R/4 := by
  have ev : ∀ᶠ e : ℝ in 𝓝 0, e ≤ e₀ ∧ C₀ * e < ρ ∧ A * e ≤ ρ/2 ∧ C * e ≤ R/4 := by
    have aux (k r : ℝ) (h : 0 < r) : ∀ᶠ e : ℝ in 𝓝 0, k * e < r :=
      (continuous_const.mul continuous_id).continuousAt (gt_mem_nhds (by simpa using h))
    filter_upwards [gt_mem_nhds he₀,aux C₀ ρ hr,aux A (ρ/2) (by positivity),
      aux C (R/4) (by positivity)] with e h₁ h₂ h₃ h₄ using ⟨le_of_lt h₁,h₂,h₃.le,h₄.le⟩
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨δ/2,by positivity,fun e he he' => sub ?_⟩
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
  exact he'.trans_lt (half_lt_self hδ)

private theorem afterLayer {e c t : ℝ} (he : 0 < e) (hc : 0 < c)
    (ht : e / c * log (1 / e) ≤ t) : exp (-c * t / e) ≤ e := by
  rw [← Real.le_log_iff_exp_le he, div_le_iff₀ he]
  rw [one_div,log_inv,div_mul_eq_mul_div,div_le_iff₀ hc] at ht
  linarith

set_option maxHeartbeats 1200000 in
/-- Quantitative Tikhonov estimate with constants uniform in the admissible initial data. -/
theorem attractingFastRoot : Fast.attractingExpected.{u} := by
  intro E _ _ _ f g m X T ρ R e₀ c C₀ hT hr hR he₀ hc hX K D hm root hf hg neg
  have cx := C1OnInterval.continuousOn hX
  have hK : IsCompact K := by
    apply (isCompact_Icc.prod (isCompact_closedBall (0 : E) ρ)).image_of_continuousOn
    exact (cx.comp continuousOn_fst (fun _ hp => hp.1)).add continuousOn_snd
  have kin (t) (ht : t ∈ Icc 0 T) (x : E) (h : ‖x - X t‖ < ρ) : x ∈ K := by
    exact ⟨(t,x-X t),⟨ht,by simpa [mem_closedBall] using h.le⟩,by simp⟩
  have cm := fun t ht x h => (hm x (kin t ht x h)).continuousAt
  obtain ⟨M,hM,lm⟩ := compactLip hK hm
  obtain ⟨N,hN,lf⟩ := compactLip (compactRegion hK hm) hf
  obtain ⟨B,hB,fast⟩ := fastDeviation f g m X T ρ R e₀ c hT hr hR he₀ hc cx hm root hf hg neg
  let C := B/c
  let L := N*(1+M)
  let P := N*R/c
  let Q := N*(C+1)
  let W := |C₀| + P + Q + 1
  let A := W * exp ((L+1)*T)
  have hC : 0 ≤ C := by unfold C; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨δ,hδ,small⟩ := smallThreshold A C C₀ ρ R e₀ hr hR he₀
  refine ⟨δ,C,A,R+C+M*A,hδ,hC,hA,by positivity,?_⟩
  intro e he hδ' x₀ y₀ hi hj
  obtain ⟨ee,iρ,aρ,cr⟩ := small e he hδ'
  let F := fun p : E × ℝ => (f (p.1,p.2,e),g (p.1,p.2,e)/e)
  let U := tube X m T ρ R
  have din (p) (hp : p ∈ U) : (p.2.1,p.2.2,e) ∈ D :=
    ⟨kin _ hp.1 _ hp.2.1,hp.2.2.le,he.le,ee⟩
  have reg : ODE.RelativeField T U (fun _ => F) := by
    apply tubeField hT cx cm
    intro p hp
    have d : ContDiffAt ℝ 1 (fun q : E × ℝ => (q.1,q.2,e)) p.2 :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
    exact ((hf _ (din p hp)).comp p.2 d).prodMk (((hg _ (din p hp)).comp p.2 d).div_const e)
  have init : (0,x₀,y₀) ∈ U := ⟨⟨le_rfl,hT⟩,hi.trans_lt iρ,hj.trans_lt (half_lt_self hR)⟩
  obtain ⟨J,u,_,_,_,sol,_,extend⟩ := continuation T U (fun _ => F) (x₀,y₀) reg init
  let x := fun t => (u t).1
  let y := fun t => (u t).2
  let z := fun t => y t - m (x t)
  have est (b) (hb : b ∈ Icc 0 T) (bj : b ∈ J) :
      ODE.uniformErrorLE 0 b x X (A*e) ∧
      ∀ t ∈ Icc 0 b, |z t| ≤ |z 0| * exp (-c*t/e) + C*e := by
    obtain ⟨hs,stay⟩ := sol b hb bj
    obtain ⟨hx,hy⟩ := projections hs.2.2
    have fz := fast e he ee b hb x y hx hy (fun s h => (stay s h).2.1.le)
      (fun s h => (stay s h).2.2.le)
    have zz (s) (hs' : s ∈ Icc 0 b) : |z s| ≤ |z 0| * exp (-c*s/e) + C*e := by
      apply (fz s hs').1.trans
      exact add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg hC he.le)
        (sub_le_self _ (exp_pos _).le))
    refine ⟨?_,zz⟩
    intro t ht
    refine slowBound (w := fun s => x s - X s)
      (dw := fun s => f (x s,y s,e) - f (X s,m (X s),0))
      (P := P) (Q := Q) (c := c) he hL hP hW (by unfold W; linarith [abs_nonneg C₀])
      hb.2 ?_ ?_ ?_ t ht
    · change ‖(u 0).1 - X 0‖ ≤ _
      rw [hs.2.1]
      exact hi.trans (mul_le_mul_of_nonneg_right (by unfold W; linarith [le_abs_self C₀]) he.le)
    · intro s h
      exact (hx.2 s h).sub ((hX.2 s ⟨h.1,h.2.trans hb.2⟩).mono (Icc_subset_Icc_right hb.2))
    intro s h
    have st := stay s h
    have kx : x s ∈ K := kin _ st.1 _ st.2.1
    have kX : X s ∈ K := kin s st.1 _ (by simpa using hr)
    have mm := lm _ kx _ kX
    rw [Real.norm_eq_abs] at mm
    have dz : |z 0| ≤ R := by
      unfold z y x
      rw [hs.2.1]
      exact hj.trans (half_le_self hR.le)
    have ys := (abs_sub_le (y s) (m (x s)) (m (X s))).trans
      (add_le_add ((zz s h).trans (add_le_add (mul_le_mul_of_nonneg_right dz
        (exp_pos _).le) le_rfl)) mm)
    apply (lf (x s,y s,e) (din _ st) (X s,m (X s),0)
      ⟨kX,by simpa using hR.le,le_rfl,he₀.le⟩).trans
    have pc : P*c = N*R := div_mul_cancel₀ _ hc.ne'
    rw [pc]
    unfold L Q
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,sub_zero,abs_of_pos he]
    have bound : max ‖x s - X s‖ (max |y s - m (X s)| e) ≤
        (1+M)*‖x s - X s‖ + (C+1)*e + R*exp (-c*s/e) := by
      have a := mul_nonneg hM (norm_nonneg (x s - X s))
      have d := mul_nonneg hC he.le
      have r := mul_nonneg hR.le (exp_pos (-c*s/e)).le
      have n := norm_nonneg (x s - X s)
      exact max_le (by linarith only [a,d,r,he])
        (max_le (by linarith only [ys,n,he]) (by linarith only [n,a,d,r]))
    apply (mul_le_mul_of_nonneg_left bound hN).trans
    exact le_of_eq (by ring)
  obtain ⟨S,hS,sub,inside⟩ := tubeCompact cx cm hr hR
  have tj : T ∈ J := by
    apply extend S hS sub
    rintro t ⟨ht,hj'⟩
    obtain ⟨slow,fast'⟩ := est t ht hj'
    have h0 := (sol t ht hj').1.2.1
    have dz : |z 0| ≤ R/2 := by unfold z x y; rw [h0]; exact hj
    apply inside t ht (x t) (y t) ((slow t ⟨ht.1,le_rfl⟩).trans aρ)
    apply (fast' t ⟨ht.1,le_rfl⟩).trans
    have exp1 : exp (-c*t/e) ≤ 1 := exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1) he.le)
    linarith [mul_le_of_le_one_right (abs_nonneg (z 0)) exp1]
  obtain ⟨hs,stay⟩ := sol T ⟨hT,le_rfl⟩ tj
  obtain ⟨hx,hy⟩ := projections hs.2.2
  obtain ⟨slow,fast'⟩ := est T ⟨hT,le_rfl⟩ tj
  refine ⟨x,y,congrArg Prod.fst hs.2.1,congrArg Prod.snd hs.2.1,hx,hy,slow,?_⟩
  intro t ht
  refine ⟨fast' t ht,?_⟩
  intro late
  have dz : |z 0| ≤ R := by
    unfold z x y
    rw [hs.2.1]
    exact hj.trans (half_le_self hR.le)
  have mm := lm (x t) (kin _ ht _ (stay t ht).2.1) (X t) (kin _ ht _ (by simpa using hr))
  rw [Real.norm_eq_abs] at mm
  apply (abs_sub_le (y t) (m (x t)) (m (X t))).trans
  apply (add_le_add ((fast' t ht).trans (add_le_add
    (mul_le_mul dz (afterLayer he hc late) (exp_pos _).le hR.le) le_rfl))
    (mm.trans (mul_le_mul_of_nonneg_left (slow t ht) hM))).trans
  exact le_of_eq (by ring)

end JointExpansions.AN15
