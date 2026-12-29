import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.BesselLocalization
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderLaurent
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselCircle
import Batteries.Tactic.OpenPrivate

open Filter Metric Set MeasureTheory Complex
open scoped Topology ContDiff Real ComplexConjugate
noncomputable section
namespace JointExpansions.AN14
open _root_.Specs.JointExpansions.AN14 _root_.Specs.JointExpansions.AN15
open Division Transfer

theorem integerCircle : integerCircleType := by
  intro n w
  exact (cylinder_integer_series n w).1.trans (AN15.besselJ_circle n w)

namespace Localization
set_option maxHeartbeats 1200000
open AN15.Circle
open private W Wsm Wzero window E phase periodic phaseSm jets dj splitCircle
  pull pullSm pullNear cutoff radius transport amplitudeBox from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselCircle
open private decay from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.RealTransfer
open private box small afst asnd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_FOLD

private def weight (x : ℝ) : ℂ := -I * Real.sin x

private lemma smoothWeight : ContDiff ℝ ∞ weight :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin)

private def outside (k : Family) : Family := fun s x => (W x - k s x) * weight x

private lemma weightedDecay {k : Family}
    (sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => k p.1 p.2))
    (out : ∀ s x, 1 ≤ |x| → k s x = 0)
    (near : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), k p.1 p.2 = 1) :
    ∃ D : ℝ, 0 < D ∧ rapid D (exterior phase (outside k)) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp near
  have pi := Real.pi_gt_three
  let b := min (r/2) 1
  have hb : 0 < b := by unfold b; positivity
  have br : b < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have b1 : b ≤ 1 := min_le_right _ _
  let K := {x : ℝ | b ≤ |x|} ∩ Icc (-π) (π+1)
  have hk : IsCompact K := isCompact_Icc.inter_left (isClosed_le continuous_const continuous_abs)
  obtain ⟨y,hy,hm⟩ := hk.exists_isMaxOn
    ⟨π,show b ≤ |π| by rw [abs_of_pos Real.pi_pos]; linarith,by linarith,by linarith⟩
    Real.continuous_cos.continuousOn
  obtain ⟨hby,yl,yu⟩ := hy
  change b ≤ |y| at hby
  have cy : Real.cos y < 1 := (Real.cos_le_one y).lt_of_ne fun he => by
    have yz := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*π) < y)
      (by linarith : y < 2*π)).mp he
    rw [yz,abs_zero] at hby
    linarith
  let D := min b ((1 - Real.cos y)/2)
  have hd : 0 < D := lt_min hb (half_pos (sub_pos.mpr cy))
  have ha : ContDiff ℝ ∞ (fun p : ℝ × ℝ => outside k p.1 p.2) :=
    ((Wsm.comp contDiff_snd).sub sm).mul (smoothWeight.comp contDiff_snd)
  have sup (s : ℝ) (hs : |s| ≤ D) : tsupport (outside k s) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    have ne : W x ≠ k s x := fun eq => hx (by simp [outside,eq])
    constructor
    · change b ≤ |x|
      by_contra! lt
      have ⟨l,u⟩ := abs_lt.mp lt
      have kx : k s x = 1 := h (show (s,x) ∈ ball ((0,0) : ℝ × ℝ) r by
        simpa [Prod.dist_eq,Real.dist_eq] using
          And.intro ((hs.trans (min_le_left _ _)).trans_lt br) (lt.trans br))
      apply ne
      simp [W,kx,Real.smoothTransition.one_of_one_le (show 1 ≤ x+π by linarith),
        Real.smoothTransition.zero_of_nonpos (show x-π ≤ 0 by linarith)]
    · by_contra hv
      have edge : x ≤ -π ∨ π+1 ≤ x := by
        simp only [mem_Icc,not_and] at hv
        exact or_iff_not_imp_left.mpr fun q => le_of_not_ge (hv (not_le.mp q).le)
      apply ne
      rw [Wzero x edge,out s x (by rcases edge with a|a <;> linarith [neg_le_abs x,le_abs_self x])]
  refine ⟨D,hd,decay hk hd ?_ (jets hk sup ha) (jets hk sup (dj (f := phase) phaseSm))⟩
  intro s hs
  have ps : ContDiff ℝ ∞ (phase s) := phaseSm.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨ha.comp (contDiff_const.prodMk contDiff_id),sup s hs,fun x hx =>
    ⟨Eventually.of_forall fun _ => ps.contDiffAt,ofReal_im _,?_⟩⟩
  have der : deriv (phase s) x = ↑(1 - (1+s)*Real.cos x) :=
    ((hasDerivAt_id' x).sub ((Real.hasDerivAt_sin x).const_mul (1+s))).ofReal_comp.deriv
  rw [der,Complex.norm_real,Real.norm_eq_abs]
  have p : s * Real.cos x ≤ D := (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)).trans hs)
  have q : Real.cos x ≤ Real.cos y := hm (sup s hs hx)
  have d : D ≤ (1 - Real.cos y)/2 := min_le_right _ _
  exact le_trans (by linarith) (le_abs_self _)

private def weightedCircle (n : ℕ) (s : ℝ) :=
  (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -π..π,
    exp (I * (n * (x : ℂ) - n * (1 + (s : ℂ)) * Real.sin x)) * (-I * Real.sin x))

private lemma splitWeighted {k : Family}
    (sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => k p.1 p.2))
    (out : ∀ s x, 1 ≤ |x| → k s x = 0)
    (near : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), k p.1 p.2 = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : ℝ), 0 < n → |s| ≤ D →
      ‖weightedCircle n s -
        (2 * (π : ℂ))⁻¹ * (∫ x, E s n x * (k s x * weight x))‖ ≤ C / (n : ℝ)^M := by
  obtain ⟨D,hD,rap⟩ := weightedDecay sm out near
  refine ⟨D,hD,fun M => ?_⟩
  obtain ⟨C,hC,bound⟩ := rap M
  let q := (2 * (π : ℂ))⁻¹
  refine ⟨‖q‖ * C,by positivity,?_⟩
  intro n s hn hs
  let F := fun x => E s n x * weight x
  have ec : Continuous (E s n) := by unfold E phase; fun_prop
  have fc : Continuous F := ec.mul smoothWeight.continuous
  have fp : Function.Periodic F (2*π) := by
    intro x
    simp only [F,periodic s n x,weight,Real.sin_add_two_pi]
  have kc : Continuous (k s) := sm.continuous.comp (continuous_const.prodMk continuous_id)
  have compact (f : ℝ → ℂ) (ho : ∀ x, x ≤ -π ∨ π+1 ≤ x → f x = 0) :
      HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -π) (b := π+1))
    intro x hx
    simp only [mem_Icc,not_and] at hx
    exact ho x (or_iff_not_imp_left.mpr fun h => le_of_not_ge (hx (not_le.mp h).le))
  have ck := compact (k s) (by
    intro x hx
    apply out
    have := Real.pi_gt_three
    rcases hx with h|h <;> linarith [neg_le_abs x,le_abs_self x])
  have iw : Integrable (fun x => F x * W x) := (fc.mul Wsm.continuous).integrable_of_hasCompactSupport
    ((compact W Wzero).mul_left (f := F))
  have ik : Integrable (fun x => E s n x * (k s x * weight x)) := (ec.mul (kc.mul smoothWeight.continuous)).integrable_of_hasCompactSupport
    ((ck.mul_right (f' := weight)).mul_left (f := E s n))
  have eq : (fun x : ℝ => exp (I * (n * (x : ℂ) - n*(1+(s : ℂ))*Real.sin x)) *
      (-I * Real.sin x)) = F := by
    funext x
    unfold F E phase weight
    push_cast
    congr 2
    ring
  unfold weightedCircle
  rw [eq,window fc fp,← mul_sub,← integral_sub iw ik,norm_mul,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have e : (fun x => F x * W x - E s n x * (k s x * weight x)) =
      (fun x => E s n x * outside k s x) := by funext x; unfold F outside; ring
  rw [e]
  exact bound s n hs (by exact_mod_cast hn)

private lemma transportBoth {t X : Hol} {R m s z : ℝ} {χ : ℝ → ℂ}
    {b : ContDiffBump ((0,0) : ℝ × ℝ)}
    (bs : |s| ≤ b.rIn) (bm : b.rOut < m)
    (tr : ∀ x : ℝ, |x| ≤ b.rOut → conj (t (x,s)) = t (x,s))
    (inj : InjOn (fun x => t (x,s)) (ball (0 : ℂ) m))
    (norm : ∀ x : ℂ, ‖x‖ < m → besselPhase (x,s) = cubicPhase z (t (x,s)))
    (iv : ∀ u : ℝ, |u| < R →
      ‖X (u,s)‖ < b.rIn ∧ t (X (u,s),s) = u ∧ AnalyticAt ℂ X (u,s) ∧
      conj (X (u,s)) = X (u,s) ∧ conj (inverseJacobian X (u,s)) = inverseJacobian X (u,s) ∧
      0 < (inverseJacobian X (u,s)).re)
    (sup : tsupport χ ⊆ Ioo (-R) R) (L : ℝ) :
    (∫ x, E s L x * pull t b χ s x) =
      (∫ u, wave z L u * (χ u * inverseJacobian X (u,s))) ∧
    (∫ x, E s L x * (pull t b χ s x * weight x)) =
      ∫ u, wave z L u * (χ u * (-I * sin (X (u,s)) * inverseJacobian X (u,s))) := by
  refine ⟨transport bs bm tr inj norm iv sup L,?_⟩
  let ψ := fun u : ℝ => χ u * (-I * sin (X (u,s)))
  have ps : tsupport ψ ⊆ Ioo (-R) R := by
    apply Subset.trans _ sup
    apply closure_mono
    intro u hu h
    exact hu (by simp [ψ,show χ u = 0 from h])
  have eq (x : ℝ) : pull t b χ s x * weight x = pull t b ψ s x := by
    let u := (t (x,s)).re
    by_cases h : b (s,x) = 0
    · simp [pull,h]
    by_cases e : χ u = 0
    · simp [pull,ψ,show χ (t (x,s)).re = 0 from e]
    have hx : |x| ≤ b.rOut := by
      by_contra! lt
      exact h (b.zero_of_le_dist (by
        simp only [Prod.dist_eq,Real.dist_eq,sub_zero]
        exact lt.le.trans (le_max_right _ _)))
    have hu := abs_lt.mpr (sup (subset_closure (show u ∈ Function.support χ from e)))
    have inv : X (u,s) = x := inj
      (by simpa using (iv u hu).1.trans (b.rIn_lt_rOut.trans bm))
      (by simpa using hx.trans_lt bm)
      ((iv u hu).2.1.trans (conj_eq_iff_re.mp (tr x hx)))
    change (b (s,x) : ℂ) * χ u * weight x = (b (s,x) : ℂ) * (χ u * (-I * sin (X (u,s))))
    rw [inv,mul_assoc,← Complex.ofReal_sin]
    rfl
  simp_rw [eq]
  rw [transport bs bm tr inj norm iv ps L]
  simp only [ψ,mul_assoc]

private lemma inverseBox {X : Hol} {g : ℂ → ℂ}
    (ag : AnalyticAt ℂ g 0) (g0 : g 0 = 0)
    (ax : AnalyticAt ℂ X (0,0))
    (odd : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), X (-p.1,p.2) = -X p) :
    ∃ d : ℝ, 0 < d ∧ ∀ u z : ℂ, ‖u‖ ≤ d → ‖z‖ ≤ d →
      AnalyticAt ℂ (fun p : ℂ × ℂ => X (p.1,g p.2)) (u,z) ∧
      X (-u,g z) = -X (u,g z) := by
  let j := fun p : ℂ × ℂ => (p.1,g p.2)
  have hj : AnalyticAt ℂ j (0,0) := afst.prod (ag.comp (f := fun p : ℂ × ℂ => p.2) asnd)
  have j0 : j (0,0) = (0,0) := by simp [j,g0]
  rw [← j0] at ax odd
  exact box ((ax.comp hj).eventually_analyticAt.and (hj.continuousAt.eventually odd))

private lemma amplitudes {g ζ : ℂ → ℂ} {X : Hol}
    (ag : AnalyticAt ℂ g 0) (g0 : g 0 = 0)
    (gr : ∀ᶠ v in 𝓝 0, ζ (g v) = v)
    (ax : AnalyticAt ℂ X (0,0))
    (odd : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), X (-p.1,p.2) = -X p)
    (aj : AnalyticAt ℂ (inverseJacobian X) (0,0))
    (ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), inverseJacobian X (-p.1,p.2) = inverseJacobian X p) :
    let a : Hol := fun p => inverseJacobian X (p.1,g p.2)
    let b : Hol := fun p => -I * sin (X (p.1,g p.2)) * a p
    ∃ d : ℝ, 0 < d ∧ ∀ R η : ℝ, R ≤ d → η ≤ d →
      (∀ v : ℂ, ‖v‖ < η → AnalyticAt ℂ g v ∧ ζ (g v) = v) ∧
      AnalyticOnNhd ℂ a (domain R η) ∧ AnalyticOnNhd ℂ b (domain R η) ∧
      (∀ p ∈ domain R η, a (-p.1,p.2) = a p ∧ b (-p.1,p.2) = -b p) := by
  intro a b
  obtain ⟨i,hi,gi⟩ := radius (ag.eventually_analyticAt.and gr)
  obtain ⟨j,hj,ja⟩ := amplitudeBox ag g0 aj ev
  obtain ⟨k,hk,xa⟩ := inverseBox ag g0 ax odd
  let d := min i (min j k)
  refine ⟨d,by unfold d; positivity,fun R η hR hη => ?_⟩
  have info (p : ℂ × ℂ) (hp : p ∈ domain R η) :
      (AnalyticAt ℂ a p ∧ a (-p.1,p.2) = a p) ∧
      AnalyticAt ℂ (fun q : ℂ × ℂ => X (q.1,g q.2)) p ∧
      X (-p.1,g p.2) = -X (p.1,g p.2) := by
    have u := (mem_ball_zero_iff.mp hp.1).le.trans (hR.trans (min_le_right _ _))
    have v := (mem_ball_zero_iff.mp hp.2).le.trans (hη.trans (min_le_right _ _))
    exact ⟨ja _ _ (u.trans (min_le_left _ _)) (v.trans (min_le_left _ _)),
      xa _ _ (u.trans (min_le_right _ _)) (v.trans (min_le_right _ _))⟩
  refine ⟨fun v hv => gi v (hv.le.trans (hη.trans (min_le_left _ _))),
    fun p hp => (info p hp).1.1,?_,?_⟩
  · intro p hp
    exact (analyticAt_const.mul (Complex.analyticAt_sin.comp (info p hp).2.1)).mul
      (info p hp).1.1
  intro p hp
  obtain ⟨⟨_,e⟩,_,o⟩ := info p hp
  refine ⟨e,?_⟩
  simp [b,o,e]

end Localization
open JointExpansions.AN14.Localization AN15.Circle
open private box small from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_FOLD
open private pull pullSm pullNear cutoff radius splitCircle from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselCircle

set_option maxHeartbeats 2000000 in
theorem besselLocalization : besselLocalizationType := by
  obtain ⟨A,ζ,g,t,X,chart,az,dz,_,ag,gl,gr,rz,odd,aj,j0,ev,real⟩ := AN15.besselChart
  have saved := chart
  obtain ⟨_,_,z0,t0,_,m,ρ,d,hm,hρ,hd,_,_,at',ax,H⟩ := chart
  have g0 : g 0 = 0 := by simpa [z0] using gl.self_of_nhds
  have ta := at' (0,0) ⟨mem_ball_self hm,mem_ball_self hd⟩
  have xa := ax (0,0) ⟨mem_ball_self hρ,mem_ball_self hd⟩
  obtain ⟨l,hl,amp⟩ := amplitudes ag g0 gr xa (odd.mono fun _ h => h.2) aj ev
  obtain ⟨v,hv,vb⟩ := box (ta.eventually_analyticAt.and real)
  let B := min v (min 1 (m/2))
  have hB : 0 < B := by unfold B; positivity
  let b : ContDiffBump ((0,0) : ℝ × ℝ) := ⟨B/2,B,half_pos hB,half_lt_self hB⟩
  have bv : b.rOut ≤ v := min_le_left _ _
  have bm : b.rOut < m :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hm)
  have b1 : b.rOut ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have x0 : X (0,0) = 0 := by
    have h := odd.self_of_nhds.2
    simp only [neg_zero] at h
    exact neg_eq_self.mp h.symm
  have xs : ∀ᶠ p in 𝓝 (0,0), ‖X p‖ < b.rIn :=
    xa.continuousAt.eventually (by rw [x0]; exact small b.rIn_pos)
  obtain ⟨w,hw,wb⟩ := box (xs.and real)
  let R := min l (min w ρ)
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨r,χ,hr,hrR,hc,sup,one⟩ := cutoff hR
  let η := min l (r^2/2)
  have hη : 0 < η := by unfold η; positivity
  have ηr : η < r^2 := (min_le_right _ _).trans_lt (half_lt_self (pow_pos hr 2))
  obtain ⟨gi,aa,ba,par⟩ := amp R η (min_le_left _ _) (min_le_left _ _)
  have ks := pullSm (t := t) (b := b) (fun x s hx hs =>
    (vb x s (hx.trans bv) (hs.trans bv)).1) hc
  have ko (s x : ℝ) (hx : 1 ≤ |x|) : pull t b χ s x = 0 := by
    have e : b (s,x) = 0 := b.zero_of_le_dist (by
      simp only [Prod.dist_eq,Real.dist_eq,sub_zero]
      exact (b1.trans hx).trans (le_max_right _ _))
    simp [pull,e]
  have kn := pullNear (b := b) ta t0 hr one
  obtain ⟨D,hD,unit⟩ := splitCircle ks ko kn
  obtain ⟨F,hF,weighted⟩ := splitWeighted ks ko kn
  have tz : Tendsto ζ (𝓝 0) (𝓝 0) := by simpa [z0] using dz.continuousAt.tendsto
  obtain ⟨δ,hδ,hp⟩ := radius ((small hD).and ((small hF).and ((small b.rIn_pos).and
    ((small hw).and ((small hd).and (az.and (gl.and (rz.and
    (tz.eventually (small (half_pos hη)))))))))))
  have param (s : ℝ) (hs : |s| ≤ δ) :
      ζ s = ((ζ s).re : ℂ) ∧ |(ζ s).re| ≤ η/2 ∧ g (ζ s) = s := by
    obtain ⟨_,_,_,_,_,_,inv,rlt,lt⟩ := hp s (by simpa)
    exact ⟨(conj_eq_iff_re.mp (rlt (conj_ofReal s))).symm,
      (abs_re_le_norm _).trans lt.le,inv⟩
  refine ⟨A,ζ,g,t,X,χ,R,η,r,η/2,δ,?_,az,dz,rz,odd,
    real.mono (fun _ h hx hs => (h hx hs).2),j0,gl,gi,hr,hrR,half_pos hη,
    half_lt_self hη,ηr,hδ,hc,sup,one,param,aa,ba,par,?_⟩
  · exact saved
  intro M
  obtain ⟨C,hC,c⟩ := unit M
  obtain ⟨K,hK,k⟩ := weighted M
  refine ⟨max C K,le_max_of_le_left hC,fun n s hn hs => ?_⟩
  obtain ⟨sd,sf,sb,sw,sm,As,inv,_,_⟩ := hp s (by simpa)
  obtain ⟨form,inj,right⟩ := H s sm
  have tr (x : ℝ) (hx : |x| ≤ b.rOut) : conj (t (x,s)) = t (x,s) :=
    ((vb x s (by simpa using hx.trans bv)
      (sb.le.trans (b.rIn_lt_rOut.le.trans bv))).2 (conj_ofReal x) (conj_ofReal s)).1
  have norm (x : ℂ) (hx : ‖x‖ < m) :
      besselPhase (x,s) = cubicPhase (ζ s).re (t (x,s)) := by
    rw [form x hx,As,zero_add,← (param s hs).1]
  have bs : |s| ≤ b.rIn := by simpa using sb.le
  obtain ⟨eq₁,eq₂⟩ := transportBoth (X := X) bs bm tr inj norm (R := R) (χ := χ) (by
    intro u hu
    have ur : ‖(u : ℂ)‖ < min w ρ := by simpa using hu.trans_le (min_le_right l (min w ρ))
    have uρ := ur.trans_le (min_le_right _ _)
    obtain ⟨xs',rl⟩ := wb u s (ur.le.trans (min_le_left _ _)) sw.le
    exact ⟨xs',(right u uρ).2,ax _ ⟨mem_ball_zero_iff.mpr uρ,mem_ball_zero_iff.mpr sm⟩,
      (rl (conj_ofReal u) (conj_ofReal s)).2⟩) sup n
  have e₁ := c n s hn (by simpa using sd.le)
  have e₂ := k n s hn (by simpa using sf.le)
  rw [eq₁] at e₁
  rw [eq₂] at e₂
  simp only [inv,(cylinder_integer_series n (n * (1 + (s : ℂ)))).1]
  exact ⟨e₁.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
    e₂.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end JointExpansions.AN14
