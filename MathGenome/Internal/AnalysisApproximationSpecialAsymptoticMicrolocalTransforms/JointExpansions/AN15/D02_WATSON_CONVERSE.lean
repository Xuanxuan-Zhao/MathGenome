import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BorelInversion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D02_LAPLACE_SUM
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D02_WATSON_CONVERSE
import Mathlib.Analysis.Analytic.IsolatedZeros
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Complex Metric
open scoped Real Topology
namespace JointExpansions.AN15.Watson
open SectorSpec GevreySpec
open private conn identityDisk germDisk subS from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BorelExtension

variable {η r₀ r δ : ℝ} {F G B : ℂ → ℂ} {a : ℕ → ℂ}

private lemma wedgeEq : openSector (Iio r) 0 δ =
    openSector univ 0 δ ∩ ball (0 : ℂ) r := by
  ext z
  constructor
  · rintro ⟨t,ht,hp,u,hu,rfl⟩
    exact ⟨⟨t,trivial,hp,u,hu,rfl⟩, by
      rw [mem_ball, dist_zero_right, BorelLaplace.polarNorm hp.le]
      exact ht⟩
  · rintro ⟨⟨t,_,hp,u,hu,rfl⟩,hz⟩
    rw [mem_ball, dist_zero_right, BorelLaplace.polarNorm hp.le] at hz
    exact ⟨t,hz,hp,u,hu,rfl⟩

private lemma wedgeOpen (hd : δ < π) : IsOpen (openSector (Iio r) 0 δ) := by
  rw [wedgeEq]
  refine IsOpen.inter (isOpen_iff_mem_nhds.mpr ?_) isOpen_ball
  intro z hz
  have h : z ≠ 0 ∧ |z.arg| < δ := by
    obtain ⟨t,_,ht,u,hu,rfl⟩ := hz
    change |u - 0| < δ at hu
    rw [sub_zero] at hu
    refine ⟨mul_ne_zero (ofReal_ne_zero.mpr ht.ne') (exp_ne_zero _), ?_⟩
    rw [polarPoint, mul_comm I, exp_mul_I, arg_mul_cos_add_sin_mul_I ht]
    · exact hu
    · rw [abs_lt] at hu
      constructor <;> linarith
  have hc := continuousAt_arg (mem_slitPlane_iff_arg.mpr
    ⟨ne_of_lt ((le_abs_self _).trans_lt (h.2.trans hd)), h.1⟩)
  filter_upwards [hc.abs.eventually (gt_mem_nhds h.2), eventually_ne_nhds h.1] with w hw hn
  exact ⟨‖w‖, trivial, norm_pos_iff.mpr hn, w.arg, by simpa using hw, by
    rw [polarPoint, mul_comm I, norm_mul_exp_arg_mul_I]⟩

private lemma realIdentity (hd : 0 < δ) (hd' : δ < π) (hr : 0 < r)
    (hf : ∀ z ∈ openSector (Iio r) 0 δ, DifferentiableAt ℂ F z)
    (hg : ∀ z ∈ openSector (Iio r) 0 δ, DifferentiableAt ℂ G z)
    {b : ℝ} (hb : 0 < b) (he : ∀ t : ℝ, 0 < t → t < b → F t = G t) :
    EqOn F G (openSector (Iio r) 0 δ) := by
  have ho := wedgeOpen (r := r) hd'
  have hc : IsPreconnected (openSector (Iio r) 0 δ) := by rw [wedgeEq]; exact conn δ r
  obtain ⟨t,ht,htr⟩ := exists_between (lt_min hr hb)
  have hz : (t : ℂ) ∈ openSector (Iio r) 0 δ :=
    ⟨t,(lt_min_iff.mp htr).1,ht,0,by simpa using hd,by simp [polarPoint]⟩
  have df : DifferentiableOn ℂ F (openSector (Iio r) 0 δ) :=
    fun z hz => (hf z hz).differentiableWithinAt
  have dg : DifferentiableOn ℂ G (openSector (Iio r) 0 δ) :=
    fun z hz => (hg z hz).differentiableWithinAt
  apply (df.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure
    (dg.analyticOnNhd ho) hc hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min (lt_add_of_pos_right t hε) (lt_min_iff.mp htr).2)
  refine ⟨(u : ℂ), ⟨he u (ht.trans hu) (lt_min_iff.mp hu').2, ?_⟩, ?_⟩
  · simpa using hu.ne'
  · rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hu)]
    linarith [(lt_min_iff.mp hu').1]

private lemma realSum (hη : 0 < η) (hη' : η < π/2) (hr : 0 < r₀)
    (hf : ∀ z ∈ openSector (Iio r₀) 0 (angle η), DifferentiableAt ℂ F z)
    (hg : ∀ δ : ℝ, 0 < δ → δ < angle η →
      UniformGevreyOne (closedSector (Iio r₀) 0 δ) F a)
    (hb : HasBorelGerm a B)
    (hd : ∀ z ∈ openSector univ 0 η, DifferentiableAt ℂ B z) :
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 < t → t < b → directionalSum B 0 t = F t := by
  obtain ⟨G,hG,dG,_,patch⟩ := borelExtension hη hη' hr hf hg
  have he : EqOn B G (openSector univ 0 η) := by
    intro z hz
    refine identityDisk hη hη' (by positivity : 0 < ‖z‖ + 1) hd
      (G := G) (fun w hw => (dG w hw.1).differentiableWithinAt) ?_ ⟨hz,by simp⟩
    filter_upwards [hb,hG] with w hw hw' using fun _ => hw.unique hw'
  obtain ⟨β,hβ,hβ'⟩ := exists_between hη
  obtain ⟨R,hR,H⟩ := patch β hβ hβ'
  obtain ⟨L,hL,inv⟩ := borelInversion (B := B) hη hη' hr hf hg hβ hβ'
    ⟨R,hR,fun M hM s hs => ⟨(H M hM s hs).1,
      (he (subS hβ'.le hs)).trans (H M hM s hs).2⟩⟩
  have hl : 0 < L := lt_trans (by positivity) hL
  refine ⟨1/L, by positivity, ?_⟩
  intro t ht ht'
  have hw : L < 1/t := (lt_div_iff₀ ht).mpr (by
    rw [mul_comm]; exact (lt_div_iff₀ hl).mp ht')
  simpa using! (inv L le_rfl (1/t) hw).2.2.2

private lemma positiveSum (hη : 0 < η) (hη' : η < π/2) (hr : 0 < r₀)
    (hf : ∀ z ∈ openSector (Iio r₀) 0 (angle η), DifferentiableAt ℂ F z)
    (hg : ∀ δ : ℝ, 0 < δ → δ < angle η →
      UniformGevreyOne (closedSector (Iio r₀) 0 δ) F a)
    (hb : HasBorelGerm a B)
    (hd : ∀ z ∈ openSector univ 0 η, DifferentiableAt ℂ B z)
    {C K : ℝ} (hk : 0 ≤ K)
    (hbound : ∀ t : ℝ, 0 < t → ‖B t‖ ≤ C * Real.exp (K*t)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ ∀ z ∈ openSector (Iio r) 0 (π/4),
      DirectionalSumConverges B 0 z ∧ directionalSum B 0 z = F z := by
  obtain ⟨b,hb',he⟩ := realSum hη hη' hr hf hg hb hd
  obtain ⟨ρ,hρ,hgerm⟩ := germDisk (a := a) (hb.mono fun _ h => h.summable)
  have d0 : DifferentiableAt ℂ B 0 := by
    apply (hgerm.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).congr_of_eventuallyEq
    filter_upwards [hb] with s hs using hs.tsum_eq.symm
  have ray := rayLaplace B 0 (max C ‖B 0‖) K hk (by
    intro t ht
    simp only [polarPoint, ofReal_zero, mul_zero, exp_zero, mul_one]
    rcases ht.eq_or_lt with h|h
    · subst t; exact d0
    · exact hd t ⟨t,trivial,h,0,by simpa using hη,by simp [polarPoint]⟩) (by
    intro t ht
    simp only [polarPoint, ofReal_zero, mul_zero, exp_zero, mul_one]
    rcases ht.eq_or_lt with h|h
    · subst t; simp
    · exact (hbound t h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hp := Real.pi_pos
  have hs : 0 < Real.sin (π/4) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let r := min r₀ (Real.sin (π/4) / (K+1))
  have hr' : 0 < r := lt_min hr (by positivity)
  have H : ∀ z ∈ openSector (Iio r) 0 (π/4),
      DirectionalSumConverges B 0 z ∧ DifferentiableAt ℂ (directionalSum B 0) z := by
    rintro _ ⟨t,ht,ht',u,hu,rfl⟩
    have hn := BorelLaplace.polarNorm ht'.le u
    have hw : K < (exp (I * ((0 : ℝ) : ℂ)) / polarPoint t u).re := by
      refine lt_of_lt_of_le ?_ (BorelLaplace.decay (δ := π/4) (by positivity)
        ⟨t,trivial,ht',u,?_,rfl⟩)
      · rw [hn, lt_div_iff₀ ht']
        have ht1 := (lt_div_iff₀ (by positivity : 0 < K+1)).mp (lt_min_iff.mp ht).2
        nlinarith
      · change |u - 0| < π/4 at hu
        change |u - 0| ≤ π/2 - π/4
        linarith
    obtain ⟨hc,_,hd'⟩ := ray _ (norm_pos_iff.mp (hn.symm ▸ ht' : 0 < ‖polarPoint t u‖)) hw
    exact ⟨hc,hd'.differentiableAt⟩
  have df : ∀ z ∈ openSector (Iio r) 0 (π/4), DifferentiableAt ℂ F z := by
    rintro _ ⟨t,ht,h,u,hu,rfl⟩
    change t < r at ht
    exact hf _ ⟨t,(show t < r₀ from lt_of_lt_of_le ht (min_le_left _ _)),h,u,lt_trans (show |u - 0| < π/4 from hu) (show π/4 < angle η by unfold angle; linarith),rfl⟩
  exact ⟨r,hr',min_le_left _ _,fun z hz => ⟨(H z hz).1,
    realIdentity (by positivity) (by linarith) hr' (fun w hw => (H w hw).2) df hb' he hz⟩⟩

private lemma turn (θ t v : ℝ) :
    direction θ * polarPoint t v = polarPoint t (θ + v) := by
  rw [polarPoint, polarPoint, direction, ofReal_add, mul_add, exp_add]
  ring

private lemma turnSum (θ : ℝ) (z : ℂ)
    (h : DirectionalSumConverges (fun w => B (direction θ * w)) 0 z ∧
      directionalSum (fun w => B (direction θ * w)) 0 z = F (direction θ * z)) :
    DirectionalSumConverges B θ (direction θ * z) ∧
    directionalSum B θ (direction θ * z) = F (direction θ * z) := by
  have hn : direction θ ≠ 0 := exp_ne_zero _
  have e : directionalKernel B θ (direction θ * z) =
      directionalKernel (fun w => B (direction θ * w)) 0 z := by
    funext t
    have p : polarPoint t θ = direction θ * polarPoint t 0 := by rw [turn,add_zero]
    rw [directionalKernel, directionalKernel, p, ← mul_neg, mul_div_mul_left _ _ hn]
  refine ⟨⟨mul_ne_zero hn h.1.1, by rw [e]; exact h.1.2⟩, ?_⟩
  rw [← h.2, directionalSum, directionalSum, e, ofReal_zero, mul_zero, exp_zero, mul_one,
    mul_inv_rev, mul_assoc z⁻¹]
  change z⁻¹ * ((direction θ)⁻¹ * direction θ) * _ = _
  rw [inv_mul_cancel₀ hn, mul_one]

theorem watsonConverse : InverseSpec.watsonConverseType := by
  intro η r₀ F a hη hη' hr hf hg
  obtain ⟨B,hb,hd,growth,_⟩ := borelExtension hη hη' hr hf hg
  have hp := Real.pi_pos
  constructor
  · refine ⟨B,hb,hd,growth,?_⟩
    intro θ hθ
    let ε := η - |θ|
    have he : 0 < ε := sub_pos.mpr hθ
    have he' : ε < π/2 := by unfold ε; linarith [abs_nonneg θ]
    let u := direction θ
    let f := fun z => F (u * z)
    let b := fun z => B (u * z)
    let c := fun n : ℕ => a n * u^n
    have hn : ‖u‖ = 1 := by
      unfold u direction
      rw [mul_comm, norm_exp_ofReal_mul_I]
    have rot : ∀ z : ℂ, DifferentiableAt ℂ (fun w => u * w) z := by
      intro z; fun_prop
    have df : ∀ z ∈ openSector (Iio r₀) 0 (angle ε), DifferentiableAt ℂ f z := by
      rintro _ ⟨t,ht,h,v,hv,rfl⟩
      apply DifferentiableAt.comp _ (hf _ ?_) (rot _)
      refine ⟨t,ht,h,θ+v,?_,(turn θ t v)⟩
      change |θ+v-0| < angle η
      change |v-0| < angle ε at hv
      simp only [sub_zero,angle,ε] at hv ⊢
      linarith [abs_add_le θ v]
    have dg : ∀ δ : ℝ, 0 < δ → δ < angle ε →
        UniformGevreyOne (closedSector (Iio r₀) 0 δ) f c := by
      intro δ hδ hδ'
      obtain ⟨C,D,R,hC,hD,hR,H⟩ := hg (|θ|+δ) (by positivity) (by
        unfold angle at *
        unfold ε at hδ'
        linarith)
      refine ⟨C,D,R,hC,hD,hR,?_⟩
      intro N hN z hz hz' hz''
      have hm : u*z ∈ SectorSpec.closedSector (Iio r₀) 0 (|θ|+δ) := by
        obtain ⟨t,ht,h,v,hv,rfl⟩ := hz
        refine ⟨t,ht,h,θ+v,?_,turn θ t v⟩
        change |θ+v-0| ≤ |θ|+δ
        change |v-0| ≤ δ at hv
        simp only [sub_zero] at hv ⊢
        linarith [abs_add_le θ v]
      have hnz : ‖u*z‖ = ‖z‖ := by rw [norm_mul,hn,one_mul]
      simpa only [hnz, mul_pow, f, c, mul_assoc] using
        H N hN _ hm (hnz.symm ▸ hz') (hnz.symm ▸ hz'')
    have db : ∀ z ∈ openSector univ 0 ε, DifferentiableAt ℂ b z := by
      rintro _ ⟨t,ht,h,v,hv,rfl⟩
      apply DifferentiableAt.comp _ (hd _ ?_) (rot _)
      refine ⟨t,ht,h,θ+v,?_,turn θ t v⟩
      change |θ+v-0| < η
      change |v-0| < ε at hv
      simp only [sub_zero,ε] at hv ⊢
      linarith [abs_add_le θ v]
    have gb : HasBorelGerm c b := by
      have ht : Tendsto (fun z : ℂ => u*z) (𝓝 0) (𝓝 0) := by
        simpa using (rot 0).continuousAt.tendsto
      filter_upwards [ht.eventually hb] with z hz
      have eq : (fun n : ℕ => c n / (n.factorial : ℂ) * z^n) =
          (fun n : ℕ => a n / (n.factorial : ℂ) * (u*z)^n) := by
        funext n
        rw [mul_pow]
        unfold c
        ring
      rw [eq]
      exact hz
    obtain ⟨C,K,_,hk,hbound⟩ := growth |θ| (abs_nonneg _) hθ
    have bound : ∀ t : ℝ, 0 < t → ‖b t‖ ≤ C * Real.exp (K*t) := by
      intro t ht
      have ht' : u*(t : ℂ) = SectorSpec.polarPoint t θ := mul_comm _ _
      have H := hbound _ ⟨t,trivial,ht,θ,by simp,ht'⟩
      simpa only [b,norm_mul,hn,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos ht] using H
    obtain ⟨r,hR,hR',H⟩ := positiveSum he he' hr df dg gb db hk bound
    refine ⟨r,π/4,hR,hR',by positivity,by unfold angle; linarith,?_⟩
    rintro _ ⟨t,ht,h,v,hv,rfl⟩
    have eq : SectorSpec.polarPoint t v = direction θ * polarPoint t (v-θ) := by
      rw [turn,add_sub_cancel]
      rfl
    rw [eq]
    apply turnSum
    exact H _ ⟨t,ht,h,v-θ,by change |v-θ-0| < π/4; rw [sub_zero]; exact hv,rfl⟩
  · intro G dG gG
    obtain ⟨b,hb',H⟩ := realSum hη hη' hr hf hg hb hd
    obtain ⟨c,hc,H'⟩ := realSum hη hη' hr dG gG hb hd
    apply realIdentity (δ := angle η) (by unfold angle; positivity)
      (by unfold angle; linarith) hr hf dG (lt_min hb' hc)
    intro t ht ht'
    exact (H t ht (lt_min_iff.mp ht').1).symm.trans (H' t ht (lt_min_iff.mp ht').2)

end JointExpansions.AN15.Watson
