import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_OSCILLATORY_ENDPOINT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.EndpointChange
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.OscillatoryJet
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.OscillatoryRemainder
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
open MeasureTheory Set Filter Topology Complex Asymptotics ContDiff
namespace JointExpansions.AN15
noncomputable section
namespace OscEndpoint
private abbrev J := Icc (0:ℝ) 1
private def Flat (n : ℕ) (g : ℝ → ℂ) :=
  ∀ i : ℕ, i < n → iteratedDerivWithin i g J 0 = 0

private lemma flatBound {n : ℕ} {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Ici 0))
    (hf : Flat n g) : ∃ C : ℝ, ∀ u ∈ J, ‖g u‖ ≤ C * u ^ n := by
  cases n with
  | zero =>
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn.mono (show J ⊆ Ici 0 from Icc_subset_Ici_self))
    exact ⟨C,fun u hu => by simpa using hC u hu⟩
  | succ n =>
    obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (n := n) zero_le_one
      ((hg.mono Icc_subset_Ici_self).of_le (by simp))
    refine ⟨C,fun u hu => ?_⟩
    have z : taylorWithinEval g n J 0 u = 0 := by
      rw [taylor_within_apply]
      exact Finset.sum_eq_zero fun i hi => by rw [hf i (Finset.mem_range.mp hi), smul_zero]
    simpa only [z, sub_zero] using hC u hu

private def amp (p d : ℝ) (g : ℝ → ℂ) (t : ℝ) := t ^ p • g (t ^ d)

private lemma smooth {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Ici 0)) (p d : ℝ) :
    ContDiffOn ℝ ∞ (amp p d g) (Ioi 0) := by
  have hp (a : ℝ) : ContDiffOn ℝ ∞ (fun t : ℝ => t ^ a) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun t ht => (show 0 < t from ht).ne'
  exact (hp p).smul (hg.comp (hp d) fun _ ht => Real.rpow_nonneg (le_of_lt ht) _)

private lemma dbound (j n : ℕ) (p d b : ℝ) (g : ℝ → ℂ)
    (hd : 0 < d) (hb : b ≤ p + d * n) (hg : ContDiffOn ℝ ∞ g (Ici 0))
    (hf : Flat n g) :
    iteratedDeriv j (amp p d g) =O[𝓝[>] 0] (fun t : ℝ => t ^ (b - j)) := by
  induction j generalizing n p b g with
  | zero =>
    obtain ⟨C,hC⟩ := flatBound hg hf
    apply IsBigO.of_bound (max C 0)
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t _ ht
    have h := ht.1
    have hu : t ^ d ∈ J := ⟨Real.rpow_nonneg h.le _,Real.rpow_le_one h.le ht.2.le hd.le⟩
    simp only [iteratedDeriv_zero, amp, norm_smul, Nat.cast_zero, sub_zero,
      Real.norm_of_nonneg (Real.rpow_nonneg h.le _)]
    calc
      _ ≤ t ^ p * (C * (t ^ d) ^ n) := mul_le_mul_of_nonneg_left (hC _ hu)
        (Real.rpow_nonneg h.le _)
      _ = C * t ^ (p + d * n) := by rw [Real.rpow_add h, Real.rpow_mul_natCast h.le]; ring
      _ ≤ _ := mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_ge h ht.2.le hb)
        (Real.rpow_nonneg h.le _) (le_max_right ..)
  | succ j ih =>
    let G := derivWithin g (Ici 0)
    have hG : ContDiffOn ℝ ∞ G (Ici 0) :=
      ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hg).2
    have fG : Flat (n-1) G := by
      intro i hi
      have e : G =ᶠ[𝓝[J] 0] derivWithin g J := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (((hg.differentiableOn (by simp) u hu.1).hasDerivWithinAt.mono
          Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)).symm
      rw [e.iteratedDerivWithin_eq (e.eq_of_nhdsWithin (left_mem_Icc.mpr zero_le_one)),
        ← iteratedDerivWithin_succ']
      exact hf _ (by omega)
    let A := amp (p-1) d g
    let B := amp (p-1+d) d G
    have ha := ih n (p-1) (b-1) g (by linarith) hg hf
    have hB := ih (n-1) (p-1+d) (b-1) G (by
      have hn : (n:ℝ) ≤ ↑(n-1:ℕ) + (1:ℝ) := by exact_mod_cast (show n ≤ n-1+1 by omega)
      nlinarith) hG fG
    rw [iteratedDeriv_succ']
    refine ((ha.const_mul_left (p:ℂ)).add (hB.const_mul_left (d:ℂ))).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      have e : deriv (amp p d g) =ᶠ[𝓝 t] (fun u => (p:ℂ) * A u) + (fun u => (d:ℂ) * B u) := by
        filter_upwards [Ioi_mem_nhds ht'] with u hu
        change 0 < u at hu
        have hp := Real.rpow_pos_of_pos hu d
        have dg : HasDerivAt g (G (u ^ d)) (u ^ d) :=
          (hg.differentiableOn (by simp) _ hp.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hp)
        have D := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')).smul
          (dg.scomp u (Real.hasDerivAt_rpow_const (p := d) (Or.inl hu.ne')))
        refine D.deriv.trans ?_
        simp only [Pi.add_apply, A,B,amp, Function.comp_apply, Complex.real_smul, ofReal_mul]
        rw [show p-1+d = p+(d-1) by ring, Real.rpow_add hu, ofReal_mul]; ring
      have sa : ContDiffAt ℝ j A t := ((smooth hg _ _).contDiffAt (Ioi_mem_nhds ht')).of_le (by simp)
      have sb : ContDiffAt ℝ j B t := ((smooth hG _ _).contDiffAt (Ioi_mem_nhds ht')).of_le (by simp)
      rw [(e.iteratedDeriv j).eq_of_nhds, iteratedDeriv_add (contDiffAt_const.mul sa)
        (contDiffAt_const.mul sb), iteratedDeriv_const_mul _ sa, iteratedDeriv_const_mul _ sb]
    · filter_upwards with t
      simp only [Nat.cast_succ, show b - (↑j + 1) = b - 1 - j by ring]

private def integralAmp (a d s : ℝ) (g : ℝ → ℂ) (L : ℝ) :=
  ∫ t in Ioi (0:ℝ), exp (↑s * I * ↑L * ↑t) * amp (a-1) d g t

private lemma intAmp {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Ici 0)) (hz : ∀ᶠ t in atTop, g t = 0) (s L : ℝ) :
    IntegrableOn (fun t : ℝ => exp (↑s * I * ↑L * ↑t) * amp (a-1) d g t) (Ioi 0) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hd).eventually hz)
  have h : ContinuousOn (fun t : ℝ => exp (↑s * I * ↑L * ↑t) * g (t ^ d)) (Ici 0) :=
    (by fun_prop : ContinuousOn (fun t : ℝ => exp (↑s * I * ↑L * ↑t)) (Ici 0)).mul
      (hg.continuousOn.comp (fun x _ => (Real.continuousAt_rpow_const x d
        (Or.inr hd.le)).continuousWithinAt) (fun x hx => Real.rpow_nonneg hx _))
  have hi : IntegrableOn (fun t : ℝ => t ^ (a-1)) (Icc 0 (max b 0)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_right ..)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have h1 := hi.smul_continuousOn (h.mono Icc_subset_Ici_self) isCompact_Icc
  have h2 : IntegrableOn (fun t : ℝ => t ^ (a-1) • (exp (↑s * I * ↑L * ↑t) * g (t ^ d)))
      (Ioi (max b 0)) := by
    refine (integrableOn_zero (ε' := ℂ)).congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp [show g (t ^ d) = 0 from hb t ((le_max_left ..).trans (le_of_lt ht))]
  simp only [amp, mul_smul_comm]
  apply (h1.union h2).mono_set
  intro x hx
  exact (le_or_gt x (max b 0)).imp (fun h' => ⟨le_of_lt hx,h'⟩) id

private def cut : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
private def monoJet (n : ℕ) (z : ℂ) (u : ℝ) := (u ^ n * cut u) • z
private lemma cutZero : ∀ᶠ u in atTop, cut u = 0 := by
  filter_upwards [eventually_ge_atTop cut.rOut] with t ht
  apply cut.zero_of_le_dist
  rw [Real.dist_eq,sub_zero]
  exact ht.trans (le_abs_self _)

private lemma monoSmooth (n : ℕ) (z : ℂ) : ContDiffOn ℝ ∞ (monoJet n z) (Ici 0) :=
  ((contDiffOn_id.pow n).mul cut.contDiff.contDiffOn).smul contDiffOn_const

private lemma monoDeriv (i n : ℕ) (z : ℂ) :
    iteratedDerivWithin i (monoJet n z) J 0 = if i = n then (↑n.factorial : ℝ) • z else 0 := by
  have h : monoJet n z =ᶠ[𝓝[J] 0] fun u : ℝ => u ^ n • z := by
    filter_upwards [cut.eventuallyEq_one.filter_mono nhdsWithin_le_nhds] with u hu
    simp [monoJet,hu]
  have h0 : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  rw [h.iteratedDerivWithin_eq (h.eq_of_nhdsWithin h0),
    iteratedDerivWithin_smul_const h0 (uniqueDiffOn_Icc zero_lt_one) (by fun_prop),
    iteratedDerivWithin_pow h0 (uniqueDiffOn_Icc zero_lt_one)]
  rcases lt_trichotomy i n with hi|rfl|hi
  · simp [hi.ne,zero_pow (show n-i ≠ 0 by omega)]
  · simp [Nat.descFactorial_self]
  · simp [hi.ne',Nat.descFactorial_eq_zero_iff_lt.mpr hi]

private lemma jet {a d s : ℝ} (ha : 0 < a) (hd : 0 < d) (hs : s = 1 ∨ s = -1)
    (n : ℕ) (z : ℂ) (b : ℝ) :
    let γ := a + d * n
    (fun L : ℝ => integralAmp a d s (monoJet n z) L -
      z * (↑(Real.Gamma γ) * exp (↑s * I * ↑Real.pi * ↑γ / 2) * ↑(L ^ (-γ))))
      =O[atTop] (fun L : ℝ => L ^ (-b)) := by
  intro γ
  obtain ⟨k,hk⟩ := exists_nat_gt (max γ b)
  let χ := fun t : ℝ => (cut (t ^ d) : ℂ)
  have hc : ContDiffOn ℝ ∞ χ (Ioi 0) :=
    ofRealCLM.contDiff.comp_contDiffOn (cut.contDiff.comp_contDiffOn
      (contDiffOn_id.rpow_const_of_ne fun t ht => (show 0 < t from ht).ne'))
  have ht : Tendsto (fun t : ℝ => t ^ d) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hd.ne'] using
      (Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have h0 : ∀ᶠ t in 𝓝[>] (0:ℝ), χ t = 1 := by
    filter_upwards [ht.eventually cut.eventuallyEq_one] with t h
    simp [χ,h]
  have hz : ∀ᶠ t in atTop, χ t = 0 := by
    filter_upwards [(tendsto_rpow_atTop hd).eventually cutZero] with t h
    simp [χ,h]
  have H := oscillatoryJet γ (by unfold γ; positivity) χ hc h0 hz s hs k
    ((le_max_left ..).trans_lt hk)
  have K : (fun L : ℝ => (L ^ k)⁻¹) =O[atTop] (fun L : ℝ => L ^ (-b)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    have h := zero_lt_one.trans_le hL
    rw [one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (L ^ k)⁻¹),
      Real.norm_of_nonneg (Real.rpow_nonneg h.le _), ← Real.rpow_natCast, ← Real.rpow_neg h.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg ((le_max_right ..).trans hk.le))
  refine ((H.trans K).const_mul_left z).congr' ?_ .rfl
  filter_upwards with L
  rw [mul_sub,integralAmp,← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t := ht
  simp only [amp,monoJet,χ,real_smul,show γ-1 = a-1+d*n by unfold γ; ring,
    Real.rpow_add hp,Real.rpow_mul_natCast hp.le,ofReal_mul]
  ring

private lemma expansion {a d s : ℝ} (ha : 0 < a) (hd : 0 < d) (hs : s = 1 ∨ s = -1)
    {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Ici 0)) (hz : ∀ᶠ u in atTop, g u = 0)
    (N : ℕ) :
    (fun L : ℝ => integralAmp a d s g L - endpointSeries g (fun j => a+d*j) s N L)
      =O[atTop] (fun L : ℝ => L ^ (-(a+d*N))) := by
  let b := a+d*N
  let γ := fun j : ℕ => a+d*j
  have aux (n : ℕ) : ∃ f : ℝ → ℂ, ContDiffOn ℝ ∞ f (Ici 0) ∧ (∀ᶠ u in atTop, f u = 0) ∧
      Flat n f ∧ (∀ i : ℕ, n ≤ i → iteratedDerivWithin i f J 0 = iteratedDerivWithin i g J 0) ∧
      (fun L : ℝ => integralAmp a d s g L - endpointSeries g γ s n L - integralAmp a d s f L)
        =O[atTop] (fun L : ℝ => L ^ (-b)) := by
    induction n with
    | zero =>
      refine ⟨g,hg,hz,fun i hi => by omega,fun _ _ => rfl,?_⟩
      simp [endpointSeries]
      exact isBigO_zero _ _
    | succ n ih =>
      obtain ⟨f,hf,ht,hflat,he,herr⟩ := ih
      let z := iteratedDerivWithin n g J 0 / ↑n.factorial
      have hM := monoSmooth n z
      have hZ : ∀ᶠ u in atTop, monoJet n z u = 0 := by
        filter_upwards [cutZero] with u hu
        simp [monoJet,hu]
      have hsub (i : ℕ) : iteratedDerivWithin i (f - monoJet n z) J 0 =
          iteratedDerivWithin i f J 0 - (if i = n then (↑n.factorial : ℝ) • z else 0) := by
        have h0 : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
        rw [iteratedDerivWithin_sub h0 (uniqueDiffOn_Icc zero_lt_one)
          (((hf.mono Icc_subset_Ici_self).of_le (by simp)) 0 h0)
          (((hM.mono Icc_subset_Ici_self).of_le (by simp)) 0 h0),monoDeriv]
      refine ⟨f - monoJet n z,hf.sub hM,?_,?_,?_,?_⟩
      · filter_upwards [ht,hZ] with u hu hv
        simp [hu,hv]
      · intro i hi
        rw [hsub]
        by_cases h : i = n
        · subst i
          rw [if_pos rfl,he _ le_rfl,real_smul,ofReal_natCast]
          have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
          unfold z
          field_simp
          <;> ring
        · rw [if_neg h,hflat i (by omega),sub_zero]
      · intro i hi
        rw [hsub,if_neg (by omega),sub_zero,he _ (by omega)]
      · refine (herr.add (jet ha hd hs n z b)).congr' ?_ .rfl
        filter_upwards with L
        have e : integralAmp a d s (f - monoJet n z) L =
            integralAmp a d s f L - integralAmp a d s (monoJet n z) L := by
          unfold integralAmp
          rw [← integral_sub (intAmp ha hd hf ht s L) (intAmp ha hd hM hZ s L)]
          simp only [amp,Pi.sub_apply,smul_sub,mul_sub]
        rw [e]
        simp only [endpointSeries,Finset.sum_range_succ,γ,z]
        ring
  obtain ⟨f,hf,ht,hflat,_,herr⟩ := aux N
  obtain ⟨k,hk⟩ := exists_nat_gt b
  have H := oscillatoryRemainder b k (amp (a-1) d f) (by unfold b; positivity) hk
    (smooth hf _ _) (by
      filter_upwards [(tendsto_rpow_atTop hd).eventually ht] with t h
      simp [amp,h]) (fun j _ => dbound j N _ d (b-1) f hd (by unfold b; linarith) hf hflat)
    s (by rcases hs with rfl|rfl <;> simp)
  refine (herr.add H).congr' ?_ .rfl
  filter_upwards with L
  simp only [integralAmp,mul_comm I (s:ℂ),sub_add_cancel,γ]

end OscEndpoint

theorem linearEndpoint : linearEndpointSpec := by
  intro β g hb hg hz s hs N _
  simpa only [OscEndpoint.integralAmp,OscEndpoint.amp,Real.rpow_one,one_mul] using
    OscEndpoint.expansion hb zero_lt_one hs hg hz N

private lemma extendRight {b : ℝ} {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Icc 0 b))
    (hz : ∀ᶠ u in 𝓝[Icc 0 b] b, f u = 0) :
    ∃ F : ℝ → ℂ, ContDiffOn ℝ ∞ F (Ici 0) ∧ EqOn F f (Icc 0 b) ∧ ∀ u > b, F u = 0 := by
  let F := fun u => if u ≤ b then f u else 0
  have he : EqOn F f (Icc 0 b) := fun u hu => if_pos hu.2
  have ho : ∀ u > b, F u = 0 := fun u hu => if_neg hu.not_ge
  refine ⟨F,?_,he,ho⟩
  intro u hu
  rcases lt_trichotomy u b with h|rfl|h
  · apply (hf.congr he u ⟨hu,h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
      with x hx hxb
    exact ⟨hx,le_of_lt hxb⟩
  · apply (contDiffWithinAt_const (c := (0:ℂ))).congr_of_eventuallyEq_of_mem _ hu
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp hz)] with x hx ex
    by_cases h : x ≤ u
    · exact (he ⟨hx,h⟩).trans (ex ⟨hx,h⟩)
    · exact ho x (lt_of_not_ge h)
  · apply (contDiffWithinAt_const (c := (0:ℂ))).congr_of_eventuallyEq_of_mem _ hu
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with x hx
    exact ho _ hx

set_option maxHeartbeats 800000 in
theorem finiteEndpoint : finiteEndpointSpec := by
  intro m ν r q A hm hv hr hq sq sa
  obtain ⟨δ,hδ,hle,H⟩ := endpointChange m ν r q A hm hv hr hq sq sa
  refine ⟨δ,hδ,hle,?_⟩
  intro ε hε U S T
  obtain ⟨phase,_,mu,hb,X,R,D,mx,mu',hl,hi,xz,_,sx,sr,rp,sd,de,_,substInt⟩ := H ε hε
  refine ⟨mu,hb,X,R,mx,mu',hl,hi,xz,sx,sr,rp,?_⟩
  intro χ sc _ hz
  let b := U ε
  have he : X b = ε := hl (right_mem_Icc.mpr hε.1.le)
  have tx : Tendsto X (𝓝[T] b) (𝓝[S] ε) := by
    have h := (sx.continuousOn b (right_mem_Icc.mpr hb.le)).tendsto_nhdsWithin mx
    rwa [he] at h
  have hu : ∀ᶠ u in 𝓝[T] b, χ (X u) = 0 := tx.eventually hz
  obtain ⟨C,hC,eC,_⟩ := extendRight (sc.comp sx mx) hu
  obtain ⟨B,hB,eB,zB⟩ := extendRight (sd.mul (sc.comp sx mx)) (by
    filter_upwards [hu] with u h
    simp [h])
  refine ⟨B,hB,fun u h => (eB h).trans (congrArg (fun v => v * χ (X u)) (de u h)),?_⟩
  intro c s hs N _
  let d := 1 / (m:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hn : (m:ℝ) ≠ 0 := by positivity
  have eq (j : ℕ) : ν / m + d*j = (ν+j) / m := by unfold d; ring
  have Hexp := OscEndpoint.expansion (show 0 < ν / m by positivity) hd hs hB
    ((eventually_gt_atTop b).mono zB) N
  simp only [eq] at Hexp
  refine Hexp.congr' ?_ .rfl
  filter_upwards with L
  congr 1
  let w := fun t : ℝ => C ((max t 0) ^ d) * exp (↑s * I * ↑L * ↑t)
  have wc : Continuous w := by
    have powc : Continuous (fun t : ℝ => (max t 0) ^ d) :=
      (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hd.le)
    exact (hC.continuousOn.comp_continuous powc (fun t =>
      Real.rpow_nonneg (le_max_right ..) _)).mul (by fun_prop)
  have root (u : ℝ) (h : 0 ≤ u) : (u ^ m) ^ d = u := by
    rw [← Real.rpow_natCast_mul h,show (m:ℝ)*d = 1 by exact mul_one_div_cancel hn,Real.rpow_one]
  have trunc : OscEndpoint.integralAmp (ν / m) d s B L =
      ∫ t in Icc 0 (b ^ m), exp (↑s * I * ↑L * ↑t) * OscEndpoint.amp (ν/m-1) d B t := by
    rw [integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro t ht
    have h : b ^ m < t := lt_of_not_ge fun h => ht.2 ⟨ht.1,h⟩
    have h' := Real.rpow_lt_rpow (pow_nonneg (show 0 ≤ b from hb.le) m) h hd
    rw [root b hb.le] at h'
    simp [OscEndpoint.amp,zB _ h']
  obtain ⟨_,_,sub⟩ := substInt w wc
  rw [trunc,← integral_const_mul]
  refine Eq.trans ?_ (Eq.trans sub.symm ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have h : t ^ d ∈ T := ⟨Real.rpow_nonneg ht.1 _,by
      exact (Real.rpow_le_rpow ht.1 ht.2 hd.le).trans_eq (root b hb.le)⟩
    simp only [w,OscEndpoint.amp,max_eq_left ht.1,eB h,eC h,real_smul,Function.comp_apply]
    ring
  · apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have h := mu' hx
    have hw : w (x ^ m * q x) = χ x * exp (↑s * I * ↑L * ↑(x ^ m * q x)) := by
      unfold w
      congr 2
      rw [← (phase x hx).2,max_eq_left (pow_nonneg h.1 m),root _ h.1,eC h,
        Function.comp_apply,hl hx]
    simp only [hw]
    rw [← mul_assoc (exp _) (exp _) _, ← Complex.exp_add]
    have ex : -(I * ↑L * ↑c) + I * ↑L * ↑(c + s * (x ^ m * q x)) =
        ↑s * I * ↑L * ↑(x ^ m * q x) := by push_cast; ring
    rw [ex]
    simp only [real_smul]
    ring
end
end JointExpansions.AN15
