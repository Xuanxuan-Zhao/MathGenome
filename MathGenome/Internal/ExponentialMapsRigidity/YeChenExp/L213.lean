import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L213
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLogStep
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLiftNormalization
noncomputable section

open Filter Function Set MeasureTheory
open scoped ContDiff ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.Base Specs.YeChenExp.CDepthDef Specs.YeChenExp.CLogStep
open Specs.YeChenExp.CReturnDef Specs.YeChenExp.CPuzzleDef Specs.YeChenExp.LLiftData
open Specs.YeChenExp.LLiftNormalization Specs.YeChenExp.L213
open Specs.YeChenExp.CLiftDef Specs.YeChenExp.CLiftLocal

open private isOpen_depthHalfPlane logCoordinate logCoordinate_mem chart_depth normalized_formula
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLogStep
open private chart_mem chart_regular chart_projection recenteredChart recenterCoord recenterCoord_real
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLiftLocal

private theorem recovery_of_chart {N : ℝ} {U : Set ℂ} {G : ℂ → ℂ} {x : ℂ}
    (hN : 1 < N) (hG : D12Complex.HolomorphicOn U G) (c : CLiftChart N U G x) :
    ReverseRadialRecovery N U G c.J x := by
  have hx : G x ≠ 0 := by
    have he := c.lift_eq 1 (by simpa only [Complex.ofReal_one] using
      (chart_mem c (left_mem_Icc.mpr hN.le)))
    rw [c.at_one] at he
    exact he.trans_ne (Complex.exp_ne_zero _)
  have hstart : G x = radialStretch N⁻¹ (G (c.J (N : ℂ))) := by
    rw [chart_projection hN.le c (right_mem_Icc.mpr hN.le)]
    exact (YeChenExp.CLiftData.radialStretch_inverse (zero_lt_one.trans hN) _ hx).symm
  refine ⟨hstart, ?_⟩
  rw [← hstart]
  intro P hP _ hEnd hTrace
  let S := Icc (1 : ℝ) N
  let p (t : S) := c.J ((t : ℝ) : ℂ)
  let q (t : S) := P t
  have hp : Continuous p := by
    exact continuousOn_iff_continuous_domRestrict.mp
      ((show ContinuousOn c.J c.domain from fun w hw =>
      (c.univalent.1.2 w hw).continuousAt.continuousWithinAt).comp
        Complex.continuous_ofReal.continuousOn (fun t ht => chart_mem c ht))
  have hq : Continuous q := continuousOn_iff_continuous_domRestrict.mp hP
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hc : IsClopen {t | p t = q t} := by
    refine ⟨isClosed_eq hp hq, isOpen_iff_mem_nhds.mpr ?_⟩
    intro t ht
    change p t = q t at ht
    have hd : DifferentiableOn ℂ G U := fun z hz => (hG.2 z hz).differentiableWithinAt
    have hg : AnalyticAt ℂ G (p t) :=
      hd.analyticOnNhd hG.1 _ (c.mapsTo (chart_mem c t.property))
    let e := (hg.hasStrictDerivAt.hasStrictFDerivAt_equiv
      (chart_regular hG c (chart_mem c t.property)).1).toOpenPartialHomeomorph G
    have hm : p t ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
    have hp' := hp.continuousAt (x := t).preimage_mem_nhds (e.open_source.mem_nhds hm)
    have hq' := hq.continuousAt (x := t).preimage_mem_nhds (e.open_source.mem_nhds (ht ▸ hm))
    filter_upwards [hp', hq'] with a ha hb
    exact e.injOn ha hb ((chart_projection hN.le c a.property).trans (hTrace a a.property).symm)
  have hu := hc.eq_univ ⟨⟨N, right_mem_Icc.mpr hN.le⟩, hEnd.symm⟩
  intro t ht
  have he : (⟨t, ht⟩ : S) ∈ {a | p a = q a} := hu ▸ mem_univ _
  exact he.symm

private theorem local_of_chart {N : ℝ} {U : Set ℂ} {G : ℂ → ℂ} {x : ℂ}
    (hN : 1 < N) (hG : D12Complex.HolomorphicOn U G) (hinto : MapsTo G U unitDisk)
    (c : CLiftChart N U G x) :
    ∃ F, LocalRadialStretch N U G c.J F x ∧ F x = c.J (N : ℂ) ∧
      Jac F x = N * ‖deriv c.J (N : ℂ) / deriv c.J 1‖ ^ 2 ∧
      ReverseRadialRecovery N U G c.J x := by
  let d : CLiftData N Unit :=
    { one_lt := hN
      A := {x}
      measurable_A := (measurableSet_singleton x).nullMeasurableSet
      label := fun _ => ()
      measurable_fiber := fun a => by
        cases a
        simp
      U := fun _ => U
      G := fun _ => G
      holomorphic := fun _ => hG
      into_disk := fun _ => hinto
      input_mem := fun y => by
        have hy : (y : ℂ) = x := y.property
        rw [hy, ← c.at_one]
        exact c.mapsTo (by simpa only [Complex.ofReal_one] using
          (chart_mem c (left_mem_Icc.mpr hN.le)))
      chart := fun y => by
        have hy : (y : ℂ) = x := y.property
        change CLiftChart N U G (y : ℂ)
        rw [hy]
        exact c }
  let a : d.A := ⟨x, mem_singleton x⟩
  obtain ⟨W, K, _, h1, _, hs, hpair, hF, _, hJac⟩ :=
    YeChenExp.CLiftData.local_stretch d a c
  let F := fun y => c.J (Specs.YeChenExp.CLiftLocal.horizontalStretch N (K y))
  have hx : K x = 1 := c.at_one ▸ hpair.2.2.2.2.1 h1
  refine ⟨F, ⟨W, K, h1, c.at_one, hpair, hF, ?_⟩, ?_, hJac, recovery_of_chart hN hG c⟩
  · intro y hy
    have hz := hpair.2.2.2.1 hy
    have he := hpair.2.2.2.2.2 hy
    let b := recenteredChart c (K y) (hs _ hz).1
      (fun t ht => recenterCoord_real (K y) t ▸ (hs _ hz).2 t ht)
    refine ⟨rfl, fun t ht => ⟨c.mapsTo ((hs _ hz).2 t ht), ?_⟩⟩
    have hh := chart_projection hN.le b ht
    change G (c.J (recenterCoord (K y) (t : ℂ))) = radialStretch t (G (c.J (K y))) at hh
    simpa only [recenterCoord_real, he] using hh
  · simp [F, hx, Specs.YeChenExp.CLiftLocal.horizontalStretch]

private theorem logCoordinate_inj {φ : ℂ → ℂ} {z : ℂ} {K : Set ℂ} {R : ℝ}
    (hR : ∀ V ∈ K, ‖V‖ ≤ R)
    (hd : 0 < depthDelta φ z) (hb : depthDelta φ z * R < Real.pi) :
    InjOn (logCoordinate φ z) K := by
  intro V hV W hW hh
  simp only [logCoordinate, sub_eq_add_neg, Complex.exp_add] at hh
  have he := (mul_right_inj' (Complex.exp_ne_zero _)).mp hh
  have him (Y : ℂ) (hY : Y ∈ K) :
      |(-(↑(depthDelta φ z) * Y)).im| < Real.pi := by
    simp only [Complex.neg_im, abs_neg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm Y).trans (hR Y hY)) hd.le).trans_lt hb
  have hi Y hY := abs_lt.mp (him Y hY)
  have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (hi V hV).1 (hi V hV).2.le (hi W hW).1 (hi W hW).2.le he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne') (neg_injective h)

private theorem stretch_neighborhood_segment {N : ℝ} (hN : 1 < N) :
    ∃ R, StretchNeighborhood R ∧ Complex.ofReal '' Icc (1 : ℝ) N ⊆ R := by
  let R := {w : ℂ | (1 / 2 : ℝ) < w.re} ∩ Metric.ball 0 (N + 1)
  have hs : Complex.ofReal '' Icc (1 : ℝ) N ⊆ R := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · change (1 / 2 : ℝ) < (t : ℂ).re
      rw [Complex.ofReal_re]
      linarith [ht.1]
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht.1)]
      linarith [ht.2]
  refine ⟨R, ⟨(isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball,
    ?_, (isCompact_closedBall (0 : ℂ) (N + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall),
    ?_⟩, hs⟩
  · simpa only [Complex.ofReal_one] using hs ⟨1, left_mem_Icc.mpr hN.le, rfl⟩
  · intro w hw
    have hw' : (1 / 2 : ℝ) ≤ w.re :=
      closure_minimal (show R ⊆ {w : ℂ | (1 / 2 : ℝ) ≤ w.re} from
        fun w ha => show (1 / 2 : ℝ) ≤ w.re from le_of_lt ha.1) (isClosed_le continuous_const Complex.continuous_re) hw
    exact lt_of_lt_of_le (by norm_num) hw'

private theorem positive_returnHeight {p q : ℕ} {a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    0 < returnHeight p q a b := by
  change 0 < ((q : ℝ) * a + (p : ℝ) * b) / (p.gcd (returnTime p q) : ℝ)
  exact div_pos (add_pos (mul_pos (by exact_mod_cast hq) ha) (mul_pos (by exact_mod_cast hp) hb))
    (by exact_mod_cast Nat.gcd_pos_of_pos_left (returnTime p q) hp)

private theorem disk_data_of_annulus {ι : Type} {l : Ultrafilter ι} {param : ℂ}
    {μ : ℂ → ℂ} {r : ι → ℝ} {I : Set ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ}
    {a b α γ X σ : ℝ} {U V : Set ℂ} {c : ι → ℂ} {φ ψ : ι → ℂ → ℂ}
    (h : LiftAnnulusData l param μ r I chart p q a b α γ X σ U V c φ ψ) :
    let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
    Differentiable ℂ (Exp.f param) ∧
      ∀ᶠ i in l.toFilter, D12Complex.BiholomorphicPair (D i) unitDisk (φ i) (ψ i) ∧
        0 < returnHeight (p i) (q i) a b := by
  rcases h with ⟨_, _, _, hret, _, _, _, _, _, _, _, _, hcoord⟩
  rcases hret with ⟨hf, _, _, _, _, ha, hb, htimes, _⟩
  refine ⟨hf, ?_⟩
  filter_upwards [htimes, hcoord] with i hi hc
  exact ⟨hc.2.2.2.2.2.2.1.2.1, positive_returnHeight hi.1 hi.2 ha hb⟩


private theorem compatible_stretch_of_normalization
    {ι : Type} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ} {D : ι → Set ℂ}
    {φ ψ : ι → ℂ → ℂ} {H : ι → ℝ} {x z : ι → ℂ} {k T : ι → ℕ}
    (hf : Differentiable ℂ (Exp.f param))
    (hD : ∀ᶠ i in l.toFilter, D12Complex.BiholomorphicPair (D i) unitDisk (φ i) (ψ i) ∧ 0 < H i)
    (hz : ∀ᶠ i in l.toFilter, z i ∈ D i)
    (hn : LiftNormalization l param μ φ ψ x z k T) :
    LiftedStretch l param D φ ψ H x z k T := by
  obtain ⟨s, L, Q, _, A, B, hL, _, hsmall, _, _, _, _, _, _, _, _, hδ, hzero, hA, hAff, hconv⟩ := hn
  let f := Exp.f param
  let Λ i := depthLogChart (φ i) (ψ i) (z i)
  let C i := logarithmicCayley (φ i) (z i)
  let δ i := depthDelta (φ i) (z i)
  let J i := L i ∘ C i
  let O i := Metric.ball (0 : ℂ) (s i)
  let g i w := (L i w - x i) / deriv (L i) 0
  have hrad : ∀ᶠ i in l.toFilter, 0 < depthRadius (φ i) (z i) ∧ depthRadius (φ i) (z i) < 1 := by
    filter_upwards [hD, hz, hzero] with i hi hzi h0
    exact ⟨h0.1, mem_ball_zero_iff.mp (hi.1.2.2.1 hzi)⟩
  have hpos : ∀ᶠ i in l.toFilter, 0 < δ i :=
    hrad.mono fun _ hr => neg_pos.mpr (Real.log_neg hr.1 hr.2)
  have hmark : ∀ᶠ i in l.toFilter, 0 < δ i ∧ Λ i 1 = z i := by
    filter_upwards [hD, hz, hrad, hpos] with i hi hzi hr hd
    exact ⟨hd, (depth_logChart_spec hi.1 hzi hr.1).2⟩
  have hlift_all (R : Set ℂ) (hR : StretchNeighborhood R) : ∀ᶠ i in l.toFilter,
      J i 1 = x i ∧ UnivalentOn R (J i) ∧
      EqOn ((f^[k i]) ∘ J i) (Λ i) R ∧ UnivalentOn R ((f^[k i + T i]) ∘ J i) := by
    obtain ⟨ho, _, hc, hh⟩ := hR
    have hp : R ⊆ depthHalfPlane := subset_closure.trans hh
    obtain ⟨M, hM⟩ := hc.isBounded.exists_norm_le
    have hb := (hδ.mul_const M).eventually (Iio_mem_nhds (show 0 * M < Real.pi by simpa using Real.pi_pos))
    filter_upwards [hD, hz, hL, hrad, hzero, hpos, hb, (hconv hc hh).1] with
      i hi hzi hLi hr h0 hd hbi hCmap
    obtain ⟨_, _, hx, hLu, hLe, hLT⟩ := hLi
    have hMap : MapsTo (C i) R (O i) := hCmap.mono_left subset_closure
    have hΨ : ∀ V ∈ R, depthNormalizedChart (φ i) (ψ i) (z i) (C i V) = Λ i V :=
      fun V hV => (normalized_formula hi.1 hzi hr.1 hr.2 (hp hV)).2
    have hΛu : InjOn (Λ i) R := by
      intro V hV W hW e
      apply logCoordinate_inj (fun V hV => hM V (subset_closure hV)) hd hbi hV hW
      exact hi.1.2.2.2.2.2.injOn (logCoordinate_mem hd (hp hV)) (logCoordinate_mem hd (hp hW)) e
    have hCu : InjOn (C i) R := by
      intro V hV W hW e
      apply hΛu hV hW
      rw [← hΨ V hV, ← hΨ W hW, e]
    have hCd : ∀ V ∈ R, DifferentiableAt ℂ (C i) V := by
      obtain ⟨⟨ψInv, hpΨ⟩, _⟩ := depth_normalizedChart_spec hi.1 hzi
      have heq : EqOn (ψInv ∘ Λ i) (C i) R := by
        intro V hV
        rw [comp_apply, ← hΨ V hV]
        exact hpΨ.2.2.2.2.1 (normalized_formula hi.1 hzi hr.1 hr.2 (hp hV)).1
      intro V hV
      have he := logCoordinate_mem hd (hp hV)
      have hΛd : DifferentiableAt ℂ (Λ i) V :=
        (hi.1.2.1.2 _ he).comp V (by unfold logCoordinate; fun_prop)
      exact ((hpΨ.2.1.2 _ (hi.1.2.2.2.1 he)).comp V hΛd).congr_of_eventuallyEq
        ((show ∀ᶠ w in 𝓝 V, w ∈ R from ho.mem_nhds hV).mono heq.symm)
    refine ⟨?_, ⟨⟨ho, ?_⟩, hLu.2.comp hCu hMap⟩, ?_,
      ⟨⟨ho, ?_⟩, hLT.2.comp hCu hMap⟩⟩
    · simp [J, C, h0.2, hx]
    · exact fun V hV => (hLu.1.2 _ (hMap hV)).comp V (hCd V hV)
    · exact fun V hV => (hLe (hMap hV)).trans (hΨ V hV)
    · exact fun V hV => (hLT.1.2 _ (hMap hV)).comp V (hCd V hV)
  refine ⟨hδ, hmark, J, hlift_all, ?_⟩
  intro N hN
  obtain ⟨R, hR, hseg⟩ := stretch_neighborhood_segment hN
  have h1 : (1 : ℂ) ∈ R := hR.2.1
  have hM : (N : ℂ) ∈ R := hseg ⟨N, right_mem_Icc.mpr hN.le, rfl⟩
  have hP : R ⊆ depthHalfPlane := subset_closure.trans hR.2.2.2
  have hderiv (v : ℂ) (hv : v ∈ depthHalfPlane) : deriv (Q ∘ depthCayley) v = A := by
    have he : (Q ∘ depthCayley) =ᶠ[𝓝 v] (fun w => A * w + B) :=
      (show ∀ᶠ w in 𝓝 v, w ∈ depthHalfPlane from isOpen_depthHalfPlane.mem_nhds hv).mono hAff
    rw [he.deriv_eq]
    simp
  have hdlim (v : ℂ) (hv : v ∈ R) :
      Tendsto (fun i => deriv (g i ∘ C i) v) l.toFilter (𝓝 A) := by
    rw [← hderiv v (hP hv)]
    exact ((hconv hR.2.2.1 hR.2.2.2).2.2).tendsto_at (subset_closure hv)
  have hvalue : Tendsto (fun i => (g i ∘ C i) (N : ℂ)) l.toFilter
      (𝓝 ((Q ∘ depthCayley) (N : ℂ))) :=
    ((hconv hR.2.2.1 hR.2.2.2).2.1).tendsto_at (subset_closure hM)
  have hnz : ∀ᶠ i in l.toFilter, deriv (L i) 0 ≠ 0 := by
    filter_upwards [(hdlim 1 h1).eventually (isOpen_ne.mem_nhds (show A ∈ {z : ℂ | z ≠ 0} from hA))] with i hi
    intro h
    apply hi
    simp [g, h, Function.comp_def]
  have hdisp := hvalue.mul hsmall
  rw [mul_zero] at hdisp
  have hlifts : ∀ᶠ i in l.toFilter,
      J i 1 = x i ∧ UnivalentOn R (J i) ∧ EqOn ((f^[k i]) ∘ J i) (Λ i) R :=
    (hlift_all R hR).mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1⟩
  refine ⟨hdisp.congr' ?_, ?_⟩
  · filter_upwards [hnz] with i hi
    change (J i (N : ℂ) - x i) / deriv (L i) 0 * deriv (L i) 0 = _
    exact div_mul_cancel₀ _ hi
  have hratio : Tendsto (fun i => deriv (J i) (N : ℂ) / deriv (J i) 1)
      l.toFilter (𝓝 1) := by
    have h := (hdlim (N : ℂ) hM).div (hdlim 1 h1) hA
    rw [div_self hA] at h
    refine h.congr' ?_
    filter_upwards [hlifts, hnz] with i hi hne
    have hd (v : ℂ) (hv : v ∈ R) :
        deriv (g i ∘ C i) v = deriv (J i) v / deriv (L i) 0 :=
      (((hi.2.1.1.2 _ hv).hasDerivAt.sub_const _).div_const _).deriv
    change deriv (g i ∘ C i) (N : ℂ) / deriv (g i ∘ C i) 1 = _
    rw [hd _ hM, hd _ h1, div_div_div_cancel_right₀ hne]
  let U i := (f^[k i]) ⁻¹' D i
  let G i := φ i ∘ (f^[k i])
  let Good (i : ι) (F : ℂ → ℂ) : Prop :=
      depth (D i) (φ i) (H i) ((f^[k i]) (J i (N : ℂ))) =
        ENNReal.ofReal N * depth (D i) (φ i) (H i) (z i) ∧
      LocalRadialStretch N (U i) (G i) (J i) F (x i) ∧
      F (x i) = J i (N : ℂ) ∧
      Jac F (x i) = N * ‖deriv (J i) (N : ℂ) / deriv (J i) 1‖ ^ 2 ∧
      ReverseRadialRecovery N (U i) (G i) (J i) (x i)
  have hlocal : ∀ᶠ i in l.toFilter, ∃ F, Good i F := by
    filter_upwards [hD, hlifts, hmark] with i hi hJ hm
    have hG : D12Complex.HolomorphicOn (U i) (G i) :=
      ⟨hi.1.1.1.preimage (hf.iterate _).continuous, fun _ hy =>
        (hi.1.1.2 _ hy).comp _ (hf.iterate _ _ )⟩
    let c : CLiftChart N (U i) (G i) (x i) :=
      { θ := depthAngle (φ i) (z i)
        δ := δ i
        δ_pos := hm.1
        domain := R
        J := J i
        segment_subset := hseg
        univalent := hJ.2.1
        mapsTo := fun V hV => by
          change (f^[k i]) (J i V) ∈ D i
          rw [show (f^[k i]) (J i V) = Λ i V from hJ.2.2 hV]
          exact hi.1.2.2.2.1 (logCoordinate_mem hm.1 (hP hV))
        at_one := hJ.1
        lift_eq := fun V hV => by
          change φ i ((f^[k i]) (J i V)) = _
          rw [show (f^[k i]) (J i V) = Λ i V from hJ.2.2 hV]
          change φ i (ψ i (logCoordinate (φ i) (z i) V)) = _
          rw [hi.1.2.2.2.2.2 (logCoordinate_mem hm.1 (hP hV))]
          simp only [logCoordinate, δ, mul_comm Complex.I] }
    obtain ⟨F, hF, hFx, hJac, hrev⟩ :=
      local_of_chart hN hG (fun _ hu => hi.1.2.2.1 hu) c
    refine ⟨F, show Good i F from ⟨?_, hF, hFx, hJac, hrev⟩⟩
    rw [show (f^[k i]) (J i (N : ℂ)) = Λ i (N : ℂ) from hJ.2.2 hM,
      ← hm.2, chart_depth hi.1 hm.1 (hP hM), chart_depth hi.1 hm.1 (hP h1)]
    simp only [Complex.ofReal_re, Complex.one_re, mul_one]
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hN.le), mul_comm N]
  classical
  let F (i : ι) : ℂ → ℂ := if h : ∃ F, Good i F then h.choose else 0
  have hF : ∀ᶠ i in l.toFilter, Good i (F i) := hlocal.mono fun i hi => by
    simpa only [F, dite_eq_left hi] using hi.choose_spec
  refine ⟨F, hF, ?_⟩
  have hlim := ((continuous_norm.continuousAt.tendsto.comp hratio).pow 2).const_mul N
  simp only [norm_one, one_pow, mul_one] at hlim
  exact hlim.congr' (hF.mono fun _ hi => hi.2.2.2.1.symm)

theorem parabolic_lifted_stretch_conditional (normalize : parabolic_lift_normalization_type) :
    parabolic_lifted_stretch_type := by
  intro ι l param μ Γ E r chart p q d k mark P Pinv a b α γ X c₀ U V c x z φ ψ κ
    hsetup hΓ D hentry hdepth
  obtain ⟨hf, hD⟩ := disk_data_of_annulus hsetup.1
  exact compatible_stretch_of_normalization hf hD
    (hentry.2.2.mono fun _ hi => hi.2.2.1) (normalize hsetup hΓ hentry hdepth)

theorem affine_lifted_stretch_conditional (normalize : affine_lift_normalization_type) :
    affine_lifted_stretch_type := by
  intro ι l param μ Γ E r chart p q k ζ ξ Z₀ s a b α γ X σ c₀ U V c x z φ ψ κ
    hsetup hΓ D hentry hdepth
  obtain ⟨hf, hD⟩ := disk_data_of_annulus hsetup.1
  exact compatible_stretch_of_normalization hf hD
    (hentry.2.2.mono fun _ hi => hi.2.2.1) (normalize hsetup hΓ hentry hdepth)

end YeChenExp

theorem _root_.«YeChenExp».«affine_lifted_stretch» : _root_.«Specs».«YeChenExp».«L213».«affine_lifted_stretch_type» :=
  @_root_.«YeChenExp».«affine_lifted_stretch_conditional» (@_root_.«YeChenExp».«affine_lift_normalization»)
theorem _root_.«YeChenExp».«parabolic_lifted_stretch» : _root_.«Specs».«YeChenExp».«L213».«parabolic_lifted_stretch_type» :=
  @_root_.«YeChenExp».«parabolic_lifted_stretch_conditional» (@_root_.«YeChenExp».«parabolic_lift_normalization»)
