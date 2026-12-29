import Mathlib.Topology.DiscreteSubset
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.TauPrimitive
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology Metric Set
noncomputable section
namespace JointExpansions.AN14

private lemma nearby {H : ℂ → ℂ} (h : UnitResiduePoles H) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, RegularGerm H z := by
  have aux : ∃ g : ℂ → ℂ, (∀ᶠ z in 𝓝[≠] a, AnalyticAt ℂ g z) ∧ H =ᶠ[𝓝[≠] a] g := by
    by_cases ha : RegularGerm H a
    · obtain ⟨g,hg,e⟩ := ha
      exact ⟨g,hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,e⟩
    obtain ⟨g,hg,e⟩ := h a ha
    refine ⟨_,?_,e⟩
    filter_upwards [hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hne
    exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hne)).add hz
  obtain ⟨g,hg,e⟩ := aux
  filter_upwards [hg, self_mem_nhdsWithin,
    (eventually_nhdsWithin_iff.mp e).eventually_nhds.filter_mono nhdsWithin_le_nhds]
    with z hz hne he
  refine ⟨g,hz,Eventually.filter_mono nhdsWithin_le_nhds ?_⟩
  filter_upwards [he,eventually_ne_nhds (show z ≠ a from hne)] with y hy hn
  exact hy hn

private def fill (H : ℂ → ℂ) (a : ℂ) := limUnder (𝓝[≠] a) H

private lemma fill_local {H : ℂ → ℂ} {a : ℂ} (ha : RegularGerm H a) :
    AnalyticAt ℂ (fill H) a ∧ fill H =ᶠ[𝓝[≠] a] H := by
  obtain ⟨g,hg,e⟩ := ha
  have he : g =ᶠ[𝓝 a] fill H := by
    filter_upwards [hg.eventually_analyticAt,(eventually_nhdsWithin_iff.mp e).eventually_nhds]
      with z hz hh
    symm
    apply Tendsto.limUnder_eq
    apply (hz.continuousAt.continuousWithinAt (s := {z}ᶜ)).tendsto.congr'
    by_cases hza : z = a
    · subst z; exact e.symm
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,
      (eventually_ne_nhds hza).filter_mono nhdsWithin_le_nhds] with y hy hn
    exact (hy hn).symm
  exact ⟨hg.congr he,(he.symm.filter_mono nhdsWithin_le_nhds).trans e.symm⟩

private def Sol (H f : ℂ → ℂ) (U : Set ℂ) :=
  AnalyticOnNhd ℂ f U ∧ ∀ a ∈ U, (fun z => deriv f z / f z) =ᶠ[𝓝[≠] a] H

private lemma disk {b : ℂ} {r : ℝ} {S : Set ℂ} (hs : S.Finite)
    (hb : b ∉ S) {H : ℂ → ℂ}
    (reg : ∀ z ∈ ball b r, z ∉ S → RegularGerm H z)
    (pol : ∀ a ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      H =ᶠ[𝓝[≠] a] fun z => (z - a)⁻¹ + g z)
    {v : ℂ} (hv : v ≠ 0) :
    ∃ f, Sol H f (ball b r) ∧ f b = v ∧
      ∀ z ∈ ball b r, (f z = 0 ↔ z ∈ S) ∧ (f z = 0 → deriv f z ≠ 0) := by
  induction S, hs using Set.Finite.induction_on generalizing H v with
  | empty =>
    have hd : DifferentiableOn ℂ (fill H) (ball b r) :=
      fun z hz => (fill_local (reg z hz (by simp))).1.differentiableAt.differentiableWithinAt
    obtain ⟨g,hb',hg⟩ := hd.isExactOn_ball.with_val_at b 0
    have d (z) (hz : z ∈ ball b r) := (hg z hz).cexp.const_mul v
    refine ⟨fun z => v * Complex.exp (g z), ⟨DifferentiableOn.analyticOnNhd
      (fun z hz => (d z hz).differentiableAt.differentiableWithinAt) isOpen_ball, ?_⟩,
      by simp [hb'], fun z _ => by simp [hv,Complex.exp_ne_zero]⟩
    intro a ha
    filter_upwards [(isOpen_ball.mem_nhds ha : ball b r ∈ 𝓝 a) |> mem_nhdsWithin_of_mem_nhds,
      (fill_local (reg a ha (by simp))).2] with z hz he
    erw [(d z hz).deriv,he]
    field_simp [Complex.exp_ne_zero]
  | @insert a S ha hs ih =>
    let K := fun z => H z - (z - a)⁻¹
    have aux (z : ℂ) (hn : z ≠ a) : AnalyticAt ℂ (fun w => (w - a)⁻¹) z :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hn)
    have rk : ∀ z ∈ ball b r, z ∉ S → RegularGerm K z := by
      intro z hz hn
      by_cases hza : z = a
      · subst z
        obtain ⟨g,hg,e⟩ := pol a (by simp)
        refine ⟨g,hg,?_⟩
        filter_upwards [e] with w hw
        simp [K,hw]
      obtain ⟨g,hg,e⟩ := reg z hz (by simp [hza,hn])
      exact ⟨_,hg.sub (aux z hza), e.sub EventuallyEq.rfl⟩
    have pk : ∀ x ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧
        K =ᶠ[𝓝[≠] x] fun z => (z - x)⁻¹ + g z := by
      intro x hx
      obtain ⟨g,hg,e⟩ := pol x (mem_insert_of_mem _ hx)
      refine ⟨_,hg.sub (aux x (by rintro rfl; contradiction)),?_⟩
      filter_upwards [e] with w hw
      simp [K,hw,add_sub_assoc]
    simp only [mem_insert_iff,not_or] at hb
    obtain ⟨f,⟨hf,ef⟩,fb,zf⟩ := ih hb.2 rk pk (div_ne_zero hv (sub_ne_zero.mpr hb.1))
    have d (z) (hz : z ∈ ball b r) :=
      ((hasDerivAt_id' z).sub_const a).mul (hf z hz).differentiableAt.hasDerivAt
    refine ⟨fun z => (z-a)*f z, ⟨fun z hz =>
      (analyticAt_id.sub analyticAt_const).mul (hf z hz), ?_⟩,
      by dsimp only; rw [fb,mul_div_cancel₀ _ (sub_ne_zero.mpr hb.1)], ?_⟩
    · intro x hx
      have hn : ∀ᶠ z in 𝓝[≠] x, z ≠ a := by
        by_cases h : x = a
        · subst x; exact self_mem_nhdsWithin
        exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
      have ns : ∀ᶠ z in 𝓝[≠] x, z ∉ S := by
        have h := (hs.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds
          (show x ∈ (S \ {x})ᶜ by simp)
        filter_upwards [mem_nhdsWithin_of_mem_nhds h,self_mem_nhdsWithin] with z hz hzx
        exact fun h => hz ⟨h,hzx⟩
      filter_upwards [hn,ns,ef x hx,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx)]
        with z hza hzs he hz
      have nz := mt (zf z hz).1.mp hzs
      change deriv f z / f z = H z - (z-a)⁻¹ at he
      erw [(d z hz).deriv, ← sub_add_cancel (H z) ((z-a)⁻¹), ← he]
      have := sub_ne_zero.mpr hza
      field_simp
      ring
    · intro z hz
      constructor
      · simp [sub_eq_zero,(zf z hz).1]
      intro h
      erw [(d z hz).deriv]
      by_cases hza : z = a
      · subst z
        simpa using mt (zf a hz).1.mp ha
      change (z-a)*f z = 0 at h
      have h0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hza)
      simpa [h0] using mul_ne_zero (sub_ne_zero.mpr hza) ((zf z hz).2 h0)

private lemma proportional {H f g : ℂ → ℂ} {U : Set ℂ} {b : ℂ}
    (hu : IsPreconnected U) (hb : b ∈ U) (hf : Sol H f U) (hg : Sol H g U)
    (hn : f b ≠ 0) :
    EqOn g (fun z => (g b / f b) * f z) U := by
  apply hg.1.eqOn_of_preconnected_of_eventuallyEq
    (fun z hz => analyticAt_const.mul (hf.1 z hz)) hu hb
  rcases (hg.1 b hb).eventually_eq_zero_or_eventually_ne_zero with h | h
  · filter_upwards [h] with z hz
    simp [hz,h.self_of_nhds]
  have ha := (hg.1 b hb).div (hf.1 b hb) hn
  have hd : deriv (g / f) =ᶠ[𝓝 b] 0 := by
    apply (ha.deriv.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).mp
    filter_upwards [h, (hf.1 b hb).continuousAt.eventually_ne hn |>.filter_mono
      nhdsWithin_le_nhds, (hf.2 b hb).trans (hg.2 b hb).symm,
      (hf.1 b hb).eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (hg.1 b hb).eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
      with z gz fz he df dg
    change deriv f z / f z = deriv g z / g z at he
    rw [deriv_div dg.differentiableAt df.differentiableAt fz]
    simp [← (div_eq_div_iff fz gz).mp he, mul_comm]
    rfl
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp
    (hd.and (ha.eventually_analyticAt.and ((hf.1 b hb).continuousAt.eventually_ne hn)))
  have d : DifferentiableOn ℂ (g / f) (ball b r) :=
    fun z hz => (hs hz).2.1.differentiableAt.differentiableWithinAt
  filter_upwards [ball_mem_nhds b hr] with z hz
  exact (div_eq_iff (hs hz).2.2).mp (isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball b r).isPreconnected d (fun _ hx => (hs hx).1) hz (mem_ball_self hr))

private lemma Sol.restrict {H f : ℂ → ℂ} {U V : Set ℂ}
    (h : Sol H f U) (hsub : V ⊆ U) : Sol H f V :=
  ⟨fun z hz => h.1 z (hsub hz), fun z hz => h.2 z (hsub hz)⟩

theorem tauPrimitive : tauPrimitiveStatement := by
  intro H h
  obtain ⟨b,hb⟩ := (nearby h 0).exists
  have disks (r : ℝ) : ∃ f, Sol H f (ball b r) ∧ f b = 1 ∧
      ∀ z ∈ ball b r, (f z = 0 ↔ ¬ RegularGerm H z) ∧ (f z = 0 → deriv f z ≠ 0) := by
    let S := closedBall b r \ {z | RegularGerm H z}
    have fin : S.Finite := by
      apply (isCompact_closedBall b r).finite_sdiff_of_mem_codiscreteWithin
      apply mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr
      exact fun z _ => mem_of_superset (nearby h z) subset_union_left
    obtain ⟨f,hf,fb,zf⟩ := disk (r := r) (H := H) fin (fun hx => hx.2 hb)
      (fun z hz hn => by
        by_contra he
        exact hn ⟨ball_subset_closedBall hz,he⟩)
      (fun a ha => h a ha.2) one_ne_zero
    refine ⟨f,hf,fb,fun z hz => ⟨(zf z hz).1.trans ?_,(zf z hz).2⟩⟩
    exact ⟨fun hx => hx.2,fun hn => ⟨ball_subset_closedBall hz,hn⟩⟩
  choose F sol val zeros using disks
  have compat (r s : ℝ) (z : ℂ) (hr : z ∈ ball b r) (hs : z ∈ ball b s) :
      F r z = F s z := by
    have hz : z ∈ ball b (min r s) := mem_ball.mpr (lt_min hr hs)
    have bp := mem_ball_self (x := b) (lt_of_le_of_lt dist_nonneg (mem_ball.mp hz))
    have e := proportional (convex_ball b (min r s)).isPreconnected bp
      ((sol s).restrict (ball_subset_ball (min_le_right r s)))
      ((sol r).restrict (ball_subset_ball (min_le_left r s)))
      (by rw [val]; exact one_ne_zero) hz
    simpa [val] using e
  let R := fun z => dist z b + 1
  have inside (z : ℂ) : z ∈ ball b (R z) := mem_ball.mpr (lt_add_one _)
  let f := fun z => F (R z) z
  have localEq (z : ℂ) : f =ᶠ[𝓝 z] F (R z) := by
    filter_upwards [isOpen_ball.mem_nhds (inside z)] with w hw
    exact compat _ _ w (inside w) hw
  have fs : Sol H f univ := by
    refine ⟨fun z _ => ((sol (R z)).1 z (inside z)).congr (localEq z).symm, ?_⟩
    intro z _
    refine EventuallyEq.trans ?_ ((sol (R z)).2 z (inside z))
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [(localEq z).eventually_nhds] with w hw
    exact congrArg₂ (· / ·) (EventuallyEq.deriv_eq hw) (EventuallyEq.eq_of_nhds hw)
  have fb : f b = 1 := val _
  have nb : f b ≠ 0 := fb ▸ one_ne_zero
  refine ⟨f, ⟨fun z => (fs.1 z trivial).differentiableAt, ⟨b,nb⟩,fun z => fs.2 z trivial⟩,
    fun z => (zeros _ z (inside z)).1, ?_, ?_⟩
  · intro z hz
    rw [(localEq z).deriv_eq]
    exact (zeros _ z (inside z)).2 hz
  intro g hg
  have gs : Sol H g univ := ⟨hg.1.differentiableOn.analyticOnNhd isOpen_univ,
    fun a _ => hg.2.2 a⟩
  have e := proportional isPreconnected_univ (mem_univ b) fs gs nb
  refine ⟨g b / f b, ?_, fun z => e (mem_univ z)⟩
  obtain ⟨z,hz⟩ := hg.2.1
  intro hc
  apply hz
  simpa [hc] using e (mem_univ z)

end JointExpansions.AN14
