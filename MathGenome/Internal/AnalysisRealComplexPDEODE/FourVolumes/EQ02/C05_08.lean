import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.LaSalle
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C05_03
import Batteries.Tactic.OpenPrivate

open Set Filter Topology D13Unified Real
namespace FourVolumes.EQ02.C05_08
open private decrease from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Trap
universe u
theorem principle : principleSpec.{u} := LaSalle.principle

private lemma smooth (b : ℝ) : ContDiff ℝ 1 (field b) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [field] <;> fun_prop

private lemma reg : ContDiff ℝ 1 energy := by unfold energy; fun_prop

private lemma eval (b t : ℝ) (z : Plane) : (ode b).toODE.eval t z = field b z :=
  (ode b).toODE.eval_of_mem (show (t,z) ∈ (ode b).toODE.domain from mem_univ _)

private lemma lip (b : ℝ) :
    LocalStateLipschitzOnTime univ (ode b).toODE.domain (ode b).toODE.eval := by
  intro z _
  obtain ⟨L,B,hB,hL⟩ := ((smooth b).contDiffAt (x := z.1.2)).exists_lipschitzOnWith
  refine ⟨mem_univ _,univ,univ_mem,B,hB,univ,univ_mem,Subset.rfl,
    fun _ _ => mem_univ _,L,L.coe_nonneg,?_⟩
  intro t _ x hx y hy p _
  simpa only [eval] using (show ‖field b x - field b y‖ ≤ L * ‖x - y‖ from hL.norm_sub_le hx hy)

private noncomputable def coord (i : Fin 2) : Plane →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

lemma dissipation (b : ℝ) (z : Plane) :
    LyapunovDerivative energy (field b) z = -b * z 1 ^ 2 := by
  have h₁ := ((coord 1).hasFDerivAt (x := z)).pow 2
  have h₂ := (Real.hasDerivAt_cos (z 0)).comp_hasFDerivAt z (coord 0).hasFDerivAt
  have h := ((HasFDerivAt.const_mul h₁ (1/2 : ℝ)).add_const 1).sub h₂
  have e : (fun x : Plane => 1 / 2 * (coord 1 x)^2 + 1) - cos ∘ ⇑(coord 0) = energy := by
    ext x
    change 1 / 2 * (x 1)^2 + 1 - cos (x 0) = _
    unfold energy
    ring
  unfold LyapunovDerivative
  rw [← e, h.fderiv]
  simp [coord, field]
  ring

private lemma edge {z : Plane} {c : ℝ} (hc : c < 2) (he : energy z ≤ c) :
    |z 0| ≠ π := by
  intro h
  have eq := Real.cos_abs (z 0)
  rw [h,cos_pi] at eq
  unfold energy at he
  nlinarith [sq_nonneg (z 1)]

private lemma compact {c : ℝ} (hc : c < 2) : IsCompact (well c) := by
  have e : well c = {z : Plane | |z 0| ≤ π} ∩ {z | energy z ≤ c} :=
    Set.ext fun _ => ⟨fun h => ⟨h.1.le,h.2⟩,fun h => ⟨lt_of_le_of_ne h.1 (edge hc h.2),h.2⟩⟩
  rw [e]
  apply (isCompact_closedBall (0 : Plane) (π + 2)).of_isClosed_subset
    ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_le reg.continuous continuous_const))
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  have ha : |z 0| ≤ π := hz.1
  have he : z 1 ^ 2 / 2 + 1 - cos (z 0) ≤ c := hz.2
  have eq := EuclideanSpace.real_norm_sq_eq z
  rw [Fin.sum_univ_two] at eq
  nlinarith [sq_abs (z 0), pow_le_pow_left₀ (abs_nonneg _) ha 2, cos_le_one (z 0), pi_pos]

private lemma nonpos {b : ℝ} (hb : 0 < b) (z : Plane) :
    LyapunovDerivative energy (field b) z ≤ 0 := by
  rw [dissipation]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _)

private lemma trap {b c : ℝ} (hb : 0 < b) (hc : c < 2) :
    PositivelyInvariant univ (field b) (well c) := by
  refine ⟨subset_univ _,?_⟩
  intro I x hx s hs h t ht st
  have sub := hx.1.1.out hs ht
  have bound (r : ℝ) (hr : r ∈ Icc s t) : energy (x r) ≤ c := by
    refine le_trans (decrease (g := energy ∘ x) hr.1 ?_) h.2
    intro u hu
    have inc := hx.1.1.out hs (sub hr)
    exact ⟨_, (reg.differentiable one_ne_zero (x u)).hasFDerivAt.comp_hasDerivWithinAt u
      ((hx.2.2.2.2 u (inc hu)).mono inc), nonpos hb _⟩
  refine ⟨?_,bound t ⟨st,le_rfl⟩⟩
  by_contra! bad
  have cont : ContinuousOn (fun r => |x r 0|) (Icc s t) :=
    ((coord 0).continuous.comp_continuousOn (hx.2.2.1.mono sub)).abs
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc st cont (show π ∈ Icc |x s 0| |x t 0| from
    ⟨h.1.le,bad⟩)
  exact edge hc (bound r hr) eq

private lemma origin {x : Plane} (h : |x 0| < π) (hs : sin (x 0) = 0)
    (hv : x 1 = 0) : x = 0 := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  have hz := (sin_eq_zero_iff_of_lt_of_lt a b).mp hs
  ext i
  fin_cases i <;> simp [hz,hv]

private lemma pd : PositiveDefiniteNearZero energy := by
  refine ⟨by simp [energy],?_⟩
  have hn : ∀ᶠ x : Plane in 𝓝 0, |x 0| < π :=
    ((isOpen_lt (by fun_prop : Continuous fun x : Plane => |x 0|) continuous_const).mem_nhds
      (by simp [pi_pos]))
  filter_upwards [hn] with z hz
  intro ne
  by_contra! h
  unfold energy at h
  have e : cos (z 0) = 1 := by nlinarith [sq_nonneg (z 1),cos_le_one (z 0)]
  exact ne (origin hz (sin_eq_zero_iff_cos_eq.mpr (.inl e)) (by nlinarith [sq_nonneg (z 1)]))

private lemma stable {b : ℝ} (hb : 0 < b) :
    UniformlyStable (Ici 0 ×ˢ univ) (fun _ => field b) := by
  apply C05_03.stable isOpen_univ (smooth b).continuous.continuousOn _
    zero_lt_one (subset_univ _) energy reg.contDiffOn pd (fun z _ => nonpos hb z)
  ext i
  fin_cases i <;> simp [field]

private lemma dot (b : ℝ) (z : Plane) :
    LaSalle.dotV (ode b) energy z = -b * z 1 ^ 2 := by
  rw [LaSalle.dotV,eval]
  exact dissipation b z

private lemma singleton {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    LaSalle.core (ode b) (well c) energy = {0} := by
  apply Set.Subset.antisymm
  · rintro p ⟨y,hy,⟨t,rfl⟩,h⟩
    have van (r : ℝ) : y r 1 = 0 := by
      have e := (h r).2
      rw [dot] at e
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr hb.ne'))
    apply mem_singleton_iff.mpr
    apply origin (h t).1.1 _ (van t)
    have d := (hy.2.2.2.2 t (mem_univ _)).hasDerivAt univ_mem
    rw [eval] at d
    have dv := (coord 1).hasFDerivAt.comp_hasDerivAt t d
    have eq : coord 1 ∘ y = fun _ => 0 := funext van
    rw [eq] at dv
    have e := dv.unique (hasDerivAt_const t (0 : ℝ))
    simpa [coord,field,van] using e
  · apply singleton_subset_iff.mpr
    have ez (t : ℝ) : (ode b).toODE.eval t 0 = 0 := by
      rw [eval]
      ext i
      fin_cases i <;> simp [field]
    refine ⟨fun _ => 0,⟨⟨ordConnected_univ,⟨0,mem_univ _,1,mem_univ _,zero_ne_one⟩⟩,
      fun _ _ => mem_univ _,continuousOn_const,?_,?_⟩,⟨0,rfl⟩,?_⟩
    · simp only [ez]
      exact continuousOn_const
    · intro t _
      rw [ez]
      exact (hasDerivAt_const t (0 : Plane)).hasDerivWithinAt
    · intro t
      exact ⟨by simp [well,energy,pi_pos,hc.le],by rw [dot]; simp⟩

theorem pendulum : pendulumSpec := by
  intro b hb
  refine ⟨stable hb,dissipation b,?_⟩
  intro c hc h₂
  have hn : well c ∈ 𝓝 (0 : Plane) := by
    have ho := (isOpen_lt (by fun_prop : Continuous fun x : Plane => |x 0|)
      (continuous_const (y := π))).inter (isOpen_lt reg.continuous (continuous_const (y := c)))
    apply mem_of_superset (ho.mem_nhds (by simp [energy,pi_pos,hc]))
    exact fun _ h => ⟨h.1,le_of_lt h.2⟩
  have inv := trap hb h₂
  have eq := singleton hb hc
  refine ⟨hn,compact h₂,inv,eq,?_⟩
  have hh : LaSalle.hypotheses (ode b) (well c) energy := by
    refine ⟨⟨0,mem_of_mem_nhds hn⟩,subset_univ _,?_,fun _ _ => reg.contDiffAt,?_⟩
    · intro I x hx h0 hz t ht
      have hf : (ode b).toODE.eval = fun _ => field b := funext fun t => funext (eval b t)
      rw [hf] at hx
      exact inv.2 I x ⟨hx.1,fun _ _ => ⟨trivial,trivial⟩,hx.2.2⟩ 0 h0 hz t ht.1 ht.2
    · intro z _
      rw [LaSalle.dotV,eval]
      exact nonpos hb z
  intro I x hm h0
  obtain ⟨fw,_,_,conv⟩ := principle (ode b) (lip b) _ _ hh (compact h₂) I x hm h0
  exact ⟨fw,conv 0 eq⟩

end FourVolumes.EQ02.C05_08
