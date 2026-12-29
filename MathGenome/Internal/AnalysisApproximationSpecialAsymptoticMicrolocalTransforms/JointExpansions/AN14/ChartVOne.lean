import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartVOne
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.ChartRow

set_option maxHeartbeats 4000000

attribute [local fun_prop] analyticAt_fst analyticAt_snd

private theorem regV (r : ChartRow) (he : r.energy = .V₁)
    (n : ℕ) (hn : 0 < n) (hy : r.Y = fun x u => 1+x*u^n)
    {x u : ℂ} (hx : x ≠ 0) (hu : u ≠ 0) (h : 1+x*u^n ≠ 0) :
    r.regular x u := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [regular, he, hy, EnergyRow.regular, EnergyRow.admissibleBase,
    EnergyRow.equation, EnergyRow.reference, ordinary, base, exceptional,
    deriv_const_add, hx, hu, h, hn']

/- Invert the power map around a nonzero root of (y-1)/x. The norm bound works for every root. -/
private theorem liftV (r : ChartRow) (he : r.energy = .V₁) (hv : r.value = some 1)
    (n : ℕ) (hn : 0 < n) (hy : r.Y = fun x u => 1+x*u^n)
    (a : ℂ) (ha : a ≠ 0) : r.liftingAt a := by
  intro U hU
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have ht : Tendsto (fun w : ℂ × ℂ => w.2/w.1) (𝓝 (a,0)) (𝓝 0) := by
    have h : ContinuousAt (fun w : ℂ × ℂ => w.2/w.1) (a,0) := by fun_prop (disch := exact ha)
    convert h.tendsto using 2
    simp
  filter_upwards [ht (Metric.ball_mem_nhds _ (pow_pos hε n)),
    continuousAt_fst.eventually_ne (x := (a,(0:ℂ))) ha,
    (show ContinuousAt (fun w : ℂ × ℂ => 1+w.2) (a,0) by fun_prop).eventually_ne
      (show (1:ℂ)+0 ≠ 0 by simp)] with w hw hx hw'
  simp only [hv]
  intro hw0 _
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (w.2/w.1) hn
  have hu0 : u ≠ 0 := fun e => (div_ne_zero hw0 hx) (by rw [← hu,e,zero_pow hn.ne'])
  have huU : u ∈ U := by
    apply hsub
    change w.2/w.1 ∈ Metric.ball 0 (ε^n) at hw
    simp only [Metric.mem_ball, dist_zero_right, ← hu, norm_pow] at hw ⊢
    exact lt_of_not_ge fun h => hw.not_ge (pow_le_pow_left₀ hε.le h n)
  let f := fun t : ℂ => t^n
  have hf : AnalyticAt ℂ f u := by unfold f; fun_prop
  have hd : deriv f u ≠ 0 := by
    unfold f
    rw [deriv_pow_field]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hu0)
  let g := hf.hasStrictDerivAt.localInverse _ _ _ hd
  have hg : AnalyticAt ℂ g (f u) := hf.analyticAt_localInverse hd
  have gi : g (f u) = u := HasStrictFDerivAt.localInverse_apply_image ..
  let b := (w.1,1+w.2)
  let j := fun z : ℂ × ℂ => (z.2-1)/z.1
  have hj : AnalyticAt ℂ j b := by unfold j; fun_prop (disch := exact hx)
  have jb : j b = f u := by simp [j,b,f,hu]
  rw [← jb] at hg gi
  refine ⟨g ∘ j, hg.comp hj, ?_, ?_⟩
  · change g (j b) ∈ U; rwa [gi]
  have ht' : Tendsto j (𝓝 b) (𝓝 (f u)) := by rw [← jb]; exact hj.continuousAt.tendsto
  have hi : ∀ᶠ t in 𝓝 (f u), f (g t) = t :=
    hf.hasStrictDerivAt.eventually_right_inverse hd
  filter_upwards [ht'.eventually hi, continuousAt_fst.eventually_ne (x := b) hx,
    continuousAt_snd.eventually_ne (x := b) hw',
    (hg.comp hj).continuousAt.eventually_ne (show (g ∘ j) b ≠ 0 by simpa [Function.comp,gi] using hu0)]
    with z hz hz1 hz2 hz0
  have eq : 1+z.1*((g ∘ j) z)^n = z.2 := by
    change 1+z.1*f (g (j z)) = _
    rw [hz]
    unfold j
    field_simp
    ring
  exact ⟨regV r he n hn hy hz1 hz0 (by rw [eq]; exact hz2), by rw [hy]; exact eq⟩

private theorem slope (s q x u : ℂ) (hx : x ≠ 0) :
    deriv (fun t => s/t+(s+q/t)*u) x = -s/x^2 + (-q/x^2)*u := by
  rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_mul_const_field,
    deriv_const_add, deriv_const_div_id, deriv_const_div_id]

private theorem nearV (n : ℕ) (hn : n ≠ 0) (a : ℂ) (ha : a ≠ 0) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0), w.1 ≠ 0 ∧ 1+w.1*w.2^n ≠ 0 :=
  (continuousAt_fst.eventually_ne ha).and
    ((show ContinuousAt (fun w : ℂ × ℂ => 1+w.1*w.2^n) (a,0) by fun_prop).eventually_ne
      (by simp [hn]))

/- Write the coefficient of u as s + q/x. Then γ = -qs removes δ from the cancellation. -/
private theorem changeF (p : Parameters) (s : ℂ) (hs : s^2 = -2*p.δ) (hd : p.δ ≠ 0) :
    ∃ q : ℂ, p.γ = -q*s ∧ V₁.F p s = fun x u => s/x+(s+q/x)*u := by
  refine ⟨s*p.γ/(2*p.δ), ?_, ?_⟩
  · field_simp
    linear_combination p.γ * hs
  · funext x u
    simp only [F, div_eq_mul_inv, mul_inv_rev]
    ring


/- In both reductions the fourth witness is the quotient by u³. We name Y only after
   simplifying Y-1, so that the remaining denominators are monomials in x, u and Y. -/
private theorem reductionV1 (p : Parameters) (hd : p.δ ≠ 0) (a : ℂ) (ha : a ≠ 0)
    (s : ℂ) (hs : s^2 = -2*p.δ) : V₁.reductionAt p s a := by
  obtain ⟨q,hg,hf⟩ := changeF p s hs hd
  refine ⟨fun w : ℂ × ℂ => (1+3*w.2*w.1/2)/(1+w.1*w.2),
    fun w : ℂ × ℂ => -w.2/(w.1*(1+w.1*w.2)),
    fun w : ℂ × ℂ => (w.2^3*w.1*(p.α*(1+w.1*w.2)^2+p.β+1/2)+p.γ*w.2*(1+w.1*w.2)^2+p.δ*(1+w.1*w.2)^2*((1+w.1*w.2)+1))/(w.1^2*(1+w.1*w.2)),
    fun w : ℂ × ℂ => (p.α*(1+w.1*w.2)^2+p.β+(q+1)^2/2)/(w.1*(1+w.1*w.2)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop (disch := simp)
  · fun_prop (disch := simp [ha])
  · fun_prop (disch := simp [ha])
  · fun_prop (disch := simp [ha])
  · exact Eventually.of_forall fun x => by simp [k]
  filter_upwards [nearV 1 (by decide) a ha] with w hw
  obtain ⟨x,u⟩ := w
  obtain ⟨hx,hy⟩ := hw
  change x ≠ 0 at hx
  change (1+x*u^1) ≠ 0 at hy
  simp only [pow_one] at hy
  dsimp only
  intro hu
  refine ⟨regV V₁ rfl 1 (by decide) (by simp; rfl) hx hu (by simpa using hy), ?_, ?_⟩
  · intro d
    simp [R, Z, show V₁.Y = fun x u => 1+x*u from rfl, energy, EnergyRow.equation, rhs, A,B,C]
    generalize hY : 1+x*u = y at hy ⊢
    field_simp
    subst y
    ring
  · rw [hf]
    rw [slope s q x u hx, deriv_const_add, deriv_const_mul_field]
    simp [R, Z, show V₁.Y = fun x u => 1+x*u from rfl, energy, EnergyRow.equation, rhs, A,B,C,k]
    rw [hg, show p.δ = -s^2/2 by rw [hs]; ring]
    generalize hY : 1+x*u = y at hy ⊢
    field_simp
    subst y
    ring


private theorem energyV1 (p : Parameters) (hd : p.δ ≠ 0)  (a : ℂ) (ha : a ≠ 0) :
    V₁.energyAt p a := by
  refine ⟨fun w : ℂ × ℂ => w.1^2/(1+w.1*w.2), fun _ => 0,
    fun w : ℂ × ℂ => (w.2^2*(-2*p.α*(1+w.1*w.2)^2+2*p.β-1)+2*p.γ*w.2*(1+w.1*w.2)+2*p.δ*(1+w.1*w.2)^2)/(1+w.1*w.2),
    ?_, analyticAt_const, ?_, ?_, ?_, ?_⟩
  · fun_prop (disch := simp)
  · fun_prop (disch := simp)
  · simp [ha]
  · filter_upwards [nearV 1 (by decide) a ha] with w hw
    obtain ⟨x,u⟩ := w
    obtain ⟨hx,hy⟩ := hw
    change x ≠ 0 at hx
    change (1+x*u^1) ≠ 0 at hy
    simp only [pow_one] at hy
    intro hu d
    change u ≠ 0 at hu
    simp [scaledEnergy, k, Z, show V₁.Y = fun x u => 1+x*u from rfl, energy, EnergyRow.equation,
      EnergyRow.E, EnergyRow.m, EnergyRow.n, EnergyRow.c]
    generalize hY : 1+x*u = y at hy ⊢
    field_simp
    subst y
    ring
  intro _
  constructor
  · obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-2*p.δ) (show 0 < 2 by decide)
    have hn : s ≠ 0 := by
      intro e
      simp [e,hd] at hs
    refine ⟨s, hs, show (-s)^2 = -2*p.δ by rw [neg_sq,hs], ?_⟩
    simp [F, div_left_inj' ha]
    intro e
    apply hn
    linear_combination e / 2
  intro s hs
  change s^2 = -2*p.δ at hs
  obtain ⟨q,hg,hf⟩ := changeF p s hs hd
  refine ⟨fun w : ℂ × ℂ => (-2*p.α*(1+w.1*w.2)^2+2*p.β+q^2-1)/(1+w.1*w.2), ?_, ?_⟩
  · fun_prop (disch := simp)
  filter_upwards [nearV 1 (by decide) a ha] with w hw
  obtain ⟨x,u⟩ := w
  obtain ⟨hx,hy⟩ := hw
  change x ≠ 0 at hx
  change (1+x*u^1) ≠ 0 at hy
  simp only [pow_one] at hy
  intro hu
  change u ≠ 0 at hu
  simp [scaledEnergy, hf, k, Z, show V₁.Y = fun x u => 1+x*u from rfl, energy, EnergyRow.equation,
    EnergyRow.E, EnergyRow.m, EnergyRow.n, EnergyRow.c]
  rw [hg, show p.δ = -s^2/2 by rw [hs]; ring]
  generalize hY : 1+x*u = y at hy ⊢
  field_simp
  subst y
  left
  ring


private theorem reductionV2 (p : Parameters) (hd : p.δ = 0) (a : ℂ) (ha : a ≠ 0)
    (s : ℂ) (hs : s^2 = -p.γ/2) : V₁Sq.reductionAt p s a := by
  have hf : V₁Sq.F p s = fun x _ => s/x := rfl
  refine ⟨fun w : ℂ × ℂ => (1+2*w.2^2*w.1)/(1+w.1*w.2^2),
    fun w : ℂ × ℂ => -w.2/(w.1*(1+w.1*w.2^2)),
    fun w : ℂ × ℂ => (w.2^4*w.1*(p.α*(1+w.1*w.2^2)^2+p.β+1/2)+p.γ*(1+w.1*w.2^2)^2)/(2*w.1^2*(1+w.1*w.2^2)),
    fun w : ℂ × ℂ => (w.2*(p.α*(1+w.1*w.2^2)^2+p.β+1/2)/2-s^2*w.2*w.1+s)/(w.1*(1+w.1*w.2^2)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop (disch := simp)
  · fun_prop (disch := simp [ha])
  · fun_prop (disch := simp [ha])
  · fun_prop (disch := simp [ha])
  · exact Eventually.of_forall fun x => by simp [k]
  filter_upwards [nearV 2 (by decide) a ha] with w hw
  obtain ⟨x,u⟩ := w
  obtain ⟨hx,hy⟩ := hw
  change x ≠ 0 at hx
  change (1+x*u^2) ≠ 0 at hy
  dsimp only
  intro hu
  refine ⟨regV V₁Sq rfl 2 (by decide) rfl hx hu hy, ?_, ?_⟩
  · intro d
    simp [R, Z, show V₁Sq.Y = fun x u => 1+x*u^2 from rfl, energy, EnergyRow.equation, rhs, A,B,C, hd]
    generalize hY : 1+x*u^2 = y at hy ⊢
    field_simp
    subst y
    ring
  · rw [hf]
    rw [deriv_const_div_id, deriv_const' ]
    simp [R, Z, show V₁Sq.Y = fun x u => 1+x*u^2 from rfl, energy, EnergyRow.equation, rhs, A,B,C,k, hd]
    rw [show p.γ = -2*s^2 by rw [hs]; ring]
    generalize hY : 1+x*u^2 = y at hy ⊢
    field_simp
    subst y
    ring


private theorem energyV2 (p : Parameters) (hd : p.δ = 0) (hγ : p.γ ≠ 0) (a : ℂ) (ha : a ≠ 0) :
    V₁Sq.energyAt p a := by
  refine ⟨fun w : ℂ × ℂ => 4*w.1^2/(1+w.1*w.2^2), fun _ => 0,
    fun w : ℂ × ℂ => (w.2^2*(-2*p.α*(1+w.1*w.2^2)^2+2*p.β-1)+2*p.γ*(1+w.1*w.2^2))/(1+w.1*w.2^2),
    ?_, analyticAt_const, ?_, ?_, ?_, ?_⟩
  · fun_prop (disch := simp)
  · fun_prop (disch := simp)
  · simp [ha]
  · filter_upwards [nearV 2 (by decide) a ha] with w hw
    obtain ⟨x,u⟩ := w
    obtain ⟨hx,hy⟩ := hw
    change x ≠ 0 at hx
    change (1+x*u^2) ≠ 0 at hy
    intro hu d
    change u ≠ 0 at hu
    simp [scaledEnergy, k, Z, show V₁Sq.Y = fun x u => 1+x*u^2 from rfl, energy, EnergyRow.equation,
      EnergyRow.E, EnergyRow.m, EnergyRow.n, EnergyRow.c, hd]
    generalize hY : 1+x*u^2 = y at hy ⊢
    field_simp
    subst y
    ring
  intro _
  constructor
  · obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-p.γ/2) (show 0 < 2 by decide)
    have hn : s ≠ 0 := by
      intro e
      exact (div_ne_zero (neg_ne_zero.mpr hγ) (by norm_num : (2:ℂ) ≠ 0)) (by rw [← hs,e]; simp)
    refine ⟨s, hs, show (-s)^2 = -p.γ/2 by rw [neg_sq,hs], ?_⟩
    simp [F, div_left_inj' ha]
    intro e
    apply hn
    linear_combination e / 2
  intro s hs
  change s^2 = -p.γ/2 at hs
  have hf : V₁Sq.F p s = fun x _ => s/x := rfl
  refine ⟨fun w : ℂ × ℂ => (-2*p.α*(1+w.1*w.2^2)^2+2*p.β-4*s^2*w.1-1)/(1+w.1*w.2^2), ?_, ?_⟩
  · fun_prop (disch := simp)
  filter_upwards [nearV 2 (by decide) a ha] with w hw
  obtain ⟨x,u⟩ := w
  obtain ⟨hx,hy⟩ := hw
  change x ≠ 0 at hx
  change (1+x*u^2) ≠ 0 at hy
  intro hu
  change u ≠ 0 at hu
  simp [scaledEnergy, hf, k, Z, show V₁Sq.Y = fun x u => 1+x*u^2 from rfl, energy, EnergyRow.equation,
    EnergyRow.E, EnergyRow.m, EnergyRow.n, EnergyRow.c, hd]
  rw [show p.γ = -2*s^2 by rw [hs]; ring]
  generalize hY : 1+x*u^2 = y at hy ⊢
  field_simp
  subst y
  left
  ring


theorem chartVOne : V₁.conditions ∧ V₁Sq.conditions := by
  constructor
  · intro p hd a ha
    exact ⟨reductionV1 p hd a ha, energyV1 p hd a ha,
      liftV V₁ rfl rfl 1 (by decide) (by simp; rfl) a ha⟩
  · intro p hp a ha
    change p.δ = 0 ∧ p.γ ≠ 0 at hp
    exact ⟨reductionV2 p hp.1 a ha, energyV2 p hp.1 hp.2 a ha,
      liftV V₁Sq rfl rfl 2 (by decide) rfl a ha⟩

end JointExpansions.AN14.Painleve.ChartRow


