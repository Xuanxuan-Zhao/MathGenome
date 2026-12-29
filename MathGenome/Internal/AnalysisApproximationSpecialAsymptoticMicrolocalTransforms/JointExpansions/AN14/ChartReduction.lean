import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartReduction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.ChartRow
private abbrev E := ℂ × ℂ

private def proj : E →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod 0

private def slot {n : ℕ} (i : Fin (n+1)) (j : Fin n) : E →L[ℂ] E :=
  if i.succAbove j < i then ContinuousLinearMap.id ℂ E else proj

/-- Replace arguments from left to right, inserting the unit vertical vector
where the difference is taken. -/
private def quotientSeries (p : FormalMultilinearSeries ℂ E ℂ) :
    FormalMultilinearSeries ℂ E ℂ := fun n =>
  ∑ i : Fin (n+1), ((p (n+1)).curryMid i (0,1)).compContinuousLinearMap (slot i)

private lemma radiusQ (p : FormalMultilinearSeries ℂ E ℂ) (hp : 0 < p.radius) :
    0 < (quotientSeries p).radius := by
  obtain ⟨C,r,hC,hr,h⟩ := p.le_mul_pow_of_radius_pos hp
  let t : NNReal := ⟨(2*r)⁻¹, by positivity⟩
  have ht : 0 < t := by change (0:ℝ) < (2*r)⁻¹; positivity
  refine lt_of_lt_of_le (ENNReal.coe_pos.mpr ht) ((quotientSeries p).le_radius_of_bound (C*r) ?_)
  intro n
  have hs (i : Fin (n+1)) : ‖((p (n+1)).curryMid i (0,1)).compContinuousLinearMap (slot i)‖ ≤
      C*r^(n+1) := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    · apply le_trans (ContinuousLinearMap.le_opNorm ..)
      simpa [Prod.norm_def] using h (n+1)
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    unfold slot
    split
    · simp
    · simp [proj, Prod.norm_def]
  have hn : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  calc
    _ ≤ (∑ _i : Fin (n+1), C*r^(n+1)) * (t:ℝ)^n :=
      mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hs i)) (by positivity)
    _ = ((n:ℝ)+1) * (C*r^(n+1)) * (2*r)⁻¹^n := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; rfl
    _ ≤ 2^n * (C*r^(n+1)) * (2*r)⁻¹^n := by gcongr
    _ = C*r := by rw [pow_succ, inv_pow, mul_pow]; field_simp

private lemma qEval (p : FormalMultilinearSeries ℂ E ℂ) (x : E) (n : ℕ) :
    x.2 * quotientSeries p n (fun _ => x) =
    p (n+1) (fun _ => x) - p (n+1) (fun _ => proj x) := by
  let f := fun (k : ℕ) => p (n+1) (fun j => if j.val < k then x else proj x)
  have he : f (n+1) - f 0 = p (n+1) (fun _ => x) - p (n+1) (fun _ => proj x) := by
    simp [f, show ∀ j : Fin (n+1), j.val ≤ n from fun j => Nat.le_of_lt_succ j.isLt]
  rw [← he, ← Finset.sum_range_sub, ← Fin.sum_univ_eq_sum_range, quotientSeries,
      sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let m := fun j : Fin n => slot i j x
  have ha : f (i.val+1) = (p (n+1)).curryMid i x m := by
    rw [ContinuousMultilinearMap.curryMid_apply]
    apply congrArg (p (n+1))
    funext j
    refine Fin.succAboveCases i ?_ (fun l => ?_) j
    · simp
    rw [Fin.insertNth_apply_succAbove]
    have hne := (Fin.val_ne_of_ne (i.succAbove_ne l))
    simp only [m, slot, Fin.lt_def]
    split_ifs <;> first | rfl | omega
  have hb : f i.val = (p (n+1)).curryMid i (proj x) m := by
    rw [ContinuousMultilinearMap.curryMid_apply]
    apply congrArg (p (n+1))
    funext j
    refine Fin.succAboveCases i ?_ (fun l => ?_) j
    · simp
    rw [Fin.insertNth_apply_succAbove]
    simp only [m, slot, Fin.lt_def]
    split <;> rfl
  rw [ha, hb]
  have hx : x.2 • ((0,1) : E) = x - proj x := by ext <;> simp [proj]
  change x.2 • ((p (n+1)).curryMid i (0,1) m) = _
  rw [← smul_apply, ← map_smul, hx, map_sub]
  rfl

lemma divideSecond {f : E → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f (a,0))
    (hz : ∀ᶠ x in 𝓝 a, f (x,0) = 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g (a,0) ∧ ∀ᶠ w in 𝓝 ((a,0) : E), f w = w.2 * g w := by
  obtain ⟨p,hp⟩ := hf
  have hq := (quotientSeries p).hasFPowerSeriesOnBall (radiusQ p hp.radius_pos)
  let b : E := (a,0)
  have ht : AnalyticAt ℂ (fun w : E => w - b) b := analyticAt_id.sub analyticAt_const
  have h0 : Tendsto (fun w : E => w - b) (𝓝 b) (𝓝 0) := by
    simpa using ht.continuousAt.tendsto
  refine ⟨fun w => (quotientSeries p).sum (w-b), ?_, ?_⟩
  · refine AnalyticAt.comp (g := (quotientSeries p).sum) ?_ ht
    change AnalyticAt ℂ _ (b-b)
    rw [sub_self]
    exact hq.analyticAt
  have h1 : Tendsto (fun w : E => proj (w-b)) (𝓝 b) (𝓝 0) :=
    by simpa [Function.comp_def] using (proj.continuous.tendsto 0).comp h0
  filter_upwards [h0.eventually hp.eventually_hasSum, h1.eventually hp.eventually_hasSum,
    h0.eventually hq.hasFPowerSeriesAt.eventually_hasSum,
    (continuous_fst.tendsto b).eventually hz] with w h k l hw
  have hsub := (hasSum_nat_add_iff' 1).mpr (h.sub k)
  have hc : (fun _ : Fin 0 => w-b) = (fun _ : Fin 0 => proj (w-b)) := by funext i; exact Fin.elim0 i
  have he : b + proj (w-b) = (w.1,0) := by ext <;> simp [proj,b]
  have eq := hsub.unique ((l.mul_left (w-b).2).congr_fun (fun n => (qEval p (w-b) n).symm))
  change (f (b+(w-b)) - f (b+proj (w-b))) - _ = _ at eq
  rw [he, hw] at eq
  simpa [Finset.sum_range_one, hc, he, hw, show b.2 = 0 from rfl] using eq

attribute [local fun_prop] analyticAt_fst analyticAt_snd
private lemma analyticY {r : ChartRow} {x u : ℂ}
    (hx : x ∈ base r.energy.equation) (hu : u ≠ 0) :
    AnalyticAt ℂ (fun w : E => r.Y w.1 w.2) (x,u) := by
  cases r <;> simp only [Y, energy, EnergyRow.equation, base,
    Set.mem_ofPred_eq] at * <;> fun_prop (disch := simp_all [sub_ne_zero])

private lemma analyticF {r : ChartRow} {p : Parameters} {x : ℂ} (s u : ℂ)
    (hx : x ∈ base r.energy.equation) :
    AnalyticAt ℂ (fun w : E => r.F p s w.1 w.2) (x,u) := by
  cases r <;> simp only [F, energy, EnergyRow.equation, base,
    Set.mem_ofPred_eq, div_eq_mul_inv, mul_inv] at * <;> fun_prop (disch := simp_all)

theorem recovery : Spec.recovery := by
  intro r p s a u v hs _ hu hd
  constructor
  · have hm := hu.meromorphicAt
    cases r <;> simp only [Y] <;> fun_prop
  intro h h0
  cases r <;> simp [value,sign,velocity,F,k,h0] at h hs hd
  all_goals exact ⟨hd, by rw [hd]; intro he; simp [he] at hs⟩

private def part (f : E → ℂ) (d w : E) := fderiv ℂ f w d

private lemma apart {f : E → ℂ} {w : E} (h : AnalyticAt ℂ f w) (d : E) :
    AnalyticAt ℂ (part f d) w :=
  ((ContinuousLinearMap.apply ℂ ℂ d).analyticAt _).comp h.fderiv

private lemma px {f : E → ℂ} {w : E} (h : AnalyticAt ℂ f w) :
    deriv (fun t => f (t,w.2)) w.1 = part f (1,0) w :=
  (h.differentiableAt.hasFDerivAt.comp_hasDerivAt w.1
    ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2))).deriv

private lemma pu {f : E → ℂ} {w : E} (h : AnalyticAt ℂ f w) :
    deriv (fun t => f (w.1,t)) w.2 = part f (0,1) w :=
  (h.differentiableAt.hasFDerivAt.comp_hasDerivAt w.2
    ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' w.2))).deriv

private lemma chain {f : E → ℂ} {x : ℂ} {u : ℂ → ℂ}
    (h : AnalyticAt ℂ f (x,u x)) (hu : AnalyticAt ℂ u x) :
    HasDerivAt (fun t => f (t,u t))
      (part f (1,0) (x,u x) + part f (0,1) (x,u x) * deriv u x) x := by
  have H := h.differentiableAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk hu.differentiableAt.hasDerivAt)
  rw [show ((1,deriv u x) : E) = (1,0) + deriv u x • ((0,1) : E) by ext <;> simp,
    map_add, map_smul, smul_eq_mul,mul_comm] at H
  exact H

private lemma mixed {f : E → ℂ} {w : E} (h : AnalyticAt ℂ f w) (a b : E) :
    part (part f a) b w = part (part f b) a w := by
  have e (d : E) : fderiv ℂ (part f d) w =
      (ContinuousLinearMap.apply ℂ ℂ d).comp (fderiv ℂ (fderiv ℂ f) w) :=
    ((ContinuousLinearMap.apply ℂ ℂ d).hasFDerivAt.comp w
      h.fderiv.differentiableAt.hasFDerivAt).fderiv
  unfold part at *
  rw [e,e]
  exact (h.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) b a

/-- After choosing an analytic branch u of the inverse of Y, the inverse
velocity along an analytic jet z is itself analytic. -/
lemma inverseVelocity {r : ChartRow} (p : Parameters) (s : ℂ)
    {x : ℂ} {u z : ℂ → ℂ} (hu : AnalyticAt ℂ u x) (hz : AnalyticAt ℂ z x)
    (hx : x ∈ base r.energy.equation) (hn : u x ≠ 0) (hy : deriv (r.Y x) (u x) ≠ 0) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v x ∧
      ∀ᶠ t in 𝓝 x, r.Z t (u t) (r.velocity p s t (u t) (v t)) = z t := by
  let f := fun w : E => r.Y w.1 w.2
  let c := fun t => (t,u t)
  have hc : AnalyticAt ℂ c x := analyticAt_id.prod hu
  have h : AnalyticAt ℂ f (c x) := analyticY (r := r) hx hn
  have hb := (apart h (0,1)).comp (f := c) hc
  have he : (part f (0,1) ∘ c) x ≠ 0 := by
    change part f (0,1) (c x) ≠ 0
    rw [← pu h]
    exact hy
  have ha := (apart h (1,0)).comp (f := c) hc
  have hf := (analyticF (r := r) (p := p) s (u x) hx).comp (f := c) hc
  refine ⟨_, (((hz.fun_sub ha).fun_div hb he).fun_sub hf).fun_div
    (hu.fun_pow r.k) (pow_ne_zero _ hn), ?_⟩
  filter_upwards [hc.continuousAt.tendsto.eventually h.eventually_analyticAt,
    hb.continuousAt.eventually_ne he, hu.continuousAt.eventually_ne hn] with t ht ht' ht''
  change part f (0,1) (t,u t) ≠ 0 at ht'
  change AnalyticAt ℂ f (t,u t) at ht
  simp only [Function.comp_apply, c, Z, velocity]
  rw [← pu ht, ← px ht]
  rw [← pu ht] at ht'
  unfold f at *
  field_simp
  ring

private lemma velocityParts {r : ChartRow} {p : Parameters} {s x u : ℂ}
    (h : AnalyticAt ℂ (fun w : E => r.F p s w.1 w.2) (x,u)) (v : ℂ) :
    deriv (fun t => r.velocity p s t u v) x = deriv (fun t => r.F p s t u) x ∧
    deriv (fun t => r.velocity p s x t v) u =
      deriv (r.F p s x) u + r.k * u^(r.k-1) * v := by
  have hx := h.comp (f := fun t => (t,u)) (analyticAt_id.prod (analyticAt_const (v := u)) (e := x))
  have hu := h.comp (f := fun t => (x,t)) ((analyticAt_const (v := x)).prod analyticAt_id (e := u))
  constructor
  · exact (hx.differentiableAt.hasDerivAt.add_const (u^r.k*v)).deriv
  · simpa only [mul_one] using! (hu.differentiableAt.hasDerivAt.add
      (((hasDerivAt_id' u).fun_pow r.k).mul_const v)).deriv

private lemma second {f : E → ℂ} {x : ℂ} {u : ℂ → ℂ}
    (h : AnalyticAt ℂ f (x,u x)) (hu : AnalyticAt ℂ u x) :
    deriv (deriv (fun t => f (t,u t))) x =
    deriv (deriv (fun t => f (t,u x))) x +
    2 * deriv (fun b => deriv (fun t => f (t,b)) x) (u x) * deriv u x +
    deriv (deriv (fun b => f (x,b))) (u x) * deriv u x ^ 2 +
    deriv (fun b => f (x,b)) (u x) * deriv (deriv u) x := by
  have h1 := apart h (1,0)
  have h2 := apart h (0,1)
  have e : deriv (fun t => f (t,u t)) =ᶠ[𝓝 x] fun t =>
      part f (1,0) (t,u t) + part f (0,1) (t,u t) * deriv u t := by
    filter_upwards [hu.eventually_analyticAt,
      ((continuousAt_id.prodMk_nhds hu.continuousAt).eventually h.eventually_analyticAt)]
      with t ht hf using (chain hf ht).deriv
  have ex : deriv (fun t => f (t,u x)) =ᶠ[𝓝 x] fun t => part f (1,0) (t,u x) := by
    filter_upwards [((continuous_id.prodMk (continuous_const (y := u x))).tendsto x).eventually
      h.eventually_analyticAt] with t ht using px ht
  have eu : deriv (fun b => f (x,b)) =ᶠ[𝓝 (u x)] fun b => part f (0,1) (x,b) := by
    filter_upwards [(((continuous_const (y := x)).prodMk continuous_id).tendsto (u x)).eventually
      h.eventually_analyticAt] with b hb using pu hb
  have em : (fun b => deriv (fun t => f (t,b)) x) =ᶠ[𝓝 (u x)] fun b => part f (1,0) (x,b) := by
    filter_upwards [(((continuous_const (y := x)).prodMk continuous_id).tendsto (u x)).eventually
      h.eventually_analyticAt] with b hb using px hb
  erw [e.deriv_eq, ((chain h1 hu).add ((chain h2 hu).mul hu.deriv.differentiableAt.hasDerivAt)).deriv,
    ex.deriv_eq, eu.deriv_eq, em.deriv_eq, eu.eq_of_nhds]
  simp only [px h1, pu h1, pu h2, mixed h (0,1) (1,0)]
  ring

theorem equationChange : Spec.equationChange := by
  intro r p s x u v hu hv ho hn hy he
  have h := analyticY (r := r) ho.1 hn
  have hf := analyticF (r := r) (p := p) s (u x) ho.1
  have hd := ((chain hf hu).add ((hu.differentiableAt.hasDerivAt.fun_pow r.k).mul
    hv.differentiableAt.hasDerivAt)).deriv
  change deriv u =ᶠ[𝓝 x] fun t => r.velocity p s t (u t) (v t) at he
  have hdd : deriv (deriv u) x = deriv (fun t => r.F p s t (u x)) x +
      deriv (r.F p s x) (u x) * deriv u x +
      (r.k * u x ^ (r.k-1) * deriv u x * v x + u x ^ r.k * deriv v x) := by
    rw [he.deriv_eq]
    simpa only [velocity, ← px hf, ← pu hf] using! hd
  have hz : deriv (fun t => r.Y t (u t)) x = r.Z x (u x) (deriv u x) := by
    simpa only [Z, ← px h, ← pu h] using (chain h hu).deriv
  refine ⟨h.comp (f := fun t => (t,u t)) (analyticAt_id.prod hu), hz, ?_⟩
  dsimp only
  obtain ⟨hx,hb⟩ := velocityParts hf (v x)
  rw [hz,second h hu,hdd,hx,hb,R,div_eq_iff hy]
  constructor <;> intro hh
  · linear_combination -hh
  · linear_combination -hh

private lemma inverseAt {f : E → E} {a : E} (h : AnalyticAt ℂ f a)
    (hin : Function.Injective (fderiv ℂ f a))
    (hsu : Function.Surjective (fderiv ℂ f a)) :
    ∃ g : E → E, AnalyticAt ℂ g (f a) ∧ (∀ᶠ w in 𝓝 a, g (f w) = w) ∧
      ∀ᶠ w in 𝓝 (f a), f (g w) = w := by
  let i : E ≃L[ℂ] E := ContinuousLinearEquiv.ofBijective (fderiv ℂ f a)
    (LinearMap.ker_eq_bot.mpr hin) (LinearMap.range_eq_top.mpr hsu)
  have hd : HasStrictFDerivAt f i.toContinuousLinearMap a := h.hasStrictFDerivAt
  refine ⟨_, ?_, hd.eventually_left_inverse, hd.eventually_right_inverse⟩
  let e := hd.toOpenPartialHomeomorph f
  have ha : a ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨p,hp⟩ := h
  refine (e.hasFPowerSeriesAt_symm ha hp (i := i) ?_).analyticAt
  exact (continuousMultilinearCurryFin1 ℂ E E).eq_symm_apply.mpr hp.hasFDerivAt.fderiv.symm

theorem reversible : Spec.reversible := by
  intro r p s x u ho hu hy
  let f := fun w : E => r.Y w.1 w.2
  let a : E := (x,u)
  have h : AnalyticAt ℂ f a := analyticY (r := r) ho.1 hu
  let T := fun w : E => (w.1,f w)
  have ht : AnalyticAt ℂ T a := analyticAt_fst.prod h
  have he (w : E) : fderiv ℂ T a w =
      (w.1, w.1 * part f (1,0) a + w.2 * part f (0,1) a) := by
    have hd := ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := a)).prodMk
      h.differentiableAt.hasFDerivAt
    rw [show fderiv ℂ T a = _ from hd.fderiv]
    refine Prod.ext rfl ?_
    change fderiv ℂ f a w = _
    have ew : w = w.1 • ((1,0) : E) + w.2 • ((0,1) : E) := by ext <;> simp
    exact (congrArg (fderiv ℂ f a) ew).trans (by rw [map_add,map_smul,map_smul]; rfl)
  have hn : part f (0,1) a ≠ 0 := by rw [← pu h]; exact hy
  have hi : Function.Injective (fderiv ℂ T a) := by
    intro b c eq
    rw [he,he,Prod.mk.injEq] at eq
    exact Prod.ext eq.1 (mul_right_cancel₀ hn (add_left_cancel (eq.1 ▸ eq.2)))
  have hs : Function.Surjective (fderiv ℂ T a) := by
    intro b
    refine ⟨(b.1,(b.2-b.1*part f (1,0) a)/part f (0,1) a), ?_⟩
    rw [he]
    simp [div_mul_cancel₀ _ hn]
  obtain ⟨g,hg,hl,hr⟩ := inverseAt ht hi hs
  have ha := hl.self_of_nhds
  refine ⟨fun w => (g w).2, analyticAt_snd.comp hg, congrArg Prod.snd ha,
    hl.mono (fun w hw => congrArg Prod.snd hw), ?_⟩
  have tg : Tendsto g (𝓝 (T a)) (𝓝 a) := by simpa only [ha] using hg.continuousAt.tendsto
  have nev : ∀ᶠ w in 𝓝 a, w.2 ≠ 0 ∧ deriv (r.Y w.1) w.2 ≠ 0 := by
    filter_upwards [continuousAt_snd.eventually_ne hu,
      (apart h (0,1)).continuousAt.eventually_ne hn, h.eventually_analyticAt] with w hw hd hh
    exact ⟨hw,(pu hh).symm ▸ hd⟩
  filter_upwards [hr,tg.eventually nev] with w hw hne
  have ex : (g w).1 = w.1 := (congrArg Prod.fst hw : (T (g w)).1 = w.1)
  have ey : r.Y (g w).1 (g w).2 = w.2 := congrArg Prod.snd hw
  rw [ex] at ey hne
  refine ⟨hne.1, ey, fun z => ?_⟩
  dsimp only [Z,velocity]
  have hm := pow_ne_zero r.k hne.1
  have hd := hne.2
  refine ⟨((z - deriv (fun t => r.Y t (g w).2) w.1) / deriv (r.Y w.1) (g w).2 -
    r.F p s w.1 (g w).2) / (g w).2^r.k, ?_, ?_⟩
  · field_simp
    ring
  · intro b hb
    apply (eq_div_iff hm).mpr
    apply eq_sub_iff_add_eq.mpr
    apply (eq_div_iff hd).mpr
    linear_combination hb

/-- L and Q divide the linear and quadratic numerators by u. Keeping the
factor u^k inside the latter numerator also handles k = 0. -/
private lemma acceleration (k : ℕ) (u f fx fu v A B C H L Q : ℂ) (R : ℂ → ℂ)
    (hu : u ≠ 0) (hp : ∀ d, u*R d = A*d^2+B*d+C)
    (hh : u*R f - u*(fx+fu*f) = u^(k+1)*H)
    (hl : (2*A-k)*f+B = u*L) (hq : u^k*(A-k) = u*Q) :
    R (f+u^k*v) = fx + (fu + k*u^(k-1)*v)*(f+u^k*v) +
      u^k*(H+(L-fu)*v+Q*v^2) := by
  have e : u * ((k:ℂ)*u^(k-1)) = k*u^k := by
    cases k with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one,pow_succ]; ring
  apply mul_left_cancel₀ hu
  rw [hp, pow_succ] at hh
  rw [hp]
  linear_combination hh + u^k*v*hl + u^k*v^2*hq - v*(f+u^k*v)*e

theorem reduction : Spec.reduction := by
  intro r p s a _ _ ha hr
  obtain ⟨A,B,C,H,hA,hB,_,hH,hz,hR⟩ := hr
  let f := fun w : E => r.F p s w.1 w.2
  have hf : AnalyticAt ℂ f (a,0) := analyticF s 0 ha
  have hl : AnalyticAt ℂ (fun w => (2*A w-r.k)*f w+B w) (a,0) := by fun_prop
  have hq : AnalyticAt ℂ (fun w : E => w.2^r.k*(A w-r.k)) (a,0) := by fun_prop
  obtain ⟨L,hL,eL⟩ := divideSecond hl (by
    filter_upwards [hz] with x hx
    rw [hx.1,hx.2]
    ring)
  obtain ⟨Q,hQ,eQ⟩ := divideSecond hq (by
    filter_upwards [hz] with x hx
    rw [hx.1]
    by_cases he : r.k = 0
    · simp [he]
    · simp [zero_pow he])
  let G := fun x u v => H (x,u) + (L (x,u) - part f (0,1) (x,u))*v + Q (x,u)*v^2
  refine ⟨G, ?_⟩
  filter_upwards [hR,eL,eQ,hH.eventually_analyticAt,hL.eventually_analyticAt,
    hQ.eventually_analyticAt,hf.eventually_analyticAt] with w hw el eq hh ll qq ff
  intro v
  dsimp only
  constructor
  · let b : ℂ × ℂ × ℂ := (w.1,w.2,v)
    let π := fun z : ℂ × ℂ × ℂ => (z.1,z.2.1)
    have ht : AnalyticAt ℂ π b := analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
    have hv : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => z.2.2) b := analyticAt_snd.comp analyticAt_snd
    have hu : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => z.2.1) b := analyticAt_fst.comp analyticAt_snd
    exact ((ff.comp (f := π) ht).add ((hu.pow r.k).mul hv)).prod
      (((hh.comp (f := π) ht).add (((ll.comp (f := π) ht).sub
        ((apart ff (0,1)).comp (f := π) ht)).mul hv)).add
          ((qq.comp (f := π) ht).mul (hv.pow 2)))
  intro hu
  obtain ⟨hreg,hpoly,hdiv⟩ := hw hu
  refine ⟨hreg, ?_⟩
  obtain ⟨ex,eu⟩ := velocityParts (r := r) (p := p) (s := s) (x := w.1) (u := w.2) ff v
  rw [ex,eu]
  unfold G
  rw [← pu ff]
  exact acceleration r.k w.2 (f w) _ _ v (A w) (B w) (C w) (H w) (L w) (Q w)
    (r.R p w.1 w.2) hu hpoly hdiv el eq

end JointExpansions.AN14.Painleve.ChartRow
