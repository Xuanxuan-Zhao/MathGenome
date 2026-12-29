import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.LewyMean
import Mathlib.Tactic.LinearCombination

noncomputable section
open scoped ContDiff Real Interval
open Filter Topology Set MeasureTheory
open Complex (I)
namespace FourVolumes.EQ01.LewyMean
private abbrev P := ℝ × ℝ
private abbrev T := 2 * Real.pi
private def F (u : E → ℂ) (w : P × ℝ) := (w.1.2 : ℂ) * phase w.2 * u (circle w.1 w.2)
private def G (u : E → ℂ) (p : P) := ∫ t in (0 : ℝ)..T, F u (p,t)
private def d (u : E → ℂ) (p : P) (t : ℝ) :=
  (fderiv ℝ (F u) (p,t)).comp (ContinuousLinearMap.inl ℝ P ℝ)

private theorem tube {p : P} {S : P × ℝ → Prop}
    (h : ∀ t ∈ [[0,T]], ∀ᶠ w in 𝓝 (p,t), S w) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ [[0,T]], S (q,t) := by
  obtain ⟨a,b,ha,_,hp,ht,hab⟩ := generalized_tube_lemma
    (isCompact_singleton (x := p)) (isCompact_uIcc (a := (0:ℝ)) (b := T))
    (isOpen_interior (s := {w | S w})) (by
      rintro ⟨q,t⟩ ⟨hq,ht⟩
      obtain rfl : q = p := hq
      exact mem_interior_iff_mem_nhds.mpr (h t ht))
  filter_upwards [ha.mem_nhds (hp (mem_singleton p))] with q hq t ht'
  exact interior_subset (hab (show (q,t) ∈ a ×ˢ b from ⟨hq, ht ht'⟩))

private theorem integrate {u : E → ℂ} {p : P}
    (h : ∀ t ∈ [[0,T]], ContDiffAt ℝ 1 (F u) (p,t)) :
    ContinuousOn (d u p) [[0,T]] ∧
    HasFDerivAt (G u) (∫ t in (0:ℝ)..T, d u p t) p := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (tube (S := fun w => ContDiffAt ℝ 1 (F u) w)
      (fun t ht => (h t ht).eventually (by simp)) (p := p))
  let K := Metric.closedBall p r
  have hp : p ∈ K := Metric.mem_closedBall_self hr.le
  have hc : ContinuousOn (fun w : P × ℝ => d u w.1 w.2) (K ×ˢ [[0,T]]) := by
    rintro ⟨q,t⟩ ⟨hq,ht⟩
    exact (((hs hq t ht).continuousAt_fderiv one_ne_zero).clm_comp
      continuousAt_const).continuousWithinAt
  have hd : ContinuousOn (d u p) [[0,T]] :=
    hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hp,ht⟩)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p r).prod isCompact_uIcc).exists_bound_of_continuousOn hc
  have hf (q) (hq : q ∈ K) : IntervalIntegrable (fun t => F u (q,t)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((hs hq t ht).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hn : K ∈ 𝓝 p := Metric.closedBall_mem_nhds _ hr
  refine ⟨hd, intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun q t => F u (q,t)) (F' := d u) (bound := fun _ => C) hn ?_ (hf p hp)
    hd.intervalIntegrable.def'.1 ?_ intervalIntegrable_const ?_⟩
  · filter_upwards [hn] with q hq using (hf q hq).def'.1
  · exact Eventually.of_forall fun t ht q hq => hC (q,t) ⟨hq,uIoc_subset_uIcc ht⟩
  · refine Eventually.of_forall fun t ht q hq => ?_
    exact ((hs hq t (uIoc_subset_uIcc ht)).differentiableAt one_ne_zero).hasFDerivAt.comp q
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (𝕜 := ℝ) t q))

private theorem smoothF {u : E → ℂ} {p : P} {t : ℝ}
    (h : ContDiffAt ℝ 1 u (circle p t)) : ContDiffAt ℝ 1 (F u) (p,t) := by
  have hc : ContDiffAt ℝ 1 (fun w : P × ℝ => circle w.1 w.2) (p,t) := by
    unfold circle xyz
    fun_prop
  exact ContDiffAt.mul (by unfold phase; change ContDiffAt ℝ 1 (fun x : P × ℝ => Complex.ofRealCLM x.1.2 * (Complex.ofRealCLM (Real.cos x.2) + I * Complex.ofRealCLM (Real.sin x.2))) (p,t); fun_prop) (h.comp (p,t) (f := fun w : P × ℝ => circle w.1 w.2) hc)

private theorem coords (p : P) (t : ℝ) :
    circle p t 0 = p.2 * Real.cos t ∧ circle p t 1 = p.2 * Real.sin t ∧ circle p t 2 = p.1 := by
  simp [circle, xyz, e]

private theorem along {u : E → ℂ} {p : P} {t : ℝ}
    (h : ContDiffAt ℝ 1 u (circle p t)) (a b c : ℝ) :
    fderiv ℝ (F u) (p,t) ((a,b),c) =
    ((b : ℂ) * phase t + p.2 * ((-Real.sin t * c : ℝ) + I * (Real.cos t * c : ℝ))) *
      u (circle p t) + (p.2 : ℂ) * phase t * fderiv ℝ u (circle p t)
      (xyz (b * Real.cos t + p.2 * (-Real.sin t * c))
        (b * Real.sin t + p.2 * (Real.cos t * c)) a) := by
  let w : ℝ → P × ℝ := fun x => ((p.1 + x*a,p.2 + x*b), t + x*c)
  have line (v k : ℝ) : HasDerivAt (fun x => v + x*k) k 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const k).const_add v
  have hw : HasDerivAt w ((a,b),c) 0 :=
    ((line p.1 a).prodMk (line p.2 b)).prodMk (line t c)
  have hw0 : w 0 = (p,t) := by simp [w]
  have hu := (h.differentiableAt one_ne_zero).hasFDerivAt
  have hf := ((smoothF h).differentiableAt one_ne_zero).hasFDerivAt
  rw [← hw0] at hf
  have hq : circle (w 0).1 (w 0).2 = circle p t := by rw [hw0]
  rw [← hq] at hu
  have cos := (line t c).cos
  have sin := (line t c).sin
  have rad := line p.2 b
  have hpath := (((rad.mul cos).smul_const (e 0)).add
    ((rad.mul sin).smul_const (e 1))).add ((line p.1 a).smul_const (e 2))
  have hp := cos.ofReal_comp.add (sin.ofReal_comp.const_mul I)
  have hprod := (rad.ofReal_comp.mul hp).mul (hu.comp_hasDerivAt 0 hpath)
  have he := (hf.comp_hasDerivAt 0 hw).unique hprod
  simpa [hw0, circle, xyz, phase] using he

private def ang (u : E → ℂ) (p : P) (t : ℝ) :=
  fderiv ℝ (F u) (p,t) ((0,0),1)

private theorem polar {u : E → ℂ} {p : P} {t : ℝ}
    (h : ContDiffAt ℝ 1 u (circle p t)) :
    (p.2 : ℂ) * d u p t (0,1) - (2 * I * (p.2 : ℂ)^2) * d u p t (1,0) +
      I * ang u p t = -(p.2 : ℂ)^2 * L u (circle p t) := by
  change (p.2 : ℂ) * fderiv ℝ (F u) (p,t) ((0,1),0) -
    (2 * I * (p.2 : ℂ)^2) * fderiv ℝ (F u) (p,t) ((1,0),0) +
    I * fderiv ℝ (F u) (p,t) ((0,0),1) = _
  rw [along h, along h, along h]
  obtain ⟨hx,hy,_⟩ := coords p t
  simp [L, hx, hy, phase, xyz]
  ring_nf
  simp [Complex.I_sq]
  ring_nf
  rw [eq_sub_of_add_eq (Complex.sin_sq_add_cos_sq t)]
  ring

private theorem averaged {u : E → ℂ} {p : P} {v : ℂ}
    (h : ∀ t ∈ [[0,T]], ContDiffAt ℝ 1 u (circle p t) ∧ L u (circle p t) = v) :
    DifferentiableAt ℝ (G u) p ∧
    (p.2 : ℂ) * fderiv ℝ (G u) p (0,1) -
      (2 * I * (p.2 : ℂ)^2) * fderiv ℝ (G u) p (1,0) =
        (T : ℂ) * (-(p.2 : ℂ)^2 * v) := by
  have hf (t) (ht : t ∈ [[0,T]]) := smoothF (h t ht).1
  obtain ⟨hd,hg⟩ := integrate hf
  have ha : ContinuousOn (ang u p) [[0,T]] := by
    intro t ht
    exact (((hf t ht).continuousAt_fderiv one_ne_zero).comp
      (continuousAt_const.prodMk_nhds continuousAt_id) |>.clm_apply
        continuousAt_const).continuousWithinAt
  have hi : (∫ t in (0:ℝ)..T, ang u p t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => F u (p,t)) _ ha.intervalIntegrable]
    · simp [F, phase, circle, T, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · intro t ht
      exact ((hf t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t p).prodMk (hasDerivAt_id' t))
  have hm := intervalIntegral.integral_congr (a := (0:ℝ)) (b := T) (μ := volume)
    (f := fun t => (p.2 : ℂ) * d u p t (0,1) - (2 * I * (p.2 : ℂ)^2) * d u p t (1,0) +
      I * ang u p t) (g := fun _ => -(p.2 : ℂ)^2 * v)
    (fun t ht => (polar (h t ht).1).trans (by rw [(h t ht).2]))
  have hj (x : P) : IntervalIntegrable (fun t => d u p t x) volume 0 T :=
    (hd.clm_apply continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_add (((hj _).const_mul _).sub ((hj _).const_mul _))
    (ha.intervalIntegrable.const_mul _), intervalIntegral.integral_sub
      ((hj _).const_mul _) ((hj _).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hi,
    mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul] at hm
  refine ⟨hg.differentiableAt, ?_⟩
  rw [hg.fderiv, ContinuousLinearMap.intervalIntegral_apply hd.intervalIntegrable,
    ContinuousLinearMap.intervalIntegral_apply hd.intervalIntegrable]
  exact hm

private def root (p : P) : P := (p.1, √p.2)

private theorem transform {u : E → ℂ} {p : P} {v : ℂ}
    (h : ∀ t ∈ [[0,T]], ContDiffAt ℝ 1 u (circle (root p) t) ∧
      L u (circle (root p) t) = v) :
    ContinuousAt (B u) p ∧ (0 < p.2 → DifferentiableAt ℝ (B u) p ∧
      fderiv ℝ (B u) p (0,1) - I * fderiv ℝ (B u) p (1,0) = -v / 2) := by
  obtain ⟨hg,he⟩ := averaged h
  change ContinuousAt (fun q => (T : ℂ)⁻¹ * G u (root q)) p ∧ _
  refine ⟨continuousAt_const.mul (hg.continuousAt.comp (f := root)
    (by unfold root; fun_prop)), fun hs => ?_⟩
  have hr : DifferentiableAt ℝ root p :=
    differentiableAt_fst.prodMk (differentiableAt_snd.sqrt hs.ne')
  have hb : DifferentiableAt ℝ (B u) p :=
    (hg.comp p hr).const_mul (T : ℂ)⁻¹
  refine ⟨hb, ?_⟩
  have hz := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hzz := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 (√p.2))
  have h₁ := (hb.hasFDerivAt.comp_hasDerivAt (l := B u) p.1 hz).unique
    ((hg.hasFDerivAt.comp_hasDerivAt (l := G u) p.1 hzz).const_mul (T : ℂ)⁻¹)
  have ht := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have htt := (hasDerivAt_const p.2 p.1).prodMk ((hasDerivAt_id' p.2).sqrt hs.ne')
  have h₂ := (hb.hasFDerivAt.comp_hasDerivAt (l := B u) p.2 ht).unique
    ((hg.hasFDerivAt.comp_hasDerivAt (l := G u) p.2 htt).const_mul (T : ℂ)⁻¹)
  rw [h₁, h₂, show ((0, 1 / (2 * √p.2)) : P) =
    (1 / (2 * √p.2)) • ((0,1) : P) by ext <;> simp, map_smul, Complex.real_smul]
  have hn : (T : ℂ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by unfold T; positivity)
  have hn' : (√p.2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hs).ne'
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  change (√p.2 : ℂ) * _ - (2 * I * (√p.2 : ℂ)^2) * _ =
    (T : ℂ) * (-(√p.2 : ℂ)^2 * v) at he
  field_simp
  apply mul_left_cancel₀ hn'
  unfold T at he
  push_cast at he
  linear_combination he

theorem mean : Spec.meanType := by
  intro ψ z₀ u _ hu hl
  refine ⟨fun z => by simp [B], ?_⟩
  have hh := (hu.eventually (by simp)).and hl
  have hc : ∀ᶠ q in 𝓝 ((z₀,0) : P), ∀ t ∈ [[0,T]],
      ContDiffAt ℝ 1 u (circle q t) ∧
      L u (circle q t) = Complex.ofReal (deriv ψ (circle q t 2)) := by
    apply tube (S := fun w => ContDiffAt ℝ 1 u (circle w.1 w.2) ∧
      L u (circle w.1 w.2) = Complex.ofReal (deriv ψ (circle w.1 w.2 2)))
    intro t _
    have hn : Tendsto (fun w : P × ℝ => circle w.1 w.2)
        (𝓝 ((z₀,0),t)) (𝓝 (xyz 0 0 z₀)) := by
      have ha : Continuous (fun w : P × ℝ => circle w.1 w.2) := by
        unfold circle xyz
        fun_prop
      simpa [circle] using ha.tendsto ((z₀,0),t)
    exact hn.eventually hh
  have hr : Tendsto root (𝓝 (z₀,0)) (𝓝 (z₀,0)) := by
    have hr' : Continuous root := by unfold root; fun_prop
    simpa [root] using hr'.tendsto (z₀,0)
  filter_upwards [hr.eventually hc] with p hp
  apply transform
  intro t ht
  exact ⟨(hp t ht).1, (hp t ht).2.trans (by rw [(coords _ _).2.2]; rfl)⟩

end FourVolumes.EQ01.LewyMean
