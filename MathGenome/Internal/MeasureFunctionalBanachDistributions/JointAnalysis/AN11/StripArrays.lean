import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.StripArrays
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Strip

noncomputable section
open MeasureTheory Complex.HadamardThreeLines
open scoped ENNReal
namespace JointAnalysis.AN11.StripArrays

private def E (x : ℝ) := ENNReal.ofReal (Real.exp x)

private lemma Eadd (x y : ℝ) : E (x+y) = E x * E y := by
  simp [E, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private lemma shift (x : ℝ≥0∞) (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    E (c + (a-b)*Real.log x.toReal) * x ^ b = E c * x ^ a := by
  rw [Eadd, mul_assoc]
  congr 1
  by_cases hz : x = 0
  · simp [hz, ENNReal.zero_rpow_of_pos ha, ENNReal.zero_rpow_of_pos hb]
  by_cases ht : x = ∞
  · rw [ht, ENNReal.top_rpow_of_pos ha, ENNReal.top_rpow_of_pos hb,
      ENNReal.mul_top (by exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')]
  have h := ENNReal.toReal_pos hz ht
  have he (r : ℝ) (hr : 0 < r) : x ^ r = E (Real.log x.toReal * r) := by
    unfold E
    rw [← Real.rpow_def_of_pos h, ← ENNReal.ofReal_rpow_of_nonneg h.le hr.le,
      ENNReal.ofReal_toReal ht]
  rw [he _ hb, he _ ha, ← Eadd]
  congr 1
  ring

private lemma rescale {α : Type} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) (c : ℝ) {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    eLpNorm' (fun x => E c * f x ^ a) p μ = E c * eLpNorm' f (p*a) μ ^ a := by
  have h := eLpNorm'_enorm_rpow (μ := μ) f p a ha
  simp only [enorm_eq_self] at h
  rw [← h]
  simp only [eLpNorm', enorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le
      (show E c ≠ ∞ from ENNReal.ofReal_ne_top)),
    ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p by positivity)]
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

variable {n m : ℕ}
private def curve (θ : ℝ) (g : Table n m) (D : Fin n → Fin m → ℝ)
    (z : ℂ) : Table n m := fun a b => Complex.exp ((z-θ)*D a b) * g a b

private lemma curve_norm (θ : ℝ) (g : Table n m) (D : Fin n → Fin m → ℝ)
    (z : ℂ) (a b) :
    ‖curve θ g D z a b‖ = Real.exp ((z.re-θ)*D a b) * ‖g a b‖ := by
  simp [curve, Complex.norm_exp]

private lemma regular_curve (θ : ℝ) (g : Table n m) (D : Fin n → Fin m → ℝ) :
    Regular (curve θ g D) := by
  have hd : Differentiable ℂ (curve θ g D) := by
    refine differentiable_pi.mpr fun a => differentiable_pi.mpr fun b => ?_
    unfold curve
    fun_prop
  refine ⟨hd, ?_⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (f := fun r : ℝ => ‖curve θ g D r‖)
    (hd.continuous.comp Complex.continuous_ofReal).norm.continuousOn
  use M
  rintro _ ⟨z,hz,rfl⟩
  refine le_trans ?_ (hM ⟨z.re,hz,rfl⟩)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro b
  change ‖curve θ g D z a b‖ ≤ ‖curve θ g D z.re‖
  rw [curve_norm, ← Complex.ofReal_re z.re, ← curve_norm]
  exact (norm_le_pi_norm _ b).trans (norm_le_pi_norm _ a)

private def mag (W : Fin n → Fin m → ℝ) (g : Table n m) (a : Fin n) (b : Fin m) :=
  ENNReal.ofReal (Real.exp (W a b) * ‖g a b‖)

private lemma boundary {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (i : α → Fin n) (j : β → Fin m)
    (θ p q u v A B : ℝ) (W U T : Fin n → Fin m → ℝ) (g : Table n m) (z : ℂ)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hA : (z.re-θ)*A = p/u-1) (hB : (z.re-θ)*B = q/v-1)
    (hW : ∀ a b, U a b + (z.re-θ)*T a b = W a b) :
    let r := fun a => eLpNorm' (fun y => mag W g a (j y)) p ν
    let N := mixed μ ν i j p q W g
    let D := fun a b => T a b + A * Real.log (mag W g a b).toReal +
      (B-A) * Real.log (r a).toReal - B * Real.log N.toReal
    mixed μ ν i j u v U (curve θ g D z) = N := by
  intro r N D
  let c := (1-q/v)*Real.log N.toReal
  let d := fun a => c + (q/v-p/u)*Real.log (r a).toReal
  have ha := div_pos hp hu
  have hb := div_pos hq hv
  have hmag (a b) :
      mag U (curve θ g D z) a b = E (d a) * mag W g a b ^ (p/u) := by
    rw [← shift _ _ ha zero_lt_one, ENNReal.rpow_one]
    simp only [mag, curve_norm, E, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    dsimp [D,d,c,mag]
    linear_combination hW a b + Real.log (ENNReal.ofReal (Real.exp (W a b) * ‖g a b‖)).toReal * hA + Real.log (r a).toReal * (hB - hA) - Real.log N.toReal * hB
  have hr (a) :
      eLpNorm' (fun y => mag U (curve θ g D z) a (j y)) u ν =
        E c * (r a) ^ (q/v) := by
    simp_rw [hmag]
    rw [rescale ν (fun y => mag W g a (j y)) (d a) hu ha,
      mul_div_cancel₀ _ hu.ne']
    exact shift (r a) c hb ha
  change eLpNorm' (fun x => eLpNorm' (fun y => mag U (curve θ g D z) (i x) (j y)) u ν) v μ = N
  simp_rw [hr]
  rw [rescale μ (fun x => r (i x)) c hv hb, mul_div_cancel₀ _ hv.ne']
  change E c * N ^ (q/v) = N
  simpa [c,E] using shift N 0 zero_lt_one hb

private lemma slopes {θ p u v : ℝ} (ht : 0 < θ) (ht' : θ < 1)
    (hu : 1 < u) (hv : 1 < v) (h : 1/p = (1-θ)/u + θ/v) :
    0 < p ∧ (0-θ)*(p/v-p/u) = p/u-1 ∧ (1-θ)*(p/v-p/u) = p/v-1 := by
  have hp : 0 < p := one_div_pos.mp (h.symm ▸
    add_pos (div_pos (sub_pos.mpr ht') (zero_lt_one.trans hu))
      (div_pos ht (zero_lt_one.trans hv)) : 0 < 1/p)
  have he : 1 = p*((1-θ)/u + θ/v) := by rw [← h, mul_one_div_cancel hp.ne']
  exact ⟨hp, by linear_combination he, by linear_combination he⟩

theorem powers : powersType := by
  intro α β _ _ n m μ ν i j θ p₀ p₁ q₀ q₁ p q W₀ W₁ g ht ht' hp₀ hp₁ hq₀ hq₁ ep eq N
  obtain ⟨hp,ap,bp⟩ := slopes ht ht' hp₀ hp₁ ep
  obtain ⟨hq,aq,bq⟩ := slopes ht ht' hq₀ hq₁ eq
  let W := fun a b => (1-θ)*W₀ a b + θ*W₁ a b
  let T := fun a b => W₀ a b - W₁ a b
  let r := fun a => eLpNorm' (fun y => mag W g a (j y)) p ν
  let A := p/p₁-p/p₀
  let B := q/q₁-q/q₀
  let D := fun a b => T a b + A * Real.log (mag W g a b).toReal +
      (B-A) * Real.log (r a).toReal - B * Real.log N.toReal
  refine ⟨curve θ g D, regular_curve .., ?_, ?_, ?_, ?_⟩
  · ext a b
    simp [curve]
  · intro z a b h
    simp [curve,h]
  · intro t
    apply boundary μ ν i j θ p q p₀ q₀ A B W W₀ T g (t * Complex.I)
      hp hq (zero_lt_one.trans hp₀) (zero_lt_one.trans hq₀)
    · simpa [A] using ap
    · simpa [B] using aq
    · intro a b
      simp [T,W]
      ring
  · intro t
    apply boundary μ ν i j θ p q p₁ q₁ A B W W₁ T g (1 + t * Complex.I)
      hp hq (zero_lt_one.trans hp₁) (zero_lt_one.trans hq₁)
    · simpa [A] using bp
    · simpa [B] using bq
    · intro a b
      simp [T,W]
      ring

theorem lift : liftType := by
  intro n m V X Y _ _ _ _ _ _ C L R h F hF
  let l := L.toContinuousLinearMap
  let r := R.toContinuousLinearMap
  let P : Table n m →ₗ[ℂ] WithLp 1 (X × Y) :=
    (WithLp.linearEquiv 1 ℂ (X × Y)).symm.toLinearMap.comp (L.prod 0)
  let S := ((LinearMap.ker C.sumMap).mkQ.comp P).toContinuousLinearMap
  have hs (z : ℂ) : C.sumValue (S (F z)) = C.left (L (F z)) := by
    change C.sumValue (Submodule.Quotient.mk (P (F z))) = _
    rw [C.sumValue_mk]
    exact add_eq_left.mpr (map_zero C.right)
  obtain ⟨M,hM⟩ := hF.2
  have bound (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) : ‖F z‖ ≤ M :=
    hM ⟨z,hz,rfl⟩
  have hd := S.differentiable.comp hF.1
  refine ⟨{ map := S ∘ F
            cont := hd.continuous.continuousOn
            bounded := ?_
            holo := hd.differentiableOn
            trace₀ := fun t => l (F (t * Complex.I))
            trace₁ := fun t => r (F (1 + t * Complex.I))
            cont₀ := l.continuous.comp (hF.1.continuous.comp (by fun_prop))
            cont₁ := r.continuous.comp (hF.1.continuous.comp (by fun_prop))
            bounded₀ := ?_
            bounded₁ := ?_
            eq₀ := fun t => hs _
            eq₁ := fun t => (hs _).trans (h _) }, hs, fun _ => rfl, fun _ => rfl⟩
  · use ‖S‖ * M
    rintro _ ⟨z,hz,rfl⟩
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound z hz) (norm_nonneg _))
  · use ‖l‖ * M
    rintro _ ⟨t,rfl⟩
    exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (bound (t * Complex.I) (by simp [verticalClosedStrip])) (norm_nonneg _))
  · use ‖r‖ * M
    rintro _ ⟨t,rfl⟩
    exact (r.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (bound (1 + t * Complex.I) (by simp [verticalClosedStrip])) (norm_nonneg _))

open Specs.AN06.Fourier Specs.FourierAN06.Scales

variable {d : ℕ}

def level (k l : ℕ) : Fin (k+1) := ⟨min l k, by omega⟩

/-- The final row represents all unused levels. -/
theorem tabulate (k : ℕ) (g : ℕ → SimpleFunc (Euclidean d) ℂ)
    (hg : ∀ l ≥ k, ∀ x, g l x = 0) :
    ∃ (m : ℕ) (j : Euclidean d → Fin m) (G : Table (k+1) m),
      Measurable j ∧ (∀ b, G (Fin.last k) b = 0) ∧
      ∀ l x, G (level k l) (j x) = g l x := by
  classical
  let inst : ∀ a : Fin (k+1), Fintype (Set.range ⇑(g a.val)) :=
    fun a => (g a.val).finite_range.fintype
  let S := (a : Fin (k+1)) → Set.range ⇑(g a.val)
  let e := Fintype.equivFin S
  let v : Euclidean d → S := fun x a => ⟨g a.val x, x, rfl⟩
  have hv : Measurable v := Measurable.of_eval fun a => (g a.val).measurable.subtype_mk
  refine ⟨_, e ∘ v, fun a b => (e.symm b a).val,
    (Measurable.of_discrete (f := e)).comp hv, ?_, ?_⟩
  · intro b
    obtain ⟨x,hx⟩ := (e.symm b (Fin.last k)).property
    exact hx.symm.trans (hg k le_rfl x)
  · intro l x
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    change g (min l k) x = g l x
    rcases le_total l k with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,hg k le_rfl,hg l h]

private lemma tableNorm {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (i : α → Fin n) (j : β → Fin m)
    (hi : Measurable i) (hj : Measurable j)
    {p q : ℝ≥0∞} (hp : 0 < p) (hp' : p < ∞) (hq : 0 < q) (hq' : q < ∞)
    (W : Fin n → Fin m → ℝ) (g : Table n m) :
    mixed μ ν i j p.toReal q.toReal W g =
    eLpNorm (fun x => eLpNorm (fun y => mag W g (i x) (j y)) p ν) q μ := by
  have hm : Measurable (fun x => eLpNorm (fun y => mag W g (i x) (j y)) p ν) :=
    (Measurable.of_discrete (f := fun a => eLpNorm (fun y => mag W g a (j y)) p ν)).comp hi
  rw [eLpNorm_eq_eLpNorm' hq.ne' hq'.ne hm.aestronglyMeasurable]
  unfold mixed
  congr 1
  funext x
  exact (eLpNorm_eq_eLpNorm' hp.ne' hp'.ne
    ((Measurable.of_discrete (f := mag W g (i x))).comp hj).aestronglyMeasurable).symm

variable {k : ℕ}
def logWeight (s : ℝ) (a : Fin (k+1)) : ℝ := Real.log 2 * (a.val * s)

theorem logWeight_affine (θ s t : ℝ) (a : Fin (k+1)) :
    (1-θ)*logWeight s a + θ*logWeight t a = logWeight ((1-θ)*s + θ*t) a := by
  unfold logWeight
  ring

private lemma dyadic_mag (s : ℝ) (G : Table (k+1) m) (hz : ∀ b, G (Fin.last k) b = 0)
    (l : ℕ) (b : Fin m) :
    ENNReal.ofReal (Real.exp (logWeight s (level k l)) * ‖G (level k l) b‖) =
    dyadicWeight s l * ‖G (level k l) b‖ₑ := by
  by_cases h : l ≤ k
  · simp [dyadicWeight, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), logWeight,
      level, min_eq_left h, ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_norm]
  · have he : level k l = Fin.last k := Fin.ext (min_eq_right (by omega))
    simp [he,hz]

theorem mixed_b (j : Euclidean d → Fin m) (hj : Measurable j)
    {p q : ℝ≥0∞} (hp : 0 < p) (hp' : p < ∞) (hq : 0 < q) (hq' : q < ∞)
    (s : ℝ) (G : Table (k+1) m) (hz : ∀ b, G (Fin.last k) b = 0) :
    mixed Measure.count volume (level k) j p.toReal q.toReal (fun a _ => logWeight s a) G =
    besovExpression (fun l : ℕ => (l : ℤ)) s p q (fun l x => G (level k l) (j x)) := by
  rw [tableNorm _ _ _ _ Measurable.of_discrete hj hp hp' hq hq']
  unfold besovExpression mag
  simp_rw [dyadic_mag s G hz]
  congr 1
  funext l
  have hm : Measurable (fun x => G (level k l) (j x)) := ((Measurable.of_discrete (f := G (level k l))).comp hj)
  rw [eLpNorm_const_mul_ennreal hm.enorm.aestronglyMeasurable,
    eLpNorm_enorm _ hm.aestronglyMeasurable]

theorem mixed_f (j : Euclidean d → Fin m) (hj : Measurable j)
    {p q : ℝ≥0∞} (hp : 0 < p) (hp' : p < ∞) (hq : 0 < q) (hq' : q < ∞)
    (s : ℝ) (G : Table (k+1) m) (hz : ∀ b, G (Fin.last k) b = 0) :
    mixed volume Measure.count j (level k) q.toReal p.toReal (fun _ a => logWeight s a)
      (fun b a => G a b) =
    triebelLizorkinExpression (fun l : ℕ => (l : ℤ)) s p q (fun l x => G (level k l) (j x)) := by
  rw [tableNorm _ _ _ _ hj Measurable.of_discrete hq hq' hp hp']
  unfold triebelLizorkinExpression mag
  simp_rw [dyadic_mag s G hz]

/-- Apply to the two linear realizations of a finite partition in a compatible
couple. Norm identification is needed only on the original support, so the
unused level and the exterior spatial cell can be discarded by both maps. -/
theorem strip_bound {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (i : α → Fin n) (j : β → Fin m)
    (θ p₀ p₁ q₀ q₁ p q : ℝ) (W₀ W₁ : Fin n → Fin m → ℝ) (g : Table n m)
    (ht : 0 < θ) (ht' : θ < 1) (hp₀ : 1 < p₀) (hp₁ : 1 < p₁)
    (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (ep : 1/p = (1-θ)/p₀ + θ/p₁) (eq : 1/q = (1-θ)/q₀ + θ/q₁)
    {V X Y : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (C : RealCouple ℂ V X Y) (L : Table n m →ₗ[ℂ] X) (R : Table n m →ₗ[ℂ] Y)
    (h : ∀ u, C.left (L u) = C.right (R u))
    (hn : ∀ u : Table n m, (∀ a b, g a b = 0 → u a b = 0) →
      ‖L u‖ₑ = mixed μ ν i j p₀ q₀ W₀ u ∧ ‖R u‖ₑ = mixed μ ν i j p₁ q₁ W₁ u) :
    ∃ G : C.Strip, C.sumValue (G.map θ) = C.left (L g) ∧
      ENNReal.ofReal (C.boundaryNorm G) ≤
        mixed μ ν i j p q (fun a b => (1-θ)*W₀ a b + θ*W₁ a b) g := by
  obtain ⟨F,hF,hθ,hz,h₀,h₁⟩ := powers μ ν i j θ p₀ p₁ q₀ q₁ p q W₀ W₁ g
    ht ht' hp₀ hp₁ hq₀ hq₁ ep eq
  obtain ⟨G,hG,e₀,e₁⟩ := lift C L R h F hF
  refine ⟨G, by rw [hG,hθ], ?_⟩
  unfold RealCouple.boundaryNorm
  apply ENNReal.ofReal_le_of_le_toReal
  apply max_le
  · apply ciSup_le
    intro t
    rw [e₀, ← h₀ t, ← (hn _ (hz _)).1]
    simp
  · apply ciSup_le
    intro t
    rw [e₁, ← h₁ t, ← (hn _ (hz _)).2]
    simp

end JointAnalysis.AN11.StripArrays
