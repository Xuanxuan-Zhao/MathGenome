import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.UniformRadius
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MixedReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SeriesBound

noncomputable section
open Filter Topology MvPowerSeries FourVolumes.EQ01.Series.Spec
open FourVolumes.EQ01.GermTransfer FourVolumes.EQ01.SeriesBound
open FourVolumes.EQ01.MixedReduction FourVolumes.EQ01.MixedReduction.Spec
open FourVolumes.EQ01.Majorants.Spec
open scoped Classical NNReal ENNReal
namespace FourVolumes.EQ01.UniformRadius
open Spec
variable {d N : ℕ} {q : Fin N → ℕ} {R M L t b : ℝ}
abbrev RS (d : ℕ) := Scalar (Coord d) ℝ
abbrev CS (d : ℕ) := Scalar (Coord d) ℂ

structure Growth (t : ℝ) (W : RS d) : Prop where
  pos : ∀ α, 0 ≤ coeff α W
  step : ∀ α i, coeff α W ≤ t * coeff (α + Finsupp.single i 1) W

lemma growthFixed {W H : RS d} (ht : 0 < t) (hl : 1 ≤ L)
    (hn : ∀ α, 0 ≤ coeff α H)
    (e : W = H + C t⁻¹ * ((∑ i, C (wt L i) * X i) * W)) :
    Growth t W ∧ ∀ α, coeff α H ≤ coeff α W := by
  have eq (α) : coeff α W = coeff α H + t⁻¹ * ∑ i,
      wt L i * (if Finsupp.single i 1 ≤ α then coeff (α - Finsupp.single i 1) W else 0) := by
    have h := congrArg (coeff α) e
    simp only [map_add,coeff_C_mul,Finset.sum_mul,map_sum,mul_assoc] at h
    rw [h]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm (X i), X, coeff_mul_monomial, mul_one]
  have hw (i : Coord d) : 1 ≤ wt L i := by cases i <;> simp [wt,hl]
  have aux (α) : coeff α H ≤ coeff α W ∧
      ∀ i, Finsupp.single i 1 ≤ α → coeff (α - Finsupp.single i 1) W ≤ t * coeff α W := by
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hp (i : Coord d) (h : Finsupp.single i 1 ≤ α) :
          0 ≤ coeff (α - Finsupp.single i 1) W :=
        (hn _).trans (ih _ (by
          refine lt_of_le_of_ne tsub_le_self ?_
          intro he
          have e := tsub_add_cancel_of_le h
          rw [he] at e
          simpa using add_left_cancel (e.trans (add_zero α).symm))).1
      let u := fun i => wt L i * (if Finsupp.single i 1 ≤ α then
        coeff (α - Finsupp.single i 1) W else 0)
      have hu (i) : 0 ≤ u i := by
        apply mul_nonneg (zero_le_one.trans (hw i))
        split
        · exact hp _ ‹_›
        · exact le_rfl
      constructor
      · rw [eq]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hu i))
      intro i hi
      have he : coeff (α - Finsupp.single i 1) W ≤ u i := by
        simp only [u,ite_eq_left hi]
        exact le_mul_of_one_le_left (hp i hi) (hw i)
      rw [eq α,mul_add,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
      exact (he.trans (Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i))).trans
        (le_add_of_nonneg_left (mul_nonneg ht.le (hn _)))
  refine ⟨⟨fun α => (hn α).trans (aux α).1, fun α i => ?_⟩,fun α => (aux α).1⟩
  simpa using (aux (α + Finsupp.single i 1)).2 i le_add_self

lemma Growth.shift {W : RS d} (h : Growth t W) (ht : 0 < t) (α β : Coord d →₀ ℕ) :
    coeff β W ≤ t ^ α.degree * coeff (α + β) W := by
  induction α using coeffInduction with
  | hz => simp
  | hs α i ih =>
    rw [map_add,Finsupp.degree_single,pow_succ,mul_assoc,add_right_comm]
    exact ih.trans (mul_le_mul_of_nonneg_left (h.step _ _) (by positivity))


lemma barrier (d : ℕ) (ht : 0 < t) (ht1 : t ≤ 1) (hl : 1 ≤ L) :
    ∃ (W S : RS d) (r : ℝ), 0 < r ∧ Good W r ∧ Growth t W ∧ Growth t S ∧
      coeff 0 W = 1 ∧ (∀ α, coeff α W ≤ coeff α S) ∧
      diff none W = C L * S ∧ ∀ i, diff (some i) W = S := by
  let w := fun s : ℝ => 1 / (1 - t⁻¹ * s)
  have hw : AnalyticAt ℝ w 0 :=
    analyticAt_const.fun_div (analyticAt_const.fun_sub
      (analyticAt_const.fun_mul analyticAt_id)) (by simp)
  let W : RS d := taylor 0 (w ∘ lin d L)
  let S : RS d := taylor 0 (deriv w ∘ lin d L)
  let P : RS d := ∑ i, C (wt L i) * X i
  have ep : taylor 0 (lin d L) = P := by
    let u := fun i => (fun _ => wt L i) * (fun z : Coord d → ℝ => z i)
    have ap (i : Coord d) : AnalyticAt ℝ (fun z : Coord d → ℝ => z i) 0 :=
      (ContinuousLinearMap.proj i : (Coord d → ℝ) →L[ℝ] ℝ).analyticAt _
    have e : ⇑(lin d L) = ∑ i, u i := by ext z; simp [lin,u]
    rw [e,(taylorSum _ u (fun i => analyticAt_const.mul (ap i))).2]
    exact Finset.sum_congr rfl fun i _ => by rw [show u i = _ from rfl,
      taylorMul analyticAt_const (ap i),taylorConst,taylorProj]
  have ew : W = C 1 + C t⁻¹ * (P * W) := by
    rw [← ep]
    apply fixedTaylor ((lin d L).analyticAt _) (anLin hw)
    have hc : Continuous (fun z => 1 - t⁻¹ * lin d L z) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (x := 0) (y := 0) (by simp)] with z hz
    simp only [Function.comp_apply,w]
    dsimp at hz
    have e := div_mul_cancel₀ (1 : ℝ) hz
    linarith
  obtain ⟨gw,_⟩ := growthFixed ht hl (H := C 1) (fun α => by rw [coeff_C]; split <;> simp) ew
  have ed : diff none W = C L * S := dlin hw none
  have dp : pderiv none P = C L := by
    simp [P, Derivation.leibniz,wt]
  have es : S = C t⁻¹ * W + C t⁻¹ * (P * S) := by
    have e := congrArg (pderiv none) ew
    unfold diff at ed
    simp only [map_add,Derivation.leibniz,smul_eq_mul,pderiv_C,dp,ed,mul_zero,add_zero,zero_add] at e
    apply mul_left_cancel₀ (show C L ≠ (0 : RS d) by
      intro h
      have hh := congrArg constantCoeff h
      simp at hh
      linarith)
    rw [e]
    ring
  obtain ⟨gs,le⟩ := growthFixed ht hl (H := C t⁻¹ * W)
    (fun α => by rw [coeff_C_mul]; exact mul_nonneg (by positivity) (gw.pos α)) es
  obtain ⟨r,hr,good⟩ := goodOfAnalytic (anLin (d := d) (L := L) hw)
  refine ⟨W,S,r,hr,good,gw,gs,?_,?_,ed,?_⟩
  · simp [W,coeffTaylorZero,w]
  · intro α
    apply le_trans _ (le α)
    rw [coeff_C_mul]
    exact le_mul_of_one_le_left (gw.pos α) (one_le_inv₀ ht |>.mpr ht1)
  intro i
  unfold W
  rw [dlin hw,show wt L (some i) = 1 from rfl,map_one,one_mul]


def mass (d : ℕ) (M R t : ℝ) (α : Coord d →₀ ℕ) :=
  ‖coeff α (geometric (Coord d) M R)‖ * t ^ α.degree

lemma productBound {S : RS d} {A v : CS d} (ht : 0 < t) (hb : 0 ≤ b)
    (hs : Growth t S) (ha : Majorized A (geometric _ M R))
    (hm : Summable (mass d M R t)) (α : Coord d →₀ ℕ)
    (hv : ∀ β : Coord d →₀ ℕ, β none ≤ α none → ‖coeff β v‖ ≤ b * coeff β S) :
    ‖coeff α (A*v)‖ ≤ (∑' γ, mass d M R t γ) * (b * coeff α S) := by
  rw [coeff_mul]
  let s := Finset.antidiagonal α
  have inj : Set.InjOn Prod.fst (s : Set ((Coord d →₀ ℕ) × (Coord d →₀ ℕ))) := by
    intro p hp q hq e
    apply Prod.ext e
    have h := (Finset.mem_antidiagonal.mp hp).trans (Finset.mem_antidiagonal.mp hq).symm
    rw [show p.1 = q.1 from e] at h
    exact add_left_cancel h
  have le := hm.sum_le_tsum (s.image Prod.fst) (fun i _ => by unfold mass; positivity)
  rw [Finset.sum_image inj] at le
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right le
    (mul_nonneg hb (hs.pos _))))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have e := Finset.mem_antidiagonal.mp hp
  have he := hs.shift ht p.1 p.2
  rw [e] at he
  rw [norm_mul]
  refine (mul_le_mul ((ha _).trans (le_abs_self _))
    ((hv p.2 ((le_add_self.trans e.le) none)).trans (mul_le_mul_of_nonneg_left he hb))
    (norm_nonneg _) (abs_nonneg _)).trans ?_
  simp only [mass,Real.norm_eq_abs]
  exact le_of_eq (by ring)

lemma lowerBound {W : RS d} (hg : Growth t W) (ht : 0 < t) (hR : t ≤ R)
    (hw : coeff 0 W = 1) (hb : 0 ≤ b) (α : Coord d →₀ ℕ) :
    b / R ^ α.degree ≤ b * coeff α W := by
  rw [div_le_iff₀ (pow_pos (ht.trans_le hR) _),mul_assoc,mul_comm (coeff α W)]
  apply le_mul_of_one_le_right hb
  have h := hg.shift ht α 0
  rw [hw,add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hR _) (hg.pos _))


variable {D J : Type} [Fintype D] [Fintype J]
lemma projAna (x : D → ℂ) (j : D) : AnalyticAt ℂ (fun z => z j) x :=
  (ContinuousLinearMap.proj j : (D → ℂ) →L[ℂ] ℂ).analyticAt _

lemma projTaylor (x : D → ℂ) (j : D) :
    taylor x (fun z => z j) = C (x j) + X j := by
  let p := (ContinuousLinearMap.proj j : (D → ℂ) →L[ℂ] ℂ)
  ext α
  induction α using coeffInduction with
  | hz => simp [coeffTaylorZero]
  | hs α i _ =>
    apply coeffStep i
    have e : partialAt i p = fun _ => (Pi.single i (1 : ℂ) : D → ℂ) j := by
      ext; simp [partialAt,p]
    change coeff α (diff i (taylor x p)) = _
    rw [← taylorDiff (p.analyticAt _),e,taylorConst,diff,map_add,pderiv_C,zero_add,pderiv_X]
    by_cases h : j = i <;> simp [h]

def shift (c : D → ℂ) (y : D ⊕ J → ℂ) := fun i => c i + y (.inl i)
def affine (c : D → ℂ) (f : (D → ℂ) → ℂ) (a : J → (D → ℂ) → ℂ) :=
  f ∘ shift (J := J) c + ∑ j, (a j ∘ shift c) * (fun y => y (.inr j))

lemma affineTaylor (c : D → ℂ) {f : (D → ℂ) → ℂ} {a : J → (D → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f c) (ha : ∀ j, AnalyticAt ℂ (a j) c)
    (z : J → ℂ) (x : D ⊕ J → ℂ) (hx : ∀ i, x (.inl i) = 0) (hz : ∀ j, x (.inr j) = z j) :
    AnalyticAt ℂ (affine c f a) x ∧
    ∀ v : J → Scalar D ℂ, (∀ j, constantCoeff (v j) = z j) →
      subst (Sum.elim (fun i => X i) (fun j => v j - C (z j))) (taylor x (affine c f a)) =
        taylor c f + ∑ j, taylor c (a j) * v j := by
  have hs : AnalyticAt ℂ (shift c) x :=
    AnalyticAt.pi fun i => analyticAt_const.fun_add (projAna _ _)
  have ex : shift c x = c := by ext i; simp [shift,hx]
  have as' (j) : AnalyticAt ℂ (a j) (shift c x) := by rw [ex]; exact ha _
  have fs : AnalyticAt ℂ f (shift c x) := by rw [ex]; exact hf
  obtain ⟨aa,ea⟩ := taylorSum Finset.univ _ (fun j =>
    ((as' j).comp hs).mul (projAna x (.inr j)))
  refine ⟨(fs.comp hs).add aa,?_⟩
  intro v hv
  let u := Sum.elim (fun i : D => X i) (fun j => v j - C (z j))
  have hu : HasSubst u := by
    apply hasSubst_of_constantCoeff_zero
    rintro (i|j) <;> simp [u,hv]
  have et (g : (D → ℂ) → ℂ) (hg : AnalyticAt ℂ g (shift c x)) :
      subst u (taylor x (g ∘ shift c)) = taylor c g := by
    have e : (fun i => taylor x (inc x (shift c) i)) =
        fun i => (X (.inl i) : Scalar (D ⊕ J) ℂ) := by
      funext i
      have h : inc x (shift c) i = fun y => y (.inl i) := by ext; simp [inc,shift,hx]
      rw [h,projTaylor,hx,map_zero,zero_add]
    have hX : HasSubst (fun i : D => (X (.inl i) : Scalar (D ⊕ J) ℂ)) :=
      hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
    rw [taylorSubst hs hg,e,ex,subst_comp_subst_apply hX hu]
    simp_rw [subst_X hu]
    exact congrFun (subst_self (σ := D) (R := ℂ)) _
  unfold affine
  rw [taylorAdd (fs.comp hs) aa,ea,subst_add hu,et f fs,← substAlgHom_apply hu,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [substAlgHom_apply,taylorMul ((as' j).comp hs) (projAna _ _),subst_mul hu,
    et _ (as' j),projTaylor,hz,subst_add hu,subst_C,subst_X hu]
  simp [u]


def limitL (d : ℕ) (q : Fin N → ℕ) (M R t : ℝ) :=
  1 + Fintype.card (MixedJet d q) * (∑' γ, mass d M R t γ)

lemma majorize {W S : RS d} {g : MixedData d q ℂ} {F : MixedRhs d q ℂ}
    {v : FamilyOver ℂ d q} {a : Fin N → MixedJet d q → CS d} {f : Fin N → CS d}
    (hv : Reduced 0 F g v)
    (he : ∀ i, formalRhs (fun y => F y i) 0 (mixedInitial q g 0) (jets v) =
      f i + ∑ j, a i j * jets v j)
    (ht : 0 < t) (hb : 0 ≤ b) (hm : Summable (mass d M R t))
    (hs : Growth t S) (hl : 1 ≤ limitL d q M R t)
    (hws : ∀ α, coeff α W ≤ coeff α S)
    (hdt : diff none W = C (limitL d q M R t) * S) (hdx : ∀ i, diff (some i) W = S)
    (hA : ∀ i j, Majorized (a i j) (geometric _ M R))
    (hf : ∀ i α, ‖coeff α (f i)‖ ≤ b * coeff α W)
    (hg : ∀ r α, α none = 0 → ‖coeff α (v r)‖ ≤ b * coeff α W) :
    ∀ r α, ‖coeff α (v r)‖ ≤ b * coeff α W := by
  suffices ∀ k : ℕ, ∀ r (α : Coord d →₀ ℕ), α none ≤ k →
      ‖coeff α (v r)‖ ≤ b * coeff α W from fun r α => this _ r α le_rfl
  intro k
  induction k with
  | zero => exact fun r α h => hg _ _ (by omega)
  | succ k ih =>
    have hj (j) (l : Fin (q j)) (a : A d) (h : a.degree + l.val ≤ q j)
        (β : Coord d →₀ ℕ) (hk : β none ≤ k) :
        ‖coeff β (readJet v j l a h)‖ ≤ b * coeff β S := by
      unfold readJet
      split
      · exact (ih _ _ hk).trans (mul_le_mul_of_nonneg_left (hws _) hb)
      dsimp only
      suffices ∀ i r, ‖coeff β (diff (some i) (v r))‖ ≤ b * coeff β S from this _ _
      intro i r
      rw [← hdx i]
      simp only [diff,coeff_pderiv,norm_mul,← Nat.cast_succ,Complex.norm_natCast]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih _ _ (by simpa using hk)) (by positivity)
    intro r α hk
    by_cases h : α none = 0
    · exact hg _ _ h
    obtain ⟨β,rfl⟩ := FirstRecurrence.predIndex α h
    have hβ : β none ≤ k := by simpa using hk
    have hd : ‖coeff β (diff none (v r))‖ ≤ b * coeff β (diff none W) := by
      rw [hv.2.2 r,hdt,coeff_C_mul,mul_left_comm b]
      unfold rhs
      split
      · exact (hj _ _ _ _ _ hβ).trans (le_mul_of_one_le_left (mul_nonneg hb (hs.pos _)) hl)
      rw [he,map_add,map_sum]
      refine (norm_add_le _ _).trans ?_
      let m := ∑' γ, mass d M R t γ
      have hsum : ‖∑ j, coeff β (a r.1 j * jets v j)‖ ≤
          ∑ _ : MixedJet d q, m * (b * coeff β S) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j _
        exact productBound ht hb hs (hA _ _) hm β fun γ hγ =>
          hj _ _ _ _ _ (hγ.trans hβ)
      refine (add_le_add ((hf _ _).trans (mul_le_mul_of_nonneg_left (hws _) hb)) hsum).trans ?_
      simp only [limitL,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,m]
      exact le_of_eq (by ring)
    simp only [diff,coeff_pderiv,norm_mul,← Nat.cast_succ,Complex.norm_natCast] at hd
    rw [← mul_assoc] at hd
    exact le_of_mul_le_mul_right hd (by positivity)


variable {r : ℝ}

lemma realize {W : RS d} {v : CS d} (c : Point d) (hr : 0 < r)
    (good : Summable (fun α => ‖coeff α W‖ * r ^ α.degree))
    (hv : ∀ α, ‖coeff α v‖ ≤ b * coeff α W) (hb : 0 ≤ b) :
    ∃ u : Point d → ℂ, AnalyticOnNhd ℂ u (Metric.ball c r) ∧ taylor c u = v := by
  let u := fun y : Point d => ∑' α, term (coeff α v) α (y - c)
  have sm (z : Point d) (hz : ∀ i, ‖z i‖ ≤ r) :
      Summable (fun α => ‖term (coeff α v) α z‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (good.mul_left b)
    intro α
    rw [term,norm_mul,norm_prod,← mul_assoc]
    apply mul_le_mul ((hv α).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hb)) _
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hb (abs_nonneg _))
    rw [Finsupp.degree_eq_sum,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _
  have sums (z : Point d) (hz : z ∈ Metric.ball 0 r) :
      Summable (fun α => ‖term (coeff α v) α z‖) ∧
      HasSum (fun α => term (coeff α v) α z) (u (c + z)) := by
    rw [Metric.mem_ball,dist_zero_right] at hz
    have h := sm z fun i => (norm_le_pi_norm z i).trans hz.le
    exact ⟨h, by simpa only [u,add_sub_cancel_left] using h.of_norm.hasSum⟩
  let ρ : ℝ≥0 := ⟨r,hr.le⟩
  have hp : HasFPowerSeriesOnBall u (series v) c ρ := by
    refine ⟨radiusBound v ρ (sm _ fun i => by simp; exact le_rfl),ENNReal.coe_pos.mpr hr,?_⟩
    intro z hz
    rw [Metric.eball_coe] at hz
    have h := (sums z hz).2
    refine ((byDegree h.summable).mp h).congr_fun ?_
    intro n
    simpa only [Finset.sum_apply] using congrFun (seriesDiag v n) z
  refine ⟨u,by simpa only [Metric.eball_coe] using! hp.analyticOnNhd,?_⟩
  apply Eq.symm
  exact (ofExpansion (x := c) (f := u) (a := v)
    (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) sums)).2

lemma identityBall {x : D → ℂ} {f g : (D → ℂ) → ℂ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.ball x r)) (hg : AnalyticOnNhd ℂ g (Metric.ball x r))
    (e : taylor x f = taylor x g) : Set.EqOn f g (Metric.ball x r) := by
  have h0 := Metric.mem_ball_self (x := x) hr
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball _ _).isPreconnected h0
  have h := analyticExpands (hf x h0)
  rw [e] at h
  have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 x)).sub_const x
  filter_upwards [ht.eventually h,ht.eventually (analyticExpands (hg x h0))] with y hy gy
  simpa using hy.2.unique gy.2

lemma planeAna (a : ℂ) (x : Plane d) : AnalyticAt ℂ (atTime a) x := by
  apply AnalyticAt.pi (f := fun i x => atTime a x i)
  rintro (_|i)
  · exact analyticAt_const
  exact projAna _ _

lemma traceTaylor (a : ℂ) {u : Point d → ℂ} (hu : AnalyticAt ℂ u (atTime a 0)) :
    taylor 0 (u ∘ atTime a) = slice 0 (taylor (atTime a 0) u) := by
  ext α
  induction α using coeffInduction generalizing u with
  | hz =>
    have h : FirstRecurrence.idx 0 (0 : A d) = 0 := by ext i; cases i <;> rfl
    change coeff 0 (taylor 0 (u ∘ atTime a)) = coeff (FirstRecurrence.idx 0 (0 : A d)) (taylor (atTime a 0) u)
    rw [h,coeff_zero_eq_constantCoeff,coeffTaylorZero,coeff_zero_eq_constantCoeff,coeffTaylorZero]; rfl
  | hs α i ih =>
    apply coeffStep i
    have ep : partialAt i (u ∘ atTime a) =ᶠ[𝓝 0] partialAt (some i) u ∘ atTime a := by
      filter_upwards [(planeAna a (0 : Plane d)).continuousAt.eventually hu.eventually_analyticAt]
        with x hx
      let p : Option (Fin d) → Plane d →L[ℂ] ℂ :=
        fun j => j.elim 0 (fun k => ContinuousLinearMap.proj k)
      have hp : HasFDerivAt (atTime a) (ContinuousLinearMap.pi p) x := by
        apply (hasFDerivAt_pi (φ := fun i x => atTime a x i) (φ' := p)).mpr
        rintro (_|j)
        · exact hasFDerivAt_const _ _
        exact (ContinuousLinearMap.proj j : Plane d →L[ℂ] ℂ).hasFDerivAt
      rw [partialAt,fderiv_comp x hx.differentiableAt hp.differentiableAt,hp.fderiv,
        ContinuousLinearMap.comp_apply]
      apply congrArg (fderiv ℂ u (atTime a x))
      ext j; cases j <;> simp [p,Pi.single_apply]
    rw [← taylorDiff (hu.comp (planeAna a _)),taylorCongr ep,← sliceDiff,
      ← taylorDiff hu,ih (analyticPartial hu _)]


lemma timeTaylor {u : Point d → ℂ} {x : Point d} (hu : AnalyticAt ℂ u x) (k : ℕ) :
    AnalyticAt ℂ ((partialAt none)^[k] u) x ∧
    taylor x ((partialAt none)^[k] u) = (diff none)^[k] (taylor x u) := by
  induction k with
  | zero => exact ⟨hu,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨analyticPartial ih.1 _,by rw [taylorDiff ih.1,ih.2]⟩

lemma foldTaylor {u : Point d → ℂ} {x : Point d} (hu : AnalyticAt ℂ u x) (l : List (Coord d)) :
    taylor x (l.foldr partialAt u) = l.foldr diff (taylor x u) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons,List.foldr_cons,taylorDiff (analyticFold hu l),ih]

lemma planeBall (a : ℂ) (hr : 0 < r) {x : Plane d} (hx : x ∈ Metric.ball 0 r) :
    atTime a x ∈ Metric.ball (atTime a 0) r := by
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hr]
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr] at hx
  rintro (_|i)
  · simpa [atTime]
  simpa [atTime] using hx i

lemma verify {a : ℂ} {A : Fin N → MixedJet d q → Point d → ℂ}
    {f : Fin N → Point d → ℂ} {g : MixedData d q ℂ} {u : Fin N → Point d → ℂ}
    (hr : 0 < r)
    (ha : ∀ i j, AnalyticOnNhd ℂ (A i j) (Metric.ball (atTime a 0) r))
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.ball (atTime a 0) r))
    (hg : ∀ i l, AnalyticOnNhd ℂ (g i l) (Metric.ball 0 r))
    (hu : ∀ i, AnalyticOnNhd ℂ (u i) (Metric.ball (atTime a 0) r))
    (v : Fin N → CS d) (ev : ∀ i, taylor (atTime a 0) (u i) = v i)
    (tr : ∀ j (l : Fin (q j)), slice 0 ((diff none)^[l.val] (v j)) = taylor 0 (g j l))
    (eq : ∀ i, (diff none)^[q i] (v i) = taylor (atTime a 0) (f i) +
      ∑ j, taylor (atTime a 0) (A i j) * mixedDiff (jetIndex j) (v j.1)) :
    (∀ x ∈ Metric.ball (0 : Plane d) r, ∀ j (l : Fin (q j)),
      (partialAt none)^[l.val] (u j) (atTime a x) = g j l x) ∧
    ∀ y ∈ Metric.ball (atTime a 0) r, ∀ i,
      (partialAt none)^[q i] (u i) y =
        f i y + ∑ j, A i j y * mixedPartial (jetIndex j) (u j.1) y := by
  have h0 := Metric.mem_ball_self (x := atTime (d := d) a 0) hr
  constructor
  · intro x hx j l
    have ht := timeTaylor (hu j _ h0) l.val
    refine identityBall (f := ((partialAt none)^[l.val] (u j)) ∘ atTime a) hr
      (fun z hz => (timeTaylor (hu j _ (planeBall a hr hz)) _).1.comp (planeAna a z))
      (hg j l) ?_ hx
    rw [traceTaylor a ht.1,ht.2,ev,tr]
  intro y hy i
  let p := fun j : MixedJet d q => A i j * mixedPartial (jetIndex j) (u j.1)
  have ap (z) (hz : z ∈ Metric.ball (atTime a 0) r) (j : MixedJet d q) :
      AnalyticAt ℂ (p j) z := (ha i j _ hz).mul (analyticFold (hu _ _ hz) _)
  suffices Set.EqOn ((partialAt none)^[q i] (u i)) (f i + ∑ j, p j)
      (Metric.ball (atTime a 0) r) by
    simpa only [Pi.add_apply,Finset.sum_apply,p,Pi.mul_apply] using this hy
  apply identityBall hr (fun z hz => (timeTaylor (hu i _ hz) _).1)
    (fun z hz => (hf i _ hz).add (taylorSum _ p (ap z hz)).1)
  obtain ⟨asum,esum⟩ := taylorSum Finset.univ p (ap _ h0)
  rw [(timeTaylor (hu i _ h0) _).2,ev,eq,taylorAdd (hf _ _ h0) asum,esum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold p mixedPartial mixedDiff
  rw [taylorMul (ha _ _ _ h0) (analyticFold (hu _ _ h0) _),foldTaylor (hu _ _ h0),ev]


lemma familyBound {I : Type} [Finite I] (c : D → ℂ) (h : r < R)
    (f : I → (D → ℂ) → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.ball c R)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i x, x ∈ Metric.closedBall c r → ‖f i x‖ ≤ b := by
  let := Fintype.ofFinite I
  choose B hB using fun i => (isCompact_closedBall c r).exists_bound_of_continuousOn
    ((hf i).mono (Metric.closedBall_subset_ball h)).continuousOn
  refine ⟨∑ i, |B i|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro i x hx
  exact ((hB i x hx).trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_univ i))

lemma lowerFinite (d : ℕ) (q : Fin N → ℕ) : Finite (Lower d q) := by
  have (j : Fin N) (l : Fin (q j)) : Finite {a : A d // a.degree + l.val < q j} := by
    apply Set.finite_coe_iff.mpr
    apply (Finsupp.finite_of_degree_lt (q j)).subset
    intro a ha
    exact lt_of_le_of_lt (Nat.le_add_right _ _) ha
  unfold Lower
  infer_instance

lemma initialBound {W : RS d} {g : MixedData d q ℂ} {F : MixedRhs d q ℂ}
    {v : FamilyOver ℂ d q} (hv : Reduced 0 F g v)
    (ht : 0 < t) (hR : t ≤ r) (hw : Growth t W) (hw0 : coeff 0 W = 1)
    (hb : 0 ≤ b)
    (hg : ∀ j, AnalyticOnNhd ℂ (data g j) (Metric.closedBall 0 r))
    (hbg : ∀ j x, x ∈ Metric.closedBall 0 r → ‖data g j x‖ ≤ b)
    (j : Lower d q) (α : Coord d →₀ ℕ) (h : α none = 0) :
    ‖coeff α (v j)‖ ≤ b * coeff α W := by
  let β : A d := Finsupp.equivFunOnFinite.symm (fun i => α (some i))
  have e : α = FirstRecurrence.idx 0 β := by ext i; cases i; exact h; rfl
  have hd : α.degree = ∑ i, β i := by
    rw [Finsupp.degree_eq_sum,Fintype.sum_option,h,zero_add]
    rfl
  apply le_trans _ (lowerBound hw ht hR hw0 hb α)
  rw [hd,e]
  change ‖coeff β (slice 0 (v j))‖ ≤ _
  rw [hv.1]
  exact estimate _ _ _ _ (ht.trans_le hR) (hg j) (hbg j) β


/- D01-06. The arbitrary common size factor b is carried through the
linear recurrence, so the majorant radius is selected before the data. -/
set_option maxHeartbeats 500000 in
theorem uniform : Spec.uniformType := by
  intro d N q hq R M hR
  let ρ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := half_lt_self hR
  let m := |M| + 1
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨s,hs,hgeom⟩ := geomGood (Coord d) hm hρ
  let t := min (s/2) (min ρ 1)
  have ht : 0 < t := lt_min (half_pos hs) (lt_min hρ zero_lt_one)
  have htρ : t ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hmass : Summable (mass d m ρ t) :=
    hgeom t ht ((min_le_left _ _).trans_lt (half_lt_self hs))
  have hl : 1 ≤ limitL d q m ρ t := by
    unfold limitL
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (tsum_nonneg fun α => by unfold mass; positivity))
  obtain ⟨W,S,p,hp,good,gw,gs,hw0,hws,hdt,hdx⟩ := barrier d ht ht1 hl
  let r := min (p/2) ρ
  have hr : 0 < r := lt_min (half_pos hp) hρ
  have hrR : r ≤ R := (min_le_right _ _).trans hρR.le
  refine ⟨r,hr,hrR,?_⟩
  intro a A hf₀ g hA hbA hf hg
  let c : Point d := atTime a 0
  let F : MixedRhs d q ℂ := fun y i => affine c (hf₀ i) (A i) y
  let z := mixedInitial q g (0 : Plane d)
  have hc : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have ea (i) := affineTaylor c (hf i c hc) (fun j => hA i j c hc)
    z (arguments 0 (0 : Plane d) z) (by rintro (_|j) <;> rfl) (fun _ => rfl)
  have ha : MixedAnalytic q (0 : Plane d) F g :=
    ⟨hq,fun j l => hg j l _ (Metric.mem_ball_self hR),AnalyticAt.pi fun i => (ea i).1⟩
  obtain ⟨_,⟨v,hv,_⟩,_,back⟩ := complexReduction q 0 F g ha
  obtain ⟨hu,_,ej⟩ := back v hv
  let U := base ha.1 v
  let f := fun i => taylor c (hf₀ i)
  let B := fun i j => taylor c (A i j)
  have he (i) : formalRhs (fun y => F y i) 0 z (jets v) =
      f i + ∑ j, B i j * jets v j := (ea i).2 _ hv.2.1
  have hB (i j) : Majorized (B i j) (geometric _ m ρ) := by
    intro α
    apply le_trans _ (Majorants.geometricLower hm hρ α)
    rw [Finsupp.degree_eq_sum]
    exact estimate c (A i j) ρ m hρ ((hA i j).mono (Metric.closedBall_subset_ball hρR))
      (fun y hy => (hbA i j y (Metric.closedBall_subset_ball hρR hy)).trans
        ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) α
  have ad (j : Lower d q) : AnalyticOnNhd ℂ (data g j) (Metric.ball 0 R) :=
    fun x hx => analyticFold (hg _ _ x hx) _
  have : Finite (Lower d q) := lowerFinite d q
  obtain ⟨b₁,hb₁,hf₁⟩ := familyBound c hρR hf₀ hf
  obtain ⟨b₂,hb₂,hg₂⟩ := familyBound 0 hρR (data g) ad
  let b := b₁ + b₂
  have hb : 0 ≤ b := add_nonneg hb₁ hb₂
  have hfb (i α) : ‖coeff α (f i)‖ ≤ b * coeff α W := by
    apply le_trans _ (lowerBound gw ht htρ hw0 hb α)
    rw [Finsupp.degree_eq_sum]
    exact estimate c _ ρ b hρ ((hf i).mono (Metric.closedBall_subset_ball hρR))
      (fun y hy => (hf₁ i y hy).trans (le_add_of_nonneg_right hb₂)) α
  have hgb := initialBound hv ht htρ gw hw0 hb
    (fun j => (ad j).mono (Metric.closedBall_subset_ball hρR))
    (fun j x hx => (hg₂ j x hx).trans (le_add_of_nonneg_left hb₁))
  have dom := majorize hv he ht hb hmass gs hl hws hdt hdx hB hfb hgb
  have domU (i α) : ‖coeff α (U i)‖ ≤ b * coeff α W :=
    dom ⟨i,⟨0,hq i⟩,0,by simp [hq]⟩ α
  choose u au eu using fun i => realize c hr
    (good r hr ((min_le_left _ _).trans_lt (half_lt_self hp))) (domU i) hb
  refine ⟨fun y i => u i y,fun y hy => AnalyticAt.pi fun i => au i y hy,?_⟩
  refine verify (a := a) (A := A) (f := hf₀) (g := g) (u := u) hr (fun i j => (hA i j).mono (Metric.ball_subset_ball hrR))
    (fun i => (hf i).mono (Metric.ball_subset_ball hrR))
    (fun i l => (hg i l).mono (Metric.ball_subset_ball hrR)) au U eu hu.1 ?_
  intro i
  have e := he i
  rw [show jets v = (fun j => mixedDiff (jetIndex j) (U j.1)) from funext ej] at e
  exact (hu.2.2 i).trans e

end FourVolumes.EQ01.UniformRadius

