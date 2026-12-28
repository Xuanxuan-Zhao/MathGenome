import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.MixedExample
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Padic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DiscreteHensel
import Mathlib.Tactic.NormNum

noncomputable section
namespace JointFoundations.FND03.Mixed
open Valued QuadraticAlgebra
local notation "v" => Padic.addValuation (p := 3)
variable {c : ℚ_[3]}

private lemma three : v 3 = 1 := by
  rw [Padic.addValuation.apply (by norm_num)]
  simp

private lemma two : v 2 = 0 := by
  rw [Padic.addValuation.apply (by norm_num)]
  simp

private lemma parity (a b : WithTop ℤ) (ha : a ≠ ⊤ ∨ b ≠ ⊤) :
    a + a ≠ b + b + 1 := by
  induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe <;>
    simp [← WithTop.coe_add, ← WithTop.coe_one] at * ; omega

private lemma nonsquare (hc : v c = 1) : ¬ IsSquare c := by
  rintro ⟨a,rfl⟩
  rw [AddValuation.map_mul] at hc
  exact parity (v a) 0 (Or.inr (by simp)) (by simpa using hc)

private lemma wnorm (hc : v c = 1) (x : K c) : weight x = v x.norm := by
  rw [norm_def, zero_mul, zero_mul, add_zero, sub_eq_add_neg]
  have h : v (-(c*x.im*x.im)) = v x.im + v x.im + 1 := by
    rw [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_mul, hc]
    ac_rfl
  by_cases hx : x = 0
  · simp [hx, weight]
  have hn : v x.re ≠ ⊤ ∨ v x.im ≠ ⊤ := by
    by_cases hr : x.re = 0
    · have hi : x.im ≠ 0 := fun he => hx (by ext <;> simp [hr, he])
      right
      simp [Padic.addValuation.apply hi]
    left
    simp [Padic.addValuation.apply hr]
  rw [AddValuation.map_add_of_distinct_val, h, AddValuation.map_mul]
  · rfl
  · rw [h, AddValuation.map_mul]
    exact parity _ _ hn

private lemma wmul (hc : v c = 1) (x y : K c) : weight (x*y) = weight x + weight y := by
  simp only [wnorm hc, map_mul, AddValuation.map_mul]

private lemma wadd (x y : K c) : min (weight x) (weight y) ≤ weight (x+y) := by
  have aux (a b : ℚ_[3]) : min (v a + v a) (v b + v b) ≤ v (a+b) + v (a+b) := by
    have h := AddValuation.map_add v a b
    rcases le_total (v a) (v b) with h'|h'
    · rw [min_eq_left h'] at h
      exact min_le_of_left_le (add_le_add h h)
    · rw [min_eq_right h'] at h
      exact min_le_of_right_le (add_le_add h h)
  unfold weight
  rw [re_add, im_add]
  apply le_min
  · exact le_trans (min_le_min (min_le_left _ _) (min_le_left _ _)) (aux _ _)
  · refine le_trans (min_le_min (min_le_right _ _) (min_le_right _ _)) ?_
    rw [min_add_add_right]
    exact add_le_add_left (aux _ _) _

private lemma evenBound (x : K c) (n : ℤ) :
    ↑(n+n) ≤ weight x ↔ (n : WithTop ℤ) ≤ v x.re ∧ (n : WithTop ℤ) ≤ v x.im := by
  rw [weight, le_min_iff]
  apply and_congr
  · generalize v x.re = a
    induction a using WithTop.recTopCoe <;> simp [← WithTop.coe_add] ; omega
  · generalize v x.im = a
    induction a using WithTop.recTopCoe <;> simp [← WithTop.coe_add, ← WithTop.coe_one] ; omega

private lemma bound (x : ℚ_[3]) (n : ℤ) :
    (n : WithTop ℤ) ≤ v x ↔ ‖x‖ ≤ (3 : ℝ)^(-n) := by
  by_cases h : x = 0
  · rw [h, AddValuation.map_zero, _root_.norm_zero]; exact iff_of_true le_top (zpow_pos (by norm_num) _).le
  rw [Padic.addValuation.apply h, WithTop.coe_le_coe, Padic.norm_eq_zpow_neg_valuation h]
  rw [show (↑(3 : ℕ) : ℝ) = 3 by norm_num, zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3), neg_le_neg_iff]

private lemma convergence : complete (c := c) := by
  intro s hs
  have hc (ε : ℝ) (he : 0 < ε) :
      ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        dist (s m).re (s n).re < ε ∧ dist (s m).im (s n).im < ε := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (show (3 : ℝ)⁻¹ < 1 by norm_num)
    obtain ⟨N,hN⟩ := hs ((k : ℤ)+k)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := (evenBound _ (k : ℤ)).mp (hN m n hm hn)
    rw [bound, bound, re_sub, im_sub, zpow_neg, zpow_natCast] at h
    rw [inv_pow] at hk
    rw [dist_eq_norm, dist_eq_norm]
    exact ⟨h.1.trans_lt hk,h.2.trans_lt hk⟩
  have cr : CauchySeq (fun n => (s n).re) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,h⟩ := hc ε he
    exact ⟨N, fun m hm n hn => (h m hm n hn).1⟩
  have ci : CauchySeq (fun n => (s n).im) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,h⟩ := hc ε he
    exact ⟨N, fun m hm n hn => (h m hm n hn).2⟩
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete cr
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete ci
  refine ⟨⟨a,b⟩, fun g => ?_⟩
  let k := max g 0
  have hp : 0 < (3 : ℝ)^(-k) := zpow_pos (by norm_num) _
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp ha _ hp
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hb _ hp
  refine ⟨max M N, fun n hn => le_trans (WithTop.coe_le_coe.mpr
    (show g ≤ k+k by unfold k; omega)) ((evenBound _ k).mpr ?_)⟩
  rw [bound, bound, re_sub, im_sub, ← dist_eq_norm, ← dist_eq_norm]
  exact ⟨(hM n (le_trans (le_max_left _ _) hn)).le,
    (hN n (le_trans (le_max_right _ _) hn)).le⟩

private def W (hc : v c = 1) : AddValuation (K c) (WithTop ℤ) :=
  AddValuation.of weight (by simp [weight]) (by simp [weight]) wadd (wmul hc)

variable [Fact (¬ IsSquare c)]
private def ringOf (hc : v c = 1) := (AddValuation.toValuation (W hc)).valuationSubring

private lemma ord (hc : v c = 1) (x y : K c) :
    Valued.value (ringOf hc) x ≤ Valued.value (ringOf hc) y ↔ weight x ≤ weight y := by
  rw [value_le_iff]
  exact ((AddValuation.toValuation (W hc)).isEquiv_valuation_valuationSubring y x).symm

private lemma groupIso (hc : v c = 1) :
    ∃ e : Valued.Gamma (ringOf hc) ≃+o ℤ,
      ∀ x : K c, WithTop.map e (Valued.value (ringOf hc) x) = weight x := by
  let A := ringOf hc
  have rep (a : Valued.Gamma A) : ∃ z : ℤ, ∀ x : K c, Valued.value A x = ↑a → weight x = ↑z := by
    obtain ⟨u,rfl⟩ := finiteValue_surjective A a
    have hu : weight (u : K c) ≠ ⊤ :=
      (Valuation.ne_zero_iff (AddValuation.toValuation (W hc))).mpr u.ne_zero
    refine ⟨_, fun x hx => Eq.trans ?_ (WithTop.coe_untop _ hu).symm⟩
    rw [← value_unit] at hx
    exact le_antisymm ((ord hc _ _).mp hx.le) ((ord hc _ _).mp hx.ge)
  choose g hg using rep
  have go (a b : Valued.Gamma A) : g a ≤ g b ↔ a ≤ b := by
    obtain ⟨u,rfl⟩ := finiteValue_surjective A a
    obtain ⟨t,rfl⟩ := finiteValue_surjective A b
    rw [← WithTop.coe_le_coe, ← hg _ _ (value_unit A u), ← hg _ _ (value_unit A t),
      ← ord hc, value_unit, value_unit, WithTop.coe_le_coe]
  let f : Valued.Gamma A →+ ℤ := AddMonoidHom.mk' g (by
    intro a b
    obtain ⟨u,rfl⟩ := finiteValue_surjective A a
    obtain ⟨t,rfl⟩ := finiteValue_surjective A b
    rw [← finiteValue_mul, ← WithTop.coe_eq_coe, WithTop.coe_add,
      ← hg _ _ (value_unit A (u*t)), ← hg _ _ (value_unit A u), ← hg _ _ (value_unit A t),
      Units.val_mul, wmul hc])
  have hw : weight (⟨0,1⟩ : K c) = 1 := by simp [weight]
  have hn : (⟨0,1⟩ : K c) ≠ 0 := by intro h; exact one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : ℚ_[3]) = 0)
  let a := Valued.finiteValue A (Units.mk0 _ hn)
  have ha : f a = 1 := by
    apply WithTop.coe_eq_coe.mp
    exact (hg a _ (value_unit A (Units.mk0 _ hn))).symm.trans hw
  have bij : Function.Bijective f := by
    refine ⟨fun x y h => le_antisymm ((go x y).mp h.le) ((go y x).mp h.ge), fun n => ⟨n • a, ?_⟩⟩
    rw [map_zsmul, ha, zsmul_eq_mul, Int.cast_id, mul_one]
  let e : Valued.Gamma A ≃+o ℤ := { AddEquiv.ofBijective f bij with map_le_map_iff' := go _ _ }
  refine ⟨e, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, weight]
  let u := Units.mk0 x hx
  change WithTop.map e (Valued.value A u) = weight (u : K c)
  rw [value_unit, WithTop.map_coe]
  exact (hg _ _ (value_unit A u)).symm

private lemma hensel (hc : v c = 1) (e : Valued.Gamma (ringOf hc) ≃+o ℤ)
    (he : ∀ x : K c, WithTop.map e (Valued.value (ringOf hc) x) = weight x) :
    Henselian (ringOf hc) := by
  let A := ringOf hc
  have transfer (g : Valued.Gamma A) (x : K c) :
      ↑g ≤ Valued.value A x ↔ ↑(e g) ≤ weight x := by
    rw [← he]
    change _ ↔ _ ≤ WithTop.map e (Valued.value A x)
    generalize Valued.value A x = z
    induction z using WithTop.recTopCoe <;> simp
  apply discreteHensel A e
  intro s hs
  obtain ⟨x,hx⟩ := convergence (c := c) s (by
    intro z
    obtain ⟨g,rfl⟩ := e.surjective z
    obtain ⟨N,hN⟩ := hs g
    exact ⟨N, fun m n hm hn => (transfer g _).mp (hN m n hm hn)⟩)
  refine ⟨x, fun g => ?_⟩
  simp only [transfer]
  exact hx (e g)

private lemma integral (hc : v c = 1) (x : K c) :
    x ∈ ringOf hc ↔ ‖x.re‖ ≤ 1 ∧ ‖x.im‖ ≤ 1 := by
  change 0 ≤ weight x ↔ _
  simpa [bound] using ((evenBound x 0).trans (and_congr (bound x.re 0) (bound x.im 0)))

private lemma residueIso (hc : v c = 1) :
    Nonempty (Valued.Residue (ringOf hc) ≃+* ZMod 3) := by
  let A := ringOf hc
  let f := algebraMap ℚ_[3] (K c)
  have mem (a : ℚ_[3]) : a ∈ PAdic.integers 3 ↔ f a ∈ A := by
    change ‖a‖ ≤ 1 ↔ _
    rw [integral]
    simp [f]
  have emb : Valued.IsValuedEmbedding (PAdic.integers 3) A f := by
    intro a b
    by_cases ha : a = 0
    · rw [ha, map_zero, zero_divides_iff, zero_divides_iff, map_eq_zero_iff f f.injective]
    rw [divides_iff_div_mem ha, divides_iff_div_mem ((map_ne_zero_iff f f.injective).mpr ha),
      mem, map_div₀]
  have sur : Function.Surjective (Valued.residueMap emb) := by
    intro z
    obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective z
    have h := (integral hc x).mp x.property
    let a := (x : K c).re
    let t : A := ⟨f a, (mem a).mp h.1⟩
    refine ⟨Valued.residue (PAdic.integers 3) a, ?_⟩
    rw [residueMap_residue, ← residue_integral]
    apply (residue_eq_iff A t x).mpr
    rw [← value_one A, lt_iff_not_ge, ord]
    have hi : 0 ≤ v (x : K c).im := by simpa using (bound _ 0).mpr (by simpa using h.2 : ‖(x : K c).im‖ ≤ (3 : ℝ)^(-(0:ℤ)))
    change ¬weight (f a - (x : K c)) ≤ weight (1 : K c)
    simp [weight,f,a]
    exact lt_of_lt_of_le (show (0 : WithTop ℤ) < 1 by simp) (le_add_of_nonneg_left (add_nonneg hi hi))
  exact ⟨(RingEquiv.ofBijective _ ⟨(Valued.residueMap emb).injective,sur⟩).symm.trans
    (PAdic.reduction 3)⟩

private lemma thetaSq (c : ℚ_[3]) : (⟨0,1⟩ : K c)^2 = algebraMap ℚ_[3] (K c) c := by
  ext <;> simp [pow_two]

private lemma separate (hc : v c = 1) (h : c = 3 ∨ c = 6) :
    (∃ x : K c, x^2 = 3) ↔ c = 3 := by
  constructor
  · rintro ⟨x,hx⟩
    rcases h with h|h
    · exact h
    exfalso
    let y := (⟨0,1⟩ : K c) / x
    have hy : y^2 = 2 := by
      unfold y
      rw [div_pow, hx, thetaSq, show algebraMap ℚ_[3] (K c) c = 6 by simpa only [map_ofNat] using congrArg (algebraMap ℚ_[3] (K c)) h]
      norm_num
    let A := ringOf hc
    have hi : y ∈ A := by
      rw [← A.valuation_le_one_iff]
      by_contra! hn
      have hl : 1 < A.valuation (y^2) := by
        rw [map_pow, pow_two]
        exact one_lt_mul_of_lt_of_le hn hn.le
      rw [hy] at hl
      exact hl.not_ge ((A.valuation_le_one_iff _).mpr (by
        simp))
    let t : A := ⟨y,hi⟩
    have ht : t^2 = 2 := by
      apply Subtype.ext
      change A.subtype (t^2) = A.subtype 2
      rw [map_pow, map_ofNat]
      exact hy
    obtain ⟨r⟩ := residueIso hc
    have hr := congrArg (fun z : A => r (IsLocalRing.residue A z)) ht
    simp only [map_pow, map_ofNat] at hr
    exact (show ∀ z : ZMod 3, z^2 ≠ 2 by decide) _ hr
  · intro h
    refine ⟨⟨0,1⟩, ?_⟩
    rw [thetaSq, show algebraMap ℚ_[3] (K c) c = 3 by simpa only [map_ofNat] using congrArg (algebraMap ℚ_[3] (K c)) h]

theorem mixedExample : exampleLaw := by
  intro c h
  have hc : v c = 1 := by
    rcases h with rfl|rfl
    · exact three
    rw [show (6 : ℚ_[3]) = 2*3 by norm_num, AddValuation.map_mul, two, three, zero_add]
  let hn : Fact (¬ IsSquare c) := ⟨nonsquare hc⟩
  obtain ⟨e,he⟩ := groupIso hc
  refine ⟨hn, ringOf hc, e, he, wmul hc, wadd, ?_, convergence, hensel hc e he,
    residueIso hc, inferInstance, separate hc h⟩
  simp [weight, one_add_one_eq_two]

end JointFoundations.FND03.Mixed
