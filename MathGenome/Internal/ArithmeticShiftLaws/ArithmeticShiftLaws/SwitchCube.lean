import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SwitchLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SwitchCube
import Mathlib.Analysis.MeanInequalities

open scoped ENNReal BigOperators
namespace ArithmeticShiftLaws.SwitchCube

open Classical
noncomputable section

abbrev cubeVertex := @SwitchCubeSpec.cubeVertex

private def average {A : Type*} (w f : A → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, w x * f x

private def indicator (p : Prop) : ℝ≥0∞ := if p then 1 else 0

private theorem indicator_and (p q : Prop) :
    indicator (p ∧ q) = indicator p * indicator q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [indicator, hp, hq]

private def joint {A B : Type*} (w : A → ℝ≥0∞) (v : A → B → ℝ≥0∞) :
    A × B → ℝ≥0∞ := fun z => w z.1 * v z.1 z.2

private theorem average_joint {A B : Type*} (w : A → ℝ≥0∞) (v : A → B → ℝ≥0∞)
    (f : A × B → ℝ≥0∞) :
    average (joint w v) f = average w (fun a => average (v a) (fun b => f (a, b))) := by
  unfold average joint
  rw [ENNReal.tsum_prod']
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]

private theorem joint_total {A B : Type*} {w : A → ℝ≥0∞} {v : A → B → ℝ≥0∞}
    (hw : ∑' a, w a = 1) (hv : ∀ a, ∑' b, v a b = 1) : ∑' z, joint w v z = 1 := by
  simp only [joint, ENNReal.tsum_prod', ENNReal.tsum_mul_left, hv, mul_one, hw]

/-- Jensen for the square, by finite weighted Hölder and passage to the sum. -/
private theorem sq_average_le {A : Type*} (w f : A → ℝ≥0∞) (hw : ∑' a, w a = 1) :
    (average w f)^2 ≤ average w (fun a => (f a)^2) := by
  have hs (s : Finset A) :
      (∑ a ∈ s, w a * f a) ≤ (average w (fun a => (f a)^2)) ^ ((2 : ℝ)⁻¹) := by
    have h := ENNReal.inner_le_weight_mul_Lp_of_nonneg s (p := 2) (by norm_num) w f
    rw [show (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num] at h
    have hw' : ∑ a ∈ s, w a ≤ 1 := hw ▸ ENNReal.sum_le_tsum s
    have hf' : (∑ a ∈ s, w a * f a ^ (2 : ℝ)) ≤ ∑' a, w a * f a ^ (2 : ℝ) :=
      ENNReal.sum_le_tsum s
    have h' := h.trans (mul_le_mul' (ENNReal.rpow_le_rpow hw' (by norm_num : 0 ≤ (2 : ℝ)⁻¹))
      (ENNReal.rpow_le_rpow hf' (by norm_num : 0 ≤ (2 : ℝ)⁻¹)))
    simpa only [average, ENNReal.one_rpow, one_mul, ← ENNReal.rpow_natCast, Nat.cast_ofNat] using h'
  have h := ENNReal.rpow_le_rpow (show average w f ≤ _ from by
    unfold average
    exact ENNReal.summable.tsum_le_of_sum_le hs) (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h
  simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat] using h

private def vectorWeight {A : Type*} {k : ℕ} (p : Fin k → A → ℝ≥0∞)
    (x : Fin k → A) : ℝ≥0∞ := ∏ i, p i (x i)

private theorem average_vector_succ {A : Type*} {k : ℕ} (p : Fin (k+1) → A → ℝ≥0∞)
    (f : (Fin (k+1) → A) → ℝ≥0∞) :
    average (vectorWeight p) f =
      average (p 0) (fun a => average (vectorWeight fun i : Fin k => p i.succ)
        (fun x => f (Fin.cons a x))) := by
  unfold average
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => A).tsum_eq, ENNReal.tsum_prod']
  simp only [Fin.consEquiv_apply, vectorWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  rfl

private theorem average_swap {A B : Type*} (w : A → ℝ≥0∞) (v : B → ℝ≥0∞)
    (f : A → B → ℝ≥0∞) :
    average w (fun a => average v (f a)) =
      average v (fun b => average w (fun a => f a b)) := by
  unfold average
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ac_rfl

open private tsum_coordinate_product from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BinExperiment

private theorem vector_total {k : ℕ} (p : Fin k → ℕ → ℝ≥0∞)
    (hp : ∀ i, ∑' a, p i a = 1) : ∑' x, vectorWeight p x = 1 := by
  simp only [vectorWeight, tsum_coordinate_product, hp, Finset.prod_const_one]

private def pairWeight {A : Type*} (p : A → ℝ≥0∞) : A × A → ℝ≥0∞ :=
  joint p fun _ => p

private theorem square_event {A : Type*} (p : A → ℝ≥0∞) (F : A → Prop) :
    average (pairWeight p) (fun ab => indicator (F ab.1 ∧ F ab.2)) =
      (average p fun a => indicator (F a)) ^ 2 := by
  rw [pairWeight, average_joint, pow_two]
  simp only [average]
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun b => by rw [indicator_and]; ac_rfl

private def vertex {k : ℕ} (x : Fin k → ℕ × ℕ) (e : Fin k → Bool) (i : Fin k) : ℕ :=
  if e i then (x i).2 else (x i).1

private theorem all_vertices_cons {k : ℕ} (F : (Fin (k+1) → ℕ) → Prop)
    (ab : ℕ × ℕ) (x : Fin k → ℕ × ℕ) :
    (∀ e, F (vertex (Fin.cons ab x) e)) ↔
      ∀ e, F (Fin.cons ab.1 (vertex x e)) ∧ F (Fin.cons ab.2 (vertex x e)) := by
  have he (b : Bool) (e : Fin k → Bool) :
      vertex (Fin.cons ab x) (Fin.cons b e) =
        Fin.cons (if b then ab.2 else ab.1) (vertex x e) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [vertex]
  constructor
  · intro h e
    exact ⟨by simpa [he] using h (Fin.cons false e), by simpa [he] using h (Fin.cons true e)⟩
  · intro h e
    refine Fin.consCases (fun b e => ?_) e
    cases b
    · simpa [he] using (h e).1
    · simpa [he] using (h e).2

private theorem cube_bound (k : ℕ) {C : Type} (w : C → ℝ≥0∞)
    (p : C → Fin k → ℕ → ℝ≥0∞) (F : C → (Fin k → ℕ) → Prop)
    (hw : ∑' c, w c = 1) (hp : ∀ c i, ∑' a, p c i a = 1) :
    (average w (fun c => average (vectorWeight (p c)) (fun x => indicator (F c x)))) ^ (2 ^ k) ≤
      average w (fun c => average (vectorWeight fun i => pairWeight (p c i))
        (fun x => indicator (∀ e, F c (vertex x e)))) := by
  induction k generalizing C with
  | zero =>
    let x₀ : Fin 0 → ℕ := fun _ => 0
    have hx (c : C) (x : Fin 0 → ℕ) : F c x = F c x₀ := by
      rw [Subsingleton.elim x x₀]
    simp [average, vectorWeight, hx, tsum_fintype]
  | succ k ih =>
    let v (c : C) := vectorWeight (fun i : Fin k => p c i.succ)
    let q (c : C) := pairWeight (p c 0)
    let G (c : C) (ab : ℕ × ℕ) (x : Fin k → ℕ) :=
      F c (Fin.cons ab.1 x) ∧ F c (Fin.cons ab.2 x)
    let f (z : C × (Fin k → ℕ)) :=
      average (p z.1 0) (fun a => indicator (F z.1 (Fin.cons a z.2)))
    have hfirst :
        average w (fun c => average (vectorWeight (p c)) (fun x => indicator (F c x))) =
          average (joint w v) f := by
      simp only [average_vector_succ, average_joint, v, f]
      simp_rw [average_swap (p _ 0)]
    -- With the common data and tail fixed, the two head tests have squared mean.
    have hsecond :
        average (joint w v) (fun z => (f z)^2) =
          average (joint w q) (fun z => average (v z.1)
            (fun x => indicator (G z.1 z.2 x))) := by
      simp only [average_joint, f, G, q]
      simp_rw [← square_event, average_swap (v _)]
    -- For the remaining induction the head pair is part of the common data.
    have hlast :
        average (joint w q)
            (fun z => average (vectorWeight fun i : Fin k => pairWeight (p z.1 i.succ))
              (fun x => indicator (∀ e, G z.1 z.2 (vertex x e)))) =
          average w (fun c => average (vectorWeight fun i => pairWeight (p c i))
            (fun x => indicator (∀ e, F c (vertex x e)))) := by
      simp only [average_joint, average_vector_succ, q, G, all_vertices_cons]
    have hq : ∀ c, ∑' ab, q c ab = 1 := fun c => joint_total (hp c 0) (fun _ => hp c 0)
    have hv : ∀ c, ∑' x, v c x = 1 := fun c => vector_total _ (fun i => hp c i.succ)
    calc
      _ = ((average (joint w v) f)^2) ^ (2 ^ k) := by
        rw [hfirst, ← pow_mul, pow_succ, Nat.mul_comm (2 ^ k) 2]
      _ ≤ (average (joint w q) (fun z => average (v z.1)
          (fun x => indicator (G z.1 z.2 x)))) ^ (2 ^ k) :=
        pow_le_pow_left' ((sq_average_le _ _ (joint_total hw hv)).trans_eq hsecond) _
      _ ≤ _ := (ih (joint w q) (fun z i => p z.1 i.succ) (fun z => G z.1 z.2)
        (joint_total hw hq) (fun z i => hp z.1 i.succ)).trans_eq hlast

open SwitchLawSpec BinExperimentSpec

private def pairedVectors (k : ℕ) :
    (Fin k → ℕ × ℕ) ≃ (Fin k → ℕ) × (Fin k → ℕ) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv x := by funext i; exact Prod.eta _
  right_inv _ := rfl

private def pairedSample (k : ℕ) :
    ((ℕ × (Fin k → ℤ)) × (Fin k → ℕ × ℕ)) ≃
      (SwitchSample k × (Fin k → ℕ)) :=
  ((Equiv.refl _).prodCongr (pairedVectors k)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodAssoc _ _ _).prodCongr (Equiv.refl _)))

theorem switchCube : SwitchCubeSpec.switchCubeStatement := by
  intro k N α β ε P Q w hN hε hαβ hP hs hw hbad E hE hcard T
  obtain ⟨hT, hγ⟩ := SwitchLaw.switchEvent N α β ε P Q w hN hε hαβ hP hs hw hbad E hE hcard
  obtain ⟨law, doubled, hlaw, hdoubled, hmarg⟩ := SwitchLaw.switchLaws N β P Q w hs hw hT
  refine ⟨law, doubled, hlaw, hdoubled, hmarg, ?_⟩
  let C := ℕ × (Fin k → ℤ)
  let ρ (c : C) := switchBinMass N β P Q w c.1 c.2 / T
  let p (c : C) (i : Fin k) := binConditional (Q i) w (c.2 i)
  let F (c : C) (m : Fin k → ℕ) := switchInteger (c.1, c.2, m) ∈ E
  let sample := Equiv.prodAssoc ℕ (Fin k → ℤ) (Fin k → ℕ)
  have hp (c : C) (i : Fin k) : ∑' a, p c i a = 1 := by
    have hQ : CoreSpec.IsPrimeSet (Q i) := fun a ha => hs.1 a ((hs.2.1 a).2 ⟨i, ha⟩)
    exact (ArithmeticShiftLaws.binLaw (Q i) w hQ hw).2.1 (c.2 i)
  have hl (c : C) (m : Fin k → ℕ) : law (c.1, c.2, m) = ρ c * vectorWeight (p c) m := by
    rw [hlaw, (SwitchLaw.switchConditionals N β P Q w hs hw c.1 c.2 m m).1]
    unfold ρ vectorWeight p
    simp only [div_eq_mul_inv]
    ac_rfl
  have hρ : ∑' c, ρ c = 1 := by
    have h := law.tsum_coe
    rw [← sample.tsum_eq, ENNReal.tsum_prod'] at h
    change (∑' c : C, ∑' m : Fin k → ℕ, law (c.1, c.2, m)) = 1 at h
    simpa only [hl, ENNReal.tsum_mul_left, vector_total _ (hp _), mul_one] using h
  have hbase :
      ENNReal.ofReal (Real.exp (-4 * (k : ℝ)) * ε / 2) ≤
        average ρ (fun c => average (vectorWeight (p c)) (fun m => indicator (F c m))) := by
    refine hγ.trans_eq ?_
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    trans ∑' x, if switchInteger x ∈ E then law x else 0
    · apply tsum_congr
      intro x
      by_cases hx : switchInteger x ∈ E <;> simp [hx, hlaw, div_eq_mul_inv]
    · rw [← sample.tsum_eq, ENNReal.tsum_prod']
      change (∑' c : C, ∑' m : Fin k → ℕ, if F c m then law (c.1, c.2, m) else 0) = _
      unfold average
      simp_rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun c => tsum_congr fun m => ?_
      by_cases hm : F c m <;> simp [hm, hl, indicator]
  have hd (c : C) (x : Fin k → ℕ × ℕ) :
      doubled ((c.1, c.2, fun i => (x i).1), fun i => (x i).2) =
        ρ c * vectorWeight (fun i => pairWeight (p c i)) x := by
    rw [hdoubled, (SwitchLaw.switchConditionals N β P Q w hs hw c.1 c.2
      (fun i => (x i).1) (fun i => (x i).2)).2]
    unfold ρ vectorWeight p pairWeight joint
    simp only [Finset.prod_mul_distrib, div_eq_mul_inv]
    ac_rfl
  refine (pow_le_pow_left' hbase _).trans ((cube_bound k ρ p F hρ hp).trans_eq ?_)
  rw [← (pairedSample k).tsum_eq, ENNReal.tsum_prod']
  change _ = ∑' c : C, ∑' x : Fin k → ℕ × ℕ,
    if ∀ e, F c (vertex x e) then doubled ((c.1, c.2, fun i => (x i).1), fun i => (x i).2)
    else 0
  unfold average
  simp_rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun c => tsum_congr fun x => ?_
  by_cases hx : ∀ e, F c (vertex x e) <;> simp [hx, hd, indicator]

end
end ArithmeticShiftLaws.SwitchCube
