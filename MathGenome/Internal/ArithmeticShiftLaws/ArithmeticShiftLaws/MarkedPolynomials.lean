import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MarkedPolynomials
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MarkTests
import Mathlib.Algebra.MvPolynomial.CommRing

open Filter Finset MvPolynomial
open scoped BigOperators

namespace ArithmeticShiftLaws.MarkedPolynomials

open CoreSpec MarkTables MarkedPolynomialsSpec

noncomputable section

private theorem markedPrimes_prime {a d : ℕ} (F : Row a d) (N : ℕ) :
    IsPrimeSet (markedPrimes F N) := by
  classical
  intro p hp
  exact (mem_filter.mp hp).2.1

private theorem markedPrimes_iff {a d N p : ℕ} (F : Row a d) :
    p ∈ markedPrimes F N ↔ p ≤ N ∧ p.Prime ∧ (p ∈ F.E ∨ F.z p ≠ 0) := by
  classical
  simp [markedPrimes]

theorem reconstruction : reconstructionStatement := by
  classical
  intro a d N F w n hn
  let Q := markedPrimes F N
  let h : (active N Q n).card = (active N Q n).card := rfl
  let s := n.primeFactors.filter (fun p => p ∈ F.E ∨ F.z p ≠ 0)
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  have hQ := markedPrimes_prime F N
  have he (j : Fin (active N Q n).card) :
      primeExponent (ordered h j).val.1 n = (ordered h j).val.2 :=
    mem_active_iff.mp (ordered_mem h j)
  have hsum : (∑ p ∈ s, contribution F p (primeExponent p n)) =
      ∑ j, contribution F (ordered h j).val.1 (ordered h j).val.2 := by
    symm
    refine sum_bij (fun j _ => (ordered h j).val.1) ?_ ?_ ?_ ?_
    · intro j _
      obtain ⟨hp, hk, _⟩ := (mem_labels_iff hQ).mp (ordered h j).property
      obtain ⟨_, hprime, hs⟩ := (markedPrimes_iff F).mp hp
      have hd : (ordered h j).val.1 ∣ n := by
        simpa using (hprime.pow_dvd_iff_le_factorization (k := 1) hn0).mpr
          (show 1 ≤ n.factorization (ordered h j).val.1 by
            change 1 ≤ primeExponent (ordered h j).val.1 n
            rw [he j]
            exact hk)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hd, hn0⟩, hs⟩
    · intro i _ j _ hij
      exact ordered_prime_injective h hij
    · intro p hp
      obtain ⟨hpn, hs⟩ := mem_filter.mp hp
      obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hpn
      have hpQ : p ∈ Q := (markedPrimes_iff F).mpr
        ⟨(Nat.le_of_dvd (by omega : 0 < n) hd).trans hnN, hprime, hs⟩
      have hk : 0 < primeExponent p n := by
        change 1 ≤ n.factorization p
        simpa using
          (hprime.pow_dvd_iff_le_factorization (k := 1) hn0).mp (by simpa using hd)
      have hd' : p ^ primeExponent p n ∣ n :=
        (hprime.pow_dvd_iff_le_factorization hn0).mpr le_rfl
      let q : Label N Q := ⟨(p, primeExponent p n), (mem_labels_iff hQ).mpr
        ⟨hpQ, hk, (Nat.le_of_dvd (by omega : 0 < n) hd').trans hnN⟩⟩
      obtain ⟨j, hj⟩ := exists_ordered_eq h (b := q) (mem_active_iff.mpr rfl)
      exact ⟨j, mem_univ _, congrArg (fun q : Label N Q => q.val.1) hj⟩
    · intro j _
      rw [he j]
  have hval : reconstructed F w n = F.J (F.b + w) +
      ∑ j, contribution F (ordered h j).val.1 (ordered h j).val.2 := by
    unfold reconstructed
    rw [hsum]
  constructor
  · simpa [marks] using hval
  · simp only [observation, hval, markedValue, Pi.add_apply, Finset.sum_apply,
      Function.comp_apply, marks, Fin.snoc_castSucc, Fin.snoc_last]
    congr 1
    rw [map_add, map_sum, Real.exp_add, Real.exp_sum]

private theorem polynomial_component {a k : ℕ} (t : (Fin a → ℝ) →ₗ[ℝ] ℝ)
    (P : MvPolynomial (Fin a) ℂ) (c : Fin a → ℝ) (f : ℂ →ₗ[ℝ] ℝ) :
    ∃ H : MvPolynomial (Fin k × Fin (a + 1)) ℝ,
      H.totalDegree ≤ P.totalDegree + k ∧
      ∀ x : Fin k → PartitionPacking.Point (a + 1),
        H.eval (fun i => x i.1 i.2) = f (markedValue t P c x) := by
  classical
  let affine (i : Fin a) : MvPolynomial (Fin k × Fin (a + 1)) ℝ :=
    C (c i) + ∑ j : Fin k, X (j, i.castSucc)
  let expFactor : MvPolynomial (Fin k × Fin (a + 1)) ℝ :=
    C (Real.exp (t c)) * ∏ j : Fin k, X (j, Fin.last a)
  let part (m : Fin a →₀ ℕ) : MvPolynomial (Fin k × Fin (a + 1)) ℝ :=
    C (f (P.coeff m)) * ∏ i, affine i ^ m i
  refine ⟨expFactor * ∑ m ∈ P.support, part m, ?_, ?_⟩
  · have ha (i : Fin a) : (affine i).totalDegree ≤ 1 := by
      apply (totalDegree_add _ _).trans
      rw [totalDegree_C, zero_max]
      exact totalDegree_finsetSum_le (by simp)
    have he : expFactor.totalDegree ≤ k := by
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      exact (totalDegree_finsetProd _ _).trans (by simp)
    have hp (m : Fin a →₀ ℕ) (hm : m ∈ P.support) : (part m).totalDegree ≤ P.totalDegree := by
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      calc
        _ ≤ ∑ i, (affine i ^ m i).totalDegree := totalDegree_finsetProd _ _
        _ ≤ ∑ i, m i := sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (ha i))
        _ ≤ P.totalDegree := by
          rw [← Finsupp.sum_fintype m (fun _ e => e) (by simp)]
          exact Finset.le_sup (f := fun m : Fin a →₀ ℕ => m.sum fun _ e => e) hm
    exact (totalDegree_mul _ _).trans
      ((add_le_add he (totalDegree_finsetSum_le hp)).trans_eq (add_comm _ _))
  · intro x
    let y (i : Fin a) := c i + ∑ j, x j i.castSucc
    have hf (r : ℝ) (z : ℂ) : f ((r : ℂ) * z) = r * f z := by
      change f ((algebraMap ℝ ℂ) r * z) = r * f z
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    have hprod (m : Fin a →₀ ℕ) :
        (∏ i, (↑(y i) : ℂ) ^ m i) = (↑(∏ i, y i ^ m i) : ℂ) := by
      push_cast
      rfl
    change _ = f ((↑(Real.exp (t c) * ∏ j, x j (Fin.last a)) : ℂ) *
      MvPolynomial.eval (fun i => (y i : ℂ)) P)
    rw [hf, MvPolynomial.eval_eq' (fun i => (y i : ℂ)) P, map_sum]
    simp only [map_mul, map_sum, map_prod, map_pow, eval_C, eval_X, part, affine, expFactor, map_add]
    congr 1
    apply sum_congr rfl
    intro m _
    rw [hprod m, mul_comm (P.coeff m), hf, mul_comm]

private theorem markedValue_perm {a k : ℕ} (t : (Fin a → ℝ) →ₗ[ℝ] ℝ)
    (P : MvPolynomial (Fin a) ℂ) (c : Fin a → ℝ)
    (x : Fin k → PartitionPacking.Point (a + 1)) (σ : Equiv.Perm (Fin k)) :
    markedValue t P c (x ∘ σ) = markedValue t P c x := by
  have harg (i : Fin a) : (∑ j, x (σ j) i.castSucc) = ∑ j, x j i.castSucc :=
    Equiv.sum_comp σ (fun j => x j i.castSucc)
  simp only [markedValue, Function.comp_apply, harg,
    Equiv.prod_comp σ (fun j => x j (Fin.last a))]

theorem symmetricPolynomials : symmetricPolynomialsStatement := by
  intro a k t P c
  obtain ⟨re, hr, hre⟩ := polynomial_component (k := k) t P c Complex.reLm
  obtain ⟨im, hi, him⟩ := polynomial_component (k := k) t P c Complex.imLm
  refine ⟨re, im, hr, hi, fun x => ⟨hre x, him x⟩, ?_⟩
  intro x σ
  have h := markedValue_perm t P c x σ
  exact ⟨(hre (x ∘ σ)).trans ((congrArg Complex.reLm h).trans (hre x).symm),
    (him (x ∘ σ)).trans ((congrArg Complex.imLm h).trans (him x).symm)⟩

/-- The four signed distances in the real and imaginary coordinates of an open box. -/
private def boxTests (center : ℂ) (radius : ℝ) (z : ℂ) : Fin 4 → ℝ :=
  ![z.re - (center.re - radius), center.re + radius - z.re,
    z.im - (center.im - radius), center.im + radius - z.im]

private theorem boxTests_iff (c z : ℂ) (r : ℝ) :
    (∀ i, 0 < boxTests c r z i) ↔ |(z - c).re| < r ∧ |(z - c).im| < r := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Complex.sub_re, Complex.sub_im, abs_lt]
  change (0 < z.re - (c.re - r) ∧ 0 < c.re + r - z.re ∧
    0 < z.im - (c.im - r) ∧ 0 < c.im + r - z.im) ↔ _
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem compactBoxes {φ : ℂ → ℂ} (hφ : Continuous φ) (hK : HasCompactSupport φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset ℂ) (r : ℂ → ℝ),
      (∀ z, φ z ≠ 0 → ∃ c ∈ S, ∀ i, 0 < boxTests c (r c) z i) ∧
      (∀ c z, (∀ i, 0 < boxTests c (r c) z i) → ‖φ z - φ c‖ ≤ δ) := by
  classical
  have hlocal (c : ℂ) : ∃ ρ > 0, ∀ z, dist z c < ρ → dist (φ z) (φ c) < δ :=
    Metric.continuousAt_iff.mp (hφ.continuousAt (x := c)) δ hδ
  choose ρ hρ hclose using hlocal
  let r (c : ℂ) := ρ c / 2
  let U (c : ℂ) := {z : ℂ | ∀ i, 0 < boxTests c (r c) z i}
  have hU (c : ℂ) : IsOpen (U c) := by
    have he : U c = ⋂ i : Fin 4, {z | 0 < boxTests c (r c) z i} := by
      ext z
      simp [U]
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    fin_cases i <;> simp [boxTests] <;> fun_prop
  have hself (c : ℂ) : c ∈ U c := by
    change ∀ i, 0 < boxTests c (r c) c i
    rw [boxTests_iff]
    have := hρ c
    simp only [sub_self, Complex.zero_re, Complex.zero_im, abs_zero, and_self, r]
    linarith
  have hcover : tsupport φ ⊆ ⋃ c, U c := fun z _ => Set.mem_iUnion.mpr ⟨z, hself z⟩
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU hcover
  refine ⟨S, r, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ tsupport φ := subset_closure hz
    simpa [U] using hS hz'
  · intro c z hz
    obtain ⟨hr, hi⟩ := (boxTests_iff c z (r c)).mp hz
    have hdist : dist z c < ρ c := by
      rw [dist_eq_norm]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by dsimp [r] at *; linarith)
    exact (by simpa [dist_eq_norm] using (hclose c z hdist).le)

private def boxPolynomials {ι : Type*}
    (c : ℂ) (r : ℝ) (re im : MvPolynomial ι ℝ) : Fin 4 → MvPolynomial ι ℝ :=
  ![re - C (c.re - r), C (c.re + r) - re, im - C (c.im - r), C (c.im + r) - im]

private theorem eval_boxPolynomials {ι : Type*} (c z : ℂ) (r : ℝ)
    (re im : MvPolynomial ι ℝ) (x : ι → ℝ) (hre : re.eval x = z.re) (him : im.eval x = z.im)
    (i : Fin 4) : (boxPolynomials c r re im i).eval x = boxTests c r z i := by
  fin_cases i <;> simp [boxPolynomials, boxTests, hre, him]

private theorem degree_boxPolynomials {ι : Type*} (c : ℂ) (r : ℝ)
    (re im : MvPolynomial ι ℝ) {D : ℕ} (hre : re.totalDegree ≤ D) (him : im.totalDegree ≤ D)
    (i : Fin 4) : (boxPolynomials c r re im i).totalDegree ≤ D := by
  have hright (P : MvPolynomial ι ℝ) (s : ℝ) (hP : P.totalDegree ≤ D) :
      (P - C s).totalDegree ≤ D :=
    (totalDegree_sub _ _).trans (by simpa only [totalDegree_C, _root_.max_zero] using hP)
  have hleft (P : MvPolynomial ι ℝ) (s : ℝ) (hP : P.totalDegree ≤ D) :
      (C s - P).totalDegree ≤ D :=
    (totalDegree_sub _ _).trans (by simpa only [totalDegree_C, zero_max] using hP)
  fin_cases i
  · exact hright re (c.re - r) hre
  · exact hleft re (c.re + r) hre
  · exact hright im (c.im - r) him
  · exact hleft im (c.im + r) him

private theorem positive_sign_iff (x : ℝ) :
    (AffineSignCount.threeWaySign x).2 = true ↔ 0 < x := by
  simp [AffineSignCount.threeWaySign, AffineSignCount.positiveSign]

private def boxSigns (S : Finset ℂ) (radius : ℂ → ℝ)
    (e : (↥S × Fin 4) ≃ Fin r) (z : ℂ) (i : Fin r) : Bool × Bool :=
  AffineSignCount.threeWaySign
    (boxTests (e.symm i).1.val (radius (e.symm i).1.val) z (e.symm i).2)

private theorem boxTestFamily {a d D L N r : ℕ} (F : Row a d)
    (hP : F.P.totalDegree ≤ D) (w : Fin L → Fin d → ℝ) (S : Finset ℂ)
    (radius : ℂ → ℝ) (e : (↥S × Fin 4) ≃ Fin r) (decode : (Fin r → Bool × Bool) → ℂ) :
    Nonempty (MarkTestsSpec.TestFamily N (markedPrimes F N) (a + 1) L (fun _ => r)
      (fun k => D + k) (fun l n => decode (boxSigns S radius e (observation F (w l) n)))) := by
  classical
  have hpoly (k : ℕ) (l : Fin L) :=
    symmetricPolynomials (a := a) (k := k) F.t F.P (F.J (F.b + w l))
  choose re im hre him hval _ using hpoly
  let p (k : ℕ) (l : Fin L) (i : Fin r) :=
    boxPolynomials (e.symm i).1.val (radius (e.symm i).1.val)
      (re k l) (im k l) (e.symm i).2
  have hp_eval (k : ℕ) (l : Fin L) (x : Fin k → PartitionPacking.Point (a + 1)) :
      evaluate (p k l) decode x =
        decode (boxSigns S radius e (markedValue F.t F.P (F.J (F.b + w l)) x)) := by
    have heq : (fun i => AffineSignCount.threeWaySign ((p k l i).eval (fun ij => x ij.1 ij.2))) =
        boxSigns S radius e (markedValue F.t F.P (F.J (F.b + w l)) x) := by
      funext i
      unfold p boxSigns
      rw [eval_boxPolynomials _ _ _ _ _ _ (hval k l x).1 (hval k l x).2]
    exact congrArg decode heq
  refine ⟨⟨marks F, p, ?_, fun _ _ => decode, ?_, ?_⟩⟩
  · intro k l i
    exact degree_boxPolynomials _ _ _ _
      ((hre k l).trans (Nat.add_le_add_right hP k))
      ((him k l).trans (Nat.add_le_add_right hP k)) _
  · intro k l x _ σ
    rw [hp_eval, hp_eval, ← Function.comp_assoc, markedValue_perm]
  · intro l n hn
    rw [hp_eval]
    exact congrArg (fun z => decode (boxSigns S radius e z)) (reconstruction F (w l) hn).2

private def boxDecode {φ : ℂ → ℂ} {S : Finset ℂ}
    (e : (↥S × Fin 4) ≃ Fin r) (s : Fin r → Bool × Bool) : ℂ := by
  classical
  exact if h : ∃ c : ↥S, ∀ i, (s (e (c, i))).2 = true then φ h.choose.val else 0

private theorem boxStep_spec {φ : ℂ → ℂ} {S : Finset ℂ} {radius : ℂ → ℝ}
    (e : (↥S × Fin 4) ≃ Fin r) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hbound : ∀ z, ‖φ z‖ ≤ B)
    (hcover : ∀ z, φ z ≠ 0 → ∃ c ∈ S, ∀ i, 0 < boxTests c (radius c) z i)
    (hclose : ∀ c z, (∀ i, 0 < boxTests c (radius c) z i) → ‖φ z - φ c‖ ≤ δ)
    (z : ℂ) :
    ‖boxDecode (φ := φ) e (boxSigns S radius e z)‖ ≤ B ∧
      ‖φ z - boxDecode (φ := φ) e (boxSigns S radius e z)‖ ≤ δ := by
  classical
  unfold boxDecode
  have hsign (c : ↥S) (i : Fin 4) :
      (boxSigns S radius e z (e (c, i))).2 = true ↔ 0 < boxTests c.val (radius c.val) z i := by
    simp [boxSigns, positive_sign_iff]
  split
  next h => exact ⟨hbound _, hclose _ _ (fun i => (hsign _ i).mp (h.choose_spec i))⟩
  next h =>
    have hz : φ z = 0 := by
      by_contra hz
      obtain ⟨c, hc, hbox⟩ := hcover z hz
      exact h ⟨⟨c, hc⟩, fun i => (hsign ⟨c, hc⟩ i).mpr (hbox i)⟩
    simpa [hz] using And.intro hB hδ

private theorem average_norm_transfer {N : ℕ} (hN : 0 < N) {f s g : ℕ → ℂ}
    (δ : ℝ) (hstep : ∀ n, ‖f n - s n‖ ≤ δ)
    (herr : prefixAverage N (fun n => ‖s n - g n‖) ≤ δ) :
    prefixAverage N (fun n => ‖f n - g n‖) ≤ δ + δ := by
  have hpoint (n : ℕ) : ‖f n - g n‖ ≤ δ + ‖s n - g n‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (s n) _).trans (add_le_add_left (hstep n) _)
  calc
    _ ≤ prefixAverage N (fun n => δ + ‖s n - g n‖) :=
      div_le_div_of_nonneg_right (sum_le_sum fun n _ => hpoint n) (by positivity)
    _ = δ + prefixAverage N (fun n => ‖s n - g n‖) := by
      have hN' : (N : ℝ) ≠ 0 := by positivity
      simp [CoreSpec.prefixAverage, sum_add_distrib, add_div, Nat.card_Icc, hN']
    _ ≤ _ := add_le_add_right herr δ

theorem finiteApproximation : finiteApproximationStatement := by
  classical
  intro a d D L R B φ hR hB hφ hK hbound ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨S, radius, hcover, hclose⟩ := compactBoxes hφ hK hδ
  let r := Fintype.card (↥S × Fin 4)
  let e : (↥S × Fin 4) ≃ Fin r := Fintype.equivFin _
  let decode := boxDecode (φ := φ) e
  let step (z : ℂ) : ℂ := decode (boxSigns S radius e z)
  have hstep (z : ℂ) : ‖step z‖ ≤ B ∧ ‖φ z - step z‖ ≤ δ :=
    boxStep_spec e hB hδ.le hbound hcover hclose z
  obtain ⟨M, hM⟩ := MarkTests.finiteApproximation (a + 1) L (fun _ => r)
    (fun k => D + k) R B δ hR hB hδ
  refine ⟨M, ?_⟩
  intro N F hN _ hP hmass w
  let Q := markedPrimes F N
  let T (l : Fin L) (n : ℕ) := step (observation F (w l) n)
  obtain ⟨hfamily⟩ := boxTestFamily (N := N) F hP w S radius e decode
  obtain ⟨c, v, hc, hv, havoid, hvbound, herr⟩ :=
    hM N Q hN (markedPrimes_prime F N) hmass T hfamily (fun l n _ => (hstep _).1)
  refine ⟨c, v, hc, hv, havoid, hvbound, fun l => ?_⟩
  have hsum : δ + δ = ε := by dsimp [δ]; ring
  rw [← hsum]
  exact average_norm_transfer hN δ
    (f := fun n => φ (observation F (w l) n)) (s := T l)
    (g := fun n => ∑ i, c l i * (v i n : ℂ)) (fun n => (hstep _).2) (herr l)

theorem phaseApproximation : phaseApproximationStatement := by
  classical
  intro N hN a d D L R φ hR hφ hK F hA hP hmass w l
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb (z : ℂ) : ‖φ z‖ ≤ B := by
    by_cases hz : φ z = 0
    · simpa [hz] using hB
    · exact (hC z (subset_closure hz)).trans (le_max_left _ _)
  refine ⟨⟨B, fun _ _ _ => hb _⟩, ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ :=
    finiteApproximation a d D L R B φ hR hB hφ hK hb (ε / 2) (by positivity)
  choose c v hc hv havoid hbound herr using fun j =>
    hM (N j) (F j) (hN.1 j) (hA j) (hP j) (hmass j) (w j)
  refine ⟨M, fun j => c j l, v, fun j => hc j l, hv, ?_⟩
  let loss (j : ℕ) := prefixAverage (N j) (fun n =>
    ‖φ (observation (F j) (w j l) n) - ∑ i, c j l i * (v j i n : ℂ)‖)
  have hn (j : ℕ) : 0 ≤ loss j :=
    div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
  exact (limsup_le_of_le (isCoboundedUnder_le_of_le atTop hn)
    (Eventually.of_forall (fun j => herr j l))).trans_lt (by linarith)

end
end ArithmeticShiftLaws.MarkedPolynomials
