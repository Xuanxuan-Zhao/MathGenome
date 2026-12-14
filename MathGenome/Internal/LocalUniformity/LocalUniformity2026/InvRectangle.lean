import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRectangle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate

namespace LocalUniformity.InvRectangle

open InvRectangleSpec
open Classical

noncomputable section

private lemma weightedCauchy {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖b i‖ :=
    norm_sum_le_of_le _ fun i hi => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha i hi)
  calc
    _ ≤ (∑ i ∈ s, ‖b i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ ≤ _ := by
      simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖b i‖))

private lemma castNormSq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.sq_norm, Complex.mul_conj]

private lemma expandNormSq {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ((‖∑ i ∈ s, a i‖ ^ 2 : ℝ) : ℂ) =
    ∑ i ∈ s, ∑ j ∈ s, a i * conj (a j) := by
  rw [castNormSq, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]

private lemma rectangleCauchy {ι κ : Type*} (I J : Finset ι) (K : Finset κ)
    (a b : κ → ι → ℂ) (d : κ → ι → ι → ℂ)
    (ha : ∀ k n, ‖a k n‖ ≤ 1) (hb : ∀ k m, ‖b k m‖ ≤ 1) :
    ‖∑ k ∈ K, ∑ m ∈ J, b k m * ∑ n ∈ I, a k n * d k n m‖ ^ 4 ≤
      (K.card : ℝ)^3 * (J.card : ℝ)^2 * (I.card : ℝ)^2 *
        ∑ k ∈ K, ∑ n ∈ I, ∑ p ∈ I, ‖∑ m ∈ J, d k n m * conj (d k p m)‖ ^ 2 := by
  let L : ℝ := ∑ k ∈ K, ∑ m ∈ J, ‖∑ n ∈ I, a k n * d k n m‖ ^ 2
  have h₁ :
      ‖∑ k ∈ K, ∑ m ∈ J, b k m * ∑ n ∈ I, a k n * d k n m‖ ^ 2 ≤
        (K.card : ℝ) * (J.card : ℝ) * L := by
    simpa only [Finset.sum_product, Finset.card_product, Nat.cast_mul, L] using
      weightedCauchy (K ×ˢ J) (fun km => b km.1 km.2)
        (fun km => ∑ n ∈ I, a km.1 n * d km.1 n km.2) (fun km _ => hb km.1 km.2)
  have hL : (L : ℂ) =
      ∑ k ∈ K, ∑ n ∈ I, ∑ p ∈ I,
        (a k n * conj (a k p)) * ∑ m ∈ J, d k n m * conj (d k p m) := by
    simp only [L, Complex.ofReal_sum, expandNormSq]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_mul]
    ring
  have h₂ : L ^ 2 ≤ (K.card : ℝ) * (I.card : ℝ)^2 *
      ∑ k ∈ K, ∑ n ∈ I, ∑ p ∈ I, ‖∑ m ∈ J, d k n m * conj (d k p m)‖ ^ 2 := by
    have hc := weightedCauchy (K ×ˢ I ×ˢ I)
      (fun knp => a knp.1 knp.2.1 * conj (a knp.1 knp.2.2))
      (fun knp => ∑ m ∈ J, d knp.1 knp.2.1 m * conj (d knp.1 knp.2.2 m))
      (fun knp _ => by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha _ _)).trans (ha _ _))
    simp only [Finset.sum_product, Finset.card_product, Nat.cast_mul, ← hL,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] at hc
    simpa only [Nat.cast_mul, pow_two, mul_assoc] using hc
  calc
    _ = (‖∑ k ∈ K, ∑ m ∈ J, b k m * ∑ n ∈ I, a k n * d k n m‖ ^ 2)^2 := by rw [← pow_mul]
    _ ≤ ((K.card : ℝ) * (J.card : ℝ) * L)^2 := pow_le_pow_left₀ (by positivity) h₁ _
    _ = ((K.card : ℝ) * (J.card : ℝ))^2 * L^2 := mul_pow ..
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left h₂ (sq_nonneg ((K.card : ℝ) * (J.card : ℝ))) using 1
      ring


private def differences (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

/-- A column coordinate is a base plus a shift, so it can range up to `2N`. -/
private def wide (N : ℕ) : Finset ℤ := Finset.Icc 1 (2 * (N : ℤ))

@[simp] private lemma mem_wide {N : ℕ} {n : ℤ} :
    n ∈ wide N ↔ 1 ≤ n ∧ n ≤ 2 * (N : ℤ) := Finset.mem_Icc

@[simp] private lemma mem_interval {N : ℕ} {n : ℤ} :
    n ∈ interval N ↔ 1 ≤ n ∧ n ≤ (N : ℤ) := Finset.mem_Icc

@[simp] private lemma mem_differences {N : ℕ} {k : ℤ} :
    k ∈ differences N ↔ -(N : ℤ) ≤ k ∧ k ≤ (N : ℤ) := Finset.mem_Icc

private lemma interval_subset_wide {N : ℕ} : interval N ⊆ wide N := by
  intro n hn
  simp only [mem_interval, mem_wide] at hn ⊢
  omega

private lemma add_mem_wide {N : ℕ} {n h : ℤ} (hn : n ∈ interval N)
    (hh : h ∈ interval N) : n + h ∈ wide N := by
  simp only [mem_interval, mem_wide] at hn hh ⊢
  omega

private lemma sub_mem_differences {N : ℕ} {n p : ℤ}
    (hn : n ∈ interval N) (hp : p ∈ interval N) : p - n ∈ differences N := by
  simp only [mem_interval] at hn hp
  simp only [mem_differences]
  omega

private def extend (N : ℕ) (H : Finset ℤ) (B : ℤ → IntegerSequence) (h n : ℤ) : ℂ :=
  if h ∈ H ∧ n ∈ interval N then B h n else 0

private def edge (N : ℕ) (H : Finset ℤ) (B : ℤ → IntegerSequence) (k n m : ℤ) : ℂ :=
  extend N H B (m - n) n * conj (extend N H B (m - n) (n + k))

private def rawCorrelation (N : ℕ) (f : IntegerSequence) (B : ℤ → IntegerSequence)
    (h : ℤ) : ℂ := ∑ n ∈ interval N, f (n + h) * conj (f n) * B h n

private lemma restrictSum {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (g : ι → ℂ) (hz : ∀ i ∈ s, ¬ p i → g i = 0) :
    ∑ i ∈ s, g i = ∑ i ∈ s.filter p, g i := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hp : p i
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp, hz i hi hp]

/-- Expand the correlation squares using the second base `n + k` and column `n + h`. -/
private lemma correlationIdentity (N : ℕ) (f : IntegerSequence) (H : Finset ℤ)
    (B : ℤ → IntegerSequence) (hf : ∀ n, n ∉ interval N → f n = 0) :
    ((∑ h ∈ H, ‖rawCorrelation N f B h‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ differences N, ∑ m ∈ wide N,
        (f m * conj (f (m + k))) *
          ∑ n ∈ interval N, (conj (f n) * f (n + k)) * edge N H B k n m := by
  let I := interval N
  let X := H ×ˢ I ×ˢ I
  let Y := differences N ×ˢ wide N ×ˢ I
  let p : ℤ × ℤ × ℤ → Prop := fun t => t.2.1 + t.1 ∈ I ∧ t.2.2 + t.1 ∈ I
  let q : ℤ × ℤ × ℤ → Prop := fun t =>
    t.2.1 - t.2.2 ∈ H ∧ t.2.2 + t.1 ∈ I ∧ t.2.1 + t.1 ∈ I ∧ t.2.1 ∈ I
  let G : ℤ × ℤ × ℤ → ℂ := fun ⟨h,n,r⟩ =>
    (f (n + h) * conj (f n) * B h n) * conj (f (r + h) * conj (f r) * B h r)
  let J : ℤ × ℤ × ℤ → ℂ := fun ⟨k,m,n⟩ =>
    (f m * conj (f (m + k))) * ((conj (f n) * f (n + k)) * edge N H B k n m)
  have hG : ∀ t ∈ X, ¬ p t → G t = 0 := by
    rintro ⟨h,n,r⟩ _ ht
    by_cases hn : n + h ∈ I
    · have hr : r + h ∉ I := fun hr => ht ⟨hn, hr⟩
      simp [G, hf _ hr]
    · simp [G, hf _ hn]
  have hJ : ∀ t ∈ Y, ¬ q t → J t = 0 := by
    rintro ⟨k,m,n⟩ _ ht
    by_cases hm₀ : m ∈ I
    swap
    · simp [J, hf _ hm₀]
    by_cases hh : m - n ∈ H
    · by_cases hn : n + k ∈ I
      · have hm : m + k ∉ I := fun hm => ht ⟨hh, hn, hm, hm₀⟩
        simp [J, hf _ hm]
      · simp [J, hf _ hn]
    · simp [J, edge, extend, hh]
  calc
    _ = ∑ t ∈ X, G t := by
      simp only [rawCorrelation, Complex.ofReal_sum, expandNormSq, X, Finset.sum_product, G, I]
    _ = ∑ t ∈ X.filter p, G t := restrictSum X p G hG
    _ = ∑ t ∈ Y.filter q, J t := by
      refine Finset.sum_nbij'
        (fun ⟨h,n,r⟩ => (r-n,n+h,n)) (fun ⟨k,m,n⟩ => (m-n,n,n+k))
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨h,n,r⟩ ht
        simp only [X, Y, p, q, Finset.mem_filter, Finset.mem_product] at ht ⊢
        obtain ⟨⟨hh,hn,hr⟩,hnh,hrh⟩ := ht
        have e₁ : n+h-n = h := by omega
        have e₂ : n+(r-n) = r := by omega
        have e₃ : n+h+(r-n) = r+h := by omega
        simpa only [e₁,e₂,e₃] using
          (show (r-n ∈ differences N ∧ n+h ∈ wide N ∧ n ∈ I) ∧
            h ∈ H ∧ r ∈ I ∧ r+h ∈ I ∧ n+h ∈ I from
            ⟨⟨sub_mem_differences hn hr,interval_subset_wide hnh,hn⟩,hh,hr,hrh,hnh⟩)
      · rintro ⟨k,m,n⟩ ht
        simp only [X, Y, p, q, Finset.mem_filter, Finset.mem_product] at ht ⊢
        obtain ⟨⟨_,_,hn⟩,hh,hr,hmk,hm⟩ := ht
        have e₁ : n+(m-n) = m := by omega
        have e₂ : n+k+(m-n) = m+k := by omega
        simpa only [e₁,e₂] using
          (show (m-n ∈ H ∧ n ∈ I ∧ n+k ∈ I) ∧ m ∈ I ∧ m+k ∈ I from
            ⟨⟨hh,hn,hr⟩,hm,hmk⟩)
      · rintro ⟨h,n,r⟩ _
        simp
      · rintro ⟨k,m,n⟩ _
        simp
      · rintro ⟨h,n,r⟩ ht
        simp only [X, p, Finset.mem_filter, Finset.mem_product] at ht
        obtain ⟨⟨hh,hn,hr⟩,_,_⟩ := ht
        have e₁ : n+h-n = h := by omega
        have e₂ : n+(r-n) = r := by omega
        have e₃ : n+h+(r-n) = r+h := by omega
        change n ∈ interval N at hn
        change r ∈ interval N at hr
        simp only [G, J, edge, extend, e₁, e₂, e₃, hh, hn, hr, and_self, ite_true,
          map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
    _ = ∑ t ∈ Y, J t := (restrictSum Y q J hJ).symm
    _ = _ := by simp only [Y, Finset.sum_product, J, I, Finset.mul_sum]


private lemma mem_additiveQuadruples {H : Finset ℤ} {a b c d : ℤ} :
    (a,b,c,d) ∈ additiveQuadruples H ↔
      (a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ d ∈ H) ∧ a+b = c+d := by
  simp only [additiveQuadruples, Finset.mem_filter, Finset.mem_product]

private def shiftQuad (n p m j : ℤ) : ShiftQuadruple :=
  (m-n, j-p, j-n, m-p)

private def displacedBases (N : ℕ) (q : ShiftQuadruple) : Finset ℤ :=
  (interval N).filter (fun n => n + (q.1 - q.2.2.2) ∈ interval N)

private def cornerProduct (B : ℤ → IntegerSequence) (q : ShiftQuadruple) (n : ℤ) : ℂ :=
  let x := q.1 - q.2.2.2
  B q.1 n * B q.2.1 (n+x) * conj (B q.2.2.1 n * B q.2.2.2 (n+x))

private lemma rectangleSum_eq (N : ℕ) (B : ℤ → IntegerSequence) (q : ShiftQuadruple) :
    rectangleSum N B q = ∑ n ∈ displacedBases N q, cornerProduct B q n := by
  rcases q with ⟨a,b,c,d⟩
  rfl

/-- The two independent base points are `n` and `n + k`. Both must remain in
    the interval after displacement by `h₁ - h₄`. -/
private lemma boxIdentity (N : ℕ) (H : Finset ℤ) (B : ℤ → IntegerSequence)
    (hH : H ⊆ interval N) :
    ∑ k ∈ differences N, ∑ n ∈ interval N, ∑ p ∈ interval N,
        ‖∑ m ∈ wide N, edge N H B k n m * conj (edge N H B k p m)‖ ^ 2 =
      ∑ q ∈ additiveQuadruples H, ‖rectangleSum N B q‖ ^ 2 := by
  let I := interval N
  let W := wide N
  let Q := additiveQuadruples H
  let X := differences N ×ˢ I ×ˢ I ×ˢ W ×ˢ W
  let Y := Q ×ˢ I ×ˢ I
  let sx : ℤ × ℤ × ℤ × ℤ × ℤ → Prop := fun ⟨k,n,p,m,j⟩ =>
    shiftQuad n p m j ∈ Q ∧ n+k ∈ I ∧ p+k ∈ I
  let sy : ShiftQuadruple × ℤ × ℤ → Prop := fun ⟨q,n,r⟩ =>
    n+(q.1-q.2.2.2) ∈ I ∧ r+(q.1-q.2.2.2) ∈ I
  let G : ℤ × ℤ × ℤ × ℤ × ℤ → ℂ := fun ⟨k,n,p,m,j⟩ =>
    (edge N H B k n m * conj (edge N H B k p m)) *
      conj (edge N H B k n j * conj (edge N H B k p j))
  let J : ShiftQuadruple × ℤ × ℤ → ℂ := fun ⟨q,n,r⟩ =>
    cornerProduct B q n * conj (cornerProduct B q r)
  have hzero : ∀ t ∈ X, ¬ sx t → G t = 0 := by
    rintro ⟨k,n,p,m,j⟩ _ ht
    by_cases hn : n+k ∈ interval N
    swap
    · simp [G, edge, extend, hn, -mem_interval]
    by_cases hp : p+k ∈ interval N
    swap
    · simp [G, edge, extend, hp, -mem_interval]
    by_cases h₁ : m-n ∈ H
    swap
    · simp [G, edge, extend, h₁]
    by_cases h₂ : j-p ∈ H
    swap
    · simp [G, edge, extend, h₂]
    by_cases h₃ : j-n ∈ H
    swap
    · simp [G, edge, extend, h₃]
    by_cases h₄ : m-p ∈ H
    swap
    · simp [G, edge, extend, h₄]
    exact (ht ⟨mem_additiveQuadruples.mpr ⟨⟨h₁,h₂,h₃,h₄⟩,by omega⟩,hn,hp⟩).elim
  apply Complex.ofReal_injective
  calc
    _ = ∑ t ∈ X, G t := by
      simp only [X, I, W, Complex.ofReal_sum, Finset.sum_product, expandNormSq, G]
    _ = ∑ t ∈ X.filter sx, G t := restrictSum X sx G hzero
    _ = ∑ t ∈ Y.filter sy, J t := by
      refine Finset.sum_nbij'
        (fun ⟨k,n,p,m,j⟩ => (shiftQuad n p m j,n,n+k))
        (fun ⟨q,n,r⟩ => (r-n,n,n+(q.1-q.2.2.2),n+q.1,n+q.2.2.1))
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨k,n,p,m,j⟩ ht
        simp only [X, Y, sx, sy, Finset.mem_filter, Finset.mem_product] at ht ⊢
        obtain ⟨⟨_,hn,hp,_,_⟩,hq,hnk,hpk⟩ := ht
        have e₁ : n + ((shiftQuad n p m j).1 - (shiftQuad n p m j).2.2.2) = p := by
          dsimp [shiftQuad]
          omega
        have e₂ : n+k + ((shiftQuad n p m j).1 - (shiftQuad n p m j).2.2.2) = p+k := by
          dsimp [shiftQuad]
          omega
        rw [e₁,e₂]
        exact ⟨⟨hq,hn,hnk⟩,hp,hpk⟩
      · rintro ⟨⟨a,b,c,d⟩,n,r⟩ ht
        simp only [X, Y, sx, sy, Q, W, Finset.mem_filter, Finset.mem_product,
          mem_additiveQuadruples] at ht ⊢
        obtain ⟨⟨hq,hn,hr⟩,hnx,hrx⟩ := ht
        obtain ⟨⟨ha,hb,hc,hd⟩,he⟩ := hq
        have e₁ : shiftQuad n (n+(a-d)) (n+a) (n+c) = (a,b,c,d) := by
          simp only [shiftQuad, Prod.mk.injEq]
          omega
        have e₂ : n+(r-n)=r := by omega
        have e₃ : n+(a-d)+(r-n)=r+(a-d) := by omega
        rw [e₁,e₂,e₃, mem_additiveQuadruples]
        exact ⟨⟨sub_mem_differences hn hr,hn,hnx,add_mem_wide hn (hH ha),
          add_mem_wide hn (hH hc)⟩,⟨⟨ha,hb,hc,hd⟩,he⟩,hr,hrx⟩
      · rintro ⟨k,n,p,m,j⟩ _
        simp only [shiftQuad, Prod.mk.injEq, true_and]
        omega
      · rintro ⟨⟨a,b,c,d⟩,n,r⟩ ht
        have he := (mem_additiveQuadruples.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp ht).1).1).2
        simp only [shiftQuad, Prod.mk.injEq, true_and]
        omega
      · rintro ⟨k,n,p,m,j⟩ ht
        simp only [X, sx, Q, I, Finset.mem_filter, Finset.mem_product,
          shiftQuad, mem_additiveQuadruples] at ht
        obtain ⟨⟨_,hn,hp,_,_⟩,⟨⟨h₁,h₂,h₃,h₄⟩,_⟩,hnk,hpk⟩ := ht
        have e₁ : n+(m-n-(m-p))=p := by omega
        have e₂ : n+k+(m-n-(m-p))=p+k := by omega
        simp only [G, J, cornerProduct, shiftQuad, e₁, e₂, edge, extend,
          h₁,h₂,h₃,h₄,hn,hp,hnk,hpk, and_self, ite_true, map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
    _ = _ := by
      simp only [Y, sy, J, Q, I, rectangleSum_eq, Complex.ofReal_sum, expandNormSq,
        Finset.sum_filter, Finset.sum_product, displacedBases]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro n _
      split_ifs with hn
      · apply Finset.sum_congr rfl
        intro r _
        simp only [hn, true_and]
        split_ifs <;> simp
      · simp only [hn, false_and, ite_false, zero_mul]


private lemma card_interval (N : ℕ) : (interval N).card = N := by
  simp [interval, Int.card_Icc]

private lemma card_wide (N : ℕ) : (wide N).card = 2 * N := by
  rw [wide, Int.card_Icc]
  omega

private lemma card_differences (N : ℕ) : (differences N).card = 2 * N + 1 := by
  rw [differences, Int.card_Icc]
  omega

private lemma card_additiveQuadruples (H : Finset ℤ) :
    (additiveQuadruples H).card ≤ H.card ^ 3 := by
  calc
    _ ≤ (H ×ˢ H ×ˢ H).card := by
      apply Finset.card_le_card_of_injOn (fun (q : ShiftQuadruple) => (q.1,q.2.1,q.2.2.1))
      · rintro ⟨a,b,c,d⟩ h
        obtain ⟨⟨ha,hb,hc,_⟩,_⟩ := mem_additiveQuadruples.mp h
        exact Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩
      · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
        have he := (mem_additiveQuadruples.mp h).2
        have he' := (mem_additiveQuadruples.mp h').2
        simp only [Prod.mk.injEq] at e ⊢
        omega
    _ = _ := by simp only [Finset.card_product]; ring

private lemma rectangleBound (N : ℕ) (H : Finset ℤ) (B : ℤ → IntegerSequence)
    {Q : ℝ} (hQ : 0 ≤ Q) (hB : ∀ h ∈ H, ∀ n ∈ interval N, ‖B h n‖ ≤ Q)
    {q : ShiftQuadruple} (hq : q ∈ additiveQuadruples H) :
    ‖rectangleSum N B q‖ ≤ (N : ℝ) * Q ^ 4 := by
  rcases q with ⟨a,b,c,d⟩
  obtain ⟨⟨ha,hb,hc,hd⟩,_⟩ := mem_additiveQuadruples.mp hq
  rw [rectangleSum_eq]
  calc
    _ ≤ ∑ _n ∈ displacedBases N (a,b,c,d), Q^4 := by
      apply norm_sum_le_of_le
      intro n hn
      obtain ⟨hn,hnx⟩ := Finset.mem_filter.mp hn
      simp only [cornerProduct, norm_mul, Complex.norm_conj]
      convert mul_le_mul
        (mul_le_mul (hB a ha n hn) (hB b hb _ hnx) (norm_nonneg _) hQ)
        (mul_le_mul (hB c hc n hn) (hB d hd _ hnx) (norm_nonneg _) hQ)
        (by positivity) (by positivity) using 1
      ring
    _ = ((displacedBases N (a,b,c,d)).card : ℝ) * Q^4 := by
      simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (card_interval N))

private lemma energyBound (N : ℕ) (hN : 0 < N) (f : IntegerSequence)
    (H : Finset ℤ) (B : ℤ → IntegerSequence) (hf : OneBoundedOnIntegers f)
    (hzero : ∀ n, n ∉ interval N → f n = 0) (hH : H ⊆ interval N) :
    (∑ h ∈ H, ‖rawCorrelation N f B h‖ ^ 2) ^ 4 ≤
      108 * (N : ℝ)^7 * ∑ q ∈ additiveQuadruples H, ‖rectangleSum N B q‖ ^ 2 := by
  let a : ℤ → ℤ → ℂ := fun k n => conj (f n) * f (n+k)
  let b : ℤ → ℤ → ℂ := fun k m => f m * conj (f (m+k))
  have ha : ∀ k n, ‖a k n‖ ≤ 1 := by
    intro k n
    simp only [a, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)
  have hb : ∀ k m, ‖b k m‖ ≤ 1 := by
    intro k m
    simp only [b, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)
  have hc := rectangleCauchy (interval N) (wide N) (differences N) a b (edge N H B) ha hb
  change ‖∑ k ∈ differences N, ∑ m ∈ wide N,
    (f m * conj (f (m+k))) * ∑ n ∈ interval N,
      (conj (f n) * f (n+k)) * edge N H B k n m‖ ^ 4 ≤ _ at hc
  have hn : 0 ≤ ∑ h ∈ H, ‖rawCorrelation N f B h‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← correlationIdentity N f H B hzero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hn, boxIdentity N H B hH, card_interval, card_wide, card_differences] at hc
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h : (2 * (N : ℝ) + 1)^3 ≤ (3 * (N : ℝ))^3 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  calc
    _ ≤ (3 * (N : ℝ))^3 * (2 * (N : ℝ))^2 * (N : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = _ := by ring


/-- Bound the contribution from small terms by their threshold times the uniform bound. -/
private lemma countLarge {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    {n Q R : ℝ} (hn : 0 < n) (hQ : 1 ≤ Q) (hR : 256 * Q^20 ≤ R)
    (hs : (s.card : ℝ) ≤ n^3)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ n * Q^4)
    (hmass : n^5 / (108 * Q^12) ≤ ∑ i ∈ s, u i ^ 2) :
    n^3 / R ≤ ((s.filter (fun i => n / R ≤ u i)).card : ℝ) := by
  have hQ₀ : 0 < Q := by linarith
  have hR₀ : 0 < R := lt_of_lt_of_le (by positivity) hR
  let good := s.filter (fun i => n / R ≤ u i)
  let bad := s.filter (fun i => ¬ n / R ≤ u i)
  have hsplit : (∑ i ∈ good, u i ^ 2) + (∑ i ∈ bad, u i ^ 2) = ∑ i ∈ s, u i ^ 2 :=
    Finset.sum_filter_add_sum_filter_not s (fun i => n / R ≤ u i) _
  have hgood : ∑ i ∈ good, u i ^ 2 ≤ (good.card : ℝ) * (n * Q^4)^2 := by
    calc
      _ ≤ ∑ _i ∈ good, (n * Q^4)^2 := Finset.sum_le_sum fun i hi =>
        let h := hu i (Finset.mem_filter.mp hi).1
        pow_le_pow_left₀ h.1 h.2 _
      _ = _ := by simp
  have hden : (256 * Q^12) * Q^4 ≤ R := by
    calc
      _ = 256 * Q^16 := by ring
      _ ≤ 256 * Q^20 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by decide)) (by norm_num)
      _ ≤ R := hR
  have hbad : ∑ i ∈ bad, u i ^ 2 ≤ n^5 / (256 * Q^12) := by
    have hbcard : (bad.card : ℝ) ≤ s.card := by
      exact_mod_cast (Finset.card_filter_le _ _)
    have hpoint : ∀ i ∈ bad, u i ^ 2 ≤ n^2 / (256 * Q^12) := by
      intro i hi
      obtain ⟨his,hib⟩ := Finset.mem_filter.mp hi
      have h := hu i his
      calc
        _ ≤ (n / R) * (n * Q^4) := by
          rw [pow_two]
          exact mul_le_mul (le_of_lt (lt_of_not_ge hib)) h.2 h.1 (by positivity)
        _ ≤ _ := by
          apply (le_div_iff₀ (by positivity : 0 < 256 * Q^12)).mpr
          calc
            _ = (n^2 / R) * ((256 * Q^12) * Q^4) := by ring
            _ ≤ (n^2 / R) * R := mul_le_mul_of_nonneg_left hden (by positivity)
            _ = _ := div_mul_cancel₀ _ (ne_of_gt hR₀)
    calc
      _ ≤ ∑ _i ∈ bad, n^2 / (256 * Q^12) := Finset.sum_le_sum hpoint
      _ = (bad.card : ℝ) * (n^2 / (256 * Q^12)) := by simp
      _ ≤ n^3 * (n^2 / (256 * Q^12)) :=
        mul_le_mul_of_nonneg_right (hbcard.trans hs) (by positivity)
      _ = _ := by ring
  have htwice : 2 * (n^5 / (256 * Q^12)) ≤ n^5 / (108 * Q^12) := by
    rw [← mul_div_assoc]
    have h₀ : 0 < Q^12 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [show 0 ≤ n^5 * Q^12 by positivity]
  have hlower : n^5 / (256 * Q^12) ≤ (good.card : ℝ) * (n * Q^4)^2 := by
    rw [← hsplit] at hmass
    linarith only [htwice, hmass, hgood, hbad]
  have hc : n^3 / (256 * Q^20) ≤ (good.card : ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n * Q^4)^2)
    calc
      (n^3 / (256 * Q^20)) * (n * Q^4)^2 = n^5 / (256 * Q^12) := by
        field_simp
      _ ≤ _ := hlower
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hR).trans hc

private lemma size_loses_power (A : ℝ) (C : ℕ) (hA : 2 ≤ A) :
    256 * InvSizeSpec.Q A C ^ 20 ≤ InvSizeSpec.Q A (C + 5) := by
  have hA₀ : 0 ≤ A := by linarith
  have hA₁ : 1 ≤ A := by linarith
  have hC : 1 ≤ A^C := one_le_pow₀ hA₁
  have h5 : 32 ≤ A^5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hA 5
    norm_num at h
    exact h
  have h256 : (256 : ℝ) ≤ Real.exp 8 := by
    have h₂ := Real.add_one_le_exp 1
    norm_num at h₂
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h₂ 8
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  calc
    _ ≤ Real.exp 8 * InvSizeSpec.Q A C ^ 20 :=
      mul_le_mul_of_nonneg_right h256 (by positivity)
    _ = Real.exp (8 + 20 * A^C) := by
      unfold InvSizeSpec.Q InvSizeSpec.power
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    _ ≤ _ := by
      unfold InvSizeSpec.Q InvSizeSpec.power
      rw [Real.exp_le_exp, pow_add]
      nlinarith only [hC, h5, mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr h5)]

/-- The sum in (i-quad) is large for the required number of ordered shift quadruples. -/
theorem fourShift : fourShiftStatement := by
  intro C
  refine ⟨C+5, 0, ?_⟩
  intro A N hA hN f H B hf hzero hH hdense hB hcorr
  let Q := InvSizeSpec.Q A C
  have hA₀ : 0 ≤ A := by linarith
  have hQ : 1 ≤ Q := Real.one_le_exp (pow_nonneg hA₀ _)
  have hQ₀ : 0 < Q := by linarith
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN.1
  have hraw : ∀ h ∈ H, (N : ℝ) / Q ≤ ‖rawCorrelation N f B h‖ := by
    intro h hh
    have hc := hcorr h hh
    change 1 / Q ≤ ‖rawCorrelation N f B h / (N : ℂ)‖ at hc
    rw [norm_div, Complex.norm_natCast] at hc
    simpa only [one_div, mul_comm, div_eq_mul_inv, one_mul] using (le_div_iff₀ hN₀).mp hc
  have hcard : ((additiveQuadruples H).card : ℝ) ≤ (N : ℝ)^3 := by
    exact_mod_cast (card_additiveQuadruples H).trans (Nat.pow_le_pow_left hdense.2.1 _)
  have hsum : (N : ℝ)^3 / Q^3 ≤ ∑ h ∈ H, ‖rawCorrelation N f B h‖ ^ 2 := by
    calc
      _ = ((N : ℝ) / Q) * ((N : ℝ) / Q)^2 := by ring
      _ ≤ (H.card : ℝ) * ((N : ℝ) / Q)^2 :=
        mul_le_mul_of_nonneg_right hdense.2.2 (sq_nonneg _)
      _ = ∑ _h ∈ H, ((N : ℝ) / Q)^2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun h hh => pow_le_pow_left₀ (by positivity) (hraw h hh) _
  have hmass : (N : ℝ)^5 / (108 * Q^12) ≤
      ∑ q ∈ additiveQuadruples H, ‖rectangleSum N B q‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 108 * (N : ℝ)^7)
    calc
      (108 * (N : ℝ)^7) * ((N : ℝ)^5 / (108 * Q^12)) =
          ((N : ℝ)^3 / Q^3)^4 := by ring
      _ ≤ (∑ h ∈ H, ‖rawCorrelation N f B h‖ ^ 2)^4 :=
        pow_le_pow_left₀ (by positivity) hsum _
      _ ≤ _ := energyBound N hN.1 f H B hf hzero hH
  exact countLarge (additiveQuadruples H) (fun q => ‖rectangleSum N B q‖)
    hN₀ hQ (size_loses_power A C hA) hcard
    (fun _ hq => ⟨norm_nonneg _, rectangleBound N H B (le_of_lt hQ₀) hB hq⟩) hmass

end

end LocalUniformity.InvRectangle
