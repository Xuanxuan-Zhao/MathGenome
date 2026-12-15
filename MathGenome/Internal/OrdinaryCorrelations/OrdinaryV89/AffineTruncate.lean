import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineTruncate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PositiveCutoff
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineAbsTail
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open scoped BigOperators ComplexConjugate
open Filter

namespace OrdinaryV89

namespace AffineTruncate

noncomputable abbrev truncatedAffineCoefficient := OrdinaryV89.truncatedAffineCoefficient

end AffineTruncate

theorem affine_phase_expansion : AffineTruncateSpec.affinePhaseExpansionStatement := by
  intro L b h v hv hu hb n hn
  have hm : 0 < (L.eval n).toNat := Int.pos_iff_toNat_pos.mp hn
  rw [Finset.mul_sum]
  obtain ⟨_, hexp⟩ := affine_divisor_expansion L b h v hb n (L.eval n) 1 hn
    Nat.one_pos (by simp)
  rw [zeroExtend_positive b _ hn] at hexp
  rw [hexp]
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_dvd_of_pos hdiv hm
  have hq : 0 < (L.eval n).toNat / d := Nat.div_pos (Nat.le_of_dvd hm hdiv) hd0
  have hvd : v (L.eval n).toNat = v d * v ((L.eval n).toNat / d) := by
    rw [← hv.2 d _ hd0 hq, Nat.mul_div_cancel' hdiv]
  have hunit : v d * conj (v d) = 1 := by
    simp [Complex.mul_conj', hu _ hd0]
  rw [hvd]
  calc
    _ = (v d * conj (v d)) * (h d * v ((L.eval n).toNat / d)) := by rw [hunit, one_mul]
    _ = _ := by ring

theorem truncatedAffineCoefficient_periodic :
    AffineTruncateSpec.truncatedAffineCoefficientPeriodicStatement := by
  intro L h v D
  classical
  refine ⟨⟨∑ d ∈ Finset.Icc 1 D, ‖h d * conj (v d)‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩,
    ⟨D.factorial, Nat.factorial_pos D, ?_⟩⟩
  · intro n _
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
  · intro n _
    unfold truncatedAffineCoefficient
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    apply and_congr_right
    rintro ⟨hd, hdD⟩
    have hq : (d : ℤ) ∣ (D.factorial : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.dvd_factorial hd hdD)
    have ha : (d : ℤ) ∣ (L.a : ℤ) * (D.factorial : ℤ) :=
      dvd_mul_of_dvd_right hq _
    have he : L.eval ((n + D.factorial : ℕ) : ℤ) =
        L.eval (n : ℤ) + (L.a : ℤ) * (D.factorial : ℤ) := by
      push_cast
      unfold AffineForm.eval
      ring
    rw [he]
    exact ⟨fun hdvd => (dvd_add_left ha).mp hdvd, fun hdvd => dvd_add hdvd ha⟩

private theorem truncatedAffineCoefficient_at_positive (L : AffineForm)
    (h v : ArithmeticSequence) (D n : ℕ) (hn : 0 < L.eval (n : ℤ)) :
    truncatedAffineCoefficient L h v D n =
      ∑ d ∈ (L.eval (n : ℤ)).toNat.divisors.filter (fun d => d ≤ D), h d * conj (v d) := by
  classical
  unfold truncatedAffineCoefficient
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  have hm : 0 < (L.eval (n : ℤ)).toNat := Int.pos_iff_toNat_pos.mp hn
  have hdvd : (d : ℤ) ∣ L.eval (n : ℤ) ↔ d ∣ (L.eval (n : ℤ)).toNat := by
    conv_lhs => rw [← Int.toNat_of_nonneg hn.le]
    exact Int.ofNat_dvd
  rw [hdvd]
  exact ⟨fun ⟨⟨_, hdD⟩, hd⟩ => ⟨⟨hd, hm.ne'⟩, hdD⟩,
    fun ⟨⟨hd, _⟩, hdD⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hm, hdD⟩, hd⟩⟩

private theorem affine_pointwise_truncation_error (L : AffineForm)
    (b h v : ArithmeticSequence) (hv : CompletelyMultiplicative v)
    (hu : ∀ m : ℕ, 0 < m → ‖v m‖ = 1)
    (hb : ∀ m : ℕ, 0 < m → b m = ∑ d ∈ m.divisors, h d * v (m / d))
    (D n : ℕ) (hn : 0 < L.eval (n : ℤ)) :
    ‖b (L.eval n).toNat - v (L.eval n).toNat * truncatedAffineCoefficient L h v D n‖ ≤
      absoluteDivisorTail h D (L.eval n).toNat := by
  classical
  rw [affine_phase_expansion L b h v hv hu hb n hn,
    truncatedAffineCoefficient_at_positive L h v D n hn, ← mul_sub, norm_mul,
    hu _ (Int.pos_iff_toNat_pos.mp hn), one_mul]
  have hsplit := Finset.sum_filter_add_sum_filter_not (L.eval (n : ℤ)).toNat.divisors
    (fun d => d ≤ D) (fun d => h d * conj (v d))
  rw [← hsplit, add_sub_cancel_left]
  simp only [not_le]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    (Int.pos_iff_toNat_pos.mp hn)
  simp [hu d hd0]

theorem affine_truncation_error : AffineTruncateSpec.affineTruncationErrorStatement := by
  intro L b h v hv hu hb hs D N hD hN S hS hpos
  classical
  let y : ℝ := (L.a : ℝ) * N + L.c.natAbs
  let m : ℕ → ℕ := fun n => (L.eval (n : ℤ)).toNat
  have hcast (n : ℕ) (hn : n ∈ S) : (m n : ℤ) = L.eval n :=
    Int.toNat_of_nonneg (hpos n hn).le
  have hinj : Set.InjOn m ↑S := by
    intro n hn j hj he
    have he' := congrArg (fun z : ℕ => (z : ℤ)) he
    rw [hcast n hn, hcast j hj] at he'
    simp only [AffineForm.eval, add_left_inj] at he'
    exact_mod_cast mul_left_cancel₀ (by exact_mod_cast L.a_pos.ne') he'
  have hsubset : S.image m ⊆ prefixIndices y := by
    intro u hu'
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu'
    have hnN : n ≤ N := by
      exact_mod_cast ((mem_prefixIndices _ _).mp (hS hn)).2
    have hle : m n ≤ L.a * N + L.c.natAbs := by
      zify
      rw [hcast n hn, AffineForm.eval]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hnN) (by positivity))
        (by simpa only [Int.natCast_natAbs] using (Int.le_natAbs (a := L.c)))
    exact (mem_prefixIndices _ _).mpr ⟨Int.pos_iff_toNat_pos.mp (hpos n hn), by dsimp [y]; exact_mod_cast hle⟩
  have htail := sum_absoluteDivisorTail h hs D hD y (by dsimp [y]; positivity)
  have hsum :
      (∑ n ∈ S, ‖b (L.eval n).toNat -
        v (L.eval n).toNat * truncatedAffineCoefficient L h v D n‖) ≤
      y * (∑' d : ℕ, if D < d then ‖h d‖ / (d : ℝ) else 0) := calc
    _ ≤ ∑ n ∈ S, absoluteDivisorTail h D (m n) :=
      Finset.sum_le_sum fun n hn => affine_pointwise_truncation_error L b h v hv hu hb D n (hpos n hn)
    _ = ∑ u ∈ S.image m, absoluteDivisorTail h D u := (Finset.sum_image hinj).symm
    _ ≤ ∑ u ∈ prefixIndices y, absoluteDivisorTail h D u :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by
        exact Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    _ ≤ _ := htail.1.trans_le htail.2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ (y * (∑' d : ℕ, if D < d then ‖h d‖ / (d : ℝ) else 0)) / (N : ℝ) :=
      div_le_div_of_nonneg_right hsum hNr.le
    _ = _ := by dsimp [y]; field_simp

private theorem exists_small_divisor_tail (h : ArithmeticSequence)
    (hs : Summable (fun d : ℕ => ‖h d‖ / (d : ℝ))) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, 1 ≤ D ∧ (∑' d : ℕ, if D < d then ‖h d‖ / (d : ℝ) else 0) < δ := by
  classical
  let f : ℕ → ℝ := fun d => ‖h d‖ / (d : ℝ)
  have hsf : Summable f := hs
  have hsplit (D : ℕ) :
      (∑' d : ℕ, if D < d then f d else 0) = (∑' d, f d) -
        ∑ d ∈ Finset.range (D + 1), f d := by
    have he := hsf.sum_add_tsum_compl (s := Finset.range (D + 1))
    rw [tsum_subtype _ f] at he
    have he' : (∑ d ∈ Finset.range (D + 1), f d) +
        (∑' d : ℕ, if D < d then f d else 0) = ∑' d, f d := by
      simpa [Set.indicator, Finset.mem_range, Nat.lt_succ_iff, not_le] using he
    linarith
  have ht : Tendsto (fun D : ℕ => (∑' d, f d) - ∑ d ∈ Finset.range (D + 1), f d)
      atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := ∑' d, f d)).sub hsf.tendsto_sum_tsum_nat
    have hsuc : Tendsto (fun D : ℕ => D + 1) atTop atTop :=
      tendsto_atTop_mono (fun D => Nat.le_add_right D 1) tendsto_id
    simpa only [sub_self, Function.comp_def] using h.comp hsuc
  obtain ⟨D, hD, hsmall⟩ := ((eventually_ge_atTop 1).and (ht (gt_mem_nhds hδ))).exists
  exact ⟨D, hD, by rw [hsplit]; exact hsmall⟩

private theorem uniform_affine_truncation (L : AffineForm) (b h v : ArithmeticSequence)
    (hv : CompletelyMultiplicative v) (hu : ∀ m : ℕ, 0 < m → ‖v m‖ = 1)
    (hb : ∀ m : ℕ, 0 < m → b m = ∑ d ∈ m.divisors, h d * v (m / d))
    (hs : Summable (fun d : ℕ => ‖h d‖ / (d : ℝ))) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ (N : ℕ), 0 < N → ∀ S : Finset ℕ,
      S ⊆ prefixIndices (N : ℝ) → (∀ n ∈ S, 0 < L.eval (n : ℤ)) →
      (∑ n ∈ S, ‖b (L.eval n).toNat -
        v (L.eval n).toNat * truncatedAffineCoefficient L h v D n‖) ≤ δ * N := by
  let C : ℝ := (L.a : ℝ) + L.c.natAbs
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast L.a_pos) (by positivity)
  obtain ⟨D, hD, ht⟩ := exists_small_divisor_tail h hs (δ / C) (div_pos hδ hC)
  refine ⟨D, hD, ?_⟩
  intro N hN S hS hp
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  apply (div_le_iff₀ hn).mp
  apply (affine_truncation_error L b h v hv hu hb hs D N hD hN S hS hp).trans
  have hC' : (L.a : ℝ) + (L.c.natAbs : ℝ) / N ≤ C :=
    add_le_add le_rfl (div_le_self (show 0 ≤ (L.c.natAbs : ℝ) by positivity)
      (show (1 : ℝ) ≤ N by exact_mod_cast hN))
  have ht0 : 0 ≤ ∑' d : ℕ, if D < d then ‖h d‖ / (d : ℝ) else 0 := by
    apply tsum_nonneg
    intro d
    split <;> positivity
  exact (mul_le_mul_of_nonneg_right hC' ht0).trans
    (by simpa only [mul_comm C] using (lt_div_iff₀ hC).mp ht |>.le)

private theorem boundedPeriodic_mul {f g : ArithmeticSequence}
    (hf : BoundedPeriodic f) (hg : BoundedPeriodic g) :
    BoundedPeriodic (fun n => f n * g n) := by
  obtain ⟨⟨F, hF, hFb⟩, p, hp, hfp⟩ := hf
  obtain ⟨⟨G, hG, hGb⟩, q, hq, hgq⟩ := hg
  refine ⟨⟨F * G, mul_nonneg hF hG, ?_⟩, p * q, Nat.mul_pos hp hq, ?_⟩
  · intro n hn
    rw [norm_mul]
    exact mul_le_mul (hFb n hn) (hGb n hn) (norm_nonneg _) hF
  · have hf' : Function.Periodic (fun n : ℕ => f (n + 1)) p := by
      intro n
      simpa only [Nat.add_right_comm n p 1] using hfp (n + 1) (Nat.succ_pos n)
    have hg' : Function.Periodic (fun n : ℕ => g (n + 1)) q := by
      intro n
      simpa only [Nat.add_right_comm n q 1] using hgq (n + 1) (Nat.succ_pos n)
    have hf'' : Function.Periodic (fun n : ℕ => f (n + 1)) (q * p) := hf'.nat_mul q
    rw [Nat.mul_comm q p] at hf''
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have he := (hf''.mul (hg'.nat_mul p)) m
    change f (m + p * q + 1) * g (m + p * q + 1) = f (m + 1) * g (m + 1) at he
    simpa only [Nat.add_right_comm m (p * q) 1] using he

private theorem boundedPeriodic_prod {ι : Type*} (s : Finset ι)
    (f : ι → ArithmeticSequence) (hf : ∀ i ∈ s, BoundedPeriodic (f i)) :
    BoundedPeriodic (fun n => ∏ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (show BoundedPeriodic (fun _ => 1) from
      ⟨⟨1, zero_le_one, fun _ _ => by simp⟩, 1, Nat.one_pos, fun _ _ => rfl⟩)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact boundedPeriodic_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem weighted_affine_truncation : AffineTruncateSpec.weightedAffineTruncationStatement := by
  intro k L b h v hb hv hu hex hs ψ hψ ε hε
  classical
  let P (N : ℕ) := (prefixIndices (N : ℝ)).filter (fun n : ℕ => ∀ i, 0 < (L i).eval n)
  let A (i : Fin k) (n : ℕ) := b i ((L i).eval n).toNat
  let V (i : Fin k) (n : ℕ) := v i ((L i).eval n).toNat
  let coeff (D : Fin k → ℕ) (i : Fin k) := truncatedAffineCoefficient (L i) (h i) (v i) (D i)
  let B (D : Fin k → ℕ) (i : Fin k) (n : ℕ) := V i n * coeff D i n
  have hP (N n : ℕ) (hn : n ∈ P N) : 0 < n ∧ ∀ i, 0 < (L i).eval (n : ℤ) :=
    ⟨((mem_prefixIndices _ _).mp (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2⟩
  have hperiod (D : Fin k → ℕ) (s : Finset (Fin k)) :
      BoundedPeriodic (fun n => ∏ i ∈ s, coeff D i n) :=
    boundedPeriodic_prod s _ fun i _ =>
      truncatedAffineCoefficient_periodic (L i) (h i) (v i) (D i)
  have happrox : ∀ s : Finset (Fin k), ∀ δ : ℝ, 0 < δ →
      ∃ D : Fin k → ℕ, (∀ i, 1 ≤ D i) ∧ ∀ N : ℕ, 0 < N →
        (∑ n ∈ P N, ‖(∏ i ∈ s, A i n) - (∏ i ∈ s, B D i n)‖) ≤ δ * N := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro δ hδ
      exact ⟨fun _ => 1, fun _ => le_rfl, fun N _ => by
        simpa using mul_nonneg hδ.le (Nat.cast_nonneg N)⟩
    | insert i s hi ih =>
      intro δ hδ
      obtain ⟨D, hD, err⟩ := ih (δ / 2) (by positivity)
      obtain ⟨M, hM, hMb⟩ := (hperiod D s).1
      let C := max 1 M
      have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
      obtain ⟨d, hd, erri⟩ := uniform_affine_truncation
        (L i) (b i) (h i) (v i) (hv i) (hu i) (hex i) (hs i) (δ / (2 * C)) (by positivity)
      refine ⟨Function.update D i d, fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst j
          simpa using hd
        · simpa [Function.update_of_ne hj] using hD j
      intro N hN
      let D' := Function.update D i d
      have heq (n : ℕ) : (∏ j ∈ s, B D' j n) = ∏ j ∈ s, B D j n := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp [D', B, coeff, Function.update_of_ne hji]
      have hbnd (n : ℕ) (hn : n ∈ P N) : ‖∏ j ∈ s, B D j n‖ ≤ C := by
        dsimp [B]
        rw [Finset.prod_mul_distrib, norm_mul, norm_prod]
        have he : (∏ j ∈ s, ‖V j n‖) = 1 := by
          exact Finset.prod_eq_one fun j _ => hu j _ (Int.pos_iff_toNat_pos.mp ((hP N n hn).2 j))
        rw [he, one_mul]
        exact (hMb n (hP N n hn).1).trans (le_max_right _ _)
      change (∑ n ∈ P N, ‖(∏ j ∈ insert i s, A j n) - (∏ j ∈ insert i s, B D' j n)‖) ≤ _
      have hpoint (n : ℕ) (hn : n ∈ P N) :
          ‖(∏ j ∈ insert i s, A j n) - (∏ j ∈ insert i s, B D' j n)‖ ≤
            ‖(∏ j ∈ s, A j n) - (∏ j ∈ s, B D j n)‖ + C * ‖A i n - B D' i n‖ := by
        rw [Finset.prod_insert hi, Finset.prod_insert hi, heq]
        calc
          _ = ‖A i n * ((∏ j ∈ s, A j n) - (∏ j ∈ s, B D j n)) +
              (∏ j ∈ s, B D j n) * (A i n - B D' i n)‖ := by congr 1; ring
          _ ≤ _ := by
            apply (norm_add_le _ _).trans
            rw [norm_mul, norm_mul]
            exact add_le_add
              (mul_le_of_le_one_left (norm_nonneg _) (hb i _ (Int.pos_iff_toNat_pos.mp ((hP N n hn).2 i))))
              (mul_le_mul_of_nonneg_right (hbnd n hn) (norm_nonneg _))
      have hnew :
          (∑ n ∈ P N, ‖A i n - B D' i n‖) ≤ (δ / (2 * C)) * N := by
        simpa [A, B, V, coeff, D'] using
          erri N hN (P N) (Finset.filter_subset _ _) (fun n hn => (hP N n hn).2 i)
      calc
        _ ≤ ∑ n ∈ P N, (‖(∏ j ∈ s, A j n) - (∏ j ∈ s, B D j n)‖ +
              C * ‖A i n - B D' i n‖) := Finset.sum_le_sum hpoint
        _ ≤ (δ / 2) * N + C * ((δ / (2 * C)) * N) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          exact add_le_add (err N hN) (mul_le_mul_of_nonneg_left hnew hC.le)
        _ = _ := by field_simp; ring
  obtain ⟨M, _, hMb⟩ := hψ.1
  let C := max 1 M
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨D, hD, herr⟩ := happrox Finset.univ (ε / C) (div_pos hε hC)
  refine ⟨D, hD, boundedPeriodic_mul hψ (hperiod D Finset.univ), ?_⟩
  intro N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  apply (div_le_iff₀ hn).mpr
  change (∑ n ∈ P N, ‖ψ n * (∏ i, A i n) -
    (ψ n * ∏ i, coeff D i n) * (∏ i, V i n)‖) ≤ ε * N
  have hpoint (n : ℕ) (hn' : n ∈ P N) :
      ‖ψ n * (∏ i, A i n) - (ψ n * ∏ i, coeff D i n) * (∏ i, V i n)‖ ≤
      C * ‖(∏ i, A i n) - (∏ i, B D i n)‖ := by
    have he : (∏ i, B D i n) = (∏ i, coeff D i n) * (∏ i, V i n) := by
      dsimp [B]
      rw [Finset.prod_mul_distrib, mul_comm]
    rw [he, mul_assoc, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hMb n (hP N n hn').1).trans (le_max_right _ _))
      (norm_nonneg _)
  calc
    _ ≤ ∑ n ∈ P N, C * ‖(∏ i, A i n) - (∏ i, B D i n)‖ := Finset.sum_le_sum hpoint
    _ ≤ C * ((ε / C) * N) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (herr N hN) hC.le
    _ = _ := by field_simp

end OrdinaryV89
