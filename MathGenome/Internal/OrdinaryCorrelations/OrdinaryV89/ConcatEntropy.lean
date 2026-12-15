import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ConcatEntropy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ShiftClosure
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Entropy
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.UniformSpace.HeineCantor

open Filter Set
open scoped Topology ENat

namespace OrdinaryV89.ConcatEntropy

open ShiftClosure
noncomputable section

namespace Implementation
def shifts : Spec.shiftsType := ConcatEntropy.shifts
def IsConcatenation : Spec.isConcatenationType := @ConcatEntropy.IsConcatenation
end Implementation

private theorem shift_mem {w : Word} : MapsTo leftShift (shifts w) (shifts w) := by
  rintro _ ⟨s, rfl⟩
  exact ⟨s + 1, funext fun j => by simp [leftShift, Nat.add_left_comm, Nat.add_comm]⟩

private theorem shifts_nonempty (w : Word) : (shifts w).Nonempty :=
  ⟨_, mem_range_self 0⟩

private theorem periodic_reduce {a : ArithmeticSequence} {q : ℕ} (hq : 0 < q)
    (ha : ∀ n, 0 < n → a (n + q) = a n) (s j : ℕ) :
    a (s + j + 1) = a (s % q + j + 1) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs : s < q
    · rw [Nat.mod_eq_of_lt hs]
    · have h₁ : s - q + j + 1 + q = s + j + 1 := by omega
      have h₂ : (s - q) % q = s % q := by
        conv_rhs => rw [show s = s - q + q by omega, Nat.add_mod_right]
      rw [← h₁, ha _ (by omega), ih (s - q) (by omega), h₂]

private theorem phase_cover {r : ℝ} (hr : 0 < r) :
    ∃ P : Finset ℂ, ∀ u : ℂ, ‖u‖ = 1 → ∃ v ∈ P, ‖u - v‖ < r := by
  classical
  have hs : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere _ _
  obtain ⟨P, hP⟩ := hs.elim_finite_subcover (fun v : ℂ => Metric.ball v r)
    (fun _ => Metric.isOpen_ball)
    (fun u _ => mem_iUnion.mpr ⟨u, Metric.mem_ball_self hr⟩)
  refine ⟨P, fun u hu => ?_⟩
  have hu' : u ∈ Metric.sphere (0 : ℂ) 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  obtain ⟨v, hv, huv⟩ := mem_iUnion₂.mp (hP hu')
  exact ⟨v, hv, by simpa [Metric.mem_ball, dist_eq_norm] using huv⟩

private theorem orbit_segment_covers {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y) (hT : LocalUniformity.HasZeroOrbitBallEntropy T)
    (a : ArithmeticSequence) (ha : OneBounded a) (hp : BoundedPeriodic a)
    (f : Y → ℂ) (hf : Continuous f) (hf₁ : ∀ y, ‖f y‖ ≤ 1)
    {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ D : ℕ, ∀ᶠ m : ℕ in atTop, ∃ C : Finset (Fin m → ℂ),
      (C.card : ℝ) ≤ D * Real.exp (e * m) ∧
      ∀ (u : ℂ) (s : ℕ) (y : Y), ‖u‖ = 1 →
        ∃ c ∈ C, ∀ j : Fin m, ‖u * a (s + j + 1) * f ((T^[j.val]) y) - c j‖ ≤ r := by
  classical
  obtain ⟨q, hq, hperiod⟩ := hp.2
  obtain ⟨P, hP⟩ := phase_cover (show 0 < r / 2 by positivity)
  obtain ⟨d, hd, hdf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (r / 2) (by positivity)
  refine ⟨P.card * q, ?_⟩
  filter_upwards [hT d hd e he] with m hm
  obtain ⟨A, hA, hmin⟩ := LocalUniformity.exists_min_orbitBallCover T d hd m
  let letter (v : ℂ) (b : Fin q) (x : Y) (j : Fin m) :=
    v * a (b.val + j + 1) * f ((T^[j.val]) x)
  let C := (P ×ˢ ((Finset.univ : Finset (Fin q)) ×ˢ A)).image
    (fun p => letter p.1 p.2.1 p.2.2)
  have hAc : (A.card : ℝ) ≤ Real.exp (e * m) := by
    rw [← hmin, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hm
  refine ⟨C, ?_, ?_⟩
  · have h := Finset.card_image_le
      (s := P ×ˢ ((Finset.univ : Finset (Fin q)) ×ˢ A))
      (f := fun p => letter p.1 p.2.1 p.2.2)
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
    have h' : (C.card : ℝ) ≤ (P.card : ℝ) * (q * (A.card : ℝ)) := by exact_mod_cast h
    push_cast
    rw [mul_assoc]
    exact h'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAc (by positivity)) (by positivity))
  · intro u s y hu
    obtain ⟨v, hv, huv⟩ := hP u hu
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hA (mem_univ y))
    let b : Fin q := ⟨s % q, Nat.mod_lt _ hq⟩
    refine ⟨letter v b x, Finset.mem_image.mpr
      ⟨(v, b, x), by simp [hv, hx], rfl⟩, fun j => ?_⟩
    have hfx := hdf
      ((LocalUniformity.mem_orbitBall T m hd x y).mp hxy j j.isLt)
    have hfx' : ‖f ((T^[j.val]) y) - f ((T^[j.val]) x)‖ ≤ r / 2 := by
      simpa [dist_eq_norm] using hfx.le
    rw [periodic_reduce hq hperiod s j]
    change ‖u * a (b.val + j + 1) * f ((T^[j.val]) y) -
        v * a (b.val + j + 1) * f ((T^[j.val]) x)‖ ≤ r
    have hw := ha (b.val + j + 1) (by omega)
    calc
      _ = ‖(u * a (b.val + j + 1)) * (f ((T^[j.val]) y) - f ((T^[j.val]) x)) +
          (u - v) * a (b.val + j + 1) * f ((T^[j.val]) x)‖ := by ring_nf
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ r / 2 + r / 2 := by
        simp only [norm_mul, hu, one_mul]
        apply add_le_add
        · exact (mul_le_mul hw hfx' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · calc
            _ ≤ (r / 2 * 1) * 1 := by gcongr; exact hf₁ _
            _ = r / 2 := by simp
      _ = r := by ring

private def PieceCovered (C : (m : ℕ) → Finset (Fin m → ℂ))
    (r : ℝ) (v : ℕ → ℂ) (s m : ℕ) : Prop :=
  ∃ c ∈ C m, ∀ j : Fin m, ‖v (s + j) - c j‖ ≤ r

private theorem all_segment_covers {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y) (hT : LocalUniformity.HasZeroOrbitBallEntropy T)
    (a : ArithmeticSequence) (ha : OneBounded a) (hp : BoundedPeriodic a)
    (f : Y → ℂ) (hf : Continuous f) (hf₁ : ∀ y, ‖f y‖ ≤ 1)
    {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ (D : ℝ) (C : (m : ℕ) → Finset (Fin m → ℂ)), 1 ≤ D ∧
      (∀ m, (C m).card ≤ D * Real.exp (e * m)) ∧
      (∀ m, (fun _ : Fin m => (0 : ℂ)) ∈ C m) ∧
      ∀ m (u : ℂ) (s : ℕ) (y : Y), ‖u‖ = 1 →
        PieceCovered C r (fun j => u * a (s + j + 1) * f ((T^[j]) y)) 0 m := by
  classical
  obtain ⟨D, hD⟩ := orbit_segment_covers T hT a ha hp f hf hf₁ hr he
  obtain ⟨M, hM⟩ := eventually_atTop.mp hD
  choose A hAc hA using fun m => hM (max m M) (le_max_right m M)
  let restrictWord (m : ℕ) (c : Fin (max m M) → ℂ) (j : Fin m) :=
    c (Fin.castLE (le_max_left m M) j)
  let C (m : ℕ) := insert (fun _ => 0) ((A m).image (restrictWord m))
  refine ⟨(D : ℝ) * Real.exp (e * M) + 1, C, by linarith [show 0 ≤ (D : ℝ) * Real.exp (e * M) by positivity], ?_, by simp [C], ?_⟩
  · intro m
    have h₁ : (C m).card ≤ (A m).card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    have h₂ : e * (max m M : ℕ) ≤ e * M + e * m := by
      have h : (max m M : ℕ) ≤ M + m := by omega
      have h' : ((max m M : ℕ) : ℝ) ≤ (M : ℝ) + m := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_left h' he.le]
    have h₃ : 1 ≤ Real.exp (e * m) := Real.one_le_exp (by positivity)
    calc
      _ ≤ ((A m).card : ℝ) + 1 := by exact_mod_cast h₁
      _ ≤ D * Real.exp (e * (max m M : ℕ)) + 1 := add_le_add (hAc m) le_rfl
      _ ≤ D * (Real.exp (e * M) * Real.exp (e * m)) + Real.exp (e * m) := by
        rw [← Real.exp_add]
        exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) (by positivity))
          h₃
      _ = _ := by ring
  · intro m u s y hu
    obtain ⟨c, hc, hc'⟩ := hA m u s y hu
    exact ⟨restrictWord m c, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc),
      fun j => by simpa [restrictWord] using hc' (Fin.castLE (le_max_left m M) j)⟩

private def RespectsCuts (C : (m : ℕ) → Finset (Fin m → ℂ))
    (r : ℝ) (n : ℕ) (B : Finset ℕ) (v : ℕ → ℂ) : Prop :=
  ∀ l h : ℕ, l < h → h ≤ n → (l = 0 ∨ l ∈ B) → (h = n ∨ h ∈ B) →
    (∀ k ∈ B, ¬ (l < k ∧ k < h)) → PieceCovered C r v l (h - l)

private def joinWords {l n : ℕ} (c : Fin l → ℂ) (d : Fin (n - l) → ℂ)
    (j : Fin n) : ℂ :=
  if h : j.val < l then c ⟨j, h⟩ else d ⟨j.val - l, by omega⟩

private theorem cover_of_cuts
    (C : (m : ℕ) → Finset (Fin m → ℂ)) {D e r : ℝ} (hD : 1 ≤ D)
    (hC : ∀ m, ((C m).card : ℝ) ≤ D * Real.exp (e * m))
    (n : ℕ) (B : Finset ℕ) (hB : ∀ k ∈ B, 0 < k ∧ k < n) :
    ∃ A : Finset (Fin n → ℂ), (A.card : ℝ) ≤ Real.exp (e * n) * D ^ (B.card + 1) ∧
      ∀ v : ℕ → ℂ, RespectsCuts C r n B v → ∃ a ∈ A, ∀ j : Fin n, ‖v j - a j‖ ≤ r := by
  classical
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · refine ⟨{fun _ => 0}, ?_, fun v hv => ⟨_, Finset.mem_singleton_self _, fun j => Fin.elim0 j⟩⟩
      simpa using one_le_pow₀ hD (n := B.card + 1)
    by_cases hnB : B.Nonempty
    · let l := B.min' hnB
      have hlmem : l ∈ B := B.min'_mem hnB
      obtain ⟨hl, hln⟩ := hB l hlmem
      let E := (B.erase l).image (fun k => k - l)
      have hlk {k} (hk : k ∈ B.erase l) : l < k :=
        lt_of_le_of_ne (B.min'_le k (Finset.mem_of_mem_erase hk))
          (Ne.symm (Finset.ne_of_mem_erase hk))
      have hE : ∀ k ∈ E, 0 < k ∧ k < n - l := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        have := hlk hj
        have := (hB j (Finset.mem_of_mem_erase hj)).2
        omega
      obtain ⟨A, hA, hcover⟩ := ih (n - l) (by omega) E hE
      let joined := ((C l) ×ˢ A).image (fun p => joinWords (n := n) p.1 p.2)
      refine ⟨joined, ?_, ?_⟩
      · have hcard : (joined.card : ℝ) ≤ ((C l).card : ℝ) * A.card := by
          exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_product (C l) A))
        have hEcard : E.card + 1 ≤ B.card := by
          have h := Finset.card_image_le (s := B.erase l) (f := fun k => k - l)
          have h' := Finset.card_erase_add_one hlmem
          change E.card ≤ (B.erase l).card at h
          omega
        calc
          _ ≤ _ := hcard
          _ ≤ (D * Real.exp (e * l)) * (Real.exp (e * (n - l : ℕ)) * D ^ (E.card + 1)) :=
            mul_le_mul (hC l) hA (by positivity) (by positivity)
          _ = Real.exp (e * n) * D ^ (E.card + 1 + 1) := by
            rw [pow_succ D (E.card + 1)]
            rw [show e * (n : ℝ) = e * l + e * (n - l : ℕ) by
              rw [Nat.cast_sub hln.le]; ring, Real.exp_add]
            ring
          _ ≤ _ := by gcongr
      · intro v hv
        obtain ⟨c, hc, hvc⟩ := hv 0 l hl hln.le (Or.inl rfl) (Or.inr hlmem)
          (fun k hk h => (not_lt_of_ge (B.min'_le _ hk)) h.2)
        simp only [Nat.sub_zero, Nat.zero_add] at hc hvc
        have htail : RespectsCuts C r (n - l) E (fun j => v (l + j)) := by
          have lift_mem {k : ℕ} (hk : k ∈ E) : l + k ∈ B := by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
            rw [Nat.add_sub_of_le (hlk hj).le]
            exact Finset.mem_of_mem_erase hj
          intro x y hxy hyn hx hy hclear
          have hx' : l + x ∈ B := by
            rcases hx with rfl | hx
            · simpa using hlmem
            · exact lift_mem hx
          have hy' : l + y = n ∨ l + y ∈ B := by
            rcases hy with hy | hy
            · exact Or.inl (by omega)
            · exact Or.inr (lift_mem hy)
          have hclear' : ∀ k ∈ B, ¬(l + x < k ∧ k < l + y) := by
            intro k hk hk'
            apply hclear (k - l)
              (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨by omega, hk⟩))
            omega
          have hh := hv (l + x) (l + y) (by omega) (by omega) (Or.inr hx') hy' hclear'
          rw [Nat.add_sub_add_left] at hh
          simpa only [PieceCovered, Nat.add_assoc] using hh
        obtain ⟨d, hd, hvd⟩ := hcover _ htail
        refine ⟨joinWords c d, Finset.mem_image.mpr ⟨(c,d), by simp [hc, hd], rfl⟩, ?_⟩
        intro j
        by_cases hj : j.val < l
        · simpa [joinWords, hj] using hvc ⟨j, hj⟩
        · simpa [joinWords, hj, Nat.add_sub_of_le (Nat.le_of_not_gt hj)] using
            hvd ⟨j.val - l, by omega⟩
    · have hnil : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnB
      subst B
      refine ⟨C n, by simpa [mul_comm] using hC n, fun v hv => ?_⟩
      simpa [PieceCovered] using hv 0 n hn le_rfl (Or.inl rfl) (Or.inl rfl) (by simp)

private theorem exists_block (cut : ℕ → ℕ) (h₀ : cut 0 = 0) (hm : StrictMono cut)
    (k : ℕ) : ∃ i, cut i ≤ k ∧ k < cut (i + 1) := by
  induction k with
  | zero =>
    have h := hm (show 0 < 0 + 1 by decide)
    exact ⟨0, h₀.le, by rwa [h₀] at h⟩
  | succ k ih =>
    obtain ⟨i, hi, hi'⟩ := ih
    by_cases h : k + 1 < cut (i + 1)
    · exact ⟨i, by omega, h⟩
    · have := hm (show i + 1 < i + 1 + 1 by omega)
      exact ⟨i + 1, by omega, by omega⟩

private def ZeroBlock (w : Word) (cut : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ j < cut (i + 1) - cut i, (w (cut i + j) : ℂ) = 0

private theorem active_count (cut : ℕ → ℕ) (hm : StrictMono cut)
    (I : Finset ℕ) {s n L : ℕ} (hL : 0 < L)
    (hI : ∀ i ∈ I, cut i < s + n ∧ s < cut (i + 1) ∧ L ≤ cut (i + 1) - cut i) :
    I.card ≤ n / L + 2 := by
  let J := I.filter (fun i => cut i < s)
  let H := I.filter (fun i => ¬ cut i < s)
  have hJ : J.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    rcases lt_trichotomy i j with h | h | h
    · have := hm.monotone (show i + 1 ≤ j by omega)
      have := (hI i hi'.1).2.1
      omega
    · exact h
    · have := hm.monotone (show j + 1 ≤ i by omega)
      have := (hI j hj'.1).2.1
      omega
  let index (i : ℕ) := (cut i - s) / L
  have hd {i j : ℕ} (hi : i ∈ H) (hij : i < j) : index i < index j := by
    have hi' := Finset.mem_filter.mp hi
    have := (hI i hi'.1).2.2
    have := hm.monotone (show i + 1 ≤ j by omega)
    have hstep : cut i - s + L * 1 ≤ cut j - s := by omega
    exact (show index i < (cut i - s + L * 1) / L by
      rw [Nat.add_mul_div_left _ _ hL]; exact Nat.lt_succ_self _).trans_le
        (Nat.div_le_div_right hstep)
  have hH : H.card ≤ n / L + 1 := by
    rw [← Finset.card_range (n / L + 1)]
    apply Finset.card_le_card_of_injOn index
    · intro i hi
      have := (hI i (Finset.mem_filter.mp hi).1).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro i hi j hj h
      rcases lt_trichotomy i j with hij | hij | hij
      · exact ((hd hi hij).ne h).elim
      · exact hij
      · exact ((hd hj hij).ne h.symm).elim
  have hsum : J.card + H.card = I.card := Finset.card_filter_add_card_filter_not _
  omega

private theorem find_window_cuts {Y : Type*} (T : Y → Y) (a : ArithmeticSequence)
    (f : Y → ℂ) (w : Word) (cut : ℕ → ℕ) (h₀ : cut 0 = 0) (hm : StrictMono cut)
    (hword : ∀ i, ZeroBlock w cut i ∨ ∃ (u : ℂ) (t : ℕ) (y : Y), ‖u‖ = 1 ∧
      ∀ j < cut (i + 1) - cut i,
        (w (cut i + j) : ℂ) = u * a (t + j + 1) * f ((T^[j]) y))
    (C : (m : ℕ) → Finset (Fin m → ℂ)) {r : ℝ} (hr : 0 ≤ r)
    (hzero : ∀ m, (fun _ : Fin m => (0 : ℂ)) ∈ C m)
    (horbit : ∀ m (u : ℂ) (s : ℕ) (y : Y), ‖u‖ = 1 →
      PieceCovered C r (fun j => u * a (s + j + 1) * f ((T^[j]) y)) 0 m)
    {L s n : ℕ} (hL : 0 < L)
    (hlong : ∀ i, s < cut (i + 1) → ¬ZeroBlock w cut i → L ≤ cut (i + 1) - cut i) :
    ∃ B : Finset ℕ, B ⊆ Finset.range n ∧ B.card ≤ 2 * (n / L + 2) ∧
      (∀ k ∈ B, 0 < k) ∧ RespectsCuts C r n B (fun j => (w (s + j) : ℂ)) := by
  classical
  let I := (Finset.range (s + n)).filter fun i =>
    cut i < s + n ∧ s < cut (i + 1) ∧ ¬ZeroBlock w cut i
  have hI {i : ℕ} (hi : i ∈ I) :
      cut i < s + n ∧ s < cut (i + 1) ∧ ¬ZeroBlock w cut i :=
    (Finset.mem_filter.mp hi).2
  have hci := active_count cut hm I hL fun i hi =>
    ⟨(hI hi).1, (hI hi).2.1, hlong i (hI hi).2.1 (hI hi).2.2⟩
  let raw := I.image (fun i => cut i - s) ∪ I.image (fun i => cut (i + 1) - s)
  let B := raw.filter (fun k => 0 < k ∧ k < n)
  refine ⟨B, fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2.2, ?_,
    fun k hk => (Finset.mem_filter.mp hk).2.1, ?_⟩
  · calc
      B.card ≤ raw.card := Finset.card_filter_le _ _
      _ ≤ (I.image (fun i => cut i - s)).card + (I.image (fun i => cut (i + 1) - s)).card :=
        Finset.card_union_le _ _
      _ ≤ I.card + I.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ _ := by omega
  · intro l h hlh hhn _ _ hclear
    by_cases hz : ∀ j : Fin (h - l), (w (s + (l + j)) : ℂ) = 0
    · exact ⟨_, hzero _, fun j => by simpa [hz j] using hr⟩
    · push Not at hz
      obtain ⟨j, hj⟩ := hz
      have hjlt := j.isLt
      obtain ⟨i, hi₁, hi₂⟩ := exists_block cut h₀ hm (s + (l + j))
      have hnonzero : ¬ ZeroBlock w cut i := by
        intro hz'
        exact hj (by simpa [Nat.add_sub_of_le hi₁] using hz' (s + (l + j) - cut i) (by omega))
      have hi : i ∈ I := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt (hm.id_le i) (by omega)),
          by omega, by omega, hnonzero⟩
      have hleft : cut i ≤ s + l := by
        by_contra! HH
        have hc : cut i - s ∈ B := Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), by omega, by omega⟩
        exact hclear _ hc ⟨by omega, by omega⟩
      have hright : s + h ≤ cut (i + 1) := by
        by_contra! HH
        have hc : cut (i + 1) - s ∈ B := Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi), by omega, by omega⟩
        exact hclear _ hc ⟨by omega, by omega⟩
      obtain ⟨u, t, y, hu, hy⟩ := (hword i).resolve_left hnonzero
      let shift := s + l - cut i
      obtain ⟨c, hc, hc'⟩ := horbit (h - l) u (t + shift) ((T^[shift]) y) hu
      refine ⟨c, hc, fun j' => ?_⟩
      have hj' := j'.isLt
      have hidx : cut i + (shift + j'.val) = s + (l + j') := by dsimp [shift]; omega
      have hrange : shift + j'.val < cut (i + 1) - cut i := by dsimp [shift]; omega
      have heq := hy (shift + j'.val) hrange
      rw [hidx, Nat.add_comm shift j'.val, Function.iterate_add_apply] at heq
      simpa only [heq, Nat.zero_add, Nat.add_assoc, Nat.add_left_comm j'.val shift] using hc' j'

private theorem cover_for_cut_patterns
    (C : (m : ℕ) → Finset (Fin m → ℂ)) {D e r : ℝ} (hD : 1 ≤ D)
    (hC : ∀ m, ((C m).card : ℝ) ≤ D * Real.exp (e * m)) (n b : ℕ) :
    ∃ A : Finset (Fin n → ℂ),
      (A.card : ℝ) ≤ Real.exp (e * n) * D ^ (b + 1) *
        ∑ j ∈ Finset.range (b + 1), (n.choose j : ℝ) ∧
      ∀ (B : Finset ℕ), (∀ k ∈ B, 0 < k ∧ k < n) → B.card ≤ b →
        ∀ v : ℕ → ℂ, RespectsCuts C r n B v → ∃ a ∈ A, ∀ j : Fin n, ‖v j - a j‖ ≤ r := by
  classical
  let patterns := (Finset.range (b + 1)).biUnion fun j =>
    (Finset.range n).powersetCard j
  have hp {B : Finset ℕ} (hB : B ∈ patterns) :
      B ⊆ Finset.range n ∧ B.card ≤ b := by
    obtain ⟨j, hj, hBj⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_powersetCard.mp hBj
    exact ⟨hb₁, by rw [hb₂]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩
  let S (B : Finset ℕ) := ∀ k ∈ B, 0 < k ∧ k < n
  let A (B : Finset ℕ) := if h : S B then (cover_of_cuts C (r := r) hD hC n B h).choose else ∅
  have hA (B : Finset ℕ) (h : S B) := (cover_of_cuts C (r := r) hD hC n B h).choose_spec
  have hcard (B : Finset ℕ) (hB : B ∈ patterns) :
      ((A B).card : ℝ) ≤ Real.exp (e * n) * D ^ (b + 1) := by
    by_cases h : S B
    · simp only [A, dite_eq_left h]
      apply (hA B h).1.trans
      have := (hp hB).2
      gcongr
    · simp only [A, dite_eq_right h, Finset.card_empty, Nat.cast_zero]
      positivity
  refine ⟨patterns.biUnion A, ?_, ?_⟩
  · have hc : ((patterns.biUnion A).card : ℝ) ≤ ∑ B ∈ patterns, ((A B).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := patterns) (t := A))
    have hpc : (patterns.card : ℝ) ≤ ∑ j ∈ Finset.range (b + 1), (n.choose j : ℝ) := by
      have h := Finset.card_biUnion_le (s := Finset.range (b + 1))
        (t := fun j => (Finset.range n).powersetCard j)
      simp only [Finset.card_powersetCard, Finset.card_range] at h
      exact_mod_cast h
    calc
      _ ≤ _ := hc
      _ ≤ ∑ _B ∈ patterns, Real.exp (e * n) * D ^ (b + 1) := Finset.sum_le_sum hcard
      _ = Real.exp (e * n) * D ^ (b + 1) * patterns.card := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpc (by positivity)
  · intro B hB hb v hv
    have hBp : B ∈ patterns := Finset.mem_biUnion.mpr
      ⟨B.card, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hb),
        Finset.mem_powersetCard.mpr ⟨fun k hk => Finset.mem_range.mpr (hB k hk).2, rfl⟩⟩
    obtain ⟨c, hc, hvc⟩ := (hA B hB).2 v hv
    have hS : S B := hB
    exact ⟨c, Finset.mem_biUnion.mpr ⟨B, hBp, by simpa only [A, dite_eq_left hS] using hc⟩, hvc⟩

theorem quantitativeCovers : Spec.quantitativeCoversStatement := by
  classical
  intro Y _ _ _ T _ hT a ha hp f hf hf₁ w hw r e hr he
  obtain ⟨cut, h₀, hmono, hword, hlength⟩ := hw
  obtain ⟨D, C, hD, hC, hzero, horbit⟩ := all_segment_covers T hT a ha hp f hf hf₁ hr he
  refine ⟨D, hD, fun L hL => ?_⟩
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp (hlength L)
  let s₀ := cut i₀
  refine ⟨(s₀ : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) s₀], ?_⟩
  filter_upwards [eventually_ge_atTop (4 * L)] with n hn
  let b := 3 * n / L
  have hL' : 0 < L := by omega
  have hquot : 4 ≤ n / L := (Nat.le_div_iff_mul_le hL').mpr hn
  have hquot' : 3 * (n / L) ≤ b := (Nat.le_div_iff_mul_le hL').mpr
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  obtain ⟨A, hA, hcover⟩ := cover_for_cut_patterns C hD hC n b
  let initial := (Finset.range s₀).image (fun s (j : Fin n) => (w (s + j) : ℂ))
  refine ⟨initial ∪ A, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    by_cases hs : s < s₀
    · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hs)),
        fun _ => by simpa using hr.le⟩
    · have hlong (i : ℕ) (hi : s < cut (i + 1)) (hz : ¬ ZeroBlock w cut i) :
          L ≤ cut (i + 1) - cut i := by
        apply (hi₀ i ?_).resolve_right hz
        by_contra! hh
        have hle := hmono.monotone (show i + 1 ≤ i₀ by omega)
        change s < cut (i + 1) at hi
        exact hs (hi.trans_le hle)
      obtain ⟨B, hB, hBc, hB₀, hFits⟩ :=
        find_window_cuts T a f w cut h₀ hmono hword C hr.le hzero horbit hL' hlong
      obtain ⟨c, hc, hvc⟩ := hcover B
        (fun k hk => ⟨hB₀ k hk, Finset.mem_range.mp (hB hk)⟩)
        (by omega) _ hFits
      exact ⟨c, Finset.mem_union_right _ hc, hvc⟩
  · let bound := Real.exp (e * n) * D ^ (b + 1) *
        ∑ j ∈ Finset.range (b + 1), (n.choose j : ℝ)
    have hbound : 1 ≤ bound := by
      have hsum : 1 ≤ ∑ j ∈ Finset.range (b + 1), (n.choose j : ℝ) := by
        simpa using (Finset.single_le_sum
          (s := Finset.range (b + 1)) (f := fun j => (n.choose j : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ b)))
      calc
        1 = (1 : ℝ) * 1 * 1 := by ring
        _ ≤ bound := by
          dsimp [bound]
          gcongr
          · exact Real.one_le_exp (by positivity)
          · exact one_le_pow₀ hD
    have hcard : ((initial ∪ A).card : ℝ) ≤ (s₀ : ℝ) + A.card := by
      have hh : initial.card ≤ s₀ := Finset.card_image_le.trans (Finset.card_range _).le
      exact_mod_cast (Finset.card_union_le initial A).trans (Nat.add_le_add_right hh _)
    calc
      _ ≤ _ := hcard
      _ ≤ (s₀ : ℝ) + bound := add_le_add le_rfl hA
      _ ≤ ((s₀ : ℝ) + 1) * bound := by
        have h := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) s₀)
        linarith

private theorem binomial_prefix_bound {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    {n b : ℕ} (hb : (b : ℝ) ≤ α * n) :
    ∑ j ∈ Finset.range (b + 1), (n.choose j : ℝ) ≤ Real.exp (Real.binEntropy α * n) := by
  have hβ : 0 < 1 - α := by linarith
  have hbn : b ≤ n := by
    suffices (b : ℝ) ≤ (n : ℝ) by exact_mod_cast this
    exact hb.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hlog : Real.log α ≤ Real.log (1 - α) :=
    (Real.log_le_log_iff hα hβ).mpr (by linarith)
  have hterm (j : ℕ) (hj : j ∈ Finset.range (b + 1)) :
      Real.exp (-(Real.binEntropy α * n)) ≤ α ^ j * (1 - α) ^ (n - j) := by
    have hjb := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hja : (j : ℝ) ≤ α * n := (show (j : ℝ) ≤ b by exact_mod_cast hjb).trans hb
    calc
      _ ≤ Real.exp ((j : ℝ) * Real.log α + ((n - j : ℕ) : ℝ) * Real.log (1 - α)) := by
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_sub (hjb.trans hbn), Real.binEntropy, Real.log_inv, Real.log_inv]
        nlinarith [mul_nonneg (sub_nonneg.mpr hja) (sub_nonneg.mpr hlog)]
      _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log hα, Real.exp_log hβ]
  have hs :
      Real.exp (-(Real.binEntropy α * n)) *
        (∑ j ∈ Finset.range (b + 1), (n.choose j : ℝ)) ≤ 1 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range (b + 1), α ^ j * (1 - α) ^ (n - j) * (n.choose j : ℝ) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hterm j hj) (by positivity)
      _ ≤ ∑ j ∈ Finset.range (n + 1), α ^ j * (1 - α) ^ (n - j) * (n.choose j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.add_le_add_right hbn 1)) (fun _ _ _ => by positivity)
      _ = 1 := by rw [← add_pow, show α + (1 - α) = 1 by ring, one_pow]
  rw [Real.exp_neg, ← div_eq_inv_mul] at hs
  exact (div_le_iff₀ (Real.exp_pos _)).mp hs |>.trans_eq (one_mul _)

theorem prefixCovers : Spec.prefixCoversStatement := by
  intro Y _ _ _ T hT hTE a ha hp f hf hf₁ w hw r hr ε hε
  obtain ⟨D, hD, hbound⟩ :=
    quantitativeCovers T hT hTE a ha hp f hf hf₁ w hw r (ε / 3) hr (by positivity)
  let α (L : ℕ) := 3 / (L : ℝ)
  have hα : Tendsto α atTop (𝓝 0) := by
    simpa [α, div_eq_mul_inv] using
      (tendsto_const_nhds (x := (3 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hEnt : Tendsto (fun L => Real.binEntropy (α L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.binEntropy_zero] using
      Real.binEntropy_continuous.continuousAt.tendsto.comp hα
  have hLog : Tendsto (fun L => α L * Real.log D) atTop (𝓝 0) := by
    simpa using hα.mul_const (Real.log D)
  obtain ⟨L, hL, hL₁, hL₂⟩ : ∃ L : ℕ, 9 ≤ L ∧
      Real.binEntropy (α L) < ε / 6 ∧ α L * Real.log D < ε / 6 := by
    have hAll : ∀ᶠ L : ℕ in atTop, 9 ≤ L ∧
        Real.binEntropy (α L) < ε / 6 ∧ α L * Real.log D < ε / 6 :=
      (eventually_ge_atTop 9).and ((hEnt.eventually_lt_const (by positivity)).and
        (hLog.eventually_lt_const (by positivity)))
    exact hAll.exists
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hAL : 0 < α L := div_pos (by norm_num) hLpos
  have hAL' : α L ≤ 1 / 2 := by
    apply (div_le_iff₀ hLpos).mpr
    have hh : (9 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  obtain ⟨P, hP, hPbound⟩ := hbound L (by omega)
  let N := ⌈Real.log (P * D) / (ε / 3)⌉₊
  filter_upwards [hPbound, eventually_ge_atTop N] with n hn hN
  obtain ⟨A, hA, HA⟩ := hn
  refine ⟨A, hA, HA.trans ?_⟩
  let b := 3 * n / L
  have hb : (b : ℝ) ≤ α L * n := by
    have hn' : b * L ≤ 3 * n := Nat.div_mul_le_self _ _
    have hn'' : (b : ℝ) * L ≤ 3 * n := by exact_mod_cast hn'
    change (b : ℝ) ≤ (3 / (L : ℝ)) * n
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hLpos).mpr hn''
  have hD₀ : 0 < D := by linarith
  have hPow : D ^ (b + 1) ≤ D * Real.exp ((α L * Real.log D) * n) := by
    rw [pow_succ']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ = Real.exp ((b : ℝ) * Real.log D) := by rw [Real.exp_nat_mul, Real.exp_log hD₀]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_right hb (Real.log_nonneg hD)])
  have hConst : P * D ≤ Real.exp (ε / 3 * n) := by
    have hreal : Real.log (P * D) / (ε / 3) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN)
    rw [← Real.exp_log (show 0 < P * D by positivity)]
    apply Real.exp_le_exp.mpr
    linarith [(div_le_iff₀ (show 0 < ε / 3 by positivity)).mp hreal]
  have hSum := binomial_prefix_bound hAL hAL' hb
  change P * (Real.exp (ε / 3 * n) * D ^ (b + 1) *
    ∑ j ∈ Finset.range (b + 1), (n.choose j : ℝ)) ≤ _
  calc
    _ ≤ P * (Real.exp (ε / 3 * n) * (D * Real.exp ((α L * Real.log D) * n)) *
          Real.exp (Real.binEntropy (α L) * n)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hPow (by positivity)) hSum
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
    _ = (P * D) * (Real.exp (ε / 3 * n) * Real.exp ((α L * Real.log D) * n) *
        Real.exp (Real.binEntropy (α L) * n)) := by ring
    _ ≤ Real.exp (ε / 3 * n) *
        (Real.exp (ε / 3 * n) * Real.exp ((α L * Real.log D) * n) *
          Real.exp (Real.binEntropy (α L) * n)) := mul_le_mul_of_nonneg_right hConst (by positivity)
    _ ≤ _ := by
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hL₁.le (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_right hL₂.le (Nat.cast_nonneg (α := ℝ) n)]

theorem zeroEntropy : Spec.zeroEntropyStatement := by
  intro Y _ _ _ T hT hTE a ha hp f hf hf₁ w hw
  obtain ⟨m, hm, hd, h⟩ := ShiftClosure.zeroEntropy
  exact ⟨m, hm, hd, h (shifts w) (shifts_nonempty w) shift_mem
    (prefixCovers T hT hTE a ha hp f hf hf₁ w hw)⟩

end
end OrdinaryV89.ConcatEntropy
