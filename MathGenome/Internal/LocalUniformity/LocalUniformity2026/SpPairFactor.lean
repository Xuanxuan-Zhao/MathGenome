import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpPairFactor
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ResultV
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LocalUniformity.SpPairFactor

universe u v

open LieModule SpPairFactorSpec
open scoped BigOperators

noncomputable section

/-- Select a residue class, and pull its one-bounded periodic multiplier
out of the sum. -/
theorem exists_residue_with_large_sum (S : Finset ℤ) (v f : ℤ → ℂ)
    (q : ℕ) (hq : 0 < q) (hv : Function.Periodic v (q : ℤ))
    (hv₁ : ∀ n, ‖v n‖ ≤ 1) {σ : ℝ}
    (hb : σ ≤ ‖∑ n ∈ S, v n * f n‖) :
    ∃ r : Fin q, σ / (q : ℝ) ≤ ‖∑ n ∈ S.filter (fun n => n % (q : ℤ) = (r.val : ℤ)), f n‖ := by
  have hqZ : 0 < (q : ℤ) := by exact_mod_cast hq
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  let e (n : ℤ) : Fin q := ⟨(n % (q : ℤ)).toNat, by
    have h₁ := Int.emod_nonneg n hqZ.ne'
    have h₂ := Int.emod_lt_of_pos n hqZ
    omega⟩
  have he (n : ℤ) : (e n).val = (n % (q : ℤ)).toNat := rfl
  have hc (n : ℤ) : (e n).val = (n % (q : ℤ)) := by
    rw [he, Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')]
  let w (r : Fin q) := ∑ n ∈ S.filter (fun n => e n = r), f n
  have hsplit : ∑ n ∈ S, v n * f n = ∑ r : Fin q, v (r.val : ℤ) * w r := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := e)
      (fun _ _ => Finset.mem_univ _) (fun n => v n * f n)]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hnr := (Finset.mem_filter.mp hn).2
    have hmod : n % (q : ℤ) = r.val := by rw [← hc, hnr]
    rw [show v n = v (r.val : ℤ) by
      conv_lhs => rw [← Int.emod_add_mul_ediv n (q : ℤ), hmod]
      simpa [mul_comm (q : ℤ)] using (hv.int_mul (n / (q : ℤ))) (r.val : ℤ)]
  have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
    ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ (fun r => ‖w r‖) hne
  refine ⟨r, (div_le_iff₀ hqR).mpr ?_⟩
  have hfilt : S.filter (fun n => n % (q : ℤ) = (r.val : ℤ)) =
      S.filter (fun n => e n = r) := by
    ext n
    simp only [Finset.mem_filter, ← hc]
    exact and_congr_right fun _ => by
      constructor
      · intro hh
        exact Fin.ext (by exact_mod_cast hh)
      · rintro rfl
        rfl
  rw [hfilt]
  rw [hsplit] at hb
  refine hb.trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ _i : Fin q, ‖w r‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      simpa using mul_le_mul (hv₁ (i.val : ℤ)) (hr i hi) (norm_nonneg _) zero_le_one
    _ = ‖w r‖ * (q : ℝ) := by simp [mul_comm]

/-- The residue class of an integer interval is a progression whose size is the
difference of the two integer quotients. -/
theorem sum_Ioc_residue (a b q r : ℤ) (hq : 0 < q) (hr₀ : 0 ≤ r) (hrq : r < q)
    (f : ℤ → ℂ) :
    (∑ n ∈ (Finset.Ioc a b).filter (fun n => n % q = r), f n) =
      ∑ j ∈ Finset.range ((b - r) / q - (a - r) / q).toNat,
        f (r + q * ((a - r) / q + 1 + (j : ℤ))) := by
  let e : ℤ ↪ ℤ :=
    ⟨fun n => r + q * n, fun x y h =>
      mul_left_cancel₀ hq.ne' (add_left_cancel h)⟩
  have he (n : ℤ) : e n = r + q * n := rfl
  have hsupp :
      (Finset.Ioc a b).filter (fun n => n % q = r) =
        (Finset.Ioc ((a - r) / q) ((b - r) / q)).map e := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_map, he]
    constructor
    · rintro ⟨⟨ha, hb⟩, hn⟩
      have heq : r + q * (n / q) = n := by rw [← hn, Int.emod_add_mul_ediv]
      have ham : a - r < (n / q) * q := by linarith [mul_comm q (n / q)]
      have hbm : (n / q) * q ≤ b - r := by linarith [mul_comm q (n / q)]
      exact ⟨n / q, ⟨(Int.ediv_lt_iff_lt_mul hq).mpr ham,
        (Int.le_ediv_iff_mul_le hq).mpr hbm⟩, heq⟩
    · rintro ⟨j, ⟨ha, hb⟩, rfl⟩
      have ham := (Int.ediv_lt_iff_lt_mul hq).mp ha
      have hbm := (Int.le_ediv_iff_mul_le hq).mp hb
      refine ⟨⟨by linarith [mul_comm q j], by linarith [mul_comm q j]⟩, ?_⟩
      simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr₀ hrq]
  rw [hsupp, Finset.sum_map, Int.Ioc_eq_finset_map, Finset.sum_map]
  rfl

/-- A one-bounded mask multiplies the maximum unweighted prefix sum by at
most one plus its total variation. -/
theorem norm_weighted_sum_le_of_prefix_le
    (w f : ℕ → ℂ) (n : ℕ) {A V : ℝ} (hA : 0 ≤ A)
    (hw : ‖w (n - 1)‖ ≤ 1)
    (hV : ∑ i ∈ Finset.range (n - 1), ‖w (i + 1) - w i‖ ≤ V)
    (hf : ∀ j ≤ n, ‖∑ i ∈ Finset.range j, f i‖ ≤ A) :
    ‖∑ i ∈ Finset.range n, w i * f i‖ ≤ (1 + V) * A := by
  rw [← show (∑ i ∈ Finset.range n, w i • f i) =
    ∑ i ∈ Finset.range n, w i * f i from rfl, Finset.sum_range_by_parts]
  apply (norm_sub_le _ _).trans
  have hfirst : ‖w (n - 1) • ∑ i ∈ Finset.range n, f i‖ ≤ A := by
    rw [norm_smul]
    simpa using mul_le_mul hw (hf n le_rfl) (norm_nonneg _) zero_le_one
  have hsecond : ‖∑ i ∈ Finset.range (n - 1),
      (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), f j‖ ≤ V * A := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (n - 1), ‖w (i + 1) - w i‖ * A := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hf (i + 1) (by omega)) (norm_nonneg _)
      _ = (∑ i ∈ Finset.range (n - 1), ‖w (i + 1) - w i‖) * A := by
        rw [Finset.sum_mul]
      _ ≤ V * A := mul_le_mul_of_nonneg_right hV hA
  exact (add_le_add hfirst hsecond).trans_eq (by ring)

/-- Retain a mask-free prefix of substantial length and mean from a
large weighted sum on a single residue class. -/
theorem exists_prefix_of_weighted_sum
    (w f : ℕ → ℂ) (n : ℕ) {V σ : ℝ} (hσ : 0 < σ)
    (hw : ‖w (n - 1)‖ ≤ 1)
    (hV : ∑ i ∈ Finset.range (n - 1), ‖w (i + 1) - w i‖ ≤ V)
    (hf : ∀ i < n, ‖f i‖ ≤ 1) (hb : σ ≤ ‖∑ i ∈ Finset.range n, w i * f i‖) :
    ∃ j ≤ n, 0 < j ∧ σ / (1 + V) ≤ (j : ℝ) ∧
      σ / ((1 + V) * (n : ℝ)) ≤ ‖(∑ i ∈ Finset.range j, f i) / (j : ℂ)‖ := by
  have hV₀ : 0 ≤ V := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hV
  have hV₁ : 0 < 1 + V := by positivity
  let S (j : ℕ) := ‖∑ i ∈ Finset.range j, f i‖
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) S
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlarge : σ / (1 + V) ≤ S j := (div_le_iff₀ hV₁).mpr
    ((hb.trans (norm_weighted_sum_le_of_prefix_le w f n (norm_nonneg _) hw hV
      (fun i hi => hjmax i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))))).trans_eq (mul_comm _ _))
  have hjpos : 0 < j := by
    by_contra! h
    have he : j = 0 := Nat.eq_zero_of_le_zero h
    have hz : S j = 0 := by simp [S, he]
    have hp : 0 < σ / (1 + V) := div_pos hσ hV₁
    linarith
  refine ⟨j, hjn, hjpos, hlarge.trans ?_, ?_⟩
  · calc
      S j ≤ ∑ i ∈ Finset.range j, ‖f i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range j, (1 : ℝ) :=
        Finset.sum_le_sum fun i hi => hf i ((Finset.mem_range.mp hi).trans_le hjn)
      _ = j := by simp
  · have hjR : 0 < (j : ℝ) := by exact_mod_cast hjpos
    have hnR : (j : ℝ) ≤ n := by exact_mod_cast hjn
    rw [norm_div, Complex.norm_natCast, ← div_div]
    exact (div_le_div_of_nonneg_left (by positivity) hjR hnR).trans
      (div_le_div_of_nonneg_right hlarge hjR.le)

/-- A Lipschitz mask and a periodic mask can be removed at a cost controlled
by the period and the variation over the full overlap. -/
theorem exists_progression_of_masked_sum (a b : ℤ) (q : ℕ) (hq : 0 < q)
    (hab : a < b) (v w f : ℤ → ℂ) (hv : Function.Periodic v (q : ℤ))
    (hv₁ : ∀ n, ‖v n‖ ≤ 1)
    (hw : ∀ n ∈ Finset.Ioc a b, ‖w n‖ ≤ 1)
    (hf : ∀ n ∈ Finset.Ioc a b, ‖f n‖ ≤ 1) {K σ : ℝ}
    (hK : 0 ≤ K) (hσ : 0 < σ)
    (hLip : ∀ n ∈ Finset.Ioc a b, ∀ m ∈ Finset.Ioc a b,
      ‖w n - w m‖ ≤ K * |(n : ℝ) - (m : ℝ)|)
    (hBias : σ ≤ ‖∑ n ∈ Finset.Ioc a b, v n * (w n * f n)‖) :
    ∃ (r : ℤ) (n : ℕ), 0 < n ∧
      (∀ i < n, r + (q : ℤ) * ((i : ℤ) + 1) ∈ Finset.Ioc a b) ∧
      σ / ((q : ℝ) * (1 + K * ((b : ℝ) - (a : ℝ)))) ≤ (n : ℝ) ∧
      σ / ((q : ℝ) * (1 + K * ((b : ℝ) - (a : ℝ))) * ((b : ℝ) - (a : ℝ))) ≤
        ‖(∑ i ∈ Finset.range n, f (r + (q : ℤ) * ((i : ℤ) + 1))) / (n : ℂ)‖ := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqZ : 0 < (q : ℤ) := by exact_mod_cast hq
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  obtain ⟨r, hr⟩ := exists_residue_with_large_sum (Finset.Ioc a b) v
    (fun n => w n * f n) q hq hv hv₁ hBias
  let r₀ : ℤ := r.val
  let lo := (a - r₀) / (q : ℤ)
  let hi := (b - r₀) / (q : ℤ)
  let N := (hi - lo).toNat
  let p (i : ℕ) := r₀ + (q : ℤ) * (lo + 1 + (i : ℤ))
  have hr₀ : 0 ≤ r₀ := Int.natCast_nonneg _
  have hrq : r₀ < (q : ℤ) := by
    change (r.val : ℤ) < (q : ℤ)
    exact_mod_cast r.isLt
  rw [sum_Ioc_residue a b q r₀ hqZ hr₀ hrq] at hr
  change σ / (q : ℝ) ≤ ‖∑ i ∈ Finset.range N, w (p i) * f (p i)‖ at hr
  have hN : 0 < N := by
    by_contra! hN
    have hz : N = 0 := Nat.eq_zero_of_le_zero hN
    have hp : 0 < σ / (q : ℝ) := div_pos hσ hqR
    simp [hz, hp.not_ge] at hr
  have hmem (i : ℕ) (hi' : i < N) : p i ∈ Finset.Ioc a b := by
    have hl : lo < lo + 1 + (i : ℤ) := by omega
    have hu : lo + 1 + (i : ℤ) ≤ hi := by omega
    have h₁ := (Int.ediv_lt_iff_lt_mul hqZ).mp hl
    have h₂ := (Int.le_ediv_iff_mul_le hqZ).mp hu
    rw [Finset.mem_Ioc]
    dsimp only [p]
    rw [mul_comm (q : ℤ)]
    exact ⟨by omega, by omega⟩
  have hpstep (i : ℕ) : p (i + 1) - p i = (q : ℤ) := by simp [p, mul_add]
  have hspan : (N - 1 : ℕ) * (q : ℤ) ≤ b - a := by
    have hl := (Finset.mem_Ioc.mp (hmem 0 hN)).1
    have hu := (Finset.mem_Ioc.mp (hmem (N - 1) (by omega))).2
    have hp : p (N - 1) - p 0 = (N - 1 : ℕ) * (q : ℤ) := by simp [p]; ring
    omega
  have hNR : (N : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    have hl := (Finset.mem_Ioc.mp (hmem 0 hN)).1
    have hu := (Finset.mem_Ioc.mp (hmem (N - 1) (by omega))).2
    have hh : (N - 1 : ℕ) ≤ (N - 1 : ℕ) * q := Nat.le_mul_of_pos_right _ hq
    have hm : (N - 1 : ℕ) * (q : ℤ) = p (N - 1) - p 0 := by simp [p]; ring
    have hh' : ((N - 1 : ℕ) : ℤ) ≤ p (N - 1) - p 0 := by
      rw [← hm]
      exact_mod_cast hh
    have hh'' : (N : ℤ) ≤ b - a := by omega
    exact_mod_cast hh''
  have hvar : ∑ i ∈ Finset.range (N - 1), ‖w (p (i + 1)) - w (p i)‖ ≤
      K * ((b : ℝ) - (a : ℝ)) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (N - 1), K * (q : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi'
        have hi'' := Finset.mem_range.mp hi'
        have hs : (p (i + 1) : ℝ) - (p i : ℝ) = (q : ℝ) := by exact_mod_cast hpstep i
        simpa only [hs, abs_of_pos hqR] using
          hLip (p (i + 1)) (hmem _ (by omega)) (p i) (hmem _ (by omega))
      _ = K * ((N - 1 : ℕ) * (q : ℝ)) := by simp; ring
      _ ≤ K * ((b : ℝ) - (a : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hspan) hK
  obtain ⟨j, hj, hjpos, hjlen, hjmean⟩ :=
    exists_prefix_of_weighted_sum (w ∘ p) (f ∘ p) N (div_pos hσ hqR)
      (hw _ (hmem _ (by omega))) hvar (fun i hi => hf _ (hmem _ hi)) hr
  have hp' (i : ℕ) : r₀ + (q : ℤ) * lo + (q : ℤ) * ((i : ℤ) + 1) = p i := by
    simp only [p]
    ring
  refine ⟨r₀ + (q : ℤ) * lo, j, hjpos, ?_, ?_, ?_⟩
  · intro i hi
    rw [hp']
    exact hmem i (hi.trans_le hj)
  · rwa [div_div] at hjlen
  · simp_rw [hp']
    rw [div_div, ← mul_assoc] at hjmean
    refine (div_le_div_of_nonneg_left hσ.le ?_ ?_).trans hjmean
    · have hNRpos : 0 < (N : ℝ) := by exact_mod_cast hN
      positivity
    · gcongr

section WindowMasks

open SpecdefSpec GridDSpec
open scoped ComplexConjugate

private theorem norm_mul_sub_mul_le {a b c d : ℂ}
    (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  rw [show a * b - c * d = (a - c) * d + a * (b - d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  nlinarith [mul_le_mul_of_nonneg_left hd (norm_nonneg (a - c)),
    mul_le_mul_of_nonneg_right ha (norm_nonneg (b - d))]

private theorem norm_sub_smoothMask {b : ℝ → ℂ} {Q x y : ℝ}
    (hb : IsSmoothMask Q b) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : ‖b x - b y‖ ≤ Q * |x - y| := by
  obtain ⟨K, hK, hQ⟩ := hb.2
  have hSup : 0 ≤ ⨆ t : Set.Icc (0 : ℝ) 1, ‖b t‖ := by
    have hBound : BddAbove (Set.range (fun t : Set.Icc (0 : ℝ) 1 => ‖b t‖)) :=
      ⟨1, fun _ ⟨t, ht⟩ => ht ▸ hb.1 t t.property⟩
    exact (norm_nonneg (b x)).trans (le_ciSup hBound ⟨x, hx⟩)
  have hd := hK.dist_le_mul x hx y hy
  rw [dist_eq_norm, Real.dist_eq] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

private theorem periodic_dilate {v : ℤ → ℂ} {q : ℕ}
    (hv : Function.Periodic v (q : ℤ)) (p : ℕ) :
    Function.Periodic (fun n : ℤ => v ((p : ℤ) * n)) (q : ℤ) := by
  intro n
  change v ((p : ℤ) * (n + (q : ℤ))) = v ((p : ℤ) * n)
  rw [mul_add]
  exact hv.nat_mul p ((p : ℤ) * n)

private theorem mem_integer_window {I : ShortInterval} {n : ℤ}
    (hn : n ∈ I.integers) : I.v < (n : ℝ) ∧ (n : ℝ) ≤ I.v + I.length := by
  obtain ⟨ha, hb⟩ := Finset.mem_Ioc.mp hn
  exact ⟨Int.floor_lt.mp ha, Int.le_floor.mp hb⟩

private theorem scaled_window_coordinate {v h : ℝ} {p : ℕ} (hp : 0 < (p : ℝ))
    (hh : 0 < h) {n : ℤ} (hn : n ∈ (ShortInterval.divide ⟨v, h⟩ (p : ℝ)).integers) :
    (((p : ℝ) * (n : ℝ) - v) / h) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ha, hb⟩ := mem_integer_window hn
  change v / (p : ℝ) < (n : ℝ) at ha
  change (n : ℝ) ≤ v / (p : ℝ) + h / (p : ℝ) at hb
  rw [← add_div] at hb
  have ha' := (div_lt_iff₀ hp).mp ha
  have hb' := (le_div_iff₀ hp).mp hb
  exact ⟨div_nonneg (by linarith) hh.le, (div_le_iff₀ hh).mpr (by linarith)⟩

/-- Extract a progression carrying bias of the unmasked pair. The bounds are
uniform in the real endpoints, including windows far from the origin. -/
theorem exists_progression_of_window_overlap : progressionStatement.{u,v} := by
  intro N k d M B A₁ A₂ h T Q x₁ x₂ z p q hT hell hQ hp hq hb₁ hb₂ hbias
  let ell := h / T
  let I₁ : ShortInterval := ⟨x₁, h⟩
  let I₂ : ShortInterval := ⟨x₂, h⟩
  let J : ShortInterval := ⟨z, 2 * ell⟩
  let J₁ := I₁.divide (p : ℝ)
  let J₂ := I₂.divide (q : ℝ)
  let S := J.integers ∩ J₁.integers ∩ J₂.integers
  change 1 ≤ ell at hell
  have hell₀ : 0 < ell := by linarith
  have hh : 0 < h := by simpa only [zero_mul] using (lt_div_iff₀ hT).mp hell₀
  have hp₀ : 0 < (p : ℝ) := hT.trans_le hp.2.1
  have hq₀ : 0 < (q : ℝ) := hT.trans_le hq.2.1
  have hQ₀ : 0 < Q := by linarith
  let a := max (max ⌊J.v⌋ ⌊J₁.v⌋) ⌊J₂.v⌋
  let b := min (min ⌊J.v + J.length⌋ ⌊J₁.v + J₁.length⌋) ⌊J₂.v + J₂.length⌋
  have hS : S = Finset.Ioc a b := by
    ext i
    simp only [S, ShortInterval.integers, Finset.mem_inter, Finset.mem_Ioc, a, b,
      max_lt_iff, le_min_iff]
    tauto
  have hab : a < b := by
    by_contra! hn
    change ell / Q ≤ ‖∑ i ∈ S, _‖ at hbias
    rw [hS, Finset.Ioc_eq_empty_of_le hn, Finset.sum_empty, norm_zero] at hbias
    exact (div_pos hell₀ hQ₀).not_ge hbias
  have habR : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr (by exact_mod_cast hab)
  have hwidth : (b : ℝ) - (a : ℝ) ≤ 2 * ell := by
    have hu : b ≤ ⌊J₁.v + J₁.length⌋ := (min_le_left _ _).trans (min_le_right _ _)
    have hl : ⌊J₁.v⌋ ≤ a := (le_max_right _ _).trans (le_max_left _ _)
    have huc : (b : ℝ) ≤ J₁.v + J₁.length := (Int.le_floor).mp hu
    have hlc : (⌊J₁.v⌋ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hl
    have hfloor := Int.lt_floor_add_one J₁.v
    have hlen : J₁.length ≤ ell :=
      div_le_div_of_nonneg_left hh.le hT hp.2.1
    linarith
  obtain ⟨hsm₁, ⟨hv₁, s₁, hs₁, hs₁Q, ht₁⟩, _, _, hone₁⟩ := hb₁
  obtain ⟨hsm₂, ⟨hv₂, s₂, hs₂, hs₂Q, ht₂⟩, _, _, hone₂⟩ := hb₂
  let s := s₁ * s₂
  let v (i : ℤ) := A₁.periodicMask ((p : ℤ) * i) * conj (A₂.periodicMask ((q : ℤ) * i))
  let u₁ (i : ℤ) := ((p : ℝ) * (i : ℝ) - x₁) / h
  let u₂ (i : ℤ) := ((q : ℝ) * (i : ℝ) - x₂) / h
  let w (i : ℤ) := A₁.smoothMask (u₁ i) * conj (A₂.smoothMask (u₂ i))
  let f (i : ℤ) := A₁.observable
      (QuotientGroup.mk (FilteredNilmanifold.AdaptedPolynomial.eval M A₁.trajectory ((p : ℝ) * (i : ℝ)))) *
      conj (A₂.observable
        (QuotientGroup.mk (FilteredNilmanifold.AdaptedPolynomial.eval M A₂.trajectory ((q : ℝ) * (i : ℝ)))))
  have hs : 0 < s := Nat.mul_pos hs₁ hs₂
  have hsQ : (s : ℝ) ≤ Q ^ 2 := by
    simpa only [s, Nat.cast_mul, pow_two] using
      mul_le_mul hs₁Q hs₂Q (Nat.cast_nonneg _) hQ₀.le
  have hv : Function.Periodic v (s : ℤ) := by
    have hp₁ := (periodic_dilate ht₁ p).nat_mul s₂
    have hp₂ := (periodic_dilate ht₂ q).nat_mul s₁
    intro i
    dsimp only [v]
    have h₁ := hp₁ i
    have h₂ := hp₂ i
    dsimp only at h₁ h₂
    rw [show (s : ℤ) = (s₂ : ℤ) * (s₁ : ℤ) by simp [s, mul_comm], h₁]
    rw [mul_comm (s₂ : ℤ), h₂]
  have hv' (i : ℤ) : ‖v i‖ ≤ 1 := by
    simpa only [v, norm_mul, Complex.norm_conj] using
      ((mul_le_mul (hv₁ _) (hv₂ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hmem₁ (i : ℤ) (hi : i ∈ Finset.Ioc a b) : u₁ i ∈ Set.Icc (0 : ℝ) 1 :=
    scaled_window_coordinate hp₀ hh (Finset.mem_inter.mp
      (Finset.mem_inter.mp (hS ▸ hi)).1).2
  have hmem₂ (i : ℤ) (hi : i ∈ Finset.Ioc a b) : u₂ i ∈ Set.Icc (0 : ℝ) 1 :=
    scaled_window_coordinate hq₀ hh (Finset.mem_inter.mp (hS ▸ hi)).2
  have hw (i : ℤ) (hi : i ∈ Finset.Ioc a b) : ‖w i‖ ≤ 1 := by
    simpa only [w, norm_mul, Complex.norm_conj] using
      ((mul_le_mul (hsm₁.1 _ (hmem₁ i hi)) (hsm₂.1 _ (hmem₂ i hi))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hf (i : ℤ) (_ : i ∈ Finset.Ioc a b) : ‖f i‖ ≤ 1 := by
    simpa only [f, norm_mul, Complex.norm_conj] using
      ((mul_le_mul (hone₁ _) (hone₂ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hcoord (a' v' : ℝ) (ha' : 0 ≤ a') (haT : a' ≤ 2 * T) (i j : ℤ) :
      |(a' * (i : ℝ) - v') / h - (a' * (j : ℝ) - v') / h| ≤
        (2 / ell) * |(i : ℝ) - (j : ℝ)| := by
    rw [← sub_div, show a' * (i : ℝ) - v' - (a' * (j : ℝ) - v') =
      a' * ((i : ℝ) - (j : ℝ)) by ring, abs_div, abs_mul,
      abs_of_nonneg ha', abs_of_pos hh, mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc
      a' / h ≤ (2 * T) / h := div_le_div_of_nonneg_right haT hh.le
      _ = 2 / ell := by dsimp [ell]; field_simp
  let K := 4 * Q / ell
  have hLip (i : ℤ) (hi : i ∈ Finset.Ioc a b) (j : ℤ) (hj : j ∈ Finset.Ioc a b) :
      ‖w i - w j‖ ≤ K * |(i : ℝ) - (j : ℝ)| := by
    have h₁ := (norm_sub_smoothMask hsm₁ (hmem₁ i hi) (hmem₁ j hj)).trans
      (mul_le_mul_of_nonneg_left (hcoord p x₁ hp₀.le hp.2.2.le i j) hQ₀.le)
    have h₂ := (norm_sub_smoothMask hsm₂ (hmem₂ i hi) (hmem₂ j hj)).trans
      (mul_le_mul_of_nonneg_left (hcoord q x₂ hq₀.le hq.2.2.le i j) hQ₀.le)
    refine (norm_mul_sub_mul_le (hsm₁.1 _ (hmem₁ i hi))
      (by simpa only [Complex.norm_conj] using hsm₂.1 _ (hmem₂ j hj))).trans ?_
    rw [← map_sub, Complex.norm_conj]
    exact (add_le_add h₁ h₂).trans_eq (by dsimp [K]; ring)
  have hbias' : ell / Q ≤ ‖∑ i ∈ Finset.Ioc a b, v i * (w i * f i)‖ := by
    change ell / Q ≤ ‖∑ i ∈ S, _‖ at hbias
    rw [← hS]
    refine hbias.trans_eq (congrArg norm (Finset.sum_congr rfl fun i _ => ?_))
    simp only [WindowTest.value, terminalAtomValue, Int.cast_mul, Int.cast_natCast,
      map_mul, v, w, u₁, u₂, f]
    ring
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨r, n, hn, hpoints, hlength, hmean⟩ :=
    exists_progression_of_masked_sum a b s hs hab v w f hv hv' hw hf hK
      (div_pos hell₀ hQ₀) hLip hbias'
  have hKwidth : 1 + K * ((b : ℝ) - (a : ℝ)) ≤ 9 * Q := by
    have h := mul_le_mul_of_nonneg_left hwidth hK
    have hEq : K * (2 * ell) = 8 * Q := by dsimp [K]; field_simp; ring
    rw [hEq] at h
    linarith
  have hden : Q * ((s : ℝ) * (1 + K * ((b : ℝ) - (a : ℝ)))) ≤ 9 * Q ^ 4 := by
    calc
      _ ≤ Q * (Q ^ 2 * (9 * Q)) := by gcongr
      _ = _ := by ring
  have hpos : 0 < (s : ℝ) := by exact_mod_cast hs
  have hKpos : 0 < 1 + K * ((b : ℝ) - (a : ℝ)) := by positivity
  refine ⟨r, s, n, hs, hn, hsQ, ?_, ?_, ?_⟩
  · intro i hi
    change _ ∈ S
    rw [hS]
    exact hpoints i hi
  · rw [div_div] at hlength
    exact (div_le_div_of_nonneg_left hell₀.le (by positivity)
      (hden.trans (by nlinarith [pow_nonneg hQ₀.le 4]))).trans hlength
  · rw [div_div, ← mul_assoc] at hmean
    have hd : Q * ((s : ℝ) * (1 + K * ((b : ℝ) - (a : ℝ)))) *
        ((b : ℝ) - (a : ℝ)) ≤ (40 * Q ^ 4) * ell := by
      calc
        _ ≤ (9 * Q ^ 4) * (2 * ell) :=
          mul_le_mul hden hwidth habR.le (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg hQ₀.le 4) hell₀.le]
    have he : ell / ((40 * Q ^ 4) * ell) = (40 * Q ^ 4)⁻¹ := by
      field_simp
    have hm := (div_le_div_of_nonneg_left hell₀.le (by positivity) hd).trans hmean
    rw [he] at hm
    simpa only [unmaskedMean, unmaskedProduct, f, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hm

end WindowMasks
section Length

open Filter SpScaleSpec
open scoped Asymptotics

/-- The divided length retains a fixed log-power lower bound after selecting
a common window length with a fixed positive multiplier. -/
private theorem eventual_divided_length (B cₕ : ℝ) (hB : 1 ≤ B) (hcₕ : 0 < cₕ) :
    ∀ᶠ X : ℝ in atTop, ∀ h T : ℝ,
      0 < T → T ≤ (L X) ^ B → cₕ * (L X) ^ (10 * B + 2) ≤ h →
      (L X) ^ 2 ≤ h / T := by
  have hpow : Tendsto (fun X => (L X) ^ (9 * B)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 9 * B by linarith)).comp Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hpow.eventually_ge_atTop cₕ⁻¹] with X hL hlarge
  change 1 ≤ L X at hL
  have hL₀ : 0 < L X := zero_lt_one.trans_le hL
  have hmul : 1 ≤ cₕ * (L X) ^ (9 * B) := by
    simpa only [mul_inv_cancel₀ hcₕ.ne'] using mul_le_mul_of_nonneg_left hlarge hcₕ.le
  intro h T hT hTmax hh
  apply (le_div_iff₀ hT).mpr
  calc
    (L X) ^ 2 * T ≤ (L X) ^ 2 * (L X) ^ B :=
      mul_le_mul_of_nonneg_left hTmax (sq_nonneg _)
    _ = (L X) ^ (2 + B) := by
      rw [← Real.rpow_natCast (L X) 2, ← Real.rpow_add hL₀]
      norm_num
    _ ≤ (cₕ * (L X) ^ (9 * B)) * (L X) ^ (2 + B) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul
        (Real.rpow_nonneg hL₀.le (2 + B))
    _ = cₕ * (L X) ^ (10 * B + 2) := by
      rw [mul_assoc, ← Real.rpow_add hL₀]
      congr 2
      ring
    _ ≤ h := hh

/-- Every fixed power of the log of the spectral bound is dominated by
`log (log X)`. The estimate is uniform over the progression and model. -/
private theorem eventual_log_length (c : ℝ) (hc : 0 ≤ c) (d C : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (ell : ℝ) (n : ℕ) (M δ : ℝ),
      (L X) ^ 2 ≤ ell → ell / spectralEnvelope c X ≤ n →
      2 ≤ M → M ≤ spectralEnvelope c X →
      0 < δ → δ < 1 / 10 → (spectralEnvelope c X)⁻¹ ≤ δ →
      (2 + (d : ℝ) + Real.log (M / δ)) ^ C ≤ Real.log (n : ℝ) := by
  have ht : Tendsto tStar atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hlog : Tendsto (fun X => Real.log (L X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have ht' := ht.eventually_ge_atTop 1
  have hlog' := hlog.eventually_ge_atTop 1
  have hsmall (a : ℝ) {K : ℝ} (hK : 0 < K) :
      ∀ᶠ X : ℝ in atTop, K * tStar X ^ a ≤ Real.exp (tStar X) := by
    have he : ∀ᶠ t : ℝ in atTop, ‖t ^ a‖ ≤ K⁻¹ * ‖Real.exp t‖ :=
      (isLittleO_rpow_exp_atTop a).bound (show 0 < K⁻¹ by positivity)
    filter_upwards [ht.eventually he] with X hX
    have hi : tStar X ^ a ≤ K⁻¹ * Real.exp (tStar X) :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hX)
    calc
      K * tStar X ^ a ≤ K * (K⁻¹ * Real.exp (tStar X)) :=
        mul_le_mul_of_nonneg_left hi hK.le
      _ = Real.exp (tStar X) := by field_simp
  filter_upwards [ht', hlog', Real.tendsto_log_atTop.eventually_ge_atTop 1, hsmall c zero_lt_one,
    hsmall (c * (C : ℝ)) (K := (2 + d + 2 : ℝ) ^ C) (by positivity)]
    with X ht₁ hlog₁ hL hsmall₁ hsmall₂
  change 1 ≤ L X at hL
  have hLpos : 0 < L X := zero_lt_one.trans_le hL
  intro ell n M δ hell hn hM hMmax hδ hδsmall hδmin
  let t := tStar X
  let Q := spectralEnvelope c X
  have hQ : 0 < Q := Real.exp_pos _
  have hexp : Real.exp t = Real.log (L X) := Real.exp_log (by linarith)
  have hQc : Q ≤ L X := by
    have hp : 0 < L X := by linarith
    rw [← Real.exp_log hp]
    apply Real.exp_le_exp.mpr
    rw [← hexp]
    simpa only [one_mul, t] using hsmall₁
  have hnL : L X ≤ (n : ℝ) := by
    apply le_trans _ hn
    apply (le_div_iff₀ hQ).mpr
    calc
      L X * Q ≤ L X * L X := mul_le_mul_of_nonneg_left hQc hLpos.le
      _ = (L X) ^ 2 := (sq _).symm
      _ ≤ ell := hell
  have hratio : M / δ ≤ Q * Q := by
    apply (div_le_iff₀ hδ).mpr
    calc
      M ≤ Q := hMmax
      _ = (Q * Q) * Q⁻¹ := by field_simp
      _ ≤ (Q * Q) * δ := by gcongr
  have hlogratio : Real.log (M / δ) ≤ 2 * t ^ c := by
    have hh' := Real.log_le_log (div_pos (by linarith) hδ) hratio
    rwa [Real.log_mul hQ.ne' hQ.ne', show Real.log Q = t ^ c from Real.log_exp _, ← two_mul] at hh'
  have hbase : 0 ≤ 2 + (d : ℝ) + Real.log (M / δ) := by
    have hn : 0 ≤ Real.log (M / δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
    positivity
  calc
    (2 + (d : ℝ) + Real.log (M / δ)) ^ C ≤ ((2 + d + 2 : ℝ) * t ^ c) ^ C := by
      apply pow_le_pow_left₀ hbase
      have htc : 1 ≤ t ^ c := Real.one_le_rpow ht₁ hc
      nlinarith
    _ = (2 + d + 2 : ℝ) ^ C * t ^ (c * (C : ℝ)) := by
      rw [mul_pow, Real.rpow_mul_natCast (by linarith)]
    _ ≤ Real.log (L X) := by rw [← hexp]; exact hsmall₂
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hnL

end Length

section Lattices

open Topology

/-- The quotient topology of the product by the product lattice is the product
of the two quotient topologies. -/
def quotientProdHomeomorph {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (A : Subgroup G) (B : Subgroup H) :
    (G × H) ⧸ (A.prod B) ≃ₜ (G ⧸ A) × (H ⧸ B) where
  toEquiv := QuotientGroup.prodEquiv A B
  continuous_toFun := by
    apply (QuotientGroup.isQuotientMap_mk (A.prod B)).continuous_iff.mpr
    exact (QuotientGroup.continuous_mk (N := A)).prodMap
      (QuotientGroup.continuous_mk (N := B))
  continuous_invFun := by
    apply (QuotientGroup.isOpenQuotientMap_mk (N := A)).prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := B)) |>.continuous_comp_iff.mp
    exact QuotientGroup.continuous_mk

theorem isLattice_prod {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (A : Subgroup G) (B : Subgroup H) (hA : IsLattice A) (hB : IsLattice B) :
    IsLattice (A.prod B) := by
  let _ := hA.1
  let _ := hB.1
  let _ := hA.2
  let _ := hB.2
  let f : A.prod B ≃ₜ A × B :=
    { toEquiv := (A.prodEquiv B).toEquiv
      continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).prodMk
        (continuous_subtype_val.snd.subtype_mk _)
      continuous_invFun := (continuous_subtype_val.prodMap continuous_subtype_val).subtype_mk _ }
  exact ⟨f.isEmbedding.discreteTopology, (quotientProdHomeomorph A B).symm.compactSpace⟩

/-- Transport discreteness and cocompactness along a topological group isomorphism. -/
theorem isLattice_comap_of_equiv {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (f : G ≃* H)
    (hf : Continuous f) (hi : Continuous f.symm) (B : Subgroup H) (hB : IsLattice B) :
    IsLattice (B.comap f.toMonoidHom) := by
  let _ := hB.1
  let e : G ≃ₜ H := ⟨f.toEquiv, hf, hi⟩
  let j := e.isEmbedding.homeomorphImage (B.comap f.toMonoidHom : Set G)
  have hs : e '' (B.comap f.toMonoidHom : Set G) = (B : Set H) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨f.symm x, by simpa using hx, f.apply_symm_apply x⟩
  refine ⟨(j.trans (Homeomorph.setCongr hs)).isEmbedding.discreteTopology, ?_⟩
  apply GridsInducedCoordinates.compact_quotient_of_surjective f.symm.toMonoidHom hi
    f.symm.surjective B _ hB.2
  intro x hx
  simpa using hx

private def comapEquiv {G H : Type*} [Group G] [Group H] (f : G ≃* H)
    (V : Subgroup H) : V.comap f.toMonoidHom ≃* V where
  toFun x := ⟨f x, x.property⟩
  invFun x := ⟨f.symm x, by simp⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv x := Subtype.ext (f.apply_symm_apply x)
  map_mul' x y := Subtype.ext (f.map_mul x y)

private theorem isLattice_comap_prod_layer {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G ≃* H × H) (hf : Continuous f) (hi : Continuous f.symm)
    (Γ V : Subgroup H) (hΓ : IsLattice (Γ.subgroupOf V)) :
    IsLattice ((Γ.prod Γ).comap f.toMonoidHom |>.subgroupOf
      ((V.prod V).comap f.toMonoidHom)) := by
  let e := (comapEquiv f (V.prod V)).trans (V.prodEquiv V)
  have he : Continuous e :=
    (hf.comp continuous_subtype_val |>.fst.subtype_mk _).prodMk
      (hf.comp continuous_subtype_val |>.snd.subtype_mk _)
  have hei : Continuous e.symm :=
    (hi.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
  have hh := isLattice_comap_of_equiv e he hei _ (isLattice_prod _ _ hΓ hΓ)
  convert hh using 1
  ext x
  rfl

/-- Realize the product filtration and lattice on a Lie group identified with a
direct square. -/
def filteredProduct {N P : NilpotentLieGroup} {k : ℕ} (M : FilteredNilmanifold N k)
    (f : P.G ≃* N.G × N.G) (hf : Continuous f) (hi : Continuous f.symm) :
    FilteredNilmanifold P k where
  lattice := (M.lattice.prod M.lattice).comap f.toMonoidHom
  isLattice := isLattice_comap_of_equiv f hf hi _ (isLattice_prod _ _ M.isLattice M.isLattice)
  layer i := ((M.layer i).prod (M.layer i)).comap f.toMonoidHom
  layer_zero := by rw [M.layer_zero, Subgroup.top_prod_top, Subgroup.comap_top]
  layer_one := by rw [M.layer_one, Subgroup.top_prod_top, Subgroup.comap_top]
  decreasing := fun _ _ hij x hx => ⟨M.decreasing hij hx.1, M.decreasing hij hx.2⟩
  trivial := by
    intro i hi'
    rw [M.trivial i hi', Subgroup.bot_prod_bot]
    exact (f.comapSubgroup).map_bot
  commutator_le := by
    intro i j
    apply Subgroup.map_le_iff_le_comap.mp
    rw [Subgroup.map_commutator]
    have hm (V : Subgroup (N.G × N.G)) : (V.comap f.toMonoidHom).map f.toMonoidHom = V := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨f.symm x, by simpa using hx, f.apply_symm_apply x⟩
    rw [hm, hm]
    rw [Subgroup.commutator_prod_prod]
    exact fun x hx => ⟨M.commutator_le i j hx.1, M.commutator_le i j hx.2⟩
  closed i := ((M.closed i).prod (M.closed i)).preimage hf
  connected i := by
    have hset : (((M.layer i).prod (M.layer i)).comap f.toMonoidHom : Set P.G) =
        f.symm '' ((M.layer i : Set N.G) ×ˢ (M.layer i : Set N.G)) := by
      ext x
      constructor
      · intro hx
        exact ⟨f x, hx, f.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change f (f.symm y) ∈ (M.layer i).prod (M.layer i)
        rw [MulEquiv.apply_symm_apply]
        exact hy
    rw [hset]
    exact ((M.connected i).prod (M.connected i)).image _ hi.continuousOn
  rational i := isLattice_comap_prod_layer f hf hi M.lattice (M.layer i) (M.rational i)

end Lattices

section Exponential

open scoped Manifold ContDiff
open private realizeBchGroup from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

/-- The product group has logarithm coordinates given by the product Lie algebra. -/
theorem realize_product (N : NilpotentLieGroup.{u,v}) (s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) :
    ∃ (P : NilpotentLieGroup.{u,v}) (f : P.G ≃* N.G × N.G)
      (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra),
      Continuous f ∧ Continuous f.symm ∧ P.lowerCentral (s + 1) = ⊥ ∧
      ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2) := by
  let : NormedAddCommGroup N.Algebra := inferInstanceAs (NormedAddCommGroup N.Model)
  let : NormedSpace ℝ N.Algebra := inferInstanceAs (NormedSpace ℝ N.Model)
  let : FiniteDimensional ℝ N.Algebra := N.finiteDimensional
  let A := N.Algebra
  let f₁ := LieHom.fst ℝ A A
  let f₂ := LieHom.snd ℝ A A
  have hN : lowerCentralSeries ℝ A A s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral, A] using hs
  have hP : lowerCentralSeries ℝ (A × A) (A × A) s = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    have hzero (F : A × A →ₗ⁅ℝ⁆ A) : F x = 0 := by
      have hm : F x ∈ LieIdeal.map F (lowerCentralSeries ℝ (A × A) (A × A) s) :=
        LieIdeal.mem_map hx
      have hl := LieIdeal.map_lowerCentralSeries_le (f := F) s hm
      simpa [hN] using hl
    have hx0 : x = 0 := Prod.ext (hzero f₁) (hzero f₂)
    simp [hx0]
  obtain ⟨hleft, hright, hExp, hLog⟩ := Bch.diffeomorphism N
  let eN : A ≃ₜ N.G := ⟨⟨N.exp, N.log, hleft, hright⟩, hExp.continuous, hLog.continuous⟩
  let e := eN.prodCongr eN
  refine realizeBchGroup (LinearEquiv.refl ℝ (A × A)) e s hP ?_ ?_ ?_ ?_
  · intro x y
    apply Prod.ext
    · change N.exp (f₁ (BchPolynomialSpec.lawValue s x y)) = N.exp x.1 * N.exp y.1
      rw [BchPolynomial.naturality s s hP hN f₁ x y]
      exact BchPolynomial.exponential N s hs _ _
    · change N.exp (f₂ (BchPolynomialSpec.lawValue s x y)) = N.exp x.2 * N.exp y.2
      rw [BchPolynomial.naturality s s hP hN f₂ x y]
      exact BchPolynomial.exponential N s hs _ _
  · intro x
    have hinv (z : A) : N.exp (-z) = (N.exp z)⁻¹ := by
      have h := (ExpDerivative.oneParameter N z).2 (-1) 1
      rw [neg_add_cancel, zero_smul, one_smul, neg_one_smul, (ExpDerivative.exponential N).1.1] at h
      exact eq_inv_of_mul_eq_one_left h.symm
    exact Prod.ext (hinv x.1) (hinv x.2)
  · exact Prod.ext (ExpDerivative.exponential N).1.1 (ExpDerivative.exponential N).1.1
  · intro x t r
    exact Prod.ext ((ExpDerivative.oneParameter N x.1).2 t r)
      ((ExpDerivative.oneParameter N x.2).2 t r)

section ProductBasis

open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

/-- Place the two copies of a basis vector next to each other. -/
private def pairIndex (d : ℕ) : (Fin d ⊕ Fin d) ≃ Fin (d * 2) :=
  (((Equiv.sumEquivSigmaBool (Fin d) (Fin d)).trans
    (Equiv.sigmaCongrRight (fun b => by cases b <;> exact Equiv.refl (Fin d)))).trans
    ((Equiv.sigmaEquivProd Bool (Fin d)).trans
      ((Equiv.prodComm Bool (Fin d)).trans
        ((Equiv.prodCongr (Equiv.refl _) (finTwoEquiv.symm)).trans finProdFinEquiv))))

private theorem pairIndex_left (d : ℕ) (i : Fin d) :
    (pairIndex d (.inl i) : ℕ) = 2 * (i : ℕ) := by
  change 0 + 2 * (i : ℕ) = _
  simp

private theorem pairIndex_right (d : ℕ) (i : Fin d) :
    (pairIndex d (.inr i) : ℕ) = 2 * (i : ℕ) + 1 := by
  change 1 + 2 * (i : ℕ) = _
  omega

private noncomputable def pairedBasis {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra) :
    Module.Basis (Fin (d * 2)) ℝ P.Algebra :=
  ((B.basis.prod B.basis).map L.symm.toLinearEquiv).reindex (pairIndex d)

private theorem pairedBasis_left {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra) (i : Fin d) :
    L (pairedBasis B L (pairIndex d (.inl i))) = (B.basis i, 0) := by
  simp [pairedBasis]

private theorem pairedBasis_right {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra) (i : Fin d) :
    L (pairedBasis B L (pairIndex d (.inr i))) = (0, B.basis i) := by
  simp [pairedBasis]

private theorem pairedBasis_repr_left {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra) (x : P.Algebra) (i : Fin d) :
    (pairedBasis B L).repr x (pairIndex d (.inl i)) = B.basis.repr (L x).1 i := by
  simp only [pairedBasis, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Module.Basis.prod_repr_inl]
  rfl

private theorem pairedBasis_repr_right {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra) (x : P.Algebra) (i : Fin d) :
    (pairedBasis B L).repr x (pairIndex d (.inr i)) = B.basis.repr (L x).2 i := by
  simp only [pairedBasis, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Module.Basis.prod_repr_inr]
  rfl

private theorem mem_paired_tail {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra) (j : ℕ) (x : P.Algebra) :
    x ∈ basisTail (fun i => pairedBasis B L i) j ↔
      (L x).1 ∈ basisTail (fun i => B.basis i) ((j + 1) / 2) ∧
      (L x).2 ∈ basisTail (fun i => B.basis i) (j / 2) := by
  simp only [mem_tail_iff_coords]
  constructor
  · intro hx
    exact ⟨fun i hi => by
      rw [← pairedBasis_repr_left B L x]
      apply hx
      rw [pairIndex_left]
      omega, fun i hi => by
      rw [← pairedBasis_repr_right B L x]
      apply hx
      rw [pairIndex_right]
      omega⟩
  · rintro ⟨h₁, h₂⟩ l hl
    obtain ⟨i | i, rfl⟩ := (pairIndex d).surjective l
    · rw [pairIndex_left] at hl
      rw [pairedBasis_repr_left]
      exact h₁ _ (by omega)
    · rw [pairIndex_right] at hl
      rw [pairedBasis_repr_right]
      exact h₂ _ (by omega)

/-- The flag of the interleaved product basis consists of products of ambient
ideal tails. The even-numbered cuts realize the product filtration. -/
private theorem paired_basis_flags {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (f : P.G ≃* N.G × N.G) (hf : Continuous f) (hi : Continuous f.symm)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra)
    (he : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2)) :
    (∀ (j : ℕ) (X Z : P.Algebra), Z ∈ basisTail (fun l => pairedBasis B L l) j →
      ⁅X, Z⁆ ∈ basisTail (fun l => pairedBasis B L l) j) ∧
    (∀ i, ∃ j ≤ d * 2, (filteredProduct M f hf hi).lieLayer i =
      (basisTail (fun l => pairedBasis B L l) j : Set P.Algebra)) := by
  constructor
  · intro j x z hz
    rw [mem_paired_tail] at hz ⊢
    rw [LieEquiv.map_lie]
    exact ⟨B.ideal_tail _ _ _ hz.1, B.ideal_tail _ _ _ hz.2⟩
  · intro i
    obtain ⟨j, hj, hj'⟩ := B.adapted_tail i
    refine ⟨2 * j, by omega, ?_⟩
    ext x
    change (f (P.exp x) ∈ (M.layer i).prod (M.layer i)) ↔
      x ∈ basisTail (fun l => pairedBasis B L l) (2 * j)
    rw [he, mem_paired_tail]
    have h₁ : (2 * j + 1) / 2 = j := by omega
    have h₂ : 2 * j / 2 = j := by omega
    rw [h₁, h₂]
    change (L x).1 ∈ M.lieLayer i ∧ (L x).2 ∈ M.lieLayer i ↔ _
    rw [hj']
    rfl

set_option maxHeartbeats 500000 in
private theorem paired_basis_height {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra) {Q : ℝ}
    (hQ : 1 ≤ Q) (hB : B.structureConstantsHeightAtMost Q) :
    ∀ i j l, RationalEntryHeightAtMost
      ((pairedBasis B L).repr ⁅pairedBasis B L i, pairedBasis B L j⁆ l) Q := by
  intro i j l
  obtain ⟨i | i, rfl⟩ := (pairIndex d).surjective i <;>
    obtain ⟨j | j, rfl⟩ := (pairIndex d).surjective j <;>
    obtain ⟨l | l, rfl⟩ := (pairIndex d).surjective l <;>
    simp only [pairedBasis_repr_left, pairedBasis_repr_right, LieEquiv.map_lie,
      pairedBasis_left, pairedBasis_right, LieAlgebra.Prod.bracket_apply, lie_zero, zero_lie,
      map_zero, Finsupp.zero_apply]
  all_goals first
    | exact hB _ _ _
    | exact ⟨0, by norm_num, by simpa [rationalHeight] using hQ⟩

private theorem pairIndex_list_prod {G : Type*} [Monoid G] {d : ℕ}
    (a : Fin (d * 2) → G) :
    (List.ofFn a).prod =
      (List.ofFn (fun i : Fin d => a (pairIndex d (.inl i)) * a (pairIndex d (.inr i)))).prod := by
  rw [List.ofFn_mul a, List.prod_flatten, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_apply]
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  congr 1 <;> apply congrArg a <;> apply Fin.ext
  · rw [pairIndex_left]
    change (i : ℕ) * 2 + 0 = 2 * (i : ℕ)
    omega
  · rw [pairIndex_right]
    change (i : ℕ) * 2 + 1 = 2 * (i : ℕ) + 1
    omega

private theorem paired_orderedExponential {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (f : P.G ≃* N.G × N.G) (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra)
    (he : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2))
    (t : Fin (d * 2) → ℝ) :
    f (orderedExponential (fun i => pairedBasis B L i) t) =
      (orderedExponential (fun i => B.basis i) (fun i => t (pairIndex d (.inl i))),
       orderedExponential (fun i => B.basis i) (fun i => t (pairIndex d (.inr i)))) := by
  simp only [orderedExponential, map_list_prod, List.map_ofFn]
  rw [pairIndex_list_prod]
  have h (i : Fin d) :
      f (P.exp (t (pairIndex d (.inl i)) • pairedBasis B L (pairIndex d (.inl i)))) *
        f (P.exp (t (pairIndex d (.inr i)) • pairedBasis B L (pairIndex d (.inr i)))) =
      (N.exp (t (pairIndex d (.inl i)) • B.basis i),
        N.exp (t (pairIndex d (.inr i)) • B.basis i)) := by
    simp only [he, map_smul, pairedBasis_left, pairedBasis_right, Prod.smul_fst, Prod.smul_snd,
      smul_zero, (ExpDerivative.exponential N).1.1, Prod.mk_mul_mk, mul_one, one_mul]
  refine (congrArg (fun g : Fin d → N.G × N.G => (List.ofFn g).prod) (funext h)).trans ?_
  apply Prod.ext
  · exact (map_list_prod (MonoidHom.fst N.G N.G) _).trans (by rw [List.map_ofFn]; rfl)
  · exact (map_list_prod (MonoidHom.snd N.G N.G) _).trans (by rw [List.map_ofFn]; rfl)

/-- The interleaved basis is integral because its ordered coordinates split
into the two ambient ordered charts. -/
noncomputable def productIntegralBasis {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (f : P.G ≃* N.G × N.G) (hf : Continuous f) (hi : Continuous f.symm)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra)
    (he : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2)) :
    AdaptedIntegralBasis (filteredProduct M f hf hi) (d * 2) where
  basis := pairedBasis B L
  ideal_tail := (paired_basis_flags B f hf hi L he).1
  adapted_tail := (paired_basis_flags B f hf hi L he).2
  bijective := by
    constructor
    · intro s t h
      have h' := congrArg f h
      rw [paired_orderedExponential B f L he, paired_orderedExponential B f L he] at h'
      have h₁ := B.bijective.1 (congrArg Prod.fst h')
      have h₂ := B.bijective.1 (congrArg Prod.snd h')
      funext i
      obtain ⟨i | i, rfl⟩ := (pairIndex d).surjective i
      · exact congrFun h₁ i
      · exact congrFun h₂ i
    · intro x
      obtain ⟨s, hs⟩ := B.bijective.2 (f x).1
      obtain ⟨t, ht⟩ := B.bijective.2 (f x).2
      refine ⟨fun i => Sum.elim s t ((pairIndex d).symm i), f.injective ?_⟩
      rw [paired_orderedExponential B f L he]
      simpa only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] using Prod.ext hs ht
  integral := by
    ext x
    change (∃ t : Fin (d * 2) → ℤ, orderedExponential (fun i => pairedBasis B L i)
      (fun i => (t i : ℝ)) = x) ↔ f x ∈ M.lattice.prod M.lattice
    constructor
    · rintro ⟨t, rfl⟩
      rw [paired_orderedExponential B f L he]
      exact ⟨B.integral ▸ ⟨fun i => t (pairIndex d (.inl i)), rfl⟩,
        B.integral ▸ ⟨fun i => t (pairIndex d (.inr i)), rfl⟩⟩
    · rintro ⟨hx, hy⟩
      obtain ⟨s, hs⟩ := B.integral.symm ▸ hx
      obtain ⟨t, ht⟩ := B.integral.symm ▸ hy
      refine ⟨fun i => Sum.elim s t ((pairIndex d).symm i), f.injective ?_⟩
      rw [paired_orderedExponential B f L he]
      simpa only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] using Prod.ext hs ht

end ProductBasis

/-- The polynomial of two divided trajectories uses the product filtration and
retains their original coefficients after projection and rescaling. -/
theorem exists_product_trajectory {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (f : P.G ≃* N.G × N.G)
    (hf : Continuous f) (hi : Continuous f.symm)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra)
    (he : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2))
    (a b : ℝ) (p q : M.AdaptedPolynomial) :
    ∃ w : (filteredProduct M f hf hi).AdaptedPolynomial, ∀ t : ℝ,
      f (FilteredNilmanifold.AdaptedPolynomial.eval _ w t) =
        (FilteredNilmanifold.AdaptedPolynomial.eval M p (a * t),
          FilteredNilmanifold.AdaptedPolynomial.eval M q (b * t)) := by
  obtain ⟨F, hF⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  let v (i : Fin (k + 1)) : N.Algebra × N.Algebra :=
    (a ^ (i : ℕ) • p.coefficient i, b ^ (i : ℕ) • q.coefficient i)
  let w : (filteredProduct M f hf hi).AdaptedPolynomial :=
    { coefficient := fun i => L.symm (v i)
      mem_layer := by
        intro i
        change f (P.exp (L.symm (v i))) ∈ (M.layer i).prod (M.layer i)
        rw [he, L.apply_symm_apply]
        have hmem (z : M.AdaptedPolynomial) (s : ℝ) :
            N.exp (s • z.coefficient i) ∈ M.layer i := by
          have hz : z.coefficient i ∈ F.layer i := by
            change z.coefficient i ∈ (F.layer i : Set N.Algebra)
            rw [(hF i).1]
            exact z.mem_layer i
          have hh := (F.layer i).smul_mem s hz
          change s • z.coefficient i ∈ (F.layer i : Set N.Algebra) at hh
          rw [(hF i).1] at hh
          exact hh
        exact ⟨hmem p _, hmem q _⟩ }
  refine ⟨w, fun t => ?_⟩
  change f (P.exp (∑ i : Fin (k + 1), t ^ (i : ℕ) • L.symm (v i))) =
    (N.exp (∑ i : Fin (k + 1), (a * t) ^ (i : ℕ) • p.coefficient i),
      N.exp (∑ i : Fin (k + 1), (b * t) ^ (i : ℕ) • q.coefficient i))
  rw [he]
  have hw : L (∑ i : Fin (k + 1), t ^ (i : ℕ) • L.symm (v i)) =
      ∑ i : Fin (k + 1), t ^ (i : ℕ) • v i := by simp
  rw [hw]
  have hfst : (∑ i : Fin (k + 1), t ^ (i : ℕ) • v i).1 =
      ∑ i : Fin (k + 1), (a * t) ^ (i : ℕ) • p.coefficient i := by
    change LinearMap.fst ℝ N.Algebra N.Algebra (∑ i : Fin (k + 1), t ^ (i : ℕ) • v i) = _
    rw [map_sum]
    simp only [LinearMap.fst_apply, Prod.smul_fst, v, smul_smul, mul_pow]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (t ^ (i : ℕ))]
  have hsnd : (∑ i : Fin (k + 1), t ^ (i : ℕ) • v i).2 =
      ∑ i : Fin (k + 1), (b * t) ^ (i : ℕ) • q.coefficient i := by
    change LinearMap.snd ℝ N.Algebra N.Algebra (∑ i : Fin (k + 1), t ^ (i : ℕ) • v i) = _
    rw [map_sum]
    simp only [LinearMap.snd_apply, Prod.smul_snd, v, smul_smul, mul_pow]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (t ^ (i : ℕ))]

  rw [hfst, hsnd]

open scoped ComplexConjugate

/-- The product observable before the analytic comparison of the coordinate metrics. -/
def productObservable {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (f : P.G ≃* N.G × N.G)
    (hf : Continuous f) (hi : Continuous f.symm) (F G : M.Quotient → ℂ) :
    (filteredProduct M f hf hi).Quotient → ℂ :=
  Quotient.lift (fun x : P.G => F (QuotientGroup.mk (f x).1) * conj (G (QuotientGroup.mk (f x).2)))
    (fun x y hxy => by
      have h : f x⁻¹ * f y ∈ M.lattice.prod M.lattice := by
        rw [← map_mul]
        exact (QuotientGroup.leftRel_apply).mp hxy
      rw [map_inv] at h
      have h₁ : (QuotientGroup.mk (f x).1 : M.Quotient) = QuotientGroup.mk (f y).1 :=
        QuotientGroup.eq.mpr h.1
      have h₂ : (QuotientGroup.mk (f x).2 : M.Quotient) = QuotientGroup.mk (f y).2 :=
        QuotientGroup.eq.mpr h.2
      rw [h₁, h₂])

section ProductMetric

open private chainDistance_le_chainCost chainDistance_nonneg quotientDistance_le
  quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem orderedChart_projection {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (f : P.G ≃* N.G × N.G) (hf : Continuous f) (hi : Continuous f.symm)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra)
    (he : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2)) (x : P.G) :
    let E := productIntegralBasis B f hf hi L he
    (∀ i, B.orderedChart (f x).1 i = E.orderedChart x (pairIndex d (.inl i))) ∧
    (∀ i, B.orderedChart (f x).2 i = E.orderedChart x (pairIndex d (.inr i))) := by
  let E := productIntegralBasis B f hf hi L he
  let t := E.orderedChart x
  have hx : orderedExponential (fun i => pairedBasis B L i) t = x :=
    (Equiv.ofBijective _ E.bijective).apply_symm_apply x
  have h' := (paired_orderedExponential B f L he t).symm.trans (congrArg f hx)
  have h₁ := B.bijective.1 ((congrArg Prod.fst h').trans
    ((Equiv.ofBijective _ B.bijective).apply_symm_apply (f x).1).symm)
  have h₂ := B.bijective.1 ((congrArg Prod.snd h').trans
    ((Equiv.ofBijective _ B.bijective).apply_symm_apply (f x).2).symm)
  exact ⟨fun i => (congrFun h₁ i).symm, fun i => (congrFun h₂ i).symm⟩

/-- A lattice-preserving map which contracts chart norms contracts both
chain distances and their quotient distances. -/
private theorem quotientDistance_le_of_orderedChart {N P : NilpotentLieGroup.{u,v}}
    {k l d e : ℕ} {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold P l}
    (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e) (g : P.G →* N.G)
    (hΓ : ∀ x ∈ Y.lattice, g x ∈ X.lattice)
    (hchart : ∀ x, ‖B.orderedChart (g x)‖ ≤ ‖E.orderedChart x‖)
    (x y : P.G) :
    B.quotientDistance (QuotientGroup.mk (g x)) (QuotientGroup.mk (g y)) ≤
      E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  have hstep (a b : P.G) : B.stepCost (g a) (g b) ≤ E.stepCost a b := by
    simpa only [AdaptedIntegralBasis.stepCost, map_mul, map_inv] using
      min_le_min (hchart (a * b⁻¹)) (hchart (b * a⁻¹))
  have hcost (a b : P.G) (v : List P.G) :
      B.chainCost (g a) (v.map g) (g b) ≤ E.chainCost a v b := by
    induction v generalizing a with
    | nil => exact hstep a b
    | cons c v ih => exact add_le_add (hstep a c) (ih c)
  have hdist (a b : P.G) : B.chainDistance (g a) (g b) ≤ E.chainDistance a b := by
    apply le_ciInf
    intro v
    exact (chainDistance_le_chainCost B _ _ _).trans (hcost a b v)
  have hs : {r : ℝ | ∃ a b : P.G, (QuotientGroup.mk a : Y.Quotient) = QuotientGroup.mk x ∧
      (QuotientGroup.mk b : Y.Quotient) = QuotientGroup.mk y ∧
      r = E.chainDistance a b}.Nonempty := ⟨_, x, y, rfl, rfl, rfl⟩
  refine le_csInf hs ?_
  rintro _ ⟨a, b, ha, hb, rfl⟩
  have hcoset {a x : P.G} (h : (QuotientGroup.mk a : Y.Quotient) = QuotientGroup.mk x) :
      (QuotientGroup.mk (g a) : X.Quotient) = QuotientGroup.mk (g x) := by
    apply QuotientGroup.eq.mpr
    simpa only [map_mul, map_inv] using hΓ _ (QuotientGroup.eq.mp h)
  rw [← hcoset ha, ← hcoset hb]
  exact (quotientDistance_le B _ _).trans (hdist a b)

private theorem product_quotientDistance {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (f : P.G ≃* N.G × N.G) (hf : Continuous f) (hi : Continuous f.symm)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra)
    (he : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2)) (x y : P.G) :
    let E := productIntegralBasis B f hf hi L he
    let D := E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y)
    B.quotientDistance (QuotientGroup.mk (f x).1) (QuotientGroup.mk (f y).1) ≤ D ∧
    B.quotientDistance (QuotientGroup.mk (f x).2) (QuotientGroup.mk (f y).2) ≤ D := by
  let E := productIntegralBasis B f hf hi L he
  have h₁ := fun t => (orderedChart_projection B f hf hi L he t).1
  have h₂ := fun t => (orderedChart_projection B f hf hi L he t).2
  constructor
  · apply quotientDistance_le_of_orderedChart B E ((MonoidHom.fst _ _).comp f.toMonoidHom)
      (fun t ht => ht.1) _ x y
    intro t
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [show B.orderedChart (((MonoidHom.fst N.G N.G).comp f.toMonoidHom) t) i =
      E.orderedChart t (pairIndex d (.inl i)) from h₁ t i]
    exact norm_le_pi_norm _ _
  · apply quotientDistance_le_of_orderedChart B E ((MonoidHom.snd _ _).comp f.toMonoidHom)
      (fun t ht => ht.2) _ x y
    intro t
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [show B.orderedChart (((MonoidHom.snd N.G N.G).comp f.toMonoidHom) t) i =
      E.orderedChart t (pairIndex d (.inr i)) from h₂ t i]
    exact norm_le_pi_norm _ _

private theorem lipschitz_le_of_lipschitzNorm {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    {Q : ℝ} (hF : B.LipschitzObservable F) (hnorm : B.lipschitzNorm F ≤ Q)
    (hbounded : ∀ x, ‖F x‖ ≤ 1) (x y : M.Quotient) :
    ‖F x - F y‖ ≤ Q * B.quotientDistance x y := by
  let S := {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y}
  have hS : S.Nonempty := hF
  have hbounded' : BddAbove (Set.range (fun z => ‖F z‖)) :=
    ⟨1, fun _ ⟨z, hz⟩ => hz ▸ hbounded z⟩
  have hSup : 0 ≤ ⨆ z, ‖F z‖ :=
    (norm_nonneg (F x)).trans (le_ciSup hbounded' x)
  change (⨆ z, ‖F z‖) + sInf S ≤ Q at hnorm
  obtain ⟨a, _, ha⟩ := hF
  rcases (quotientDistance_nonneg B x y).eq_or_lt with hzero | hpos
  · simpa only [← hzero, mul_zero] using ha x y
  · apply (div_le_iff₀ hpos).mp
    exact (le_csInf hS fun c hc => (div_le_iff₀ hpos).mpr (hc.2 x y)).trans (by linarith)

private theorem productObservable_bounds {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (f : P.G ≃* N.G × N.G) (hf : Continuous f) (hi : Continuous f.symm)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra)
    (he : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2))
    (F G : M.Quotient → ℂ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hF : B.LipschitzObservable F) (hG : B.LipschitzObservable G)
    (hnF : B.lipschitzNorm F ≤ Q) (hnG : B.lipschitzNorm G ≤ Q)
    (hbF : ∀ x, ‖F x‖ ≤ 1) (hbG : ∀ x, ‖G x‖ ≤ 1) :
    let E := productIntegralBasis B f hf hi L he
    let H := productObservable M f hf hi F G
    E.LipschitzObservable H ∧ E.lipschitzNorm H ≤ 1 + 2 * Q := by
  let E := productIntegralBasis B f hf hi L he
  let H := productObservable M f hf hi F G
  have hsup (x) : ‖H x‖ ≤ 1 := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    change ‖F (QuotientGroup.mk (f x).1) * conj (G (QuotientGroup.mk (f x).2))‖ ≤ 1
    rw [norm_mul, Complex.norm_conj, ← one_mul (1 : ℝ)]
    exact mul_le_mul (hbF _) (hbG _) (norm_nonneg _) zero_le_one
  have hLip (x y) : ‖H x - H y‖ ≤ (2 * Q) * E.quotientDistance x y := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨h₁, h₂⟩ := product_quotientDistance B f hf hi L he x y
    change ‖F (QuotientGroup.mk (f x).1) * conj (G (QuotientGroup.mk (f x).2)) -
      F (QuotientGroup.mk (f y).1) * conj (G (QuotientGroup.mk (f y).2))‖ ≤ _
    refine (norm_mul_sub_mul_le (hbF _) (by rw [Complex.norm_conj]; exact hbG _)).trans ?_
    rw [← map_sub, Complex.norm_conj]
    have hF' := (lipschitz_le_of_lipschitzNorm B F hF hnF hbF _ _).trans
      (mul_le_mul_of_nonneg_left h₁ hQ)
    have hG' := (lipschitz_le_of_lipschitzNorm B G hG hnG hbG _ _).trans
      (mul_le_mul_of_nonneg_left h₂ hQ)
    exact (add_le_add hF' hG').trans_eq (by ring)
  refine ⟨⟨2 * Q, by positivity, hLip⟩, ?_⟩
  refine add_le_add (ciSup_le hsup) (csInf_le ⟨0, fun c hc => hc.1⟩ ?_)
  exact ⟨by positivity, hLip⟩

end ProductMetric

/-- A frequency in the first factor is unchanged on passing to the square. -/
theorem productObservable_frequency {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) (f : P.G ≃* N.G × N.G)
    (hf : Continuous f) (hi : Continuous f.symm)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra)
    (he : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2))
    (F G : M.Quotient → ℂ) (Z : N.Algebra) (m : ℤ)
    (hF : HasCentralFrequency M Z m F) :
    HasCentralFrequency (filteredProduct M f hf hi) (L.symm (Z, 0)) m
      (productObservable M f hf hi F G) := by
  obtain ⟨⟨hnz, hcent, hper⟩, hfreq⟩ := hF
  have hline (t : ℝ) : f (P.exp (t • L.symm (Z, 0))) = (N.exp (t • Z), 1) := by
    rw [he, map_smul, L.apply_symm_apply, Prod.smul_fst, Prod.smul_snd, smul_zero,
      (ExpDerivative.exponential N).1.1]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    apply hnz
    have hh := congrArg (fun x => (L x).1) h
    simpa using hh
  · intro y
    apply L.injective
    change L ⁅L.symm (Z, 0), y⁆ = L 0
    rw [map_zero, LieEquiv.map_lie, L.apply_symm_apply]
    exact Prod.ext (hcent (L y).1) (zero_lie _)
  · intro t
    change f (P.exp (t • L.symm (Z, 0))) ∈ M.lattice.prod M.lattice ↔ _
    rw [hline]
    exact ⟨fun h => (hper t).mp h.1, fun h => ⟨(hper t).mpr h, M.lattice.one_mem⟩⟩
  · intro t x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    change F (QuotientGroup.mk (f (P.exp (t • L.symm (Z, 0)) * x)).1) *
      conj (G (QuotientGroup.mk (f (P.exp (t • L.symm (Z, 0)) * x)).2)) =
        additivePhase ((m : ℝ) * t) *
          (F (QuotientGroup.mk (f x).1) * conj (G (QuotientGroup.mk (f x).2)))
    rw [map_mul, hline]
    change F (N.exp (t • Z) • QuotientGroup.mk (f x).1) *
      conj (G (QuotientGroup.mk (1 * (f x).2))) = _
    rw [hfreq, one_mul, mul_assoc]

open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

/-- The final basis vector spans the center when the center is a line. In
particular the height of that line in the integral basis is one. -/
private theorem last_basis_central {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (hd : 0 < d) :
    let j : Fin d := ⟨d - 1, by omega⟩
    ∀ y : N.Algebra, ⁅B.basis j, y⁆ = 0 := by
  let j : Fin d := ⟨d - 1, by omega⟩
  change ∀ y : N.Algebra, ⁅B.basis j, y⁆ = 0
  intro y
  have hmem : B.basis j ∈ basisTail (fun i => B.basis i) j.val :=
    Submodule.subset_span ⟨j, by simp, rfl⟩
  have hb := Basis.bracket_mem_next_tail Bch.logarithmFiltration B j y _ hmem
  have hz : ⁅y, B.basis j⁆ = 0 := by
    apply B.basis.repr.injective
    ext i
    have hi : i.val < j.val + 1 := by dsimp [j]; omega
    simpa only [map_zero, Finsupp.zero_apply] using (mem_tail_iff_coords _ _ _).mp hb i hi
  rw [← lie_skew, hz, neg_zero]

private theorem product_lineData {N P : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (hd : 0 < d)
    (f : P.G ≃* N.G × N.G) (hf : Continuous f) (hi : Continuous f.symm)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra)
    (he : ∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2))
    (Z : N.Algebra) (m : ℤ) (F G : M.Quotient → ℂ) {Q : ℝ}
    (hQ : 1 ≤ Q) (hZ : ∀ Y : N.Algebra, (∀ W : N.Algebra, ⁅Y, W⁆ = 0) →
      ∃ t : ℝ, Y = t • Z)
    (hF : HasCentralFrequency M Z m F) (hm : m ≠ 0) (hmQ : |(m : ℝ)| ≤ Q) :
    let E := productIntegralBasis B f hf hi L he
    ∃ (V : Submodule ℝ P.Algebra) (a : Module.Basis (Fin 1) ℝ V) (W : V),
      (W : P.Algebra) = L.symm (Z, 0) ∧
      ResultVSpec.LineData E V a W m (productObservable M f hf hi F G) Q := by
  let E := productIntegralBasis B f hf hi L he
  let j : Fin d := ⟨d - 1, by omega⟩
  let x : P.Algebra := E.basis (pairIndex d (.inl j))
  let V := ℝ ∙ x
  obtain ⟨t, ht⟩ := hZ (B.basis j) (last_basis_central B hd)
  have htn : t ≠ 0 := by
    intro hzero
    exact B.basis.ne_zero j (by simpa [hzero] using ht)
  have hx : x = t • L.symm (Z, 0) := by
    apply L.injective
    change L (pairedBasis B L (pairIndex d (.inl j))) = _
    rw [pairedBasis_left]
    rw [map_smul]
    change (B.basis j, 0) = t • L (L.symm (Z, 0))
    rw [L.apply_symm_apply]
    exact Prod.ext ht (by simp)
  have hmem : L.symm (Z, 0) ∈ V := by
    refine Submodule.mem_span_singleton.mpr ⟨t⁻¹, ?_⟩
    rw [hx, smul_smul, inv_mul_cancel₀ htn, one_smul]
  let x' : V := ⟨x, Submodule.mem_span_singleton_self x⟩
  have hx' : x' ≠ 0 := fun h => E.basis.ne_zero _ (congrArg Subtype.val h)
  let a := FiniteDimensional.basisSingleton (Fin 1)
    (finrank_span_singleton (E.basis.ne_zero (pairIndex d (.inl j)))) x' hx'
  refine ⟨V, a, ⟨_, hmem⟩, rfl, productObservable_frequency M f hf hi L he F G Z m hF,
    hm, hmQ, ?_⟩
  intro i
  change RationalEntryHeightAtMost (E.basis.repr (a 0 : P.Algebra) i) Q
  have ha : a 0 = x' := FiniteDimensional.basisSingleton_apply _ _ _ _ _
  rw [ha]
  change RationalEntryHeightAtMost (E.basis.repr (E.basis (pairIndex d (.inl j))) i) Q
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split
  · exact ⟨1, by norm_num, by simpa [rationalHeight] using hQ⟩
  · exact ⟨0, by norm_num, by simpa [rationalHeight] using hQ⟩

private theorem cube_one_eq_range (n : ℕ) :
    InvPairSpec.cube (0 : InvPairSpec.Point 1) n =
      (Finset.range n).map
        (⟨fun j (_ : Fin 1) => (j : ℤ) + 1,
          fun j k h => by
            have hh := congrFun h 0
            change (j : ℤ) + 1 = (k : ℤ) + 1 at hh
            omega⟩ : ℕ ↪ InvPairSpec.Point 1) := by
  ext x
  simp only [InvPairSpec.cube, InvPairSpec.box, Fintype.mem_piFinset, Pi.zero_apply,
    Finset.mem_Icc, zero_add, Finset.mem_map, Finset.mem_range]
  constructor
  · intro hx
    obtain ⟨hx₁, hx₂⟩ := hx 0
    refine ⟨(x 0 - 1).toNat, by omega, ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    change ((x 0 - 1).toNat : ℤ) + 1 = x 0
    omega
  · rintro ⟨j, hj, rfl⟩ i
    change 1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ (n : ℤ)
    constructor <;> omega

/-- The residue-class progression indexed by a prefix uses the same samples as
the progression mean in Result V. -/
theorem progressionMean_eq_sum_range {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ)
    (g : ℝ → N.G) (r : ℤ) (q n : ℕ) :
    ResultVSpec.progressionMean F g r q n =
      (∑ i ∈ Finset.range n,
        F (QuotientGroup.mk (g ((r : ℝ) + (q : ℝ) * ((i : ℝ) + 1))))) / (n : ℂ) := by
  rw [ResultVSpec.progressionMean, InvPairSpec.mean, cube_one_eq_range, Finset.sum_map,
    Finset.card_map, Finset.card_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change F (QuotientGroup.mk (g ((q : ℝ) * (((i : ℤ) + 1 : ℤ) : ℝ) + (r : ℝ)))) = _
  simp [add_comm ((r : ℝ))]
open Filter SpScaleSpec GridDSpec in
/-- Apply Result V to the unmasked pair on its retained progression with an
exponent depending only on the filtration degree. -/
theorem factor_window_pair_uniform : uniformFactorizationStatement.{u,v} := by
  intro k
  obtain ⟨C, hC⟩ := ResultV.progression.{u,v} k
  refine ⟨C, ?_⟩
  intro d c B₀ hc hB₀ hd
  have ht : Tendsto tStar atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have ht' := ht.eventually_ge_atTop (max 1 (Real.log 40 + 4))
  intro cₕ hcₕ
  filter_upwards [eventual_log_length (c + 1) (by linarith) (d * 2) C,
    eventual_divided_length B₀ cₕ hB₀ hcₕ,
    ht', Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX hdivided htx hLX
  intro N M B Z m A₁ A₂ h T x₁ x₂ z p q
  dsimp only
  intro hT hTmax hh hp hq hB hZ hF hm hmQ hb₁ hb₂ hbias
  have hL : 1 ≤ SpScaleSpec.L X := hLX
  let Q := spectralEnvelope c X
  let M₀ := 1 + 2 * Q
  let δ := (40 * Q ^ 4)⁻¹
  let t := tStar X
  have ht₁ : 1 ≤ t := (le_max_left _ _).trans htx
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have htc : 1 ≤ t ^ c := Real.one_le_rpow ht₁ hc
  have hQ : 1 ≤ Q := Real.one_le_exp (le_trans zero_le_one htc)
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hM₀ : 2 ≤ M₀ := by dsimp [M₀]; linarith
  have hinv : 40 * Q ^ 4 ≤ spectralEnvelope (c + 1) X := by
    have hlog : 0 ≤ Real.log 40 := Real.log_nonneg (by norm_num)
    have ht'' : Real.log 40 + 4 ≤ t := (le_max_right _ _).trans htx
    have hpow : Real.log 40 + 4 * t ^ c ≤ t ^ (c + 1) := by
      rw [Real.rpow_add ht₀, Real.rpow_one]
      nlinarith [mul_le_mul_of_nonneg_left htc hlog,
        mul_le_mul_of_nonneg_left ht'' (zero_le_one.trans htc)]
    change 40 * (Real.exp (t ^ c)) ^ 4 ≤ Real.exp (t ^ (c + 1))
    rw [← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 40), ← Real.exp_add]
    rw [Real.exp_le_exp]
    simpa only [Nat.cast_ofNat, Real.log_exp] using hpow
  have hMmax : M₀ ≤ spectralEnvelope (c + 1) X := by
    have hqpow : Q ≤ Q ^ 4 := by
      simpa using (pow_le_pow_right₀ hQ (show 1 ≤ (4 : ℕ) by decide))
    exact (show M₀ ≤ 40 * Q ^ 4 by dsimp [M₀]; linarith).trans hinv
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδsmall : δ < 1 / 10 := by
    change (40 * Q ^ 4)⁻¹ < 1 / 10
    have hpow : 1 ≤ Q ^ 4 := one_le_pow₀ hQ
    rw [one_div]
    apply (inv_lt_inv₀ (by positivity : 0 < 40 * Q ^ 4) (by norm_num : (0 : ℝ) < 10)).mpr
    linarith
  have hell₂ := hdivided h T hT hTmax hh
  have hell : 1 ≤ h / T := (one_le_pow₀ hL).trans hell₂
  obtain ⟨r, s, n, hs, hn, hsQ, hpoints, hlength, hmean⟩ :=
    exists_progression_of_window_overlap B A₁ A₂ h T Q x₁ x₂ z p q hT hell hQ hp hq hb₁ hb₂ hbias
  let _ := ExpDerivative.nilpotentAlgebra N
  obtain ⟨j, hj⟩ := LieModule.IsNilpotent.nilpotent (R := ℝ) (L := N.Algebra) (M := N.Algebra)
  obtain ⟨P, f, L, hf, hi, _, he⟩ := realize_product N j (by simpa [NilpotentLieGroup.lowerCentral] using hj)
  let Y := filteredProduct M f hf hi
  let E := productIntegralBasis B f hf hi L he
  let H := productObservable M f hf hi A₁.observable A₂.observable
  obtain ⟨w, hw⟩ := exists_product_trajectory M f hf hi L he (p : ℝ) (q : ℝ)
    A₁.trajectory A₂.trajectory
  obtain ⟨V, a, W, hW, hline⟩ :=
    product_lineData B hd f hf hi L he Z m A₁.observable A₂.observable hQ hZ hF hm hmQ
  have hWne : W ≠ 0 := by
    intro hW₀
    have hz := hline.1.1.1
    apply hz
    rw [hW₀]
    rfl
  have hspan : V = ℝ ∙ (W : P.Algebra) := by
    have hfin : Module.finrank ℝ V = 1 := by simpa using Module.finrank_eq_card_basis a
    apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).mpr W.property)
    intro x hx
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' W hWne).mp hfin ⟨x, hx⟩
    exact Submodule.mem_span_singleton.mpr ⟨t, congrArg Subtype.val ht⟩
  have hQle : Q ≤ M₀ := by dsimp [M₀]; linarith
  have hBQ : E.structureConstantsHeightAtMost M₀ :=
    fun i j l => let ⟨r, hr, h⟩ := paired_basis_height B L hQ hB i j l
      ⟨r, hr, h.trans hQle⟩
  have hline' : ResultVSpec.LineData E V a W m H M₀ :=
    ⟨hline.1, hline.2.1, hline.2.2.1.trans hQle, fun i =>
      let ⟨r, hr, h⟩ := hline.2.2.2 i
      ⟨r, hr, h.trans hQle⟩⟩
  obtain ⟨hFH, hnH⟩ := productObservable_bounds B f hf hi L he A₁.observable A₂.observable
    hQ₀.le hb₁.2.2.1 hb₂.2.2.1 hb₁.2.2.2.1 hb₂.2.2.2.1 hb₁.2.2.2.2 hb₂.2.2.2.2
  have hmean' : δ ≤ ‖ResultVSpec.progressionMean H (FilteredNilmanifold.AdaptedPolynomial.eval Y w)
      r s n‖ := by
    rw [progressionMean_eq_sum_range]
    simpa only [unmaskedMean, unmaskedProduct, H, productObservable, QuotientGroup.mk,
      Quotient.lift_mk, hw] using hmean
  have hlength' : h / T / spectralEnvelope (c + 1) X ≤ (n : ℝ) :=
    (div_le_div_of_nonneg_left (by linarith : 0 ≤ h / T) (by positivity) hinv).trans hlength
  have hδmin : (spectralEnvelope (c + 1) X)⁻¹ ≤ δ := by
    exact inv_anti₀ (by positivity : 0 < 40 * Q ^ 4) hinv
  have hlog := hX (h / T) n M₀ δ hell₂ hlength' hM₀ hMmax hδ hδsmall hδmin
  have hfactor := hC P (d * 2) n Y E V a W m H w M₀ δ r s
    hM₀ hδ hδsmall hs hBQ hFH hnH hline' hlog hmean'
  rw [hspan, hW] at hfactor
  exact ⟨P, Y, f, L, E, pairIndex d, w, r, s, n, hf, hi, he,
    fun _ _ => Iff.rfl, fun _ => Iff.rfl,
    fun i => ⟨pairIndex_left d i, pairIndex_right d i⟩,
    fun x i => ⟨pairedBasis_repr_left B L x i, pairedBasis_repr_right B L x i⟩,
    hw, hs, hn, hsQ, hlength, hpoints, hmean, hlog, hfactor⟩

/-- The divided-window factorization at fixed dimension and scale parameters. -/
theorem factor_window_pair : factorizationStatement.{u,v} := by
  intro k d c B₀ hc hB₀ hd
  obtain ⟨C, hC⟩ := factor_window_pair_uniform.{u,v} k
  exact ⟨C, hC d c B₀ hc hB₀ hd⟩

end Exponential

end

end LocalUniformity.SpPairFactor
