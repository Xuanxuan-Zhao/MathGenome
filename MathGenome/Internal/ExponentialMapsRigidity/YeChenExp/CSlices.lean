import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CSlices
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulusDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import Mathlib.Data.Nat.ModEq
import Mathlib.Topology.LocallyFinite
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section

open Filter Function Set
open scoped Topology

namespace YeChenExp

private theorem returnGCD_pos {p q : ℕ} (hp : 0 < p) : 0 < returnGCD p q :=
  Nat.gcd_pos_of_pos_left _ hp

private theorem returnGCD_dvd_q (p q : ℕ) : returnGCD p q ∣ q :=
  (Nat.dvd_add_iff_right (Nat.gcd_dvd_left p (p + q))).mpr (Nat.gcd_dvd_right p (p + q))

private theorem returnSliceCount_mul (p q : ℕ) :
    returnGCD p q * returnSliceCount p q = returnTime p q :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right p (p + q))

private theorem annulusTime_cast {p q : ℕ} (hT : 0 < returnTime p q) (j : ℤ) :
    (annulusTime p q j : ℤ) = j * (p : ℤ) % (returnTime p q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hT.ne'))

private theorem annulusTime_lt {p q : ℕ} (hT : 0 < returnTime p q) (j : ℤ) :
    annulusTime p q j < returnTime p q := by
  exact_mod_cast ((annulusTime_cast hT j).trans_lt (Int.emod_lt_of_pos _ (by exact_mod_cast hT)))

theorem annulusTime_periodic : Specs.YeChenExp.CSlices.annulusTime_periodic_type := by
  intro p q hp _ j
  have hT : 0 < returnTime p q := by unfold returnTime Specs.YeChenExp.CReturnDef.returnTime; omega
  have hgp : (returnGCD p q : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast (Nat.gcd_dvd_left p (p + q))
  obtain ⟨k, hk⟩ := hgp
  have hL : (returnGCD p q : ℤ) * (returnSliceCount p q : ℤ) = (returnTime p q : ℤ) := by
    exact_mod_cast returnSliceCount_mul p q
  have h : (returnSliceCount p q : ℤ) * (p : ℤ) = k * (returnTime p q : ℤ) := by
    rw [hk, ← hL]; ring
  apply Int.ofNat_inj.mp
  rw [annulusTime_cast hT, annulusTime_cast hT, add_mul, h, Int.add_mul_emod_self_right]

theorem annulusTime_succ : Specs.YeChenExp.CSlices.annulusTime_succ_type := by
  intro p q hp hq j
  have hT : returnTime p q = p + q := rfl
  have hpos : 0 < returnTime p q := by omega
  have hlt := annulusTime_lt hpos j
  have hmod : ((j + 1) * (p : ℤ)) % (returnTime p q : ℤ) =
      ((annulusTime p q j : ℤ) + p) % (returnTime p q : ℤ) := by
    rw [annulusTime_cast hpos, add_mul, one_mul, Int.emod_add_emod]
  have hTc : (returnTime p q : ℤ) = (p : ℤ) + q := by exact_mod_cast hT
  apply Int.ofNat_inj.mp
  rw [annulusTime_cast hpos, hmod]
  split_ifs with hj
  · change annulusTime p q j < q at hj
    rw [Nat.cast_add, Int.emod_eq_of_lt (by omega) (by omega)]
  · change ¬annulusTime p q j < q at hj
    have hrest : ((annulusTime p q j : ℤ) + p) =
        ((annulusTime p q j : ℤ) - q) + (returnTime p q : ℤ) := by omega
    have hqj : q ≤ annulusTime p q j := Nat.le_of_not_lt hj
    rw [hrest, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega),
      Nat.cast_sub hqj]

private theorem time_dvd {p q : ℕ} (hT : 0 < returnTime p q) (j : ℤ) :
    returnGCD p q ∣ annulusTime p q j := by
  apply Int.natCast_dvd_natCast.mp
  rw [annulusTime_cast hT]
  have hp : (returnGCD p q : ℤ) ∣ (p : ℤ) := by exact_mod_cast Nat.gcd_dvd_left p (p + q)
  have hT' : (returnGCD p q : ℤ) ∣ (returnTime p q : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_right p (p + q)
  rw [Int.emod_def]
  exact dvd_sub (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_left hT' _)

private theorem time_nat (p q j : ℕ) :
    annulusTime p q (j : ℤ) = j * p % returnTime p q := by
  change (((j : ℤ) * (p : ℤ)) % (returnTime p q : ℤ)).toNat = _
  rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]

theorem annulusTime_traversal : Specs.YeChenExp.CSlices.annulusTime_traversal_type := by
  intro p q hp _
  classical
  let T := returnTime p q
  let g := returnGCD p q
  let L := returnSliceCount p q
  have hT : 0 < T := Nat.add_pos_left hp _
  have hg := returnGCD_pos (q := q) hp
  have hL : g * L = T := returnSliceCount_mul p q
  have hinj : Set.InjOn (fun j : ℕ => annulusTime p q (j : ℤ)) (Iio L) := by
    intro i hi j hj he
    have hmul : i * p ≡ j * p [MOD T] := by
      change i * p % T = j * p % T
      simpa only [time_nat] using he
    have hc := hmul.cancel_right_div_gcd hT
    have hmod : i ≡ j [MOD L] := by
      simpa only [L, returnSliceCount, Specs.YeChenExp.CReturnDef.returnSliceCount,
        Specs.YeChenExp.CReturnDef.returnGCD, Nat.gcd_comm T p] using hc
    exact hmod.eq_of_lt_of_lt hi hj
  have hmaps : Set.MapsTo (fun j : ℕ => annulusTime p q (j : ℤ)) (Iio L)
      {t | t < T ∧ g ∣ t} := fun j _ => ⟨annulusTime_lt hT _, time_dvd hT _⟩
  refine ⟨hmaps, hinj, ?_⟩
  let A := (Finset.range L).image (fun j : ℕ => annulusTime p q (j : ℤ))
  let B := (Finset.range L).image (g * ·)
  have hB (t : ℕ) : t ∈ B ↔ t < T ∧ g ∣ t := by
    simp only [B, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hL ▸ Nat.mul_lt_mul_of_pos_left hk hg, dvd_mul_right _ _⟩
    · rintro ⟨hk, k, rfl⟩
      exact ⟨k, Nat.lt_of_mul_lt_mul_left (show g * k < g * L from hL.symm ▸ hk), rfl⟩
  have hsub : A ⊆ B := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact (hB _).2 (hmaps (Finset.mem_range.mp hj))
  have hcA : A.card = L := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    simpa only [Finset.coe_range] using hinj
  have hcB : B.card = L := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    exact fun _ _ h => Nat.eq_of_mul_eq_mul_left hg h
  intro t ht
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcA, hcB])
  have hm : t ∈ A := heq ▸ (hB t).2 ht
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
  exact ⟨j, Finset.mem_range.mp hj, he⟩

theorem annulusStep_counts : Specs.YeChenExp.CSlices.annulusStep_counts_type := by
  intro p q hp hq
  classical
  let T := returnTime p q
  let g := returnGCD p q
  let L := returnSliceCount p q
  let Q := q / g
  let P := p / g
  have hg := returnGCD_pos (q := q) hp
  have hL : g * L = T := returnSliceCount_mul p q
  have hQ : g * Q = q := Nat.mul_div_cancel' (returnGCD_dvd_q p q)
  have hP : g * P = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p (p + q))
  have hsum : P + Q = L := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.mul_add, hP, hQ, hL]; rfl
  obtain ⟨hm, hi, hs⟩ := annulusTime_traversal hp hq
  let A := (Finset.range L).filter (fun j : ℕ => annulusTime p q j < q)
  have hA : A.card = Q := by
    rw [← Finset.card_range Q]
    refine Finset.card_bij (fun j _ => annulusTime p q (j : ℤ) / g) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjL, hjq⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_range]
      apply Nat.div_lt_of_lt_mul
      rw [hQ]
      exact hjq
    · intro i hiA j hjA he
      have hil := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
      have hjl := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
      apply hi hil hjl
      have hilD : g ∣ annulusTime p q (i : ℤ) := (hm hil).2
      have hjlD : g ∣ annulusTime p q (j : ℤ) := (hm hjl).2
      simpa only [Nat.mul_div_cancel' hilD, Nat.mul_div_cancel' hjlD]
        using congrArg (g * ·) he
    · intro k hk
      have hkQ := Finset.mem_range.mp hk
      have hkq : g * k < q := hQ ▸ Nat.mul_lt_mul_of_pos_left hkQ hg
      obtain ⟨j, hj, he⟩ := hs (show g * k < T ∧ g ∣ g * k from
        ⟨hkq.trans (Nat.lt_add_of_pos_left hp), dvd_mul_right _ _⟩)
      change annulusTime p q (j : ℤ) = g * k at he
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, he ▸ hkq⟩,
        by rw [he, Nat.mul_div_cancel_left _ hg]⟩
  refine ⟨hA, ?_⟩
  have hc := Finset.card_filter_add_card_filter_not
    (s := Finset.range L) (p := fun j : ℕ => annulusTime p q j < q)
  simp only [not_lt, Finset.card_range] at hc
  change ((Finset.range L).filter (fun j : ℕ => q ≤ annulusTime p q j)).card = P
  change A.card + _ = L at hc
  omega

theorem annulusSlices_two_three : Specs.YeChenExp.CSlices.annulusSlices_two_three_type := by
  refine ⟨by decide, ?_⟩
  intro a b
  constructor
  · have h0 := annulusBaseHeight_zero 2 3 a b
    have h1 := annulusBaseHeight_succ 2 3 a b 0
    have h2 := annulusBaseHeight_succ 2 3 a b 1
    have h3 := annulusBaseHeight_succ 2 3 a b 2
    have h4 := annulusBaseHeight_succ 2 3 a b 3
    have h5 := annulusBaseHeight_succ 2 3 a b 4
    change annulusBaseHeight 2 3 a b 1 - _ = a at h1
    change annulusBaseHeight 2 3 a b 2 - _ = a at h2
    change annulusBaseHeight 2 3 a b 3 - _ = b at h3
    change annulusBaseHeight 2 3 a b 4 - _ = a at h4
    change annulusBaseHeight 2 3 a b 5 - _ = b at h5
    linarith
  · change ((3 : ℝ) * a + 2 * b) / (↑(1 : ℕ) : ℝ) = _
    simp

theorem annulusTransition_identity : Specs.YeChenExp.CSlices.annulusTransition_identity_type := by
  intro f chart U V p q hp hq z hfor hback j
  have htime : annulusTime p q (j + 1) =
      if annulusTime p q j < q then annulusTime p q j + p else annulusTime p q j - q :=
    annulusTime_succ hp hq j
  change (f^[annulusTime p q j]) (chart (annulusTransition f chart U V p q j z)) =
    (f^[annulusTime p q (j + 1)]) (chart z)
  rw [htime]
  unfold annulusTransition Specs.YeChenExp.CAnnulusDef.annulusTransition
  split_ifs with hj
  · rw [(returnMap_spec hfor).2, Function.iterate_add_apply]
  · change ¬annulusTime p q j < q at hj
    have hadd : annulusTime p q j - q + q = annulusTime p q j :=
      Nat.sub_add_cancel (Nat.le_of_not_lt hj)
    nth_rw 1 [← hadd]
    rw [Function.iterate_add_apply, (annulusBackwardReturn_spec hback).2]


private theorem annulusBaseHeight_full {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a b : ℝ) :
    annulusBaseHeight p q a b (returnSliceCount p q : ℤ) = returnHeight p q a b := by
  classical
  let g := returnGCD p q
  let L := returnSliceCount p q
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast (returnGCD_pos (q := q) hp).ne'
  obtain ⟨hA, hB⟩ := annulusStep_counts hp hq
  change ((Finset.range L).filter (fun j : ℕ => annulusTime p q j < q)).card = q / g at hA
  change ((Finset.range L).filter (fun j : ℕ => q ≤ annulusTime p q j)).card = p / g at hB
  change annulusBaseHeight p q a b (L : ℤ) = _
  simp only [annulusBaseHeight, Specs.YeChenExp.CAnnulusDef.annulusBaseHeight,
    Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  simp only [Specs.YeChenExp.CAnnulusDef.annulusSliceHeight,
    Finset.sum_ite, not_lt, Finset.sum_const, nsmul_eq_mul, hA, hB]
  change (↑(q / g) : ℝ) * a + (↑(p / g) : ℝ) * b = ((q : ℝ) * a + p * b) / g
  rw [eq_div_iff hg]
  have hq' : (g : ℝ) * (↑(q / g) : ℝ) = q := by
    exact_mod_cast Nat.mul_div_cancel' (returnGCD_dvd_q p q)
  have hp' : (g : ℝ) * (↑(p / g) : ℝ) = p := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left p (p + q))
  calc
    _ = ((g : ℝ) * (↑(q / g) : ℝ)) * a + ((g : ℝ) * (↑(p / g) : ℝ)) * b := by ring
    _ = _ := by rw [hq', hp']

theorem annulusSlice_periodic : Specs.YeChenExp.CSlices.annulusSlice_periodic_type := by
  intro p q hp hq f chart U V a b
  let L : ℤ := (returnSliceCount p q : ℤ)
  have ht (j : ℤ) : annulusTime p q (j + L) = annulusTime p q j :=
    annulusTime_periodic hp hq j
  have hXi (j : ℤ) : annulusIterateChart f chart p q (j + L) =
      annulusIterateChart f chart p q j := by
    unfold annulusIterateChart Specs.YeChenExp.CAnnulusDef.annulusIterateChart
    exact congrArg (fun k : ℕ => fun z => (f^[k]) (chart z)) (ht j)
  have hh (j : ℤ) : annulusSliceHeight p q a b (j + L) = annulusSliceHeight p q a b j := by
    unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
    exact congrArg (fun k : ℕ => if k < q then a else b) (ht j)
  have hC (j : ℤ) : annulusTransition f chart U V p q (j + L) =
      annulusTransition f chart U V p q j := by
    unfold annulusTransition Specs.YeChenExp.CAnnulusDef.annulusTransition
    exact congrArg (fun k : ℕ => if k < q then returnMap f chart U p else
      annulusBackwardReturn f chart U V q) (ht j)
  have hZ (j : ℤ) : annulusSliceCoordinate f chart U V p q a b (j + L) =
      annulusSliceCoordinate f chart U V p q a b j := by
    funext x v
    change (x : ℂ) + _ * (annulusTransition f chart U V p q (j + L) x - _) = _
    change (x : ℂ) + ((v / annulusSliceHeight p q a b (j + L) : ℝ) : ℂ) *
      (annulusTransition f chart U V p q (j + L) x - (x : ℂ)) =
      (x : ℂ) + ((v / annulusSliceHeight p q a b j : ℝ) : ℂ) *
      (annulusTransition f chart U V p q j x - (x : ℂ))
    rw [hh, hC]
  refine ⟨hXi, hh, hC, hZ, fun j => ?_, ?_⟩
  · funext x v
    change annulusIterateChart f chart p q (j + L) (annulusSliceCoordinate f chart U V p q a b (j + L) x v) =
      annulusIterateChart f chart p q j (annulusSliceCoordinate f chart U V p q a b j x v)
    rw [hXi, hZ]
  · let B := annulusBaseHeight p q a b
    have hstep (j : ℤ) : B ((j + 1) + L) - B (j + 1) = B (j + L) - B j := by
      have h₁ := annulusBaseHeight_succ p q a b (j + L)
      have h₂ := annulusBaseHeight_succ p q a b j
      rw [hh] at h₁
      rw [show j + 1 + L = j + L + 1 by ring]
      change B (j + L + 1) - B (j + 1) = B (j + L) - B j
      change B (j + L + 1) - B (j + L) = _ at h₁
      change B (j + 1) - B j = _ at h₂
      linarith
    intro j
    change B (j + L) = B j + returnHeight p q a b
    have h0 : B (0 + L) - B 0 = returnHeight p q a b := by
      simp only [B, zero_add, annulusBaseHeight_zero, sub_zero]
      exact annulusBaseHeight_full hp hq a b
    have hall : B (j + L) - B j = returnHeight p q a b := by
      induction j using Int.induction_on with
      | zero => exact h0
      | succ j ih => rwa [hstep]
      | pred j ih =>
        rwa [← hstep (-(j : ℤ) - 1), sub_add_cancel]
    linarith


open private univalent_inverse deriv_ne_zero_of_univalent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit

private theorem returnRectangle_compact (x₀ x₁ y₀ y₁ : ℝ) :
    IsCompact (returnRectangle x₀ x₁ y₀ y₁) :=
  isCompact_Icc.reProdIm isCompact_Icc

private theorem return_holomorphic {f chart : ℂ → ℂ} {U D : Set ℂ} {t : ℕ}
    (hf : Differentiable ℂ f) (hc : UnivalentOn U chart)
    (hD : IsOpen D) (hdom : D ⊆ returnMapDomain f chart U t) :
    D12Complex.HolomorphicOn D (returnMap f chart U t) := by
  refine ⟨hD, fun z hz => ?_⟩
  have hz' := hdom hz
  have hinv := (univalent_inverse hc).2.1.2 _ hz'.2
  exact hinv.comp z (((hf.iterate t) _).comp z (hc.1.2 z hz'.1))

private theorem transfer_return {ι : Type} {l : Filter ι}
    {f : ℂ → ℂ} {chart : ι → ℂ → ℂ} {t : ι → ℕ} {D R : Set ℂ}
    {U : ι → Set ℂ} {d : ℝ}
    (hf : Differentiable ℂ f) (hD : IsOpen D)
    (hU : ∀ᶠ i in l, R ⊆ U i ∧ UnivalentOn (U i) (chart i))
    (hdom : ∀ᶠ i in l, D ⊆ returnMapDomain f (chart i) R (t i))
    (hconv : TendstoUniformlyOn (fun i => returnMap f (chart i) R (t i))
      (fun z => z + (d : ℂ) * Complex.I) l D) :
    (∀ᶠ i in l, D ⊆ returnMapDomain f (chart i) (U i) (t i)) ∧
    Specs.YeChenExp.Limits.HolomorphicConvergesOn l (fun _ => D) D
      (fun i => returnMap f (chart i) (U i) (t i)) (fun z => z + (d : ℂ) * Complex.I) := by
  have hdomU : ∀ᶠ i in l, D ⊆ returnMapDomain f (chart i) (U i) (t i) := by
    filter_upwards [hU, hdom] with i hi hd z hz
    exact ⟨hi.1 (hd hz).1, image_mono hi.1 (hd hz).2⟩
  refine ⟨hdomU, ⟨hD, fun z _ => differentiableAt_id.add_const _⟩, ?_, ?_⟩
  · filter_upwards [hdomU, hU] with i hd hi
    exact return_holomorphic hf hi.2 hD hd
  · have heq : ∀ᶠ i in l, EqOn (returnMap f (chart i) R (t i))
        (returnMap f (chart i) (U i) (t i)) D := by
      filter_upwards [hU, hdom] with i hi hd z hz
      obtain ⟨hw, he⟩ := returnMap_spec (hd hz)
      exact (returnMap_eq_of_eq hi.2.2 (hi.1 hw) he).symm
    exact fun _ _ hsub => ⟨Eventually.of_forall fun _ => hsub, (hconv.congr heq).mono hsub⟩

private theorem locallyUniform_iteratedDeriv {ι : Type} {l : Filter ι}
    {F : ι → ℂ → ℂ} {G : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hhol : ∀ᶠ i in l, D12Complex.HolomorphicOn D (F i))
    (h : TendstoLocallyUniformlyOn F G l D) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv k (F i)) (iteratedDeriv k G) l D := by
  have hana (n : ℕ) : ∀ᶠ i in l, AnalyticOnNhd ℂ (iteratedDeriv n (F i)) D := by
    induction n with
    | zero =>
      filter_upwards [hhol] with i hi
      simpa using (show DifferentiableOn ℂ (F i) D from
        fun z hz => (hi.2 z hz).differentiableWithinAt).analyticOnNhd hD
    | succ n ih =>
      filter_upwards [ih] with i hi z hz
      simpa only [iteratedDeriv_succ] using (hi z hz).deriv
  induction k with
  | zero => simpa using h
  | succ n ih =>
    simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv
      ((hana n).mono fun _ hi z hz => (hi z hz).differentiableAt.differentiableWithinAt) hD

private theorem regular_iterateChart {f chart : ℂ → ℂ} {p q : ℕ} {U V W : Set ℂ}
    (hf : Differentiable ℂ f) (hpq : 0 < returnTime p q)
    (hU : UnivalentOn U chart) (hW : IsOpen W)
    (hp : W ⊆ returnMapDomain f chart U p)
    (hq : V ⊆ returnMapDomain f chart U q)
    (hphol : D12Complex.HolomorphicOn W (returnMap f chart U p))
    (hqhol : UnivalentOn V (returnMap f chart U q))
    (hmap : MapsTo (returnMap f chart U p) W V)
    (hpd : ∀ z ∈ W, deriv (returnMap f chart U p) z ≠ 0) (j : ℤ) :
    D12Complex.HolomorphicOn W (annulusIterateChart f chart p q j) ∧
    ∀ z ∈ W, deriv (annulusIterateChart f chart p q j) z ≠ 0 := by
  let Mp := returnMap f chart U p
  let Mq := returnMap f chart U q
  let t := annulusTime p q j
  let Xi := annulusIterateChart f chart p q j
  have hXi : D12Complex.HolomorphicOn W Xi :=
    ⟨hW, fun z hz => (hf.iterate t _).comp z (hU.1.2 z (hp hz).1)⟩
  refine ⟨hXi, fun z hz hzero => ?_⟩
  have hzw := hmap hz
  have hm := (returnMap_spec (hq hzw)).1
  have hMp := hphol.2 z hz
  have hMq := hqhol.1.2 _ hzw
  have hChart := hU.1.2 _ hm
  have hreg : deriv (chart ∘ (Mq ∘ Mp)) z ≠ 0 := by
    rw [deriv_comp z hChart (hMq.comp z hMp), deriv_comp z hMq hMp]
    exact mul_ne_zero (deriv_ne_zero_of_univalent hU hm)
      (mul_ne_zero (deriv_ne_zero_of_univalent hqhol hzw) (hpd z hz))
  have hEq : chart ∘ (Mq ∘ Mp) =ᶠ[𝓝 z] (f^[q + p]) ∘ chart := by
    filter_upwards [hW.mem_nhds hz] with w hw
    change chart (Mq (Mp w)) = (f^[q + p]) (chart w)
    rw [(returnMap_spec (hq (hmap hw))).2, (returnMap_spec (hp hw)).2, iterate_add_apply]
  have ht : t ≤ q + p := by
    have ht' := annulusTime_lt hpq j
    change t < p + q at ht'
    omega
  have hSplit : (f^[q + p]) ∘ chart = (f^[q + p - t]) ∘ Xi := by
    funext w
    change (f^[q + p]) (chart w) = (f^[q + p - t]) ((f^[t]) (chart w))
    rw [← iterate_add_apply, Nat.sub_add_cancel ht]
  rw [hEq.deriv_eq, hSplit, deriv_comp z (hf.iterate _ _) (hXi.2 z hz), hzero, mul_zero] at hreg
  exact hreg rfl

theorem annulusReturnBranches : Specs.YeChenExp.CSlices.annulusReturnBranches_type := by
  classical
  intro ι l f I chart p q a b hData K hK hKS
  obtain ⟨hf, _, hI, _, _, _, _, hpos, hchart, hp, hq, _⟩ := hData
  let S := returnStrip I
  let Fp := fun z : ℂ => z + (a : ℂ) * Complex.I
  let Fq := fun z : ℂ => z + ((-b : ℝ) : ℂ) * Complex.I
  let Gq := fun z : ℂ => z + (b : ℂ) * Complex.I
  have hS : IsOpen S := hI.preimage Complex.continuous_re
  have hGqS : MapsTo Gq S S := by
    intro z hz
    change (Gq z).re ∈ I
    change z.re ∈ I at hz
    simpa [Gq, Complex.add_re, Complex.mul_re] using hz
  have hleft (z : ℂ) : Fq (Gq z) = z := by simp [Fq, Gq]
  have hright (z : ℂ) : Gq (Fq z) = z := by simp [Fq, Gq]
  have hFpS : MapsTo Fp S S := by
    intro z hz
    change (Fp z).re ∈ I
    change z.re ∈ I at hz
    simpa [Fp, Complex.add_re, Complex.mul_re] using hz
  have hKG : IsCompact (K ∪ Gq '' K ∪ Fp '' K) :=
    (hK.union (hK.image (by fun_prop))).union (hK.image (by fun_prop))
  obtain ⟨A, hA, hKA, hAS⟩ := exists_compact_between hKG hS
    (union_subset (union_subset hKS (image_subset_iff.mpr (hGqS.mono_left hKS)))
      (image_subset_iff.mpr (hFpS.mono_left hKS)))
  let D := interior A
  have hD : IsOpen D := isOpen_interior
  have hDA : D ⊆ A := interior_subset
  obtain ⟨xp, xp', yp, yp', hRp, hAp, _, hdomp, hlimp⟩ := hp hA hAS
  obtain ⟨xq, xq', yq, yq', hRq, hAq, _, hdomq, hlimq⟩ := hq hA hAS
  let Rp := returnRectangle xp xp' yp yp'
  let Rq := returnRectangle xq xq' yq yq'
  have hRcompact : IsCompact (Rp ∪ Rq) :=
    (returnRectangle_compact _ _ _ _).union (returnRectangle_compact _ _ _ _)
  obtain ⟨x, x', y, y', hR, hRR, _, _, _⟩ :=
    hp hRcompact (union_subset hRp hRq)
  let R := returnRectangle x x' y y'
  have hcharts : ∀ᶠ i in l.toFilter, ∃ U : Set ℂ, R ⊆ U ∧ UnivalentOn U (chart i) :=
    hchart x x' y y' hR
  let U (i : ι) : Set ℂ :=
    if h : ∃ U : Set ℂ, R ⊆ U ∧ UnivalentOn U (chart i) then h.choose else ∅
  have hU : ∀ᶠ i in l.toFilter, R ⊆ U i ∧ UnivalentOn (U i) (chart i) := by
    filter_upwards [hcharts] with i hi
    simpa only [U, dite_eq_left hi] using hi.choose_spec
  have hUp : ∀ᶠ i in l.toFilter, interior Rp ⊆ U i ∧ UnivalentOn (U i) (chart i) :=
    hU.mono fun i hi => ⟨interior_subset.trans (subset_union_left.trans (hRR.trans
      (interior_subset.trans hi.1))), hi.2⟩
  have hUq : ∀ᶠ i in l.toFilter, interior Rq ⊆ U i ∧ UnivalentOn (U i) (chart i) :=
    hU.mono fun i hi => ⟨interior_subset.trans (subset_union_right.trans (hRR.trans
      (interior_subset.trans hi.1))), hi.2⟩
  obtain ⟨hdp, hcp⟩ := transfer_return hf hD hUp
    (hdomp.mono fun _ hi => hDA.trans hi) (hlimp.mono hDA)
  obtain ⟨hdq, hcq⟩ := transfer_return hf hD hUq
    (hdomq.mono fun _ hi => hDA.trans hi) (hlimq.mono hDA)
  have hFq : Injective Fq := fun _ _ he => add_right_cancel he
  obtain ⟨V, g, G, hV, hVcomp, hfinal, hpair, hG, hderivG⟩ :=
    inverseOnCompacta l.toFilter (fun _ => D) D
      (fun i => returnMap f (chart i) (U i) (q i)) Fq hcq hFq.injOn
  have hKtarget : K ⊆ (D ∩ Fq '' D) ∩ Fp ⁻¹' D := by
    intro z hz
    exact ⟨⟨hKA (Or.inl (Or.inl hz)), Gq z, hKA (Or.inl (Or.inr ⟨z, hz, rfl⟩)), hleft z⟩,
      hKA (Or.inr ⟨z, hz, rfl⟩)⟩
  have hFp : Continuous Fp := by fun_prop
  obtain ⟨B, hB, hKB, hBsub⟩ := exists_compact_between hK
    ((hD.inter hfinal.2.1.1).inter (hD.preimage hFp)) hKtarget
  let W := interior B
  have hW : IsOpen W := isOpen_interior
  have hWB : W ⊆ B := interior_subset
  have hWD : W ⊆ D := hWB.trans (fun _ hz => (hBsub hz).1.1)
  have hWF : W ⊆ Fq '' D := hWB.trans (fun _ hz => (hBsub hz).1.2)
  obtain ⟨P, hP, hFP, hPD⟩ := exists_compact_between (hB.image hFp) hD
    (image_subset_iff.mpr (fun _ hz => (hBsub hz).2))
  obtain ⟨δ, hδ, hthick⟩ := (hB.image hFp).exists_thickening_subset_open isOpen_interior hFP
  have hmap : ∀ᶠ i in l.toFilter,
      MapsTo (returnMap f (chart i) (U i) (p i)) W (V i) := by
    have hh := Metric.tendstoUniformlyOn_iff.mp ((hcp.2.2 hB (fun _ hz =>
      (hBsub hz).1.1)).2) δ hδ
    filter_upwards [hh, hVcomp P hP hPD] with i hi hVi z hz
    apply hVi
    apply interior_subset
    apply hthick
    exact Metric.mem_thickening_iff.mpr
      ⟨Fp z, mem_image_of_mem _ (hWB hz), (dist_comm _ _).trans_lt (hi z (hWB hz))⟩
  have hlocalp := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).2
      (fun C hCD hC => (hcp.2.2 hC hCD).2)
  have hderp (k : ℕ) := locallyUniform_iteratedDeriv hD hcp.2.1 hlocalp k
  have hregp : ∀ᶠ i in l.toFilter,
      ∀ z ∈ W, deriv (returnMap f (chart i) (U i) (p i)) z ≠ 0 := by
    have huder := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).1 (hderp 1) B
      (fun _ hz => (hBsub hz).1.1) hB
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huder 1 zero_lt_one] with i hi z hz
    have hdz : deriv Fp z = 1 := ((hasDerivAt_id z).add_const _).deriv
    intro he
    have hh : dist (iteratedDeriv 1 Fp z) (iteratedDeriv 1
        (returnMap f (chart i) (U i) (p i)) z) < 1 := hi z (hWB hz)
    simp only [iteratedDeriv_one, hdz, he, dist_zero_right, norm_one, lt_self_iff_false] at hh
  have hBo : ∀ᶠ i in l.toFilter, B ⊆ returnMap f (chart i) (U i) (q i) '' V i :=
    (hG.2.2 hB (fun _ hz => (hBsub hz).1.2)).1
  have hback : ∀ᶠ i in l.toFilter,
      V i ⊆ returnMapDomain f (chart i) (U i) (q i) ∧
      W ⊆ returnMap f (chart i) (U i) (q i) '' V i ∧
      EqOn (G i) (annulusBackwardReturn f (chart i) (U i) (V i) (q i)) W := by
    filter_upwards [hBo, hpair, hdq] with i hi hbi hd
    have hsub : V i ⊆ returnMapDomain f (chart i) (U i) (q i) :=
      fun _ hx => hd (hV i hx).1
    refine ⟨hsub, hWB.trans hi, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hi (hWB hz)
    have he : V i ∩ returnMapDomain f (chart i) (U i) (q i) = V i :=
      inter_eq_left.mpr hsub
    change G i _ = Function.invFunOn _ (V i ∩ _) _
    rw [he, hbi.2.2.2.2.1 hw]
    exact (hbi.2.2.2.2.1.injOn.leftInvOn_invFunOn hw).symm
  refine ⟨W, U, V, hW, hKB, hWD.trans (hDA.trans hAS), ?_, ?_, ?_⟩
  · filter_upwards [hU, hdp, hcp.2.1, hback, hpair] with i hu hdp_i hcp_i hb_i hbi
    have hsub := hWD.trans hdp_i
    refine ⟨hu.2, fun _ hz => (hsub hz).1, hb_i.1,
      ⟨hbi.1, hbi.2.2.2.2.1.injOn⟩, hsub, hb_i.2.1, ⟨hW, fun z hz => hcp_i.2 z (hWD hz)⟩,
      ⟨hW, fun z hz => ?_⟩⟩
    apply (hbi.2.1.2 z (hb_i.2.1 hz)).congr_of_eventuallyEq
    exact mem_of_superset (hW.mem_nhds hz) hb_i.2.2.symm
  · intro k
    have hGqEq : EqOn g Gq (Fq '' D) := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hfinal.2.2.2.2.1 hz).trans (hright z).symm
    constructor
    · intro C hC hCW
      exact ⟨Eventually.of_forall fun _ => hCW,
        (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).1 (hderp k) C (hCW.trans hWD) hC⟩
    · intro C hC hCW
      refine ⟨Eventually.of_forall fun _ => hCW, ?_⟩
      apply (((hderivG k hC (hCW.trans hWF)).2.congr (hback.mono fun i hi =>
        (hi.2.2.iteratedDeriv_of_isOpen hW k).mono hCW))).congr_right
      exact (hGqEq.iteratedDeriv_of_isOpen hfinal.2.1.1 k).mono (hCW.trans hWF)

  · filter_upwards [hpos, hU, hdp, hcp.2.1, hback, hpair, hmap, hregp] with
      i hpi hui hdom hph hbi hpair_i hmap_i hd_i j
    apply regular_iterateChart hf (Nat.add_pos_left hpi.1 _) hui.2 hW (hWD.trans hdom)
      hbi.1 ⟨hW, fun z hz => hph.2 z (hWD hz)⟩
      ⟨hpair_i.1, hpair_i.2.2.2.2.1.injOn⟩ hmap_i hd_i j

private theorem annulusSliceHeight_pos {p q : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (j : ℤ) : 0 < annulusSliceHeight p q a b j := by
  unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
  split <;> assumption

theorem annulusGlue : Specs.YeChenExp.CSlices.annulusGlue_type := by
  classical
  intro f chart U V p q a b α γ hp hq ha hb hc hseam
  let L := returnSliceCount p q
  let H := returnHeight p q a b
  let B := annulusBaseHeight p q a b
  let ell := annulusSliceHeight p q a b
  let Ψ := annulusSliceMap f chart U V p q a b
  let Φ := annulusPhi f chart U V p q a b
  have hL : 0 < L := by
    have hm := returnSliceCount_mul p q
    have hT : returnTime p q = p + q := rfl
    by_contra! h
    have he : returnSliceCount p q = 0 := Nat.eq_zero_of_le_zero h
    rw [he, mul_zero, hT] at hm
    omega
  have hB0 : B 0 = 0 := annulusBaseHeight_zero ..
  have hBL : B (L : ℤ) = H := annulusBaseHeight_full hp hq a b
  have hstep (j : ℤ) : B (j + 1) = B j + ell j := by
    have h : B (j + 1) - B j = ell j := annulusBaseHeight_succ ..
    linarith
  have hmono : StrictMono (fun j : ℕ => B (j : ℤ)) := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [Nat.cast_succ, hstep]
    exact lt_add_of_pos_right _ (annulusSliceHeight_pos ha hb _)
  have hH : 0 < H := by rw [← hBL, ← hB0]; exact hmono hL
  let : Fact (0 < H) := ⟨hH⟩
  obtain ⟨_, hell, _, _, hΨ, hB⟩ := annulusSlice_periodic hp hq f chart U V a b
  have hB' (j : ℤ) : B (j + (L : ℤ)) = B j + H := hB j
  have hcover (n : ℕ) (y : ℝ) (hy₀ : 0 ≤ y) (hy₁ : y ≤ B (n : ℤ)) (hn : 0 < n) :
      ∃ j : Fin n, y ∈ Icc (B (j.1 : ℤ)) (B ((j.1 : ℤ) + 1)) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn' : 0 < n ∧ y ≤ B (n : ℤ)
      · obtain ⟨j, hj⟩ := ih hn'.2 hn'.1
        exact ⟨j.castSucc, hj⟩
      · refine ⟨Fin.last n, ?_, ?_⟩
        · by_cases hz : n = 0
          · simpa [hz, hB0] using hy₀
          · exact le_of_not_ge fun he => hn' ⟨Nat.pos_of_ne_zero hz, he⟩
        · simpa only [Fin.val_last, Nat.cast_succ] using hy₁
  have hhalf (j : ℕ) (hj : j < L) (y x : ℝ)
      (hy : y ∈ Ico (B (j : ℤ)) (B ((j : ℤ) + 1))) :
      Φ x (y : AddCircle H) = Ψ (j : ℤ) x (y - B (j : ℤ)) := by
    have h0 : 0 ≤ B (j : ℤ) := hB0 ▸ hmono.monotone (Nat.zero_le j)
    have hLast : B ((j : ℤ) + 1) ≤ H := by
      rw [← hBL, ← Nat.cast_succ]
      exact hmono.monotone (Nat.succ_le_of_lt hj)
    exact annulusPhi_on_slice ha hb hH hj ⟨h0.trans hy.1, hy.2.trans_le hLast⟩ hy
  have hclosed (j : ℕ) (hj : j < L) (x y : ℝ) (hx : x ∈ Icc α γ)
      (hy : y ∈ Icc (B (j : ℤ)) (B ((j : ℤ) + 1))) :
      Φ x (y : AddCircle H) = Ψ (j : ℤ) x (y - B (j : ℤ)) := by
    rcases lt_or_eq_of_le hy.2 with hlt | rfl
    · exact hhalf j hj y x ⟨hy.1, hlt⟩
    have hv : B ((j : ℤ) + 1) - B j = ell j := annulusBaseHeight_succ ..
    rw [hv]
    -- Use the next half-open formula, interpreting the last upper endpoint as zero.
    have hs : Ψ (j : ℤ) x (ell j) = Ψ ((j : ℤ) + 1) x 0 := hseam j x hx
    rw [hs]
    by_cases hn : j + 1 < L
    · have hbnd : B ((j : ℤ) + 1) < B (((j + 1 : ℕ) : ℤ) + 1) := by
        rw [Nat.cast_succ, hstep ((j : ℤ) + 1)]
        exact lt_add_of_pos_right _ (annulusSliceHeight_pos ha hb _)
      simpa only [Nat.cast_succ, sub_self] using
        hhalf (j + 1) hn (B ((j : ℤ) + 1)) x ⟨by rw [Nat.cast_succ], hbnd⟩
    · have hJ : (j : ℤ) + 1 = (L : ℤ) := by omega
      rw [hJ, hBL, AddCircle.coe_period]
      have hz : Φ x ((0 : ℝ) : AddCircle H) = Ψ 0 x 0 := by
        have h1 : 0 < B (0 + 1) := by
          rw [hstep, hB0, zero_add]
          exact annulusSliceHeight_pos ha hb _
        simpa only [Nat.cast_zero, hB0, sub_zero] using
          hhalf 0 hL 0 x ⟨hB0.le, by simpa only [Nat.cast_zero] using h1⟩
      have hp0 : Ψ (L : ℤ) x 0 = Ψ 0 x 0 := by
        simpa only [zero_add] using congrFun (congrFun (hΨ 0) x) 0
      exact (AddCircle.coe_zero H ▸ hz).trans hp0.symm
  refine ⟨?_, ?_⟩
  · let P := Icc α γ × Icc (0 : ℝ) H
    let Q := Icc α γ × AddCircle H
    let π : P → Q := fun z => (z.1, (z.2.1 : AddCircle H))
    have hπ : Continuous π := continuous_fst.prodMk
      ((AddCircle.continuous_mk' H).comp (continuous_subtype_val.comp continuous_snd))
    have hπsurj : Surjective π := by
      intro ⟨x, y⟩
      let z := AddCircle.equivIco H 0 y
      have hz : z.val ∈ Icc (0 : ℝ) H := ⟨z.property.1, by simpa using z.property.2.le⟩
      exact ⟨(x, ⟨z.val, hz⟩), Prod.ext rfl ((AddCircle.equivIco H 0).symm_apply_apply y)⟩
    let : CompactSpace (Icc α γ) := isCompact_iff_compactSpace.mp isCompact_Icc
    let : CompactSpace (Icc (0 : ℝ) H) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hquot := Topology.IsQuotientMap.of_surjective_continuous hπsurj hπ
    apply hquot.continuous_iff.mpr
    let S (j : Fin L) : Set P := {z | z.2.1 ∈ Icc (B (j.1 : ℤ)) (B ((j.1 : ℤ) + 1))}
    have hS : ⋃ j, S j = univ := by
      refine eq_univ_of_forall fun z => ?_
      obtain ⟨j, hj⟩ := hcover L z.2.1 z.2.2.1 (z.2.2.2.trans_eq hBL.symm) hL
      exact mem_iUnion.mpr ⟨j, hj⟩
    apply (locallyFinite_of_finite S).continuous hS
      (fun _ => isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd))
    intro j
    let A : P → ℝ × ℝ := fun z => (z.1.1, z.2.1 - B (j.1 : ℤ))
    have hA : Continuous A :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const)
    have hm : MapsTo A (S j) (Icc α γ ×ˢ Icc 0 (ell j.1)) := by
      intro z hz
      change z.2.1 ∈ Icc (B (j.1 : ℤ)) (B ((j.1 : ℤ) + 1)) at hz
      exact ⟨z.1.2, sub_nonneg.mpr hz.1, sub_le_iff_le_add.mpr
        (hz.2.trans_eq ((hstep _).trans (add_comm _ _)))⟩
    exact ((hc (j.1 : ℤ)).comp hA.continuousOn hm).congr
      (fun z hz => hclosed j.1 j.2 z.1.1 z.2.1 z.1.2 hz)
  · intro j x hx v hv
    have hLz : 0 < (L : ℤ) := by exact_mod_cast hL
    let r := (j % (L : ℤ)).toNat
    have hrz : (r : ℤ) = j % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hLz.ne')
    have hr : r < L := by exact_mod_cast hrz.trans_lt (Int.emod_lt_of_pos _ hLz)
    have hj : (r : ℤ) + (j / (L : ℤ)) * (L : ℤ) = j := by
      rw [hrz, mul_comm]
      exact Int.emod_add_mul_ediv ..
    have hbper : Periodic (fun k : ℤ => ((B k + v : ℝ) : AddCircle H)) (L : ℤ) := by
      intro k
      change ((B (k + (L : ℤ)) + v : ℝ) : AddCircle H) = _
      rw [hB', add_right_comm, AddCircle.coe_add_period]
    have hbj := hbper.int_mul (j / (L : ℤ)) (r : ℤ)
    have hsj := hΨ.int_mul (j / (L : ℤ)) (r : ℤ)
    have hlj := hell.int_mul (j / (L : ℤ)) (r : ℤ)
    change ((B ((r : ℤ) + _) + v : ℝ) : AddCircle H) = _ at hbj
    change Ψ ((r : ℤ) + _) = Ψ (r : ℤ) at hsj
    change ell ((r : ℤ) + _) = ell (r : ℤ) at hlj
    simp only [Int.cast_id] at hbj hsj hlj
    change Ψ ((r : ℤ) + (j / (L : ℤ)) * (L : ℤ)) = Ψ (r : ℤ) at hsj
    change ell ((r : ℤ) + (j / (L : ℤ)) * (L : ℤ)) = ell (r : ℤ) at hlj
    rw [hj] at hbj hsj hlj
    change v ∈ Icc 0 (ell j) at hv
    rw [hlj] at hv
    change Φ x (↑(B j + v)) = Ψ j x v
    rw [hbj, hsj]
    have hv' : B (r : ℤ) + v ∈ Icc (B (r : ℤ)) (B ((r : ℤ) + 1)) := by
      rw [hstep]
      exact ⟨le_add_of_nonneg_right hv.1, add_le_add_right hv.2 _⟩
    simpa only [add_sub_cancel_left] using hclosed r hr x (B (r : ℤ) + v) hx hv'


private theorem sliceInterpolation {f chart : ℂ → ℂ} {U V : Set ℂ} {p q : ℕ}
    {a b : ℝ} {j : ℤ} (x v : ℝ) :
    annulusSliceCoordinate f chart U V p q a b j x v =
      (x : ℂ) + (v / annulusSliceHeight p q a b j) •
        (annulusTransition f chart U V p q j x - (x : ℂ)) := by
  rw [Complex.real_smul]
  rfl

private theorem interpolation_estimate {C : ℂ → ℂ} {h m ε x v : ℝ}
    (hm : 0 < m) (hmh : m ≤ h) (hv : v ∈ Icc 0 h)
    (hC : DifferentiableAt ℂ C (x : ℂ))
    (hval : ‖C x - ((x : ℂ) + (h : ℂ) * Complex.I)‖ < ε * min 1 m)
    (hder : ‖deriv C (x : ℂ) - 1‖ < ε) (he : 0 < ε) :
    let Z := fun x v : ℝ => (x : ℂ) + (v / h) • (C x - (x : ℂ))
    ‖Z x v - ((x : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
    ‖deriv (fun s : ℝ => Z s v) x - 1‖ < ε ∧
    ‖deriv (Z x) v - Complex.I‖ < ε := by
  dsimp only
  have hh := hm.trans_le hmh
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hratio : |v / h| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hv.1 hh.le)]
    exact (div_le_one hh).mpr hv.2
  have hdx :
      deriv (fun y : ℝ => (y : ℂ) + (v / h) • (C y - (y : ℂ))) x =
        1 + (v / h) • (deriv C (x : ℂ) - 1) :=
    by
      have hreal : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
        exact (hasDerivAt_id x).ofReal_comp
      exact (hreal.add ((hC.hasDerivAt.comp_ofReal.sub hreal).const_smul (v / h))).deriv
  have hdv :
      deriv (fun y : ℝ => (x : ℂ) + (y / h) • (C x - (x : ℂ))) v =
        (1 / h) • (C x - (x : ℂ)) :=
    ((((hasDerivAt_id v).div_const h).smul_const (C x - (x : ℂ))).const_add (x : ℂ)).deriv
  have hvalue :
      (x : ℂ) + (v / h) • (C x - (x : ℂ)) - ((x : ℂ) + (v : ℂ) * Complex.I) =
      (v / h) • (C x - ((x : ℂ) + (h : ℂ) * Complex.I)) := by
    simp only [Complex.real_smul, Complex.ofReal_div]
    field_simp
    ring
  have hvertical :
      (1 / h) • (C x - (x : ℂ)) - Complex.I =
      (1 / h) • (C x - ((x : ℂ) + (h : ℂ) * Complex.I)) := by
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
    field_simp
    ring
  rw [hdx, hdv, hvalue, hvertical, add_sub_cancel_left, norm_smul, norm_smul, norm_smul]
  simp only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one hh.le)]
  refine ⟨(mul_le_of_le_one_left (norm_nonneg _) hratio).trans_lt
    (hval.trans_le (mul_le_of_le_one_right he.le (min_le_left ..))),
    (mul_le_of_le_one_left (norm_nonneg _) hratio).trans_lt hder, ?_⟩
  rw [one_div, inv_mul_lt_iff₀ hh]
  exact hval.trans_le (by
    rw [mul_comm h ε]
    exact mul_le_mul_of_nonneg_left ((min_le_right ..).trans hmh) he.le)

private theorem holomorphic_smooth {C : ℂ → ℂ} {W : Set ℂ} {z : ℂ}
    (h : D12Complex.HolomorphicOn W C) (hz : z ∈ W) : ContDiffAt ℝ ⊤ C z := by
  have hcd : ContDiffAt ℂ ⊤ C z := ((show DifferentiableOn ℂ C W from fun w hw =>
    (h.2 w hw).differentiableWithinAt).analyticOnNhd h.1 z hz).contDiffAt
  exact hcd.restrict_scalars ℝ

private theorem upward_of_close {z : ℂ} (hz : ‖z - Complex.I‖ < 1) : 0 < z.im := by
  have h := Complex.abs_im_le_norm (z - Complex.I)
  simp only [Complex.sub_im, Complex.I_im] at h
  have := (neg_le_abs (z.im - 1)).trans_lt (h.trans_lt hz)
  linarith

private theorem tangent_comp {A B : ℝ → ℂ} {C : ℂ → ℂ} {N : Set ℂ}
    (hA : ContDiffAt ℝ ⊤ A 0) (hB : ContDiffAt ℝ ⊤ B 0)
    (heq : A 0 = B 0) (ha : 0 < (deriv A 0).im) (hb : 0 < (deriv B 0).im)
    (hz : A 0 ∈ N) (hc : UnivalentOn N C) :
    ContDiffAt ℝ ⊤ (C ∘ A) 0 ∧ ContDiffAt ℝ ⊤ (C ∘ B) 0 ∧
    deriv (C ∘ A) 0 ≠ 0 ∧ deriv (C ∘ B) 0 ≠ 0 ∧
    ∀ r : ℝ, 0 < r → deriv (C ∘ A) 0 ≠ -(r : ℂ) * deriv (C ∘ B) 0 := by
  have hC := holomorphic_smooth hc.1 hz
  have hd := deriv_ne_zero_of_univalent hc hz
  have hda := deriv.scomp 0 (hc.1.2 _ hz) (hA.differentiableAt (by simp))
  have hdb := deriv.scomp_of_eq 0 (hc.1.2 _ hz) (hB.differentiableAt (by simp)) heq
  rw [← heq] at hdb
  have hneA : deriv A 0 ≠ 0 := fun he => by simp [he] at ha
  have hneB : deriv B 0 ≠ 0 := fun he => by simp [he] at hb
  refine ⟨hC.comp 0 hA, (heq ▸ hC).comp 0 hB, ?_, ?_, ?_⟩
  · rw [hda, smul_eq_mul]
    exact mul_ne_zero hneA hd
  · rw [hdb, smul_eq_mul]
    exact mul_ne_zero hneB hd
  · intro r hr he
    rw [hda, hdb, smul_eq_mul, smul_eq_mul, ← mul_assoc] at he
    have hi := congrArg Complex.im (mul_right_cancel₀ hd he)
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero, zero_mul, add_zero] at hi
    nlinarith


private theorem upward_product {z d : ℂ} (hz : ‖z - Complex.I‖ < 1 / 4)
    (hd : ‖d - 1‖ < 1 / 4) : 0 < (z * d).im := by
  apply upward_of_close
  have hzn : ‖z‖ ≤ 5 / 4 := by
    have h := norm_add_le (z - Complex.I) Complex.I
    rw [sub_add_cancel, Complex.norm_I] at h
    linarith
  have h := norm_add_le (z * (d - 1)) (z - Complex.I)
  rw [show z * (d - 1) + (z - Complex.I) = z * d - Complex.I by ring, norm_mul] at h
  have hm := mul_le_mul hzn hd.le (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 4)
  linarith

theorem annulusSlices : Specs.YeChenExp.CSlices.annulusSlices_type := by
  intro ι l f I chart p q a b α γ hData hInterval
  have hInt : Icc α γ ⊆ I := hInterval.2
  let K := returnRectangle α γ 0 (max a b)
  have hK : IsCompact K := returnRectangle_compact ..
  have hKS : K ⊆ returnStrip I := fun _ hz => hInt hz.1
  obtain ⟨W, U, V, hW, hKW, _, hbranches, hconv, hregular⟩ :=
    annulusReturnBranches hData K hK hKS
  obtain ⟨hf, _, _, _, _, ha, hb, hpos, _⟩ := hData
  have hKmem {x v : ℝ} (hx : x ∈ Icc α γ) (hv : v ∈ Icc 0 (max a b)) :
      (x : ℂ) + (v : ℂ) * Complex.I ∈ K := by
    change (x + v * Complex.I : ℂ).re ∈ Icc α γ ∧
      (x + v * Complex.I : ℂ).im ∈ Icc 0 (max a b)
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using And.intro hx hv
  have hRealK (x : ℝ) (hx : x ∈ Icc α γ) : (x : ℂ) ∈ K := by
    simpa using hKmem hx (show (0 : ℝ) ∈ Icc 0 (max a b) from
      ⟨le_rfl, ha.le.trans (le_max_left _ _)⟩)
  let M (i : ι) := returnMap f (chart i) (U i) (p i)
  let R (i : ι) := annulusBackwardReturn f (chart i) (U i) (V i) (q i)
  let C (i : ι) := annulusTransition f (chart i) (U i) (V i) (p i) (q i)
  let E (i : ι) := annulusSliceHeight (p i) (q i) a b
  let Z (i : ι) := annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b
  let Xi (i : ι) := annulusIterateChart f (chart i) (p i) (q i)
  have hInterp (i : ι) (j : ℤ) : Z i j = fun x v : ℝ =>
      (x : ℂ) + (v / E i j) • (C i j x - (x : ℂ)) := by
    funext x v
    exact sliceInterpolation x v
  have hTrans (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
      ∀ᶠ i in l.toFilter, ∀ j : ℤ, ∀ z ∈ K,
        ‖C i j z - (z + (E i j : ℂ) * Complex.I)‖ < ε ∧
        ‖deriv (C i j) z - 1‖ < δ := by
    have h₁ := Metric.tendstoUniformlyOn_iff.mp ((hconv 0).1 hK hKW).2 ε hε
    have h₂ := Metric.tendstoUniformlyOn_iff.mp ((hconv 0).2 hK hKW).2 ε hε
    have h₃ := Metric.tendstoUniformlyOn_iff.mp ((hconv 1).1 hK hKW).2 δ hδ
    have h₄ := Metric.tendstoUniformlyOn_iff.mp ((hconv 1).2 hK hKW).2 δ hδ
    filter_upwards [h₁, h₂, h₃, h₄] with i h₁ h₂ h₃ h₄ j z hz
    have hA : deriv (fun w : ℂ => w + (a : ℂ) * Complex.I) z = 1 :=
      ((hasDerivAt_id z).add_const _).deriv
    have hB : deriv (fun w : ℂ => w + (b : ℂ) * Complex.I) z = 1 :=
      ((hasDerivAt_id z).add_const _).deriv
    have h₁' : ‖M i z - (z + (a : ℂ) * Complex.I)‖ < ε := by
      rw [← dist_eq_norm_sub, dist_comm]
      exact h₁ z hz
    have h₂' : ‖R i z - (z + (b : ℂ) * Complex.I)‖ < ε := by
      rw [← dist_eq_norm_sub, dist_comm]
      exact h₂ z hz
    have h₃' : ‖deriv (M i) z - 1‖ < δ := by
      rw [← dist_eq_norm_sub, dist_comm, ← hA]
      simpa only [iteratedDeriv_one] using h₃ z hz
    have h₄' : ‖deriv (R i) z - 1‖ < δ := by
      rw [← dist_eq_norm_sub, dist_comm, ← hB]
      simpa only [iteratedDeriv_one] using h₄ z hz
    dsimp only [C, E, annulusSliceHeight, annulusTransition,
      Specs.YeChenExp.CAnnulusDef.annulusTransition, Specs.YeChenExp.CAnnulusDef.annulusSliceHeight]
    split_ifs <;> constructor <;> assumption
  have hmin : 0 < min a b := lt_min ha hb
  have hheight (i : ι) (j : ℤ) : min a b ≤ E i j ∧ E i j ≤ max a b := by
    dsimp [E, annulusSliceHeight, Specs.YeChenExp.CAnnulusDef.annulusSliceHeight]
    split
    · exact ⟨min_le_left .., le_max_left ..⟩
    · exact ⟨min_le_right .., le_max_right ..⟩
  have hCHol : ∀ᶠ i in l.toFilter, ∀ j : ℤ, D12Complex.HolomorphicOn W (C i j) := by
    filter_upwards [hbranches] with i hi j
    dsimp only [C, annulusTransition, Specs.YeChenExp.CAnnulusDef.annulusTransition]
    split
    · exact hi.2.2.2.2.2.2.1
    · exact hi.2.2.2.2.2.2.2
  have hZconv (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in l.toFilter, ∀ j : ℤ, ∀ x ∈ Icc α γ, ∀ v ∈ Icc 0 (E i j),
        ‖Z i j x v - ((x : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
        ‖deriv (fun s : ℝ => Z i j s v) x - 1‖ < ε ∧
        ‖deriv (Z i j x) v - Complex.I‖ < ε ∧
        ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => Z i j z.1 z.2) (x, v) := by
    filter_upwards [hTrans (ε * min 1 (min a b)) ε (mul_pos he (lt_min zero_lt_one hmin)) he,
      hCHol] with i hi hhol j x hx v hv
    have hk := hRealK x hx
    obtain ⟨hc, hd⟩ := hi j x hk
    obtain ⟨h₁, h₂, h₃⟩ := interpolation_estimate hmin
      (hheight i j).1 hv ((hhol j).2 _ (hKW hk)) hc hd he
    simp only [hInterp]
    refine ⟨h₁, h₂, h₃, ?_⟩
    have hsmooth := holomorphic_smooth (hhol j) (hKW hk)
    have hcast : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => (z.1 : ℂ)) (x, v) := by fun_prop
    have hcomp : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => C i j (z.1 : ℂ)) (x, v) :=
      hsmooth.comp (x, v) hcast
    exact hcast.add ((show ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => z.2 / E i j) (x, v) from
      by fun_prop).smul (hcomp.sub hcast))
  refine ⟨U, V, hZconv, ?_⟩
  obtain ⟨ρ, hρ, hρW⟩ := hK.exists_thickening_subset_open hW hKW
  filter_upwards [hpos, hbranches, hCHol, hZconv ρ hρ, hZconv (1 / 4) (by norm_num),
    hTrans 1 (1 / 4) zero_lt_one (by norm_num), hregular] with i hi hbch hhol hzρ hzsmall ht hreg
  have hZW (j : ℤ) (x : ℝ) (hx : x ∈ Icc α γ) (v : ℝ) (hv : v ∈ Icc 0 (E i j)) :
      Z i j x v ∈ W :=
    hρW ((Metric.mem_thickening_iff (E := K) (x := Z i j x v)).mpr
      ⟨_, hKmem hx ⟨hv.1, hv.2.trans (hheight i j).2⟩, by
        rw [dist_eq_norm_sub]; exact (hzρ j x hx v hv).1⟩)
  have hXiC (j : ℤ) (z : ℂ) (hz : z ∈ W) : Xi i j (C i j z) = Xi i (j + 1) z := by
    apply annulusTransition_identity hi.1 hi.2 (hbch.2.2.2.2.1 hz) _ j
    exact image_mono (subset_inter (Subset.rfl) hbch.2.2.1) (hbch.2.2.2.2.2.1 hz)
  have hZ0 (j : ℤ) (x : ℝ) : Z i j x 0 = x := by
    simp [Z, sliceInterpolation]
  have hZtop (j : ℤ) (x : ℝ) : Z i j x (E i j) = C i j x := by
    dsimp only [Z]
    rw [sliceInterpolation]
    change (x : ℂ) + (E i j / E i j) • (C i j x - (x : ℂ)) = _
    rw [div_self (hmin.trans_le (hheight i j).1).ne', one_smul, add_sub_cancel]
  have hcont (j : ℤ) :
      ContinuousOn (fun z : ℝ × ℝ => Xi i j (Z i j z.1 z.2))
        (Icc α γ ×ˢ Icc 0 (E i j)) := by
    have hZc : ContinuousOn (fun z : ℝ × ℝ => Z i j z.1 z.2)
        (Icc α γ ×ˢ Icc 0 (E i j)) := by
      simp only [Z, sliceInterpolation]
      have hc : ContinuousOn (C i j) W := fun z hz => ((hhol j).2 z hz).continuousAt.continuousWithinAt
      have hcx : ContinuousOn (fun z : ℝ × ℝ => C i j (z.1 : ℂ))
          (Icc α γ ×ˢ Icc 0 (E i j)) :=
        hc.comp ((Complex.continuous_ofReal.comp continuous_fst).continuousOn)
          (fun z hz => hKW (hRealK z.1 hz.1))
      exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.add
        (((continuous_snd.div_const _).continuousOn).smul
          (hcx.sub (Complex.continuous_ofReal.comp continuous_fst).continuousOn))
    have hXi : ContinuousOn (Xi i j) W := by
      intro z hz
      exact ((((hf.iterate _) _).comp z (hbch.1.1.2 z (hbch.2.1 hz))).continuousAt).continuousWithinAt
    exact hXi.comp hZc (fun z hz => hZW j z.1 hz.1 z.2 hz.2)
  have hseam (j : ℤ) (x : ℝ) (hx : x ∈ Icc α γ) :
      Xi i j (Z i j x (E i j)) = Xi i (j + 1) (Z i (j + 1) x 0) := by
    rw [hZtop, hZ0]
    exact hXiC j x (hKW (hRealK x hx))
  obtain ⟨hΦ, hclosed⟩ := annulusGlue hi.1 hi.2 ha hb hcont hseam
  refine ⟨hΦ, ?_⟩
  intro j x hx
  let incoming := fun v : ℝ => Z i j x (E i j + v)
  let outgoing := fun v : ℝ => C i j (Z i (j + 1) x v)
  have hxW := hKW (hRealK x hx)
  have heq : incoming 0 = outgoing 0 := by
    change Z i j x (E i j + 0) = C i j (Z i (j + 1) x 0)
    rw [add_zero, hZtop, hZ0]
  have hZsmooth (k : ℤ) (v : ℝ) : ContDiffAt ℝ ⊤ (Z i k x) v := by
    rw [hInterp]
    fun_prop
  have hinc : ContDiffAt ℝ ⊤ incoming 0 := by
    exact (hZsmooth j (E i j + 0)).comp 0 (by fun_prop)
  have hout : ContDiffAt ℝ ⊤ outgoing 0 :=
    (holomorphic_smooth (hhol j) (by rwa [hZ0])).comp 0 (hZsmooth (j + 1) 0)
  have hE (k : ℤ) : 0 < E i k := hmin.trans_le (hheight i k).1
  have hinPos : 0 < (deriv incoming 0).im := by
    apply upward_of_close
    have hh := (hzsmall j x hx (E i j) ⟨(hE j).le, le_rfl⟩).2.2.1
    change ‖deriv (fun v : ℝ => Z i j x (E i j + v)) 0 - Complex.I‖ < 1
    rw [deriv_comp_const_add, add_zero]
    exact hh.trans (by norm_num)
  have houtPos : 0 < (deriv outgoing 0).im := by
    have hd := (ht j x (hRealK x hx)).2
    have hv := (hzsmall (j + 1) x hx 0 ⟨le_rfl, (hE (j + 1)).le⟩).2.2.1
    change 0 < (deriv (C i j ∘ Z i (j + 1) x) 0).im
    rw [deriv.scomp_of_eq 0 ((hhol j).2 _ hxW)
      ((hZsmooth (j + 1) 0).differentiableAt (by simp)) (hZ0 _ _).symm, smul_eq_mul]
    exact upward_product hv (by rwa [hZ0])
  refine ⟨hclosed j x hx, ?_, heq, hinc, hout, hinPos, houtPos, ?_, ?_⟩
  · filter_upwards [hW.mem_nhds hxW] with z hz
    exact hXiC j z hz
  · have hw : incoming 0 ∈ W := by
      change Z i j x (E i j + 0) ∈ W
      rw [add_zero]
      exact hZW j x hx _ ⟨(hE j).le, le_rfl⟩
    obtain ⟨N, _, _, hN, _, _, hpair, _, _⟩ :=
      D12Complex.LocalHolomorphicInverse.local_holomorphic_inverse W (Xi i j)
        (incoming 0) (hreg j).1 hw ((hreg j).2 _ hw)
    exact ⟨N, hN, hpair.1, hpair.2.2.2.2.1.injOn⟩
  · intro u N hN huni
    exact tangent_comp hinc hout heq hinPos houtPos hN huni

end YeChenExp
