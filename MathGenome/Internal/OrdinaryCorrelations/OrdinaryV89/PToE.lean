import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PToE
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalAdjust
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FormsDefs

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.PToE

noncomputable section

/-- A polynomial in finitely many observation coordinates is an admissible predictor. -/
private theorem prediction_product {ι : Type} [Fintype ι] {b : ArithmeticSequence}
    (hb : P b) (L : ι → AffineForm) (hL : ∀ i, (L i).c ≠ 0)
    (k : ι → ℕ) (a : ∀ i, Fin (k i) → ℂ)
    (g : ∀ i, Fin (k i) → ArithmeticSequence)
    (hg : ∀ i j, OneBounded (g i j) ∧ Multiplicative (g i j)) :
    Tendsto (fun N : ℕ =>
      (∑ t ∈ LocalUniformity.initialSegment N,
        b t * ∏ i, ∑ j, a i j * zeroExtend (g i j) ((L i).eval t)) / (N : ℂ))
      atTop (𝓝 0) := by
  classical
  let e := Fintype.equivFin (Σ i, Fin (k i))
  let F : ExternalObservations (Fintype.card (Σ i, Fin (k i))) :=
    { forms := fun l => L (e.symm l).1
      factors := fun l => g (e.symm l).1 (e.symm l).2
      oneBounded := fun l => (hg _ _).1
      multiplicative := fun l => (hg _ _).2 }
  let Φ : C(Fin (Fintype.card (Σ i, Fin (k i))) → ↥K, ℂ) :=
    ⟨fun z => ∏ i, ∑ j, a i j * (z (e ⟨i, j⟩) : ℂ), by fun_prop⟩
  have hΦ (t : ℕ) :
      Φ (F.point t) = ∏ i, ∑ j, a i j * zeroExtend (g i j) ((L i).eval t) := by
    refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change a i j * zeroExtend (g (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2)
      ((L (e.symm (e ⟨i, j⟩)).1).eval t) = _
    rw [e.symm_apply_apply]
  simpa only [hΦ] using hb _ F (fun l => hL (e.symm l).1) Φ

private def supported (d : ℕ) (f : ArithmeticSequence) : ArithmeticSequence :=
  fun m => if d ∣ m then f (m / d) else 0

private theorem prediction_supported_product {ι : Type} [Fintype ι]
    {b : ArithmeticSequence} (hb : P b) (L : ι → AffineForm)
    (hL : ∀ i, (L i).c ≠ 0) (d : ℕ) (hd : 0 < d)
    (f : ι → ArithmeticSequence)
    (hf : ∀ i, OneBounded (f i) ∧ Multiplicative (f i)) :
    Tendsto (fun N : ℕ =>
      (∑ t ∈ LocalUniformity.initialSegment N,
        b t * ∏ i, zeroExtend (supported d (f i)) ((L i).eval t)) / (N : ℂ))
      atTop (𝓝 0) := by
  classical
  choose k a g hg heq using fun i =>
    LocalAdjust.supportedDivision (f i) d (hf i).1 (hf i).2 hd
  have hext (i : ι) (z : ℤ) :
      zeroExtend (supported d (f i)) z = ∑ j, a i j * zeroExtend (g i j) z := by
    by_cases hz : 0 < z
    · simp only [zeroExtend_positive _ _ hz]
      exact heq i z.toNat (by omega)
    · simp [zeroExtend_nonpositive _ _ (le_of_not_gt hz)]
  simpa only [hext] using prediction_product hb L hL k a g hg

private theorem supported_scaled (d : ℕ) (hd : 0 < d) (f : ArithmeticSequence) (z : ℤ) :
    zeroExtend (supported d f) ((d : ℤ) * z) = zeroExtend f z := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  by_cases hz : 0 < z
  · rw [zeroExtend_positive _ _ (mul_pos hd' hz), zeroExtend_positive _ _ hz]
    rw [Int.toNat_mul hd'.le hz.le, Int.toNat_natCast]
    simp [supported, Nat.mul_div_cancel_left _ hd]
  · rw [zeroExtend_nonpositive _ _ (mul_nonpos_of_nonneg_of_nonpos hd'.le (le_of_not_gt hz)),
      zeroExtend_nonpositive _ _ (le_of_not_gt hz)]

/-- Reindex a residue-class prefix, absorbing the fixed initial interval into a
constant correction before dividing by the original cutoff. -/
private theorem affine_transport (L : AffineForm) (u : IntegerSequence)
    (hu : ∀ n, L.eval n ≤ 0 → u n = 0) (v : ArithmeticSequence)
    (hv : ∀ t : ℕ, 0 < t →
      v t = if (L.a : ℤ) ∣ (t : ℤ) - L.c then u (((t : ℤ) - L.c) / L.a) else 0)
    (hlim : Tendsto (fun M : ℕ =>
      (∑ t ∈ LocalUniformity.initialSegment M, v t) / (M : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ LocalUniformity.initialSegment N, u n) / (N : ℂ)) atTop (𝓝 0) := by
  classical
  have hd : (0 : ℤ) < L.a := by exact_mod_cast L.a_pos
  have hmono : StrictMono L.eval := fun x y h => by
    exact add_lt_add_left (mul_lt_mul_of_pos_left h hd) _
  let B : ℤ := min 0 (-L.c)
  have hB : B ≤ 1 := (min_le_left _ _).trans (by decide)
  have hLB : L.eval B ≤ 0 := by
    have hmul := mul_le_mul_of_nonpos_right (show (1 : ℤ) ≤ L.a by omega)
      (min_le_left (0 : ℤ) (-L.c))
    have hBc : B ≤ -L.c := min_le_right _ _
    unfold AffineForm.eval
    change (L.a : ℤ) * B ≤ 1 * B at hmul
    omega
  let M (N : ℕ) := (L.eval (N : ℤ)).toNat
  have hM : Tendsto M atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop (j + L.c.natAbs)] with N hN
    have hmul := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ L.a by omega)
      (Int.natCast_nonneg N)
    dsimp [M, AffineForm.eval]
    omega
  let C : ℂ := ∑ n ∈ Finset.Ico B (1 : ℤ), u n
  have hsum (N : ℕ) (hN : 1 ≤ N) :
      ∑ t ∈ LocalUniformity.initialSegment (M N), v t =
        (∑ n ∈ LocalUniformity.initialSegment N, u n) + C := by
    have hchange :
        ∑ t ∈ LocalUniformity.initialSegment (M N), v t =
          ∑ n ∈ Finset.Icc B (N : ℤ), u n := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := LocalUniformity.initialSegment (M N)) (p := fun t => (L.a : ℤ) ∣ (t : ℤ) - L.c),
        ← Finset.sum_filter_add_sum_filter_not
        (s := Finset.Icc B (N : ℤ)) (p := fun n => 0 < L.eval n)]
      have hvzero : ∑ t ∈ (LocalUniformity.initialSegment (M N)).filter
          (fun t : ℕ => ¬ (L.a : ℤ) ∣ (t : ℤ) - L.c), v t = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        obtain ⟨ht, hnd⟩ := Finset.mem_filter.mp ht
        exact (hv t (Finset.mem_Icc.mp ht).1).trans (ite_eq_right hnd)
      have huzero : ∑ n ∈ (Finset.Icc B (N : ℤ)).filter
          (fun n => ¬ 0 < L.eval n), u n = 0 :=
        Finset.sum_eq_zero fun n hn => hu n (le_of_not_gt (Finset.mem_filter.mp hn).2)
      rw [hvzero, huzero, add_zero, add_zero]
      have hforward (t : ℕ) (ht : 0 < t) (hdiv : (L.a : ℤ) ∣ (t : ℤ) - L.c) :
          L.eval (((t : ℤ) - L.c) / L.a) = t := by
        simp only [AffineForm.eval, Int.mul_ediv_cancel_of_dvd hdiv]
        omega
      have hback (n : ℤ) (hn : 0 < L.eval n) :
          (((L.eval n).toNat : ℤ) - L.c) / L.a = n := by
        rw [Int.toNat_of_nonneg hn.le]
        simp [AffineForm.eval, Int.mul_ediv_cancel_left _ hd.ne']
      refine Finset.sum_nbij' (fun t : ℕ => ((t : ℤ) - L.c) / L.a) (fun n => (L.eval n).toNat)
        ?_ ?_ (fun t ht => ?_) (fun n hn => ?_) (fun t ht => ?_)
      · intro t ht
        simp only [LocalUniformity.initialSegment, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
        have he := hforward t (by omega) ht.2
        refine ⟨⟨?_, ?_⟩, by omega⟩
        · by_contra! h
          have := hmono h
          omega
        · apply hmono.le_iff_le.mp
          dsimp [M] at ht
          omega
      · intro n hn
        simp only [LocalUniformity.initialSegment, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        have hle := hmono.monotone hn.1.2
        refine ⟨⟨by omega, by dsimp [M]; omega⟩, ?_⟩
        rw [Int.toNat_of_nonneg hn.2.le]
        exact ⟨n, by simp [AffineForm.eval]⟩
      · obtain ⟨ht, hdiv⟩ := Finset.mem_filter.mp ht
        have ht' : 0 < t := (Finset.mem_Icc.mp ht).1
        rw [hforward t ht' hdiv, Int.toNat_natCast]
      · exact hback n (Finset.mem_filter.mp hn).2
      · obtain ⟨ht, hdiv⟩ := Finset.mem_filter.mp ht
        rw [hv t (Finset.mem_Icc.mp ht).1, ite_eq_left hdiv]
    have hunion : Finset.Ico B (1 : ℤ) ∪ Finset.Icc 1 (N : ℤ) = Finset.Icc B N := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hchange, ← hunion,
      Finset.sum_union (Finset.disjoint_left.mpr (by
        intro n h₁ h₂
        exact (not_lt_of_ge (Finset.mem_Icc.mp h₂).1) (Finset.mem_Ico.mp h₁).2))]
    change C + _ = _ + C
    rw [add_comm C]
    congr 1
    refine Finset.sum_nbij' Int.toNat (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [LocalUniformity.initialSegment, Finset.mem_Icc] at hn ⊢
      omega
    · intro n hn
      simp only [LocalUniformity.initialSegment, Finset.mem_Icc] at hn ⊢
      omega
    · intro n hn
      exact Int.toNat_of_nonneg (by have := (Finset.mem_Icc.mp hn).1; omega)
    · intro n _
      exact Int.toNat_natCast n
    · intro n hn
      rw [Int.toNat_of_nonneg (by have := (Finset.mem_Icc.mp hn).1; omega)]
  have hratio : Tendsto (fun N : ℕ => (M N : ℂ) / (N : ℂ)) atTop (𝓝 (L.a : ℂ)) := by
    have h := (tendsto_const_nhds (x := (L.a : ℂ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (L.c : ℂ))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_atTop.1 hM) 1] with N hN hpos
    have hcast : (M N : ℤ) = L.eval N := Int.toNat_of_nonneg (by dsimp [M] at hpos; omega)
    have he : (M N : ℂ) = (L.a : ℂ) * (N : ℂ) + (L.c : ℂ) := by
      exact_mod_cast hcast
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [he, add_div, mul_div_cancel_right₀ _ hn]
  have h := ((hlim.comp hM).mul hratio).sub (tendsto_const_div_atTop_nhds_zero_nat C)
  simp only [zero_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_atTop.1 hM) 1] with N hN hpos
  change ((∑ t ∈ LocalUniformity.initialSegment (M N), v t) / (M N : ℂ)) *
    ((M N : ℂ) / (N : ℂ)) - C / (N : ℂ) = _
  have hm : (M N : ℂ) ≠ 0 := by exact_mod_cast (show M N ≠ 0 by omega)
  rw [div_mul_div_cancel₀ hm, hsum N hN, add_div, add_sub_cancel_right]

/-- The prediction test at the identity form gives cancellation for every
mixed affine family after moving its distinguished form to the identity. -/
theorem pToE : PToESpec.pToEStatement := by
  intro b _hb _hMult hp k hk F
  cases k with
  | zero => omega
  | succ k =>
    classical
    let L := F.forms 0
    let d := L.a
    let c := L.c
    have hd : 0 < d := L.a_pos
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    let q : ℤ := (c.natAbs : ℤ) + 1
    let h : ℤ := (d : ℤ) * q - c
    have hh : 0 < h := by
      have hq : 0 ≤ q := by dsimp [q]; omega
      have hmul := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ d by omega) hq
      dsimp [h, q] at *
      omega
    -- The extra coordinate uses supported division of the constant function
    -- to encode the residue class by testing divisibility at the shifted input.
    let Q : Option (Fin k) → AffineForm
      | none => ⟨1, h, by decide⟩
      | some j =>
        let A := F.forms j.succ
        ⟨A.a, (d : ℤ) * A.c - (A.a : ℤ) * c, A.a_pos⟩
    let f : Option (Fin k) → ArithmeticSequence
      | none => fun _ => 1
      | some j => F.factors j.succ
    have hQ (j : Option (Fin k)) : (Q j).c ≠ 0 := by
      cases j with
      | none => exact hh.ne'
      | some j =>
        intro hj
        have hcross : (d : ℤ) * (F.forms j.succ).c = ((F.forms j.succ).a : ℤ) * c :=
          sub_eq_zero.mp hj
        have hrat : (F.forms j.succ).ratio = L.ratio := by
          unfold AffineForm.ratio
          apply (div_eq_div_iff (by exact_mod_cast (F.forms j.succ).a_pos.ne')
            (by exact_mod_cast hd.ne')).2
          have hcross' : (d : ℚ) * ((F.forms j.succ).c : ℚ) =
              ((F.forms j.succ).a : ℚ) * (c : ℚ) := by exact_mod_cast hcross
          simpa only [mul_comm] using hcross'
        exact (Fin.succ_ne_zero j) (F.distinct_ratios hrat)
    have hf (j : Option (Fin k)) : OneBounded (f j) ∧ Multiplicative (f j) := by
      cases j with
      | none =>
        refine ⟨fun n hn => ?_, rfl, fun m n hm hn hmn => ?_⟩ <;> simp [f]
      | some j => exact ⟨F.oneBounded j.succ, F.multiplicative j.succ⟩
    let u : IntegerSequence := affineProduct F.forms F.factors
    let v : ArithmeticSequence :=
      fun t => b t * ∏ j, zeroExtend (supported d (f j)) ((Q j).eval t)
    have hu (n : ℤ) (hn : L.eval n ≤ 0) : u n = 0 :=
      affineProduct_eq_zero_of_nonpositive F.forms F.factors n 0 hn
    have hhead : F.factors 0 = b := F.first_factor
    have hv (t : ℕ) (ht : 0 < t) :
        v t = if (d : ℤ) ∣ (t : ℤ) - c then u (((t : ℤ) - c) / d) else 0 := by
      have hth : 0 < (t : ℤ) + h := by omega
      have hres : d ∣ ((t : ℤ) + h).toNat ↔ (d : ℤ) ∣ (t : ℤ) - c := by
        rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hth.le]
        have he : (t : ℤ) + h = (d : ℤ) * q + ((t : ℤ) - c) := by dsimp [h]; ring
        rw [he, dvd_add_right (dvd_mul_right _ _)]
      have hresidue :
          zeroExtend (supported d (f none)) ((Q none).eval t) =
            if (d : ℤ) ∣ (t : ℤ) - c then 1 else 0 := by
        change zeroExtend (supported d (fun _ => 1)) (1 * (t : ℤ) + h) = _
        rw [one_mul, zeroExtend_positive _ _ hth]
        simp only [supported, hres]
      change b t * (∏ j, zeroExtend (supported d (f j)) ((Q j).eval t)) = _
      rw [Fintype.prod_option, hresidue]
      by_cases hdiv : (d : ℤ) ∣ (t : ℤ) - c
      · rw [ite_eq_left hdiv, ite_eq_left hdiv, one_mul]
        let n : ℤ := ((t : ℤ) - c) / d
        have he : (d : ℤ) * n = (t : ℤ) - c := Int.mul_ediv_cancel_of_dvd hdiv
        have hLt : L.eval n = t := by
          change (d : ℤ) * n + c = t
          omega
        change _ = u n
        unfold u affineProduct
        rw [Fin.prod_univ_succ, hhead]
        change _ = zeroExtend b (L.eval n) * _
        rw [hLt, zeroExtend_positive _ _ (by exact_mod_cast ht), Int.toNat_natCast]
        congr 1
        refine Finset.prod_congr rfl (fun j _ => ?_)
        have hscale : (Q (some j)).eval t = (d : ℤ) * (F.forms j.succ).eval n := by
          have ht' : (t : ℤ) = (d : ℤ) * n + c := by omega
          simp only [Q, AffineForm.eval]
          rw [ht']
          ring
        rw [hscale, supported_scaled d hd]
      · simp [hdiv]
    have hlim := prediction_supported_product hp Q hQ d hd f hf
    have hnat := affine_transport L u hu v hv hlim
    apply (prefixAverage_tendsto_iff_nat (fun n => u n)).2
    simpa only [prefixAverage, prefixIndices, Nat.floor_natCast, Complex.ofReal_natCast] using hnat

end
end OrdinaryV89.PToE
