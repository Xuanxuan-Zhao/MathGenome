import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeBases
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ScaleBasis
import Mathlib.RingTheory.Localization.Module

open Filter Module Asymptotics
open scoped Asymptotics Topology BigOperators

namespace ComplexShiftLimits

open ScaleBasisSpec

theorem extractFrequencyLimits : extractFrequencyLimitsStatement := by
  intro s D L N τ
  let seq (n : ℕ) (p : L × Fin (D + 1)) : EReal := normalize N τ p.2 p.1 n
  obtain ⟨x, σ, hσ, hx⟩ := CompactSpace.tendsto_subseq seq
  refine ⟨σ, fun v j => if hj : j ≤ D then x (v, ⟨j, by omega⟩) else 0, hσ, ?_⟩
  intro v j hj
  change Tendsto _ _ (𝓝 (if hj : j ≤ D then x (v, ⟨j, by omega⟩) else 0))
  rw [dite_eq_left hj]
  exact tendsto_pi_nhds.1 hx (v, ⟨j, by omega⟩)

private theorem mem_mapped_lattice {s : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (P : Submodule ℤ L) (v : L) : v.val ∈ P.map L.subtype ↔ v ∈ P := by
  constructor
  · rintro ⟨w, hw, he⟩
    exact (Subtype.ext he : w = v) ▸ hw
  · exact fun h => ⟨v, h, rfl⟩

private theorem pure_mapped_lattice {s : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (P : Submodule ℤ L) (h : ∀ (v : L) (k : ℤ), k ≠ 0 → k • v ∈ P → v ∈ P) :
    IsPureIn (P.map L.subtype) L := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, _, rfl⟩
    exact v.property
  · intro v hv k hk hkv
    exact (mem_mapped_lattice P ⟨v, hv⟩).2
      (h ⟨v, hv⟩ k hk ((mem_mapped_lattice P (k • (⟨v, hv⟩ : L))).1 hkv))

private theorem eventually_pow_ne_zero {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) (j : ℕ) :
    ∀ᶠ n in atTop, N n ^ j ≠ 0 :=
  (hN.eventually_gt_atTop 0).mono fun _ hn => pow_ne_zero _ hn.ne'

theorem frequencyFiltration : frequencyFiltrationStatement := by
  intro s D L N τ hN hD
  let B (j : ℕ) : Submodule ℤ L :=
    { carrier := {v | BoundedAt N τ j v}
      zero_mem' := by simp [BoundedAt, isBigO_zero]
      add_mem' := by
        intro v w hv hw
        exact (hv.add hw).congr_left fun n => (map_add (τ n) v w).symm
      smul_mem' := by
        intro k v hv
        change BoundedAt N τ j (k • v)
        simpa only [BoundedAt, map_smul, zsmul_eq_mul] using
          (show BoundedAt N τ j v from hv).const_mul_left (k : ℝ) }
  let C (j : ℕ) : Submodule ℤ L :=
    { carrier := {v | VanishingAt N τ j v}
      zero_mem' := by simp [VanishingAt]
      add_mem' := by
        intro v w hv hw
        exact (hv.add hw).congr_left fun n => (map_add (τ n) v w).symm
      smul_mem' := by
        intro k v hv
        change VanishingAt N τ j (k • v)
        simpa only [VanishingAt, map_smul, zsmul_eq_mul] using
          (show VanishingAt N τ j v from hv).const_mul_left (k : ℝ) }
  refine ⟨fun j => (B j).map L.subtype, fun j => (C j).map L.subtype, ?_, ?_, ?_, ?_⟩
  · intro j
    constructor
    · apply pure_mapped_lattice
      intro v k hk h
      change BoundedAt N τ j (k • v) at h
      simp only [BoundedAt, map_smul, zsmul_eq_mul] at h
      exact (isBigO_const_mul_left_iff (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0)).mp h
    · apply pure_mapped_lattice
      intro v k hk h
      change VanishingAt N τ j (k • v) at h
      simp only [VanishingAt, map_smul, zsmul_eq_mul] at h
      exact (isLittleO_const_mul_left_iff (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0)).mp h
  · exact fun j v => ⟨mem_mapped_lattice (B j) v, mem_mapped_lattice (C j) v⟩
  · intro j
    constructor
    · exact Submodule.map_mono fun v hv => (show VanishingAt N τ j v from hv).isBigO
    · have hpow : (fun n => N n ^ j) =o[atTop] (fun n => N n ^ (j + 1)) := by
        apply isLittleO_of_tendsto' ((eventually_pow_ne_zero hN (j + 1)).mono
          fun _ hn he => (hn he).elim)
        apply hN.inv_tendsto_atTop.congr'
        filter_upwards [hN.eventually_gt_atTop 0] with n hn
        rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero _ hn.ne'), one_div]
        rfl
      exact Submodule.map_mono fun v hv => (show BoundedAt N τ j v from hv).trans_isLittleO hpow
  · have htop : B D = ⊤ := eq_top_iff.mpr fun v _ => hD v
    change (B D).map L.subtype = L
    rw [htop, Submodule.map_top, Submodule.range_subtype]

private theorem not_bounded_of_abs_tendsto {u : ℕ → ℝ}
    (h : Tendsto (fun n => |u n|) atTop atTop) :
    ¬ IsBoundedUnder (· ≤ ·) atTop (fun n => ‖u n‖) := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hb, hg⟩ := ((eventually_map.mp hc).and (h.eventually_gt_atTop c)).exists
  exact (not_lt_of_ge (by simpa only [Real.norm_eq_abs] using hb)) hg

private theorem real_frequency_limit {s : ℕ} {L : Submodule ℤ (ExponentVector s)}
    {N : ℕ → ℝ} {τ : Frequency L} {j : ℕ} {v : L} {x : EReal}
    (h : Tendsto (fun n => (normalize N τ j v n : EReal)) atTop (𝓝 x))
    (hb : BoundedAt N τ j v) :
    Tendsto (normalize N τ j v) atTop (𝓝 x.toReal) := by
  induction x using EReal.rec with
  | bot =>
      exact (not_bounded_of_abs_tendsto
        (tendsto_abs_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.mp h))
        (div_isBoundedUnder_of_isBigO hb)).elim
  | coe r => simpa only [EReal.toReal_coe] using EReal.tendsto_coe.mp h
  | top =>
      exact (not_bounded_of_abs_tendsto
        (tendsto_abs_atTop_atTop.comp (EReal.tendsto_coe_nhds_top_iff.mp h))
        (div_isBoundedUnder_of_isBigO hb)).elim

private theorem frequency_abs_tendsto {s : ℕ} {L : Submodule ℤ (ExponentVector s)}
    {N : ℕ → ℝ} {τ : Frequency L} {j : ℕ} {v : L} {x : EReal}
    (hN : Tendsto N atTop atTop)
    (h : Tendsto (fun n => (normalize N τ j v n : EReal)) atTop (𝓝 x))
    (hb : ¬ BoundedAt N τ j v) :
    Tendsto (fun n => |τ n v| / N n ^ j) atTop atTop := by
  have hdiv : Tendsto (fun n => |normalize N τ j v n|) atTop atTop := by
    induction x using EReal.rec with
    | bot => exact tendsto_abs_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.mp h)
    | coe r =>
        exact (hb (isBigO_of_div_tendsto_nhds
          ((eventually_pow_ne_zero hN j).mono fun _ hn he => (hn he).elim)
          r (EReal.tendsto_coe.mp h))).elim
    | top => exact tendsto_abs_atTop_atTop.comp (EReal.tendsto_coe_nhds_top_iff.mp h)
  apply hdiv.congr'
  filter_upwards [hN.eventually_gt_atTop 0] with n hn
  change |τ n v / N n ^ j| = _
  rw [abs_div, abs_of_pos (pow_pos hn j)]

private theorem frequency_prefixes {s D : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (B C : ℕ → Submodule ℤ (ExponentVector s))
    (hp : ∀ j, IsPureIn (B j) L ∧ IsPureIn (C j) L)
    (hc : ∀ j, C j ≤ B j ∧ B j ≤ C (j + 1)) :
    ∃ (m : ℕ) (b : Basis (Fin m) ℤ L),
      (∀ j ≤ D, ∃ (r : ℕ) (hr : r ≤ m), B j = basisPrefix b r hr) ∧
      (∀ j ≤ D, ∃ (r : ℕ) (hr : r ≤ m), C j = basisPrefix b r hr) := by
  let K (n : ℕ) := if n % 2 = 0 then C (n / 2) else B (n / 2)
  have he (j : ℕ) : K (2 * j) = C j := by simp [K]
  have ho (j : ℕ) : K (2 * j + 1) = B j := by
    have hmod : (2 * j + 1) % 2 = 1 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    simp [K, hmod, hdiv]
  have hmono : Monotone K := by
    apply monotone_nat_of_le_succ
    intro n
    by_cases h : n % 2 = 0
    · have hn : n = 2 * (n / 2) := by omega
      conv_lhs => rw [hn, he]
      conv_rhs => rw [show n + 1 = 2 * (n / 2) + 1 by omega, ho]
      exact (hc _).1
    · conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega, ho]
      conv_rhs => rw [show n + 1 = 2 * (n / 2 + 1) by omega, he]
      exact (hc _).2
  obtain ⟨m, b, hb⟩ := adaptedLatticeBasis (L := L)
    (fun i : Fin (2 * (D + 1)) => K i.val) (fun _ _ hij => hmono hij)
    (fun i => by
      by_cases h : i.val % 2 = 0
      · simpa only [K, ite_eq_left h] using (hp (i.val / 2)).2
      · simpa only [K, ite_eq_right h] using (hp (i.val / 2)).1)
  refine ⟨m, b, ?_, ?_⟩
  · intro j hj
    simpa only [ho] using hb ⟨2 * j + 1, by omega⟩
  · intro j hj
    simpa only [he] using hb ⟨2 * j, by omega⟩

private theorem basis_mem_prefix {s m r : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (hr : r ≤ m) (i : Fin m) (hi : i.val < r) :
    (b i).val ∈ basisPrefix b r hr :=
  Submodule.subset_span ⟨⟨i.val, hi⟩, by congr⟩

private theorem coord_eq_zero_of_mem_prefix {s m r : ℕ} {L : Submodule ℤ (ExponentVector s)}
    {b : Basis (Fin m) ℤ L} {hr : r ≤ m} {i : Fin m} (hi : r ≤ i.val)
    {v : L} (hv : v.val ∈ basisPrefix b r hr) : b.coord i v = 0 := by
  let P := Submodule.span ℤ (Set.range fun k : Fin r => b (Fin.castLE hr k))
  have hp : P.map L.subtype = basisPrefix b r hr := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hker : P ≤ LinearMap.ker (b.coord i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    have hki : Fin.castLE hr k ≠ i := fun e => by
      have := congrArg Fin.val e
      exact (Nat.not_lt_of_ge hi) (this ▸ k.isLt)
    simp [Basis.coord_apply, hki]
  exact hker ((mem_mapped_lattice P v).mp (hp.symm ▸ hv))

private theorem adapt_frequency_basis {s D : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (N : ℕ → ℝ) (τ : Frequency L) (hN : Tendsto N atTop atTop)
    (hD : ∀ v, BoundedAt N τ D v) (lim : L → ℕ → EReal)
    (hlim : ∀ v j, j ≤ D → Tendsto (fun n => (normalize N τ j v n : EReal))
      atTop (𝓝 (lim v j))) :
    ∃ (m : ℕ) (b : Basis (Fin m) ℤ L) (d : Fin m → ℕ) (β : Fin m → ℝ),
      IsAdaptedFrequencyBasis N τ D b d β := by
  classical
  obtain ⟨B, C, hp, hmem, hchain, _⟩ := frequencyFiltration N τ hN hD
  obtain ⟨m, b, hB, hC⟩ := frequency_prefixes (D := D) B C hp hchain
  have hmono : Monotone B :=
    monotone_nat_of_le_succ fun j => (hchain j).2.trans (hchain (j + 1)).1
  have hex (i : Fin m) : ∃ j, BoundedAt N τ j (b i) := ⟨D, hD _⟩
  let d (i : Fin m) := Nat.find (hex i)
  let β (i : Fin m) := (lim (b i) (d i)).toReal
  have hd (i : Fin m) : d i ≤ D := Nat.find_min' (hex i) (hD _)
  have hleast (i : Fin m) (j : ℕ) : BoundedAt N τ j (b i) ↔ d i ≤ j := by
    refine ⟨Nat.find_min' (hex i), fun hij => (hmem j _).1.mp ?_⟩
    exact hmono hij ((hmem (d i) _).1.mpr (Nat.find_spec (hex i)))
  have hβ (i : Fin m) : Tendsto (normalize N τ (d i) (b i)) atTop (𝓝 (β i)) :=
    real_frequency_limit (hlim _ _ (hd i)) (Nat.find_spec (hex i))
  refine ⟨m, b, d, β, ⟨?_, ?_, hd, fun i j _ => hleast i j, hβ, ?_, ?_, ?_⟩⟩
  · intro j hj
    obtain ⟨r, hr, he⟩ := hB j hj
    exact ⟨r, hr, fun v => he ▸ (hmem j v).1⟩
  · intro j _ hj
    obtain ⟨r, hr, he⟩ := hC j hj
    exact ⟨r, hr, fun v => he ▸ (hmem j v).2⟩
  · intro i hi
    have hj : d i - 1 ≤ D := (Nat.sub_le _ _).trans (hd i)
    exact frequency_abs_tendsto hN (hlim _ _ hj) fun hc => by
      have := (hleast i _).mp hc
      omega
  · intro j _
    let S := {i : Fin m // d i = j ∧ β i ≠ 0}
    change LinearIndependent ℚ (fun i : S => β i.val)
    apply LinearIndependent.localization ℚ (nonZeroDivisors ℤ)
    apply Fintype.linearIndependent_iff.mpr
    intro l hl i
    have hj : j ≤ D := i.property.1 ▸ hd i.val
    obtain ⟨r, hr, hrC⟩ := hC j hj
    let v : L := ∑ k : S, l k • b k.val
    have hsum : Tendsto (fun n => ∑ k : S, l k • normalize N τ j (b k.val) n)
        atTop (𝓝 (∑ k : S, l k • β k.val)) := by
      apply tendsto_finsetSum
      intro k _
      have hk := (hβ k.val).const_smul (l k)
      simpa only [k.property.1] using hk
    have hvlim : Tendsto (normalize N τ j v) atTop (𝓝 0) := by
      rw [hl] at hsum
      convert hsum using 1
      funext n
      change τ n (∑ k : S, l k • b k.val) / N n ^ j = _
      simp only [map_sum, map_smul, zsmul_eq_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => mul_div_assoc _ _ _
    have hvC : v.val ∈ C j :=
      (hmem j v).2.mpr (isLittleO_of_tendsto'
        ((eventually_pow_ne_zero hN j).mono fun _ hn he => (hn he).elim) hvlim)
    have hiC : (b i.val).val ∉ C j := by
      intro hi
      have hz := ((hmem j (b i.val)).2.mp hi).tendsto_div_nhds_zero
      have hl := hβ i.val
      rw [i.property.1] at hl
      exact i.property.2 (tendsto_nhds_unique hl hz)
    have hir : r ≤ i.val.val := by
      by_contra! h
      exact hiC (hrC ▸ basis_mem_prefix b hr i.val h)
    have hcoord := coord_eq_zero_of_mem_prefix (b := b) hir (hrC ▸ hvC)
    have he : b.coord i.val v = l i := by
      unfold v
      rw [map_sum, Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hne : k.val ≠ i.val := fun e => hki (Subtype.ext e)
        simp [Basis.coord_apply, hne]
      · simp
    exact he ▸ hcoord
  · intro a ha l hs ⟨i, hi⟩
    let v := b.equivFun.symm l
    obtain ⟨r, hr, he⟩ := hB a ha.le
    have hiv : a < d i := lt_of_not_ge fun h => hi (hs i h)
    have hir : r ≤ i.val := by
      by_contra! h
      have hbi : (b i).val ∈ B a := he ▸ basis_mem_prefix b hr i h
      exact (not_le_of_gt hiv) ((hleast i a).mp ((hmem a _).1.mp hbi))
    have hv : ¬ BoundedAt N τ a v := by
      intro hv
      have hv' := (hmem a v).1.mpr hv
      have hz := coord_eq_zero_of_mem_prefix (b := b) hir (he ▸ hv')
      exact hi (by simpa only [v, Basis.coord_equivFun_symm] using hz)
    have ht := frequency_abs_tendsto hN (hlim v a ha.le) hv
    simpa only [v, Basis.equivFun_symm_apply, map_sum, map_smul, zsmul_eq_mul] using ht

theorem separateFrequencyScales : separateFrequencyScalesStatement := by
  intro s D L N τ hN hD
  obtain ⟨σ, lim, hσ, hlim⟩ := extractFrequencyLimits (D := D) N τ
  obtain ⟨m, b, d, β, hadapt⟩ := adapt_frequency_basis (N ∘ σ) (τ ∘ σ)
    (hN.comp hσ.tendsto_atTop) (fun v => (hD v).comp_tendsto hσ.tendsto_atTop) lim hlim
  exact ⟨σ, lim, m, b, d, β, hσ, hlim, hadapt⟩

end ComplexShiftLimits
