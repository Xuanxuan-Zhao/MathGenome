import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L201
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLatticeRay
import Mathlib.Order.Filter.Ultrafilter.Basic

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LAllTimesRank
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSeparateTimes
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTimeSum
noncomputable section

open Filter Set Module Asymptotics
open scoped Topology BigOperators ENNReal

namespace YeChenExp

open Specs.YeChenExp.Limits
open Specs.YeChenExp.LReturns
open Specs.YeChenExp.LBoundedTimeRank
open Specs.YeChenExp.LComponentData
open Specs.YeChenExp.L201
local notation "EffectiveTimes" => Specs.YeChenExp.Scales.effectiveTimes

private theorem mem_positive_of_pos {c U r A} {T : AddSubgroup (SignedTime U)}
    (hT : (T : Set (SignedTime U)) = signedReturnTimes c U r A)
    {t : T} (ht : 0 < (t : SignedTime U)) :
    (t : SignedTime U) ∈ positiveReturnTimes c U r A := by
  have hm : (t : SignedTime U) ∈ (T : Set (SignedTime U)) := t.property
  rw [hT] at hm
  rcases hm with (⟨s, ⟨H, i, hi, hpos, _⟩, hs⟩ | hz) | hp
  · have hsi : 0 < s := by
      rw [← hi]
      exact Germ.coe_pos.mpr (hpos.mono fun n hn => Int.natCast_pos.mpr hn)
    rw [← hs] at ht
    exact (not_lt_of_ge (neg_nonpos.mpr hsi.le) ht).elim
  · exact (ne_of_gt ht (mem_singleton_iff.mp hz)).elim
  · exact hp

private theorem ratio_limit_of_representatives {U : FreeUltrafilter} {p u : ℕ → ℕ} {x : ℝ}
    (h : (timeRatio (signedOfNat U p) (signedOfNat U u)).Tendsto (𝓝 x)) :
    Tendsto (fun n => (p n : ℝ) / (u n : ℝ)) (freeFilter U) (𝓝 x) := by
  have h' : Tendsto (fun n => ((p n : ℤ) : ℝ) / ((u n : ℤ) : ℝ))
      (freeFilter U) (𝓝 x) := Germ.coe_tendsto.mp h
  simpa only [Int.cast_natCast] using h'

private theorem pos_of_ratio_limit {U : FreeUltrafilter} {t : SignedTime U} {u : ℕ → ℕ}
    {x : ℝ} (hu : PositiveTime U u) (hx : 0 < x)
    (h : (timeRatio t (signedOfNat U u)).Tendsto (𝓝 x)) : 0 < t := by
  induction t using Germ.inductionOn with
  | _ f =>
    have hl : Tendsto (fun n => (f n : ℝ) / ((u n : ℤ) : ℝ))
        (freeFilter U) (𝓝 x) := Germ.coe_tendsto.mp h
    apply Germ.coe_pos.mpr
    filter_upwards [hu, hl.eventually_const_lt hx] with n hn hratio
    have hden : (0 : ℝ) < ((u n : ℤ) : ℝ) := by exact_mod_cast hn
    have hnum := (lt_div_iff₀ hden).mp hratio
    exact_mod_cast (show (0 : ℝ) < f n by simpa using hnum)

private theorem comparable_of_ratio_limits {U : FreeUltrafilter} {p q u : ℕ → ℕ}
    {x y : ℝ} (hu : PositiveTime U u) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n => (p n : ℝ) / (u n : ℝ)) (freeFilter U) (𝓝 x))
    (hq : Tendsto (fun n => (q n : ℝ) / (u n : ℝ)) (freeFilter U) (𝓝 y)) :
    Asymp (freeFilter U) (fun n => (p n : ℝ)) (fun n => (q n : ℝ)) := by
  have hpLo := hp.eventually_const_lt (show x / 2 < x by linarith)
  have hqLo := hq.eventually_const_lt (show y / 2 < y by linarith)
  have hpHi := hp.eventually (gt_mem_nhds (show x < x + 1 by linarith))
  have hqHi := hq.eventually (gt_mem_nhds (show y < y + 1 by linarith))
  refine ⟨⟨(x + 1) / (y / 2), by positivity, ?_⟩,
    ⟨(y + 1) / (x / 2), by positivity, ?_⟩⟩
  · filter_upwards [hu, hpHi, hqLo] with n hn hp' hq'
    have hn' : 0 < (u n : ℝ) := by exact_mod_cast hn
    refine ((div_lt_iff₀ hn').mp hp').le.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < y / 2 by positivity)]
    calc
      ((x + 1) * (u n : ℝ)) * (y / 2) = (x + 1) * ((y / 2) * (u n : ℝ)) := by ring
      _ ≤ (x + 1) * (q n : ℝ) :=
        mul_le_mul_of_nonneg_left ((lt_div_iff₀ hn').mp hq').le (by positivity)
  · filter_upwards [hu, hqHi, hpLo] with n hn hq' hp'
    have hn' : 0 < (u n : ℝ) := by exact_mod_cast hn
    refine ((div_lt_iff₀ hn').mp hq').le.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < x / 2 by positivity)]
    calc
      ((y + 1) * (u n : ℝ)) * (x / 2) = (y + 1) * ((x / 2) * (u n : ℝ)) := by ring
      _ ≤ (y + 1) * (p n : ℝ) :=
        mul_le_mul_of_nonneg_left ((lt_div_iff₀ hn').mp hp').le (by positivity)

private theorem basis_relation {U : FreeUltrafilter} {T : AddSubgroup (SignedTime U)}
    (b : Basis (Fin 2) ℤ T) {m n : ℤ} (h : m • b 0 + n • b 1 = 0) : m = 0 ∧ n = 0 := by
  exact ⟨by simpa using congrArg (fun t => b.repr t 0) h,
    by simpa using congrArg (fun t => b.repr t 1) h⟩

private theorem irrational_displacement_ratio {U : FreeUltrafilter}
    {T : AddSubgroup (SignedTime U)} (b : Basis (Fin 2) ℤ T)
    (β : T →+ ℝ) (hβ : Function.Injective β) (hb : β (b 1) < 0) :
    Irrational (β (b 0) / (-β (b 1))) := by
  refine (irrational_iff_ne_rational _).2 fun m n hn hrat => ?_
  have h := (div_eq_div_iff (neg_pos.mpr hb).ne' (Int.cast_ne_zero.mpr hn)).mp hrat
  have hz : n • b 0 + m • b 1 = 0 := by
    apply hβ
    simp only [map_add, map_zsmul, map_zero, zsmul_eq_mul]
    linarith
  exact hn (basis_relation b hz).1

private theorem eventually_constant_of_bound {U : FreeUltrafilter} {v : ℕ → ℕ} {k : ℕ}
    (h : ∀ᶠ n in freeFilter U, v n ≤ k) :
    ∃ m : ℕ, ∀ᶠ n in freeFilter U, v n = m := by
  obtain ⟨m, _, hm⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U.1)
    (is := Iic k) (P := fun m n => v n = m) (finite_Iic k)).mp
    (h.mono fun n hn => ⟨v n, hn, rfl⟩)
  exact ⟨m, hm⟩

private theorem gcd_quotient_tendsto {U : FreeUltrafilter}
    {T : AddSubgroup (SignedTime U)} (b : Basis (Fin 2) ℤ T) {p q : ℕ → ℕ}
    (hp : signedOfNat U p = (b 0 : SignedTime U)) (hpos : PositiveTime U p)
    (hq : signedOfNat U q = (b 1 : SignedTime U)) :
    Tendsto (fun n => (p n + q n) / Nat.gcd (p n) (q n)) (freeFilter U) atTop := by
  refine tendsto_atTop.2 fun k => ?_
  by_contra h
  have hbnd := (Ultrafilter.eventually_not (f := U.1)).mpr h
  let g := fun n => Nat.gcd (p n) (q n)
  have hpB : ∀ᶠ n in freeFilter U, p n / g n ≤ k :=
    hbnd.mono fun i hi => (Nat.div_le_div_right (Nat.le_add_right (p i) (q i))).trans
      (Nat.le_of_lt (not_le.mp hi))
  have hqB : ∀ᶠ n in freeFilter U, q n / g n ≤ k :=
    hbnd.mono fun i hi => (Nat.div_le_div_right (Nat.le_add_left (q i) (p i))).trans
      (Nat.le_of_lt (not_le.mp hi))
  obtain ⟨m, hm⟩ := eventually_constant_of_bound hpB
  obtain ⟨n, hn⟩ := eventually_constant_of_bound hqB
  have hp' : ∀ᶠ i in freeFilter U, m * g i = p i := hm.mono fun i hi => by
    rw [← hi, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hq' : ∀ᶠ i in freeFilter U, n * g i = q i := hn.mono fun i hi => by
    rw [← hi, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  have hm0 : m ≠ 0 := by
    let : NeBot (freeFilter U) := inferInstanceAs (NeBot (U.1 : Filter ℕ))
    obtain ⟨i, hi, heq⟩ := (hpos.and hp').exists
    rintro rfl
    simp_all
  have hz : (n : ℤ) • b 0 + (-(m : ℤ)) • b 1 = 0 := by
    apply Subtype.ext
    change (n : ℤ) • (b 0 : SignedTime U) + (-(m : ℤ)) • (b 1 : SignedTime U) = 0
    rw [← hp, ← hq]
    change (Germ.ofFun (fun i => (n : ℤ) * (p i : ℤ) + -(m : ℤ) * (q i : ℤ)) :
      SignedTime U) = Germ.ofFun (fun _ => 0)
    apply Germ.coe_eq.mpr
    filter_upwards [hp', hq'] with i hi hj
    rw [← hi, ← hj]
    push_cast
    ring
  exact hm0 (Int.natCast_eq_zero.mp (neg_eq_zero.mp (basis_relation b hz).2))

private theorem basis_times_le {U : FreeUltrafilter}
    {T : AddSubgroup (SignedTime U)} (b : Basis (Fin 2) ℤ T) {p q j : ℕ → ℕ}
    (hp : signedOfNat U p = (b 0 : SignedTime U))
    (hq : signedOfNat U q = (b 1 : SignedTime U))
    (hj : ∀ k : ℕ, ∀ᶠ n in freeFilter U, k * (p n + q n) ≤ j n) (t : T) :
    -signedOfNat U j ≤ (t : SignedTime U) ∧ (t : SignedTime U) ≤ signedOfNat U j := by
  let m := b.repr t 0
  let k := b.repr t 1
  have ht : m • b 0 + k • b 1 = t := by
    simpa only [Fin.sum_univ_two] using b.sum_repr t
  have ht' := congrArg (fun t : T => (t : SignedTime U)) ht
  change m • (b 0 : SignedTime U) + k • (b 1 : SignedTime U) = _ at ht'
  rw [← hp, ← hq] at ht'
  rw [← ht']
  change (Germ.ofFun (fun n => -(j n : ℤ)) : SignedTime U) ≤
      Germ.ofFun (fun n => m * (p n : ℤ) + k * (q n : ℤ)) ∧
    (Germ.ofFun (fun n => m * (p n : ℤ) + k * (q n : ℤ)) : SignedTime U) ≤
      Germ.ofFun (fun n => (j n : ℤ))
  rw [Germ.coe_le, Germ.coe_le]
  have hbound : ∀ᶠ n in freeFilter U, |m * (p n : ℤ) + k * (q n : ℤ)| ≤ (j n : ℤ) := by
    filter_upwards [hj (m.natAbs + k.natAbs)] with n hn
    have hi : ((m.natAbs : ℤ) + (k.natAbs : ℤ)) * ((p n : ℤ) + (q n : ℤ)) ≤ j n := by
      exact_mod_cast hn
    calc
      |m * (p n : ℤ) + k * (q n : ℤ)| ≤ |m * (p n : ℤ)| + |k * (q n : ℤ)| := abs_add_le ..
      _ = (m.natAbs : ℤ) * (p n : ℤ) + (k.natAbs : ℤ) * (q n : ℤ) := by
        simp only [abs_mul, Int.abs_eq_natAbs, Int.natAbs_natCast]
      _ ≤ (j n : ℤ) := by
        rw [add_mul, mul_add, mul_add] at hi
        linarith [show 0 ≤ (m.natAbs : ℤ) * (q n : ℤ) by positivity,
          show 0 ≤ (k.natAbs : ℤ) * (p n : ℤ) by positivity]
  exact ⟨hbound.mono fun _ hn => (abs_le.mp hn).1,
    hbound.mono fun _ hn => (abs_le.mp hn).2⟩

private theorem discrete_of_separated {U : FreeUltrafilter}
    {T : AddSubgroup (SignedTime U)} (β : T →+ ℝ) {η : ℝ} (hη : 0 < η)
    (hgap : ∀ s t, s ≠ t → η ≤ |β s - β t|) : DiscreteTopology (range β) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  have hx : (Subtype.val : range β → ℝ) ⁻¹' Metric.ball x.val η = {x} := by
    ext y
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, mem_singleton_iff]
    constructor
    · intro hy
      obtain ⟨s, hs⟩ := y.property
      obtain ⟨t, ht⟩ := x.property
      by_contra hne
      have hst : s ≠ t := by
        intro heq
        apply hne
        exact Subtype.ext (hs.symm.trans (heq ▸ ht))
      exact (not_lt_of_ge (hgap s t hst)) (by rwa [hs, ht])
    · rintro rfl
      simpa using hη
  rw [← hx]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

private theorem not_effective_return_index {c μ U r d a}
    (h : LComponentData c μ U r d a) : d ∉ EffectiveTimes c U r := by
  let : NeBot (freeFilter U) := inferInstanceAs (NeBot (U.1 : Filter ℕ))
  rintro ⟨δ, hδ, hbound⟩
  have hδ' : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  have he := h.2.2.2.2.2.1.eventually_lt_const hδ'
  obtain ⟨i, hi, hlt⟩ := (hbound.and he).exists
  have hr := h.2.1.1 i
  have hdiv : ENNReal.ofReal δ ≤
      Specs.YeChenExp.Exp.b c (d i) / ENNReal.ofReal (r i) := by
    refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hr).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 ?_
    rwa [← ENNReal.ofReal_mul hδ.le]
  exact (not_lt_of_ge hdiv) hlt

private theorem littleO_of_not_bigO {U : FreeUltrafilter} {s d : ℕ → ℕ}
    (h : ¬ (fun n => (d n : ℝ)) =O[freeFilter U] (fun n => (s n : ℝ))) :
    (fun n => (s n : ℝ)) =o[freeFilter U] (fun n => (d n : ℝ)) := by
  refine IsLittleO.of_bound fun C hC => ?_
  have hb : ¬ ∀ᶠ n in freeFilter U, (d n : ℝ) ≤ C⁻¹ * (s n : ℝ) := by
    intro he
    exact h (isBigO_iff.mpr ⟨C⁻¹, by simpa only [Real.norm_natCast] using he⟩)
  have he := (Ultrafilter.eventually_not (f := U.1)).mpr hb
  filter_upwards [he] with n hn
  simp only [Real.norm_natCast]
  have hlt : C⁻¹ * (s n : ℝ) < (d n : ℝ) := lt_of_not_ge hn
  rw [inv_mul_lt_iff₀ hC] at hlt
  simpa only [mul_comm] using hlt.le

/-- The lattice basis conclusion, conditional on the four upstream statements. -/
theorem return_time_basis_conditional
    (rank : Specs.YeChenExp.LAllTimesRank.all_times_rank_type)
    (separate : Specs.YeChenExp.LSeparateTimes.return_displacements_separated_type)
    (downward : Specs.YeChenExp.MTimeSum.mem_effectiveTimes_of_le_type)
    (sumEff : Specs.YeChenExp.MTimeSum.sum_mem_effectiveTimes_type) :
    return_time_basis_type := by
  intro c μ U r d a h A T hT S P Q β hS hPQ hβ hnondisc hchart
  obtain ⟨u, hu, _, e, he, hecoord, hLdisc, _, _, _, hspan⟩ :=
    rank h T hT S P Q β hS hPQ hβ hnondisc hchart
  let L := e.range.toIntSubmodule
  let : DiscreteTopology L := hLdisc
  let : IsZLattice ℝ L := ⟨hspan⟩
  let E : T ≃ₗ[ℤ] L := LinearEquiv.ofInjective e.toIntLinearMap he
  have hE (t : T) : (E t).val = e t := rfl
  have hdisp : Function.Injective (fun v : L => v.val.2) := by
    intro v w hvw
    obtain ⟨s, rfl⟩ := E.surjective v
    obtain ⟨t, rfl⟩ := E.surjective w
    change (E s).val.2 = (E t).val.2 at hvw
    rw [hE, hE, (hecoord s).2, (hecoord t).2] at hvw
    exact congrArg E (hβ hvw)
  obtain ⟨l, hlp, hlq, hlpos, hlneg⟩ := latticeRayBasis L hdisp
  let b := l.map E.symm
  have hb (i : Fin 2) : e (b i) = (l i).val := by
    rw [← hE]
    exact congrArg Subtype.val (E.apply_symm_apply (l i))
  obtain ⟨_, uSeq, huEq, huPos, _, _⟩ := hu
  have hratio (i : Fin 2) :
      (timeRatio (b i : SignedTime U) (signedOfNat U uSeq)).Tendsto (𝓝 (e (b i)).1) :=
    (congrArg (fun v : SignedTime U =>
      (@timeRatio U (b i : SignedTime U) v).Tendsto (𝓝 (e (b i)).1)) huEq).mpr
      (hecoord (b i)).1
  have hbpos (i : Fin 2) : 0 < (b i : SignedTime U) := by
    apply pos_of_ratio_limit (x := (e (b i)).1) huPos
    · rw [hb]
      fin_cases i <;> assumption
    · exact hratio i
  have hpR := mem_positive_of_pos hT (hbpos 0)
  have hqR := mem_positive_of_pos hT (hbpos 1)
  obtain ⟨_, p, hp, hpPos, hpEff, _⟩ := id hpR
  obtain ⟨_, q, hq, hqPos, hqEff, _⟩ := id hqR
  have hbp : 0 < β (b 0) := by rw [← (hecoord (b 0)).2, hb]; exact hlpos
  have hbq : β (b 1) < 0 := by rw [← (hecoord (b 1)).2, hb]; exact hlneg
  have hlim (i : Fin 2) (s : ℕ → ℕ) (hs : signedOfNat U s = (b i : SignedTime U)) :
      Tendsto (fun n => (s n : ℝ) / (uSeq n : ℝ)) (freeFilter U) (𝓝 (l i).val.1) := by
    apply ratio_limit_of_representatives
    rw [← hb]
    exact (congrArg (fun t : SignedTime U =>
      (@timeRatio U t (signedOfNat U uSeq)).Tendsto (𝓝 (e (b i)).1)) hs).mpr (hratio i)
  refine ⟨b, p, q, hpR, hqR, hp, hq, hbp, hbq, irrational_displacement_ratio b β hβ hbq,
    comparable_of_ratio_limits huPos hlp hlq (hlim 0 p hp) (hlim 1 q hq),
    gcd_quotient_tendsto b hp hpPos hq, ?_⟩
  let total := fun n => p n + q n
  have htotal : total ∈ EffectiveTimes c U r := by
    let times : Fin 2 → ℕ → ℕ := ![p, q]
    have heff (i : Fin 2) : times i ∈ EffectiveTimes c U r := by
      fin_cases i
      · exact hpEff
      · exact hqEff
    simpa only [Fin.sum_univ_two, times, total, Matrix.cons_val_zero, Matrix.cons_val_one]
      using sumEff c μ U r h.1 h.2.1 2 times heff
  have heffective (j : ℕ → ℕ) : j ∈ EffectiveTimes c U r ↔
      (fun n => (j n : ℝ)) =O[freeFilter U] (fun n => (total n : ℝ)) := by
    constructor
    · intro hj
      by_contra hbig
      have hjLarge (k : ℕ) : ∀ᶠ n in freeFilter U, k * total n ≤ j n := by
        have hnk : ¬ ∀ᶠ n in freeFilter U, (j n : ℝ) ≤ (k : ℝ) * (total n : ℝ) := by
          intro he'
          exact hbig (isBigO_iff.mpr ⟨k, by simpa only [Real.norm_natCast] using he'⟩)
        filter_upwards [(Ultrafilter.eventually_not (f := U.1)).mpr hnk] with n hn
        exact_mod_cast (le_of_lt (lt_of_not_ge hn))
      have hpos : PositiveTime U j :=
        (hpPos.and (hjLarge 1)).mono fun n hn => by dsimp [total] at hn; omega
      obtain ⟨η, hη, hgap⟩ := separate h T hT S P Q β hS hPQ hchart j hpos hj
      exact hnondisc (discrete_of_separated β hη fun s t hst =>
        let hs := basis_times_le b hp hq hjLarge s
        let ht := basis_times_le b hp hq hjLarge t
        hgap s t hst hs.1 hs.2 ht.1 ht.2)
    · intro hj
      obtain ⟨C, hC⟩ := isBigO_iff.mp hj
      obtain ⟨k, hk⟩ := exists_nat_ge C
      have hbound : ∀ᶠ n in freeFilter U, j n ≤ k * total n := by
        filter_upwards [hC] with n hn
        simp only [Real.norm_natCast] at hn
        exact_mod_cast hn.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
      have hkEff : (fun n => k * total n) ∈ EffectiveTimes c U r := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
          using sumEff c μ U r h.1 h.2.1 k (fun _ => total) (fun _ => htotal)
      exact downward c U r j _ hbound hkEff
  exact ⟨heffective, littleO_of_not_bigO (fun hd => not_effective_return_index h ((heffective d).mpr hd))⟩

end YeChenExp

theorem _root_.«YeChenExp».«return_time_basis» : _root_.«Specs».«YeChenExp».«L201».«return_time_basis_type» :=
  @_root_.«YeChenExp».«return_time_basis_conditional» (@_root_.«YeChenExp».«all_times_rank») (@_root_.«YeChenExp».«return_displacements_separated») (@_root_.«YeChenExp».«mem_effectiveTimes_of_le») (@_root_.«YeChenExp».«sum_mem_effectiveTimes»)
