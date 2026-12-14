import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpExpand
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Budget
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalMixing

namespace LocalUniformity.SpExpand

open Filter Asymptotics
open SpRecordsSpec SpExpandSpec
open scoped BigOperators Topology Classical

noncomputable section

private theorem mem_mixingBand {T : ℝ} {p : ℕ} :
    p ∈ PositionalMixingSpec.primeBand T ↔ GridDSpec.PrimeInBand T p := by
  classical
  simp only [PositionalMixingSpec.primeBand, primesUpTo, Finset.mem_filter,
    Finset.mem_Icc, GridDSpec.PrimeInBand]
  constructor
  · rintro ⟨⟨_, hp⟩, hT⟩
    exact ⟨hp, hT⟩
  · rintro ⟨hp, hlo, hhi⟩
    exact ⟨⟨⟨hp.pos, Nat.le_floor hhi.le⟩, hp⟩, hlo, hhi⟩

private theorem bandPrimes_eq (T : ℝ) :
    bandPrimes T = PositionalMixingSpec.primeBand T := by
  classical
  ext p
  rw [mem_mixingBand]
  simp only [bandPrimes, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_ceil.mpr h.2.2, h⟩⟩

private theorem gramBand_eq (T : ℝ) :
    GramSpec.primeBand T true false = PositionalMixingSpec.primeBand T := by
  simp [GramSpec.primeBand, PositionalMixingSpec.primeBand]

section Finite

universe u v w z
variable {H : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold H k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
  (G : ComparisonGraph M d V E C)

private theorem record_count_le (A B : Finset V) :
    edgeCount G.incidence A B ≤
      (PositionalMixingSpec.closeQuadruples A B (SpRelationSpec.position G.windows)
        G.T C.discrepancy).card * G.J₀ := by
  classical
  let f (e : E) := ((G.incidence.src e, G.incidence.dst e), (G.incidence.p e, G.incidence.q e))
  let target := PositionalMixingSpec.closeQuadruples A B (SpRelationSpec.position G.windows)
    G.T C.discrepancy
  have hm : (recordsBetween G.incidence A B : Set E).MapsTo f target := by
    intro e he
    have he' : G.incidence.src e ∈ A ∧ G.incidence.dst e ∈ B := by
      simpa [recordsBetween] using he
    change f e ∈ target
    simpa only [target, f, PositionalMixingSpec.closeQuadruples, Finset.mem_filter,
      Finset.mem_product, mem_mixingBand] using
      And.intro (And.intro he' ⟨(G.comparison e).1, (G.comparison e).2.1⟩)
        (G.position_comparison e)
  unfold edgeCount
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _j ∈ target, G.J₀ := by
      apply Finset.sum_le_sum
      intro j _
      refine (Finset.card_le_card ?_).trans (G.multiplicity_le j.1.1 j.2.1 j.2.2)
      intro e he
      have heq := (Finset.mem_filter.mp he).2
      simpa [SpRecordsSpec.multiplicity] using
        And.intro (congrArg (fun x => x.1.1) heq)
          (And.intro (congrArg (fun x => x.2.1) heq) (congrArg (fun x => x.2.2) heq))
    _ = _ := by simp [Nat.mul_comm, target]

private theorem count_reverse (A B : Finset V) :
    edgeCount G.incidence A B = edgeCount G.incidence B A := by
  classical
  let I := G.incidence
  unfold edgeCount
  refine Finset.card_nbij' I.reverse I.reverse ?_ ?_ ?_ ?_
  · intro e he
    simpa [recordsBetween, I, Incidence.reverse_src, Incidence.reverse_dst, and_comm] using he
  · intro e he
    simpa [recordsBetween, I, Incidence.reverse_src, Incidence.reverse_dst, and_comm] using he
  · exact I.reverse_involutive.leftInverse.leftInvOn _
  · exact I.reverse_involutive.leftInverse.leftInvOn _

private theorem count_union_src {A B : Finset V} (h : Disjoint A B) (F : Finset V) :
    edgeCount G.incidence (A ∪ B) F =
      edgeCount G.incidence A F + edgeCount G.incidence B F := by
  classical
  have h₁ : recordsBetween G.incidence (A ∪ B) F =
      recordsBetween G.incidence A F ∪ recordsBetween G.incidence B F := by
    ext e
    simp [recordsBetween, or_and_right]
  have h₂ : Disjoint (recordsBetween G.incidence A F) (recordsBetween G.incidence B F) := by
    refine Finset.disjoint_left.mpr fun e he he' =>
      Finset.disjoint_left.mp h (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he').2.1
  simp only [edgeCount, h₁, Finset.card_union_of_disjoint h₂]

private theorem count_cut {A B : Finset V} (h : Disjoint A B) :
    (edgeCount G.incidence (A ∪ B) (A ∪ B) : ℝ) =
      (edgeCount G.incidence A A : ℝ) + edgeCount G.incidence B B +
        2 * edgeCount G.incidence A B := by
  rw [count_union_src G h, count_reverse G A (A ∪ B), count_reverse G B (A ∪ B),
    count_union_src G h A, count_union_src G h B, count_reverse G B A]
  push_cast
  ring

private theorem density_mul (A : Finset V) (hA : 0 < (A.card : ℝ))
    (hp : 0 < (primeCount G.T : ℝ)) :
    density G A * ((A.card : ℝ) * (primeCount G.T : ℝ) ^ 2) =
      (edgeCount G.incidence A A : ℝ) := by
  rw [density, div_mul_cancel₀ _ (by positivity)]

private theorem density_nonneg (A : Finset V) : 0 ≤ density G A := by
  unfold density
  positivity

private theorem density_of_maximum {A U : Finset V}
    (hA : 0 < (A.card : ℝ)) (hU : 0 < (U.card : ℝ)) (hN : 0 < graphScale G)
    (hmax : density G A * (graphScale G / A.card) ^ (1 / 3 : ℝ) ≤
      density G U * (graphScale G / U.card) ^ (1 / 3 : ℝ)) :
    density G A ≤ density G U * ((A.card : ℝ) / U.card) ^ (1 / 3 : ℝ) := by
  have heq : (graphScale G / A.card) ^ (1 / 3 : ℝ) *
      ((A.card : ℝ) / U.card) ^ (1 / 3 : ℝ) = (graphScale G / U.card) ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (graphScale G / U.card) ^ (1 / 3 : ℝ) by positivity)
  convert mul_le_mul_of_nonneg_right hmax
    (show 0 ≤ ((A.card : ℝ) / U.card) ^ (1 / 3 : ℝ) by positivity) using 1
  all_goals rw [← heq]; ring

private theorem density_upper (A : Finset V) (hA : 0 < (A.card : ℝ))
    (hp : 0 < (primeCount G.T : ℝ)) {b : ℝ}
    (hmix : mixingEstimate G b) :
    density G A ≤ b * ((A.card : ℝ) / graphScale G + Real.log (graphScale G) ^ (-40 : ℝ)) := by
  have hm := hmix A A
  rw [Real.sqrt_mul_self hA.le, ← density_mul G A hA hp] at hm
  apply le_of_mul_le_mul_right _ (show 0 < (A.card : ℝ) * (primeCount G.T : ℝ) ^ 2 by positivity)
  convert hm using 1
  ring

private theorem cut_bound {U A B : Finset V} (hdj : Disjoint A B) (hU : A ∪ B = U)
    (hUn : 0 < (U.card : ℝ)) (hAn : 0 < (A.card : ℝ)) (hBn : 0 < (B.card : ℝ))
    (hp : 0 < (primeCount G.T : ℝ))
    (hA : density G A ≤ density G U * ((A.card : ℝ) / U.card) ^ (1 / 3 : ℝ))
    (hB : density G B ≤ density G U * ((B.card : ℝ) / U.card) ^ (1 / 3 : ℝ)) :
    (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) / 2 * density G U *
      min (A.card : ℝ) (B.card : ℝ) * (primeCount G.T : ℝ) ^ 2 ≤
      (edgeCount G.incidence A B : ℝ) := by
  have hn : (U.card : ℝ) = (A.card : ℝ) + B.card := by
    exact_mod_cast (hU ▸ Finset.card_union_of_disjoint hdj)
  have hd := density_nonneg G U
  have hbnd (F : Finset V) (t : ℝ) (hF : 0 < (F.card : ℝ))
      (hr : ((F.card : ℝ) / U.card) ^ (1 / 3 : ℝ) ≤ t)
      (h : density G F ≤ density G U * ((F.card : ℝ) / U.card) ^ (1 / 3 : ℝ)) :
      (edgeCount G.incidence F F : ℝ) ≤
        density G U * t * ((F.card : ℝ) * (primeCount G.T : ℝ) ^ 2) := by
    rw [← density_mul G F hF hp]
    gcongr
    exact h.trans (mul_le_mul_of_nonneg_left hr hd)
  have hbig (x : ℝ) (hx : 0 ≤ x) (hxn : x ≤ (U.card : ℝ)) :
      (x / U.card) ^ (1 / 3 : ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow
      (div_nonneg hx hUn.le) ((div_le_one hUn).mpr hxn) (by norm_num : 0 ≤ (1 / 3 : ℝ))
  have hsmall (x : ℝ) (hx : 0 ≤ x) (hxn : 2 * x ≤ (U.card : ℝ)) :
      (x / U.card) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow (div_nonneg hx hUn.le) _ (by norm_num)
    apply (div_le_iff₀ hUn).mpr
    linarith
  have he := count_cut G hdj
  rw [hU, ← density_mul G U hUn hp] at he
  rcases le_total (A.card : ℝ) B.card with hab | hba
  · have ha := hbnd A _ hAn (hsmall _ hAn.le (by linarith)) hA
    have hb := hbnd B 1 hBn (hbig _ hBn.le (by linarith)) hB
    rw [min_eq_left hab]
    rw [hn] at he
    linarith only [he, ha, hb]
  · have ha := hbnd A 1 hAn (hbig _ hAn.le (by linarith)) hA
    have hb := hbnd B _ hBn (hsmall _ hBn.le (by linarith)) hB
    rw [min_eq_right hba]
    rw [hn] at he
    linarith only [he, ha, hb]

private theorem choose_expanding_set {b c₁ : ℝ}
    (hN : 0 < graphScale G) (hp : 0 < (primeCount G.T : ℝ))
    (hb : 2 ≤ b) (hV : (Fintype.card V : ℝ) ≤ b * graphScale G)
    (hD : b⁻¹ ≤ density G Finset.univ) (hmix : mixingEstimate G b)
    (hc : 0 < c₁) (herr : Real.log (graphScale G) ^ (-40 : ℝ) ≤ c₁)
    (hcut : c₁ ≤ (Fintype.card V : ℝ) / graphScale G) :
    ∃ U : Finset V, expandingSet G c₁ (b ^ 12)⁻¹ (b ^ 6)⁻¹ U := by
  classical
  let admissible : Finset (Finset V) :=
    Finset.univ.powerset.filter (fun A => c₁ * graphScale G ≤ (A.card : ℝ))
  have hadm (A : Finset V) :
      A ∈ admissible ↔ c₁ * graphScale G ≤ (A.card : ℝ) := by simp [admissible]
  have hfull : Finset.univ ∈ admissible :=
    (hadm _).mpr (by simpa using (le_div_iff₀ hN).mp hcut)
  obtain ⟨U, hUm, hmax⟩ := admissible.exists_max_image
    (fun A => density G A * (graphScale G / A.card) ^ (1 / 3 : ℝ)) ⟨_, hfull⟩
  have hU := (hadm U).mp hUm
  have hpos (A : Finset V) (hA : c₁ * graphScale G ≤ (A.card : ℝ)) :
      0 < (A.card : ℝ) := (mul_pos hc hN).trans_le hA
  have hUn := hpos U hU
  have hmax' (A : Finset V) (hA : c₁ * graphScale G ≤ (A.card : ℝ)) :=
    hmax A ((hadm A).mpr hA)
  have hlocal (A : Finset V) (hA : c₁ * graphScale G ≤ (A.card : ℝ)) :
      density G A ≤ density G U * ((A.card : ℝ) / U.card) ^ (1 / 3 : ℝ) :=
    density_of_maximum G (hpos A hA) hUn hN (hmax' A hA)
  let q := ((U.card : ℝ) / graphScale G) ^ (1 / 3 : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hcube : q ^ (3 : ℕ) = (U.card : ℝ) / graphScale G := by
    dsimp [q]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hV' : ((Finset.univ : Finset V).card : ℝ) / graphScale G ≤ b := by
    simpa using (div_le_iff₀ hN).mpr hV
  have hr : (((Finset.univ : Finset V).card : ℝ) / graphScale G) ^ (1 / 3 : ℝ) ≤ b :=
    (Real.rpow_le_rpow (by positivity) hV' (by norm_num)).trans
      (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
  have hqle : q ≤ b ^ 2 * density G U := by
    have hl := mul_le_mul_of_nonneg_right (hD.trans (hlocal _ ((hadm _).mp hfull))) hq.le
    rw [mul_assoc] at hl
    have heq : (((Finset.univ : Finset V).card : ℝ) / U.card) ^ (1 / 3 : ℝ) * q =
        (((Finset.univ : Finset V).card : ℝ) / graphScale G) ^ (1 / 3 : ℝ) := by
      dsimp [q]
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [heq] at hl
    have hh := hl.trans (mul_le_mul_of_nonneg_left hr (density_nonneg G U))
    rw [← div_eq_inv_mul] at hh
    have hh' := (div_le_iff₀ (show 0 < b by linarith)).mp hh
    nlinarith only [hh']
  have hdup : density G U ≤ 2 * b * q ^ 3 := by
    have he := herr.trans ((le_div_iff₀ hN).mpr hU)
    have hd := density_upper G U hUn hp hmix
    rw [← hcube] at he hd
    nlinarith only [hd, mul_le_mul_of_nonneg_left he (show 0 ≤ b by linarith)]
  have hqsmall : (b ^ 4)⁻¹ ≤ q := by
    have hb' : 0 < b := by linarith
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < b ^ 4)).mpr
    rcases le_total q 1 with hq₁ | h₁q
    · have hq₂ : 1 ≤ 2 * b ^ 3 * q ^ 2 := by
        have hh : q ≤ (2 * b ^ 3 * q ^ 2) * q := by
          linarith only [hqle, mul_le_mul_of_nonneg_left hdup (sq_nonneg b)]
        exact le_of_mul_le_mul_right (by simpa using hh) hq
      calc
        1 ≤ 2 * b ^ 3 * q ^ 2 := hq₂
        _ ≤ b * b ^ 3 * q := by
          gcongr
          nlinarith only [mul_le_mul_of_nonneg_left hq₁ hq.le]
        _ = q * b ^ 4 := by ring
    · exact one_le_mul_of_one_le_of_one_le h₁q (one_le_pow₀ (by linarith))
  have hn : (b ^ 12)⁻¹ * graphScale G ≤ (U.card : ℝ) := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (b ^ 4)⁻¹) hqsmall 3
    rw [hcube, inv_pow, ← pow_mul] at hh
    exact (le_div_iff₀ hN).mp hh
  have hd : (b ^ 6)⁻¹ ≤ density G U := by
    have hh := (inv_le_iff_one_le_mul₀ (by positivity : 0 < b ^ 4)).mp hqsmall
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < b ^ 6)).mpr
    linarith only [hh, mul_le_mul_of_nonneg_left hqle (by positivity : 0 ≤ b ^ 4)]
  refine ⟨U, hU, hmax', hn, hd, fun A _ hA => hlocal A hA, ?_, ?_⟩
  · intro A B hdj hab hA hB
    exact cut_bound G hdj hab hUn (hpos A hA) (hpos B hB) hp (hlocal A hA) (hlocal B hB)
  · intro A hAU hA
    have hratio : ((A.card : ℝ) / U.card) ^ (1 / 3 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity)
        ((div_le_one hUn).mpr (by exact_mod_cast Finset.card_le_card hAU)) (by norm_num)
    have hden := (hlocal A hA).trans (mul_le_of_le_one_right (density_nonneg G U) hratio)
    rw [← density_mul G U hUn hp, ← density_mul G A (hpos A hA) hp]
    linarith only [mul_le_mul_of_nonneg_right hden
      (show 0 ≤ (A.card : ℝ) * (primeCount G.T : ℝ) ^ 2 by positivity)]

end Finite

private theorem eventual_envelope_mul {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) {Q K : ℝ} (hQ : 0 < Q) (hK : 0 < K) :
    ∀ᶠ i in l, K * SpScaleSpec.spectralEnvelope Q (X i) ≤
      SpScaleSpec.spectralEnvelope (Q + 1) (X i) := by
  have ht : Tendsto (fun i => SpScaleSpec.tStar (X i)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hX))
  filter_upwards [ht.eventually_ge_atTop (1 : ℝ), ht.eventually_ge_atTop (1 + Real.log K)]
    with i hi hj
  dsimp [SpScaleSpec.spectralEnvelope]
  rw [← Real.exp_log hK, ← Real.exp_add, Real.exp_le_exp,
    Real.rpow_add (zero_lt_one.trans_le hi), Real.rpow_one]
  have hq := Real.one_le_rpow hi hQ.le
  have hh := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hq)
  nlinarith only [hh, hj, hq]

private theorem exp_envelope_pow {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) (Q : ℝ) (hQ : 0 < Q) (n : ℕ) :
    SpScaleSpec.IsSpectralBound l X (fun i => SpScaleSpec.spectralEnvelope Q (X i) ^ n) := by
  have ht : Tendsto (fun i => SpScaleSpec.tStar (X i)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hX))
  refine ⟨Q + 1, by linarith, ?_⟩
  filter_upwards [ht.eventually_ge_atTop (1 : ℝ), ht.eventually_ge_atTop (n : ℝ)] with i hi hn
  dsimp [SpScaleSpec.spectralEnvelope]
  rw [abs_of_nonneg (by positivity), ← Real.exp_nat_mul, Real.exp_le_exp,
    Real.rpow_add (zero_lt_one.trans_le hi), Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (mul_comm _ _)

private theorem square_error_le {D : ℕ} {Δ N T : ℝ} (hS : 1 ≤ Real.log N) (hT : 0 ≤ T)
    (ha : 100 ≤ SpScaleSpec.A1 D)
    (herror : ‖SpScaleSpec.gramError Δ (Real.log N) T‖ ≤
      1 * ‖Real.log N ^ (-(2 * (SpScaleSpec.A1 D : ℝ)))‖) :
    GramSpec.kappa Δ N T ^ 2 ≤ Real.log N ^ (-40 : ℝ) := by
  have hs : 0 < Real.log N := zero_lt_one.trans_le hS
  have hk : 0 ≤ GramSpec.kappa Δ N T := by
    unfold GramSpec.kappa
    exact add_nonneg (mul_nonneg hs.le (Real.rpow_nonneg hT _))
      (mul_nonneg (Real.rpow_nonneg hT _) (sq_nonneg _))
  have he : GramSpec.kappa Δ N T ≤ Real.log N ^ (-20 : ℝ) := by
    calc
      GramSpec.kappa Δ N T ≤ Real.log N ^ (-(2 * (SpScaleSpec.A1 D : ℝ))) := by
        apply le_of_abs_le
        simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg
          (Real.rpow_nonneg hs.le _), SpScaleSpec.gramError, GramSpec.kappa] using herror
      _ ≤ Real.log N ^ (-20 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hS
        have hh : (100 : ℝ) ≤ (SpScaleSpec.A1 D : ℝ) := by exact_mod_cast ha
        linarith
  convert pow_le_pow_left₀ hk he 2 using 1
  rw [← Real.rpow_mul_natCast hs.le]
  norm_num

private theorem mixing_of_quadruples {H : NilpotentLieGroup} {k d : ℕ}
    {M : FilteredNilmanifold H k} {V : Type*} {E : Type*} [Fintype V] [Fintype E]
    {C : PositionBounds} (G : ComparisonGraph M d V E C) {c b Δ : ℝ}
    (hc : 0 < c) (hb : (G.J₀ : ℝ) ≤ b)
    (hκ : GramSpec.kappa Δ (graphScale G) G.T ^ 2 ≤ Real.log (graphScale G) ^ (-40 : ℝ))
    (hq : ∀ A B : Finset V,
      ((PositionalMixingSpec.closeQuadruples A B (SpRelationSpec.position G.windows)
        G.T C.discrepancy).card : ℝ) ≤
        c * (primeCount G.T : ℝ) ^ 2 * ((A.card : ℝ) * B.card / graphScale G +
          GramSpec.kappa Δ (graphScale G) G.T ^ 2 * Real.sqrt ((A.card : ℝ) * B.card))) :
    mixingEstimate G (c * b) := by
  intro A B
  let n : ℝ := (PositionalMixingSpec.closeQuadruples A B (SpRelationSpec.position G.windows)
    G.T C.discrepancy).card
  have hh : (edgeCount G.incidence A B : ℝ) ≤ n * G.J₀ := by
    dsimp [n]
    exact_mod_cast record_count_le G A B
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hcard := hh.trans (mul_le_mul_of_nonneg_left hb hn)
  have hb' : 0 ≤ b := (Nat.cast_nonneg _).trans hb
  calc
    _ ≤ _ := hcard
    _ ≤ (c * (primeCount G.T : ℝ) ^ 2 * ((A.card : ℝ) * B.card / graphScale G +
        Real.log (graphScale G) ^ (-40 : ℝ) * Real.sqrt ((A.card : ℝ) * B.card))) * b := by
      apply mul_le_mul_of_nonneg_right _ hb'
      refine (hq A B).trans ?_
      gcongr
    _ = _ := by ring

theorem expansion_conditional.{a,u,v,w,z}
    (hmix : PositionalMixingSpec.mixingStatement.{w})
    (hlog : BudgetSpec.logarithmicBudgetStatement.{a})
    (hterminal : BudgetSpec.terminalBudgetStatement.{a}) :
    expansionStatement.{a,u,v,w,z} := by
  intro D k Δ hstruct hΔ
  obtain ⟨bg, c, C₀, hbg, hA1, hc, _, hbudget⟩ := hterminal D k Δ hstruct hΔ
  refine ⟨bg, hbg, ?_⟩
  intro ι l X bStar B hX hStar hB H k' d M hd C V E instV instE G hY hh hT Q hQ hJ
  obtain ⟨cₕ, hch, hT⟩ := hT
  obtain ⟨hsc, _, hsub, _⟩ := hlog l X (fun i => (G i).Y) (fun i => (G i).windows.length)
    hX hY hh
  obtain ⟨hband, hGram⟩ := hbudget l X (fun i => (G i).Y) (fun i => (G i).windows.length)
    (fun i => (G i).T) bStar B cₕ hX hY hh hStar hB hch hT
  change Tendsto (fun i => graphScale (G i)) l atTop at hsc
  have hS := (Real.tendsto_log_atTop.comp hsc).eventually_ge_atTop (1 : ℝ)
  have hN := hsc.eventually_ge_atTop (1 : ℝ)
  have herror := hGram.bound (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨m, hm, hmix⟩ := hmix Δ hstruct.2.2 hΔ C.lower C.upper C.discrepancy
    C.lower_pos C.lower_le_upper C.discrepancy_pos.le
  let b₀ i := SpScaleSpec.spectralEnvelope Q (X i)
  have hb₀ (i : ι) : 0 < b₀ i := Real.exp_pos _
  let Cmix i := m * b₀ i
  have hmixSpectral : SpScaleSpec.IsSpectralBound l X Cmix := by
    refine ⟨Q + 1, by linarith, ?_⟩
    filter_upwards [eventual_envelope_mul hX hQ hm] with i hi
    exact (abs_of_pos (mul_pos hm (hb₀ i))).trans_le hi
  have hprime : ∀ᶠ i in l, 1 ≤ (G i).T ∧ 0 < (primeCount (G i).T : ℝ) := by
    filter_upwards [hband, hS] with i hi hs
    have hbgpos : 0 ≤ bg := (show (0 : ℝ) ≤ 1100 by norm_num).trans
      ((le_max_left (1100 : ℝ) _).trans (le_of_lt hbg))
    refine ⟨(Real.one_le_rpow hs hbgpos).trans hi.1, ?_⟩
    have hp := (hi.2.2 true false).2.2
    rw [gramBand_eq, ← bandPrimes_eq] at hp
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _).trans_le hp
  have hmixEv : ∀ᶠ i in l, 0 < Cmix i ∧ mixingEstimate (G i) (Cmix i) := by
    -- Apply positional mixing within each graph, using its own finite vertex type.
    filter_upwards [hJ, hN, hS, hprime, herror] with i hj hn hs ht he
    refine ⟨mul_pos hm (hb₀ i),
      mixing_of_quadruples (G i) hm hj (square_error_le hs (zero_le_one.trans ht.1) hA1 he) ?_⟩
    intro A B'
    have h := hmix Finset.univ A B' (SpRelationSpec.position (G i).windows)
      (graphScale (G i)) (G i).T hn ht.1 (Finset.subset_univ _) (Finset.subset_univ _)
      (fun a _ => (G i).positions a)
      (fun a _ b _ hab => (G i).windows.separated a b hab)
    simpa only [primeCount, bandPrimes_eq, GramSpec.kappa] using h
  refine ⟨Cmix, hmixSpectral, hmixEv, ?_⟩
  intro K d₀ hsize
  let R := max 2 (max m K)
  have hR : 2 ≤ R := le_max_left _ _
  have hmR : m ≤ R := (le_max_left m K).trans (le_max_right _ _)
  have hKR : K ≤ R := (le_max_right m K).trans (le_max_right _ _)
  let b i := SpScaleSpec.spectralEnvelope (Q + 1) (X i)
  have hbb (i : ι) : 0 < b i := Real.exp_pos _
  have hdom := eventual_envelope_mul hX hQ (show 0 < R by linarith)
  have ht : Tendsto (fun i => SpScaleSpec.tStar (X i)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hX))
  -- Fix bounds for the size and density before introducing the cutoff envelope.
  refine ⟨fun i => (b i ^ 12)⁻¹, fun i => (b i ^ 6)⁻¹, ?_, ?_, ?_⟩
  · simpa only [inv_inv] using exp_envelope_pow hX (Q + 1) (by linarith) 12
  · simpa only [inv_inv] using exp_envelope_pow hX (Q + 1) (by linarith) 6
  intro Q₁ hQ₁
  have hcutEnv : SpScaleSpec.IsSpectralBound l X (fun i => SpScaleSpec.spectralEnvelope Q₁ (X i)) :=
    ⟨Q₁, hQ₁, Eventually.of_forall fun _ => (abs_of_pos (Real.exp_pos _)).le⟩
  have hcutSmall := hsub _ hcutEnv 1 zero_lt_one
  filter_upwards [hN, hS, hprime, hmixEv, hsize, hdom, ht.eventually_ge_atTop (1 : ℝ), hcutSmall]
    with i hn hs hp hmi hsz hdom hi hcutSmall
  have hn' := zero_lt_one.trans_le hn
  have hb₀₁ : 1 ≤ b₀ i := Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
  have hb₂ : 2 ≤ b i := calc
    2 = 2 * 1 := by ring
    _ ≤ R * b₀ i := by gcongr
    _ ≤ b i := hdom
  have hle_b {t : ℝ} (ht : t ≤ R) : t ≤ b i := by
    exact ht.trans ((le_mul_of_one_le_right (by linarith) hb₀₁).trans hdom)
  have hCmix_b : Cmix i ≤ b i := (mul_le_mul_of_nonneg_right hmR (hb₀ i).le).trans hdom
  have hmix_b : mixingEstimate (G i) (b i) := by
    intro A B'
    apply (hmi.2 A B').trans
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmix_b (sq_nonneg _))
    exact add_nonneg (div_nonneg (by positivity) hn'.le)
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs) _) (Real.sqrt_nonneg _))
  refine ⟨by positivity, by positivity, ?_⟩
  intro c₁ hc₁ hcut
  have henvp : 0 < SpScaleSpec.spectralEnvelope Q₁ (X i) := Real.exp_pos _
  have hsmall : Real.log (graphScale (G i)) ^ (-40 : ℝ) ≤ c₁ := by
    have he : SpScaleSpec.spectralEnvelope Q₁ (X i) ≤ Real.log (graphScale (G i)) := by
      simpa only [abs_of_pos henvp, SpScaleSpec.S, Real.rpow_one, graphScale] using hcutSmall
    calc
      _ ≤ Real.log (graphScale (G i)) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
      _ ≤ (SpScaleSpec.spectralEnvelope Q₁ (X i))⁻¹ := by
        rw [Real.rpow_neg_one]
        exact inv_anti₀ henvp he
      _ ≤ _ := hc₁
  exact choose_expanding_set (G i) hn' hp.2 hb₂
    (hsz.2.1.trans (mul_le_mul_of_nonneg_right (hle_b hKR) hn'.le))
    ((inv_anti₀ (hb₀ i) ((le_mul_of_one_le_left (hb₀ i).le
      (show 1 ≤ R by linarith)).trans hdom)).trans (hsz.2.2.1.trans hsz.2.2.2))
    hmix_b ((inv_pos.mpr henvp).trans_le hc₁) hsmall hcut

end

/-- The Section 8 mixing and expansion estimates for a family of comparison graphs. -/
theorem expansion.{a,u,v,w,z} : expansionStatement.{a,u,v,w,z} :=
  expansion_conditional.{a,u,v,w,z} PositionalMixing.positionalMixing.{w}
    Budget.logarithmicBudget.{a} Budget.terminalBudget.{a}

end LocalUniformity.SpExpand
