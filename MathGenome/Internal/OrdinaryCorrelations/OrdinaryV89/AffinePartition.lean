import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePartition
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineGroups
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.Algebra.Field.ZMod

namespace OrdinaryV89.AffinePartition

open AffineCentreSpec AffineGroupsSpec
open Filter

noncomputable section

private theorem group_subset {P : Finset Nat.Primes} {r h : ℕ}
    (partition : PrimePartition P r h) (i : Fin r × Fin h) : partition.groups i ⊆ P := by
  intro p hp
  rw [← partition.cover]
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩

private theorem primeDivides_mul {p : Nat.Primes} {e : ℕ+} (he : p.val ∣ (e : ℕ))
    (z : ProfiniteInt) : primeDivides p (((e : ℕ) : ProfiniteInt) * z) := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  change ProfiniteInt.residue p.val (((e : ℕ) : ProfiniteInt) * z) = 0
  rw [map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr he, zero_mul]

private theorem affineValue_mul (reading : Reading) (e : ℕ+) (z : ProfiniteInt) :
    affineValue reading e (((e : ℕ) : ProfiniteInt) * z) =
      ((e : ℕ) : ProfiniteInt) * affineValue reading 1 z := by
  simp only [affineValue, PNat.val_ofNat, Nat.cast_one, mul_one]
  ring

theorem countOfDivisionGate : AffinePartitionSpec.countOfDivisionGateStatement := by
  classical
  intro P r h partition readings K T₀ e he z hg l
  have hhit := (AffineGroups.divisionGate_eq_one partition readings e z).mp hg
  obtain ⟨hd, hw⟩ := hhit
  obtain ⟨x, rfl⟩ := (CodingWeight.divides_iff e z).mp hd
  obtain ⟨_, S, hS, hK, hprod⟩ := (AffineCentre.mem_divisorSet P K T₀ e).mp he
  have hfactor (p : Nat.Primes) (hp : p ∈ S) : p.val ∣ (e : ℕ) :=
    hprod ▸ (AffineCentre.prime_dvd_primeProduct p S).mpr hp
  choose witness hgroup hnot hdiv using hw
  let extra := Finset.univ.image fun j : Fin h => witness (l, j)
  have hinj : Function.Injective (fun j : Fin h => witness (l, j)) := by
    intro j k hjk
    change witness (l, j) = witness (l, k) at hjk
    by_contra hne
    have hip : (l, j) ≠ (l, k) := fun heq => hne (congrArg Prod.snd heq)
    exact Finset.disjoint_left.mp (partition.disjoint hip) (hgroup (l, j))
      (hjk.symm ▸ hgroup (l, k))
  have hcard : extra.card = h := by
    simp [extra, Finset.card_image_of_injective _ hinj]
  have hdisj : Disjoint S extra := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp'
    exact hnot (l, j) (primeDivides_mul (hfactor _ hp) x)
  have hsub : S ∪ extra ⊆ dividingPrimes P
      (affineValue (readings l) e (((e : ℕ) : ProfiniteInt) * x)) := by
    intro p hp
    apply (AffineCentre.mem_dividingPrimes _ _ p).mpr
    rcases Finset.mem_union.mp hp with hp | hp
    · refine ⟨hS hp, ?_⟩
      rw [affineValue_mul]
      exact primeDivides_mul (hfactor _ hp) _
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨group_subset partition (l, j) (hgroup (l, j)), hdiv (l, j)⟩
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdisj, hK, hcard] at hc

theorem divisionGateMulLeGate : AffinePartitionSpec.divisionGateMulLeGateStatement := by
  classical
  intro P r h partition readings e z
  by_cases hd : divisionHit partition readings e (((e : ℕ) : ProfiniteInt) * z)
  · have hh : hit partition readings z := by
      intro i
      obtain ⟨p, hp, hn, ha⟩ := hd.2 i
      refine ⟨p, hp, ?_⟩
      let : NeZero p.val := ⟨p.property.ne_zero⟩
      have hcast : ((e : ℕ) : ZMod p.val) ≠ 0 := by
        intro hz
        exact hn (primeDivides_mul ((ZMod.natCast_eq_zero_iff _ _).mp hz) z)
      rw [affineValue_mul] at ha
      change ProfiniteInt.residue p.val (((e : ℕ) : ProfiniteInt) *
        affineValue (readings i.1) 1 z) = 0 at ha
      rw [map_mul, map_natCast] at ha
      exact (mul_eq_zero.mp ha).resolve_left hcast
    simp [divisionGate, gate, hd, hh]
  · simp [divisionGate, gate, hd, apply_ite]

/-- Assigning a new element to a least-loaded part keeps any two loads
within one maximal summand of each other. -/
private theorem exists_balanced_partition (P : Finset Nat.Primes) (r h : ℕ)
    (hr : 0 < r) (hh : 0 < h) (δ : ℝ) (hδ : 0 ≤ δ)
    (hterm : ∀ p ∈ P, (p.val : ℝ)⁻¹ ≤ δ) :
    ∃ partition : PrimePartition P r h,
      ∀ i j, reciprocalSum (partition.groups i) ≤ reciprocalSum (partition.groups j) + δ := by
  classical
  let : Nonempty (Fin r × Fin h) := ⟨⟨⟨0, hr⟩, ⟨0, hh⟩⟩⟩
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _,
      Finset.eq_empty_iff_forall_notMem.mpr (by simp [Finset.mem_biUnion])⟩,
      by simpa [reciprocalSum] using hδ⟩
  | @insert p P hp ih =>
    obtain ⟨old, hbal⟩ := ih (fun q hq => hterm q (Finset.mem_insert_of_mem hq))
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ
      (fun i => reciprocalSum (old.groups i)) Finset.univ_nonempty
    let groups (i : Fin r × Fin h) := if i = k then insert p (old.groups i) else old.groups i
    have hp' (i) : p ∉ old.groups i := fun hmem => hp (group_subset old i hmem)
    have hmem (i : Fin r × Fin h) (q : Nat.Primes) :
        q ∈ groups i ↔ (i = k ∧ q = p) ∨ q ∈ old.groups i := by
      by_cases hik : i = k <;> simp only [groups, hik, ite_true, ite_false,
        Finset.mem_insert, true_and, false_and, false_or]
    refine ⟨⟨groups, ?_, ?_⟩, ?_⟩
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro q hi hj
      rcases (hmem i q).mp hi with ⟨hik, hqp⟩ | hiOld
      · subst q
        rcases (hmem j p).mp hj with ⟨hjk, _⟩ | hjOld
        · exact hij (hik.trans hjk.symm)
        · exact hp' j hjOld
      · rcases (hmem j q).mp hj with ⟨_, hqp⟩ | hjOld
        · subst q
          exact hp' i hiOld
        · exact Finset.disjoint_left.mp (old.disjoint hij) hiOld hjOld
    · ext q
      rw [Finset.mem_biUnion, Finset.mem_insert, ← old.cover, Finset.mem_biUnion]
      simp only [Finset.mem_univ, true_and, hmem]
      constructor
      · rintro ⟨i, ⟨_, hq⟩ | hq⟩
        · exact Or.inl hq
        · exact Or.inr ⟨i, hq⟩
      · rintro (hq | ⟨i, hi⟩)
        · exact ⟨k, Or.inl ⟨rfl, hq⟩⟩
        · exact ⟨i, Or.inr hi⟩
    · intro i j
      change reciprocalSum (groups i) ≤ reciprocalSum (groups j) + δ
      have hmass (i) : reciprocalSum (groups i) =
          reciprocalSum (old.groups i) + if i = k then (p.val : ℝ)⁻¹ else 0 := by
        by_cases hik : i = k <;> simp [groups, reciprocalSum, hik, hp', add_comm]
      rw [hmass, hmass]
      have hpos : 0 ≤ (p.val : ℝ)⁻¹ := by positivity
      have hmax := hterm p (Finset.mem_insert_self p P)
      have hj : 0 ≤ (if j = k then (p.val : ℝ)⁻¹ else 0) := by
        split <;> positivity
      by_cases hik : i = k
      · subst i
        simp only [ite_true]
        linarith [hk j (Finset.mem_univ j)]
      · rw [ite_eq_right hik]
        linarith [hbal i j]

private theorem partition_mass_error {P : Finset Nat.Primes} {r h : ℕ}
    (partition : PrimePartition P r h) (hrh : 0 < r * h) (δ : ℝ)
    (hbal : ∀ i j, reciprocalSum (partition.groups i) ≤ reciprocalSum (partition.groups j) + δ)
    (i : Fin r × Fin h) :
    |reciprocalSum (partition.groups i) - reciprocalSum P / ((r * h : ℕ) : ℝ)| ≤ δ := by
  classical
  let m (j : Fin r × Fin h) := reciprocalSum (partition.groups j)
  have hsum : ∑ j, m j = reciprocalSum P := by
    calc
      ∑ j, m j = reciprocalSum (Finset.univ.biUnion partition.groups) :=
        (Finset.sum_biUnion (f := fun p : Nat.Primes => (p.val : ℝ)⁻¹)
          (fun a _ b _ hab => partition.disjoint hab)).symm
      _ = reciprocalSum P := congrArg reciprocalSum partition.cover
  have hc : (0 : ℝ) < ((r * h : ℕ) : ℝ) := by exact_mod_cast hrh
  have hlo : (m i - δ) * ((r * h : ℕ) : ℝ) ≤ reciprocalSum P := by
    rw [← hsum]
    have hl (j : Fin r × Fin h) : m i - δ ≤ m j :=
      sub_le_iff_le_add.mpr (hbal i j)
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, mul_comm ((r * h : ℕ) : ℝ)] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => hl j)
  have hhi : reciprocalSum P ≤ (m i + δ) * ((r * h : ℕ) : ℝ) := by
    rw [← hsum]
    have hu (j : Fin r × Fin h) : m j ≤ m i + δ := hbal j i
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, mul_comm ((r * h : ℕ) : ℝ)] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => hu j)
  change |m i - _| ≤ δ
  rw [abs_le]
  constructor
  · linarith [(div_le_iff₀ hc).mpr hhi]
  · linarith [(le_div_iff₀ hc).mpr hlo]

private theorem reciprocalSum_window (lambda₀ Y : ℝ) :
    reciprocalSum (primeWindow lambda₀ Y) =
      ∑ p ∈ LocalUniformity.primesUpTo (Y ^ windowExponent lambda₀) \
        LocalUniformity.primesUpTo Y, (p : ℝ)⁻¹ := by
  classical
  have himage : (primeWindow lambda₀ Y).image (fun p : Nat.Primes => p.val) =
      LocalUniformity.primesUpTo (Y ^ windowExponent lambda₀) \ LocalUniformity.primesUpTo Y := by
    ext p
    have hmem (X : ℝ) : p ∈ LocalUniformity.primesUpTo X ↔ p.Prime ∧ (p : ℝ) ≤ X :=
      LocalUniformity.mem_primesUpTo X p
    simp only [Finset.mem_image, Finset.mem_sdiff, AffineCentre.mem_primeWindow,
      hmem]
    constructor
    · rintro ⟨q, ⟨hlo, hhi⟩, rfl⟩
      exact ⟨⟨q.property, hhi⟩, fun h => (not_le_of_gt hlo) h.2⟩
    · rintro ⟨⟨hp, hhi⟩, hlo⟩
      exact ⟨⟨p, hp⟩, ⟨lt_of_not_ge (fun h => hlo ⟨hp, h⟩), hhi⟩, rfl⟩
  rw [← himage]
  exact (Finset.sum_image (g := fun p : Nat.Primes => p.val) (f := fun p : ℕ => (p : ℝ)⁻¹)
    (fun (a : Nat.Primes) _ b _ hab => show a = b from Subtype.ext hab)).symm

private theorem tendsto_reciprocalSum_window (lambda₀ : ℝ) (hlambda : 0 < lambda₀) :
    Tendsto (fun Y => reciprocalSum (primeWindow lambda₀ Y)) atTop (nhds lambda₀) := by
  obtain ⟨C, _, hC⟩ := PrimeCounts.reciprocalPrimeInterval
  have hlim : Tendsto (fun Y : ℝ => C / Real.log Y) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with Y hY
  have hYpos : 0 < Y := by linarith
  have hlog : Real.log Y ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hexp : 1 ≤ windowExponent lambda₀ := by
    unfold windowExponent
    simpa using Real.exp_le_exp.mpr hlambda.le
  have hpow : Y ≤ Y ^ windowExponent lambda₀ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y) hexp
  have htarget : Real.log (Real.log (Y ^ windowExponent lambda₀) / Real.log Y) = lambda₀ := by
    rw [Real.log_rpow hYpos, mul_div_cancel_right₀ _ hlog, windowExponent, Real.log_exp]
  rw [Real.dist_eq, reciprocalSum_window]
  simpa only [htarget] using hC Y _ hY hpow

theorem existsBalancedPartitions : AffinePartitionSpec.existsBalancedPartitionsStatement := by
  classical
  intro lambda₀ r hlambda hr
  have hh : 0 < extraCount lambda₀ := by unfold extraCount; omega
  let δ (Y : ℝ) := (max Y 1)⁻¹
  have hpartition (Y : ℝ) := exists_balanced_partition (primeWindow lambda₀ Y)
    r (extraCount lambda₀) hr hh (δ Y) (by positivity : 0 ≤ δ Y) (by
      intro p hp
      apply inv_anti₀ (by positivity : 0 < max Y 1)
      apply max_le
      · exact ((AffineCentre.mem_primeWindow lambda₀ Y p).mp hp).1.le
      · exact_mod_cast p.property.one_lt.le)
  choose partitions hbal using hpartition
  refine ⟨partitions, fun i => ?_⟩
  have hδlim : Tendsto δ atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun Y : ℝ => le_max_left Y 1) tendsto_id)
  have havg := (tendsto_reciprocalSum_window lambda₀ (by linarith)).div_const
    (((r * extraCount lambda₀ : ℕ) : ℝ))
  have herr : Tendsto (fun Y => reciprocalSum ((partitions Y).groups i) -
      reciprocalSum (primeWindow lambda₀ Y) / ((r * extraCount lambda₀ : ℕ) : ℝ))
      atTop (nhds 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun Y => ?_) hδlim
    simpa only [Real.dist_eq, sub_zero] using
      partition_mass_error (partitions Y) (Nat.mul_pos hr hh) (δ Y) (hbal Y) i
  simpa [beta] using herr.add havg

end

end OrdinaryV89.AffinePartition
