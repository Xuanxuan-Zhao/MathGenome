import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGroups
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCentre

namespace OrdinaryV89.AffineGroups

noncomputable section

abbrev Reading := AffineGroupsSpec.Reading
abbrev PrimePartition := AffineGroupsSpec.PrimePartition
abbrev readingsBelow {r : ℕ} := @AffineGroupsSpec.readingsBelow r
abbrev affineValue := AffineGroupsSpec.affineValue
abbrev primeDivides := AffineGroupsSpec.primeDivides
abbrev beta := AffineGroupsSpec.beta
abbrev gateConstant := AffineGroupsSpec.gateConstant
abbrev divisionHit {P : Finset Nat.Primes} {r h : ℕ} := @AffineGroupsSpec.divisionHit P r h
abbrev hit {P : Finset Nat.Primes} {r h : ℕ} := @AffineGroupsSpec.hit P r h
abbrev divisionGate {P : Finset Nat.Primes} {r h : ℕ} := @AffineGroupsSpec.divisionGate P r h
abbrev gate {P : Finset Nat.Primes} {r h : ℕ} := @AffineGroupsSpec.gate P r h
abbrev gateAverage {P : Finset Nat.Primes} {r h : ℕ} := @AffineGroupsSpec.gateAverage P r h

theorem gateConstant_pos (lambda₀ : ℝ) (r : ℕ) (hlambda : 0 < lambda₀) (hr : 0 < r) :
    0 < gateConstant lambda₀ r := by
  have hh : 0 < AffineCentreSpec.extraCount lambda₀ := by
    unfold AffineCentreSpec.extraCount
    positivity
  have hbeta : 0 < beta lambda₀ r :=
    div_pos hlambda (Nat.cast_pos.mpr (Nat.mul_pos hr hh))
  have hbase : 0 < 1 - Real.exp (- beta lambda₀ r) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hbeta))
  exact pow_pos hbase _

variable {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
  (readings : Fin r → Reading)

theorem gateAverage_eq_zero_of_empty (E : Finset ℕ+) (b : ℕ) (z : ProfiniteInt)
    (hz : AffineCentreSpec.eligibleCount E P b z = 0) :
    gateAverage partition readings E b z = 0 := by
  simp [gateAverage, AffineGroupsSpec.gateAverage, hz]

@[simp] theorem divisionGate_eq_one (e : ℕ+) (z : ProfiniteInt) :
    divisionGate partition readings e z = 1 ↔ divisionHit partition readings e z := by
  classical
  by_cases hz : divisionHit partition readings e z <;>
    simp [divisionGate, AffineGroupsSpec.divisionGate, hz]

@[simp] theorem gate_eq_one (z : ProfiniteInt) :
    gate partition readings z = 1 ↔ hit partition readings z := by
  classical
  by_cases hz : hit partition readings z <;>
    simp [gate, AffineGroupsSpec.gate, hz]

private theorem measurableSet_divides (q : ℕ) [NeZero q] :
    MeasurableSet {z : ProfiniteInt | ProfiniteInt.Divides q z} :=
  (ProfiniteInt.isClopen_residue_fiber q 0).1.measurableSet

private theorem measurableSet_primeDivides (p : Nat.Primes) :
    MeasurableSet {z : ProfiniteInt | primeDivides p z} := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  exact measurableSet_divides p.val

theorem continuous_affineValue (reading : Reading) (e : ℕ+) :
    Continuous (affineValue reading e) :=
  (continuous_const.mul continuous_id).add continuous_const

private theorem measurableSet_divisionHit (e : ℕ+) :
    MeasurableSet {z : ProfiniteInt | divisionHit partition readings e z} := by
  let : NeZero (e : ℕ) := ⟨e.ne_zero⟩
  unfold divisionHit AffineGroupsSpec.divisionHit
  simp only [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
  refine (measurableSet_divides (e : ℕ)).inter (MeasurableSet.iInter fun i => ?_)
  refine MeasurableSet.iUnion fun p => (MeasurableSet.const _).inter ?_
  exact (measurableSet_primeDivides p).compl.inter
    ((measurableSet_primeDivides p).preimage (continuous_affineValue (readings i.1) e).measurable)

theorem measurable_divisionGate (e : ℕ+) : Measurable (divisionGate partition readings e) :=
  Measurable.ite (measurableSet_divisionHit partition readings e) measurable_const measurable_const

private theorem measurableSet_hit :
    MeasurableSet {z : ProfiniteInt | hit partition readings z} := by
  unfold hit AffineGroupsSpec.hit
  simp only [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun i =>
    MeasurableSet.iUnion fun p => (MeasurableSet.const _).inter ?_
  exact (measurableSet_primeDivides p).preimage (continuous_affineValue (readings i.1) 1).measurable

theorem measurable_gate : Measurable (gate partition readings) :=
  Measurable.ite (measurableSet_hit partition readings) measurable_const measurable_const

private abbrev eligible (P : Finset Nat.Primes) (b : ℕ) (e : ℕ+) (z : ProfiniteInt) : Prop :=
  let : NeZero (e : ℕ) := ⟨e.ne_zero⟩
  ProfiniteInt.Divides (e : ℕ) z ∧
    (AffineCentreSpec.cutoff P b).toFun (CodingWeight.quotient e z) = 1

private theorem measurableSet_eligible (P : Finset Nat.Primes) (b : ℕ) (e : ℕ+) :
    MeasurableSet {z : ProfiniteInt | eligible P b e z} := by
  let : NeZero (e : ℕ) := ⟨e.ne_zero⟩
  exact (measurableSet_divides (e : ℕ)).inter
    (measurableSet_eq_fun ((AffineCentreSpec.cutoff P b).measurable.comp
      (CodingWeight.measurable_quotient e)) measurable_const)

theorem measurable_gateAverage (E : Finset ℕ+) (b : ℕ) :
    Measurable (gateAverage partition readings E b) := by
  classical
  have hsum : Measurable (fun z =>
      ∑ e ∈ E, if eligible P b e z then divisionGate partition readings e z else 0) :=
    Finset.measurable_sum E fun e _ => Measurable.ite (measurableSet_eligible P b e)
      (measurable_divisionGate partition readings e) measurable_const
  have hcount : Measurable (fun z => ∑ e ∈ E, if eligible P b e z then (1 : ℝ) else 0) :=
    Finset.measurable_sum E fun e _ => Measurable.ite (measurableSet_eligible P b e)
      measurable_const measurable_const
  convert hsum.div hcount using 1
  funext z
  simp only [gateAverage, AffineGroupsSpec.gateAverage, AffineCentreSpec.eligibleCount,
    AffineCentreSpec.eligibleDivisors, Pi.div_apply, Finset.sum_filter]
  rw [Finset.sum_boole]

end

end OrdinaryV89.AffineGroups
