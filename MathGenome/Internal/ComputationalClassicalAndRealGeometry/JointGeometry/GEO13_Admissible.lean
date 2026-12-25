import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Admissible

namespace JointGeometry.GEO13

open scoped BigOperators

abbrev paddedEntry : List ℕ → ℕ → ℕ := Specs.JointGeometry.GEO13.paddedEntry
abbrev isAdmissible : List ℕ → Prop := Specs.JointGeometry.GEO13.isAdmissible
abbrev AdmissibleSequence := Specs.JointGeometry.GEO13.AdmissibleSequence

def weight : AdmissibleSequence → ℕ := Specs.JointGeometry.GEO13.weight
def excess : AdmissibleSequence → ℕ := Specs.JointGeometry.GEO13.excess
noncomputable def differences : AdmissibleSequence → (ℕ →₀ ℕ) :=
  Specs.JointGeometry.GEO13.differences

abbrev Partition := Specs.JointGeometry.GEO13.Partition
abbrev RestrictedPartition := Specs.JointGeometry.GEO13.RestrictedPartition

def steenrodPart : ℕ → ℕ := Specs.JointGeometry.GEO13.steenrodPart
def steenrodParts : Set ℕ := Specs.JointGeometry.GEO13.steenrodParts
def bordismParts : Set ℕ := Specs.JointGeometry.GEO13.bordismParts

noncomputable def geometricFactor : ℕ → PowerSeries ℤ :=
  Specs.JointGeometry.GEO13.geometricFactor

noncomputable def hilbertPartialProduct : Set ℕ → ℕ → PowerSeries ℤ :=
  Specs.JointGeometry.GEO13.hilbertPartialProduct

noncomputable def hilbertProduct : Set ℕ → PowerSeries ℤ :=
  Specs.JointGeometry.GEO13.hilbertProduct

@[simp] theorem paddedEntry_eq_zero {i : List ℕ} {k : ℕ} (h : i.length ≤ k) :
    paddedEntry i k = 0 := by
  simp [Specs.JointGeometry.GEO13.paddedEntry, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none h]

theorem tail_sum_le_paddedEntry (i : AdmissibleSequence) :
    i.val.tail.sum ≤ paddedEntry i.val 0 := by
  rcases i with ⟨entries, h⟩
  induction entries with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hxs : isAdmissible xs := ⟨
      fun a ha => h.1 a (List.mem_cons_of_mem x ha),
      fun k => h.2 (k + 1)⟩
    have hfirst : 2 * paddedEntry xs 0 ≤ x := h.2 0
    change xs.sum ≤ x
    calc
      xs.sum = paddedEntry xs 0 + xs.tail.sum := by
        cases xs <;> simp [Specs.JointGeometry.GEO13.paddedEntry]
      _ ≤ 2 * paddedEntry xs 0 := by
        rw [two_mul]
        exact Nat.add_le_add_left (ih hxs) _
      _ ≤ x := hfirst

@[simp] theorem differences_apply (i : AdmissibleSequence) (k : ℕ) :
    differences i k = paddedEntry i.val k - 2 * paddedEntry i.val (k + 1) := by
  unfold differences Specs.JointGeometry.GEO13.differences
  rw [Finsupp.onFinset_apply]

/-- At each positive part, the geometric factor is the inverse of `1 - X^i`. -/
theorem geometricFactor_mul {i : ℕ} (hi : 0 < i) :
    geometricFactor i * (1 - PowerSeries.X ^ i) = 1 := by
  apply PowerSeries.invOfUnit_mul
  simp [map_sub, map_pow, hi.ne']

private theorem coeff_mul_geometricFactor_of_lt (p : PowerSeries ℤ) {d i : ℕ} (h : d < i) :
    PowerSeries.coeff d (p * geometricFactor i) = PowerSeries.coeff d p := by
  have heq : p * geometricFactor i - (p * geometricFactor i) * PowerSeries.X ^ i = p := by
    rw [← mul_one_sub, mul_assoc, geometricFactor_mul (Nat.zero_lt_of_lt h), mul_one]
  simpa [map_sub, PowerSeries.coeff_mul_X_pow', h.not_ge] using
    congrArg (PowerSeries.coeff d) heq

private theorem coeff_mul_prod_geometricFactor_of_lt (p : PowerSeries ℤ) (d : ℕ)
    (parts : Finset ℕ) (h : ∀ i ∈ parts, d < i) :
    PowerSeries.coeff d (p * ∏ i ∈ parts, geometricFactor i) = PowerSeries.coeff d p := by
  induction parts using Finset.induction_on with
  | empty => simp
  | @insert i parts hi ih =>
    rw [Finset.prod_insert hi, mul_left_comm p, mul_comm (geometricFactor i)]
    exact (coeff_mul_geometricFactor_of_lt _ (h i (Finset.mem_insert_self _ _))).trans
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The coefficient of degree `d` stabilizes by the cutoff `d`. -/
theorem coeff_hilbertProduct (allowed : Set ℕ) (d cutoff : ℕ) (h : d ≤ cutoff) :
    PowerSeries.coeff d (hilbertProduct allowed) =
      PowerSeries.coeff d (hilbertPartialProduct allowed cutoff) := by
  classical
  let small := (Finset.Icc 1 d).filter (· ∈ allowed)
  let large := (Finset.Icc 1 cutoff).filter (· ∈ allowed)
  change PowerSeries.coeff d (PowerSeries.mk
    (fun n => PowerSeries.coeff n (hilbertPartialProduct allowed n))) =
      PowerSeries.coeff d (∏ i ∈ large, geometricFactor i)
  rw [PowerSeries.coeff_mk]
  change PowerSeries.coeff d (∏ i ∈ small, geometricFactor i) =
    PowerSeries.coeff d (∏ i ∈ large, geometricFactor i)
  have hsub : small ⊆ large := by
    intro i hi
    simp only [small, large, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    exact ⟨⟨hi.1.1, hi.1.2.trans h⟩, hi.2⟩
  have hlarge : ∀ i ∈ large \ small, d < i := by
    intro i hi
    simp only [Finset.mem_sdiff, small, large, Finset.mem_filter, Finset.mem_Icc] at hi
    exact lt_of_not_ge (fun hid => hi.2 ⟨⟨hi.1.1.1, hid⟩, hi.1.2⟩)
  rw [← Finset.prod_sdiff hsub, mul_comm (∏ i ∈ large \ small, geometricFactor i)]
  exact (coeff_mul_prod_geometricFactor_of_lt _ d _ hlarge).symm

@[simp] theorem constantCoeff_hilbertProduct (allowed : Set ℕ) :
    PowerSeries.constantCoeff (hilbertProduct allowed) = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_hilbertProduct allowed 0 0 le_rfl]
  simp [hilbertPartialProduct, Specs.JointGeometry.GEO13.hilbertPartialProduct]

end JointGeometry.GEO13
