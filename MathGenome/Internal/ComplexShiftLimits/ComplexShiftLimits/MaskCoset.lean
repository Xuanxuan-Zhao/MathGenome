import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskClosed
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskProgression
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskSubgroupFinite
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskCoset
import Batteries.Tactic.OpenPrivate

open MeasureTheory

namespace ComplexShiftLimits.MaskCoset

open MaskCosetSpec
open private finite_circle_power_fiber from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskSubgroupFinite

/-- A single positive step bounds the order of every admissible top over zero displacement. -/
private theorem zeroDisplacementPower (k : ℕ) (M : ResidueMask) :
    ∃ d : ℕ, 0 < d ∧ ∀ t : Circle, maskAdmissible k M M 0 t → t ^ (d ^ k) = 1 := by
  let S : Set ProfiniteInt := {z | 0 < M.radius z}
  have hS : MeasurableSet S := measurableSet_lt measurable_const M.measurable_radius
  obtain ⟨d, hd, hprogression⟩ := MaskProgression.existsPositiveStep S k hS M.live_pos
  refine ⟨d, hd, fun t ht => ?_⟩
  obtain ⟨z, hz, Q, hQ, hmatch⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hprogression.ne' (ae_restrict_of_ae ht.2)
  obtain ⟨hdegree, htop⟩ := (phasePolynomialFiberIff k t Q).mp hQ
  have hvalues (i : Fin (k + 1)) : Q (0 + (i.val : ℤ) * (d : ℤ)) = 1 := by
    have hl : 0 < M.radius (ResidueSpec.translate (0 + (i.val : ℤ) * (d : ℤ)) z) := by
      have hi := hz i.val (Nat.le_of_lt_succ i.isLt)
      simpa only [S, Set.mem_ofPred_eq, Nat.cast_mul, zero_add] using hi
    have he := hmatch _ hl
    rw [add_zero] at he
    exact mul_left_cancel (he.symm.trans (mul_one _).symm)
  have hpath : (fun n : ℤ => Q (0 + n * (d : ℤ))) = 1 :=
    funext (phasePolynomialProgressionConstant k Q 0 (d : ℤ) 1 hdegree hvalues)
  have hdiff : phaseDifference 1 (1 : Path Circle) = 1 := by
    funext h
    simp [phaseDifference, TopCoordinatesSpec.phaseDifference]
  have hone : leadingDifference k (1 : Path Circle) = 1 := by
    change ((phaseDifference 1)^[k] (1 : Path Circle)) 0 = 1
    exact congrFun (Function.iterate_fixed hdiff k) 0
  have hp := (phasePolynomialProgression k Q 0 (d : ℤ) hdegree).2
  rw [hpath, hone, htop, ← Nat.cast_pow, zpow_natCast] at hp
  exact hp.symm

theorem finiteSelfLeadingSet : finiteSelfLeadingSetStatement := by
  intro k M
  obtain ⟨J, hJ⟩ := MaskClosed.admissibleSubgroup k M
  have hclosed : IsClosed (J : Set (Multiplicative ProfiniteInt × Circle)) := by
    let f (x : Multiplicative ProfiniteInt × Circle) : ProfiniteInt × Circle :=
      (x.1.toAdd, x.2)
    have hf : Continuous f := continuous_fst.prodMk continuous_snd
    have hpre := (MaskClosed.isClosedAdmissible k M M).preimage hf
    convert hpre using 1
    ext x
    exact hJ x.1.toAdd x.2
  obtain ⟨d, hd, hpower⟩ := zeroDisplacementPower k M
  have hkernel : Set.Finite {x ∈ (J : Set (Multiplicative ProfiniteInt × Circle)) | x.1 = 1} := by
    refine (finite_circle_power_fiber (pow_pos hd k) (1 : Circle)).of_injOn
      (f := Prod.snd) ?_ ?_
    · rintro ⟨a, t⟩ ⟨ha, ha0⟩
      change a = 1 at ha0
      subst a
      exact hpower t ((hJ 0 t).mp ha)
    · rintro ⟨a, t⟩ ⟨_, ha⟩ ⟨b, u⟩ ⟨_, hb⟩ htu
      exact Prod.ext (ha.trans hb.symm) htu
  let H := J.map (MonoidHom.snd (Multiplicative ProfiniteInt) Circle)
  refine ⟨H, ?_, MaskSubgroupFinite.finiteCircleProjection J hclosed hkernel⟩
  ext t
  constructor
  · rintro ⟨⟨a, u⟩, ha, rfl⟩
    exact ⟨a.toAdd, (hJ a.toAdd u).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨(Multiplicative.ofAdd a, t), (hJ a t).mpr ha, rfl⟩

theorem leadingSetCoset : leadingSetCosetStatement := by
  intro k M₁ M₂
  rcases (maskLeadingSet k M₁ M₂).eq_empty_or_nonempty with h | ⟨t₀, a₀, h₀⟩
  · exact Or.inl h
  have h₁ (t : Circle) :
      t ∈ maskLeadingSet k M₁ M₂ ↔ t / t₀ ∈ maskLeadingSet k M₁ M₁ := by
    constructor
    · rintro ⟨a, h⟩
      exact ⟨a - a₀, (MaskClosed.admissibleCoset h₀ a t).1.mp h⟩
    · rintro ⟨a, h⟩
      refine ⟨a + a₀, (MaskClosed.admissibleCoset h₀ (a + a₀) t).1.mpr ?_⟩
      simpa only [add_sub_cancel_right] using h
  have h₂ (t : Circle) :
      t ∈ maskLeadingSet k M₁ M₂ ↔ t / t₀ ∈ maskLeadingSet k M₂ M₂ := by
    constructor
    · rintro ⟨a, h⟩
      exact ⟨a - a₀, (MaskClosed.admissibleCoset h₀ a t).2.mp h⟩
    · rintro ⟨a, h⟩
      refine ⟨a + a₀, (MaskClosed.admissibleCoset h₀ (a + a₀) t).2.mpr ?_⟩
      simpa only [add_sub_cancel_right] using h
  refine Or.inr ⟨t₀, ⟨a₀, h₀⟩, ?_, ?_⟩
  · ext t
    simpa only [mul_div_cancel_right] using (h₁ (t * t₀)).symm.trans (h₂ (t * t₀))
  · ext t
    constructor
    · intro ht
      refine ⟨t / t₀, (h₁ t).mp ht, ?_⟩
      change t₀ * (t / t₀) = t
      rw [mul_comm, div_mul_cancel]
    · rintro ⟨u, hu, rfl⟩
      apply (h₁ _).mpr
      change t₀ * u / t₀ ∈ maskLeadingSet k M₁ M₁
      rw [mul_comm, mul_div_cancel_right]
      exact hu

end ComplexShiftLimits.MaskCoset
