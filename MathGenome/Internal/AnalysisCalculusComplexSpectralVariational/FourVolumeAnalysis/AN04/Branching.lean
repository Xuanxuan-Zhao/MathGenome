import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Branching
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.PositivePeriods
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.WeierstrassDegreeBranching
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.TorusCubicBiholomorphism

namespace FourVolumeAnalysis.AN04.Branching
open D12Complex D12Complex.TorusSurface D12Complex.Ch22
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.HalfPeriodValues (halfPeriod)
open Specs.FourVolumeAnalysis.AN04.Branching (properties)

private theorem positive (a b : ℂ) (ha : a ≠ 0) (hb : 0 < (b / a).im) :
    properties (lattice a b) (projection a b) (weierstrassP a b) := by
  classical
  obtain ⟨_, _, F, _, _, hF, _, hinf, _, _, count, _⟩ :=
    WeierstrassDegreeBranching.degree_branching a b ha hb
  obtain ⟨hinj, hoff, hall⟩ := HalfPeriodValues.classes a b ha hb
  have fin (z : ℂ) (hz : z ∉ lattice a b) :
      F (projection a b z) = sphereFinite (weierstrassP a b z) :=
    (WeierstrassDegreeBranching.descent_apply hF z).trans (ite_eq_right hz)
  have mult (q : Torus a b) : Specs.D12Complex.Ch22.WeierstrassDegreeBranching.multiplicity a b q =
      if q ∈ ({0} ∪ Set.range (fun i => projection a b (halfPeriod a b i))) then (2 : ℕ) else 1 := by
    unfold Specs.D12Complex.Ch22.WeierstrassDegreeBranching.multiplicity
      Specs.D12Complex.Ch22.WeierstrassDegreeBranching.ramificationClasses
    split_ifs <;> rfl
  simp only [mult] at count
  refine ⟨halfPeriod a b, F, hinj, hoff, hall, HalfPeriodValues.zeros a b ha hb,
    HalfPeriodValues.all_simple_zeros a b ha hb, HalfPeriodValues.distinct_values a b ha hb,
    fin, hinf, ?_, ?_, count, ?_⟩
  · intro y
    obtain ⟨D, hs, _, hsum⟩ := count y
    by_contra hempty
    have hD : D = 0 := by
      ext q
      exact not_ne_iff.mp (fun hn => hempty ⟨q, (hs q).mp hn⟩)
    simp [hD] at hsum
  · intro x y
    have h0 := (hinf 0).mpr rfl
    by_cases hx : x = 0
    · subst x
      rw [h0, eq_comm, hinf, neg_zero, or_self]
    by_cases hy : y = 0
    · subst y
      simp [h0, hinf, hx, eq_comm (a := (0 : Torus a b))]
    obtain ⟨z, rfl⟩ := (quotient_topology a b).1.surjective x
    obtain ⟨w, rfl⟩ := (quotient_topology a b).1.surjective y
    have hz := mt (HalfPeriodValues.projection_zero_iff z).mpr hx
    have hw := mt (HalfPeriodValues.projection_zero_iff w).mpr hy
    rw [fin z hz, fin w hw, sphereFinite_injective.eq_iff]
    exact TorusCubicBiholomorphism.fibre_separation a b ha hb z w hz hw
  · intro d _ S hS
    refine ⟨WeierstrassDegreeBranching.descended_holomorphic ha hb (d := d) hS hF, ?_⟩
    intro e he q hq
    rw [hS] at he
    simpa only [mult] using WeierstrassDegreeBranching.coordinate_orders ha hb (d := d) he hF hq

theorem branching : Specs.FourVolumeAnalysis.AN04.Branching.branching := by
  intro a b h
  obtain ⟨c, _, ha, hc, he⟩ := PositivePeriods.orient a b h
  apply (PositivePeriods.quotient_iff a b c he
    (fun L p => properties L p (weierstrassP a b))).mp
  have hf : weierstrassP a c = weierstrassP a b := by
    unfold weierstrassP
    change Specs.D12Complex.Ch22.WeierstrassSeries.lattice a c =
      Specs.D12Complex.Ch22.WeierstrassSeries.lattice a b at he
    rw [he]
  rw [← hf]
  exact positive a c ha hc

end FourVolumeAnalysis.AN04.Branching
