import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.IndAll
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiDouble
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTestChoices
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiWitnessScale
import Mathlib.Data.Set.Finite.Lattice

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiDouble
open Set Filter
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

private theorem firstEntrySetup_of_twoLevels {d : ℕ} (f : Rat d) (x : S)
    (H : Fin 2 → Set S) (hH : IsTwoLevelSystem f x H) :
    ∃ σ aStar R : ℝ, ∀ b : ℕ → ℕ, Tendsto b atTop atTop →
      IsFirstEntrySetup f x H b σ aStar R := by
  obtain ⟨σ, hσ⟩ := exists_twoLevelSeparation f x H hH
  obtain ⟨_, _, aStar, l, h, haStar, hl, _, hdisk⟩ := ind_two f x H σ hH hσ
  obtain ⟨hpos, _, ⟨R, hR, hradius⟩, _⟩ := maxLevelRadius_properties f x H hH
  let C := max (max 1 l⁻¹) h
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hlC : l⁻¹ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hhC : h ≤ C := le_max_right _ _
  refine ⟨σ, aStar, R, fun b hb => ⟨hH, hb, hσ, haStar, hR, ?_, C, hC, ?_⟩⟩
  · intro i j z
    apply le_trans _ (hradius z j)
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro k u z hk i j hi w hw
    obtain ⟨hwDomain, hwLower, hwUpper, hwSeparated⟩ := hdisk z j i hi k u hk w hw
    refine ⟨hwDomain, ?_, hwUpper.trans ?_, hwSeparated⟩
    · calc
        maxLevelRadius f H j z / C ≤ maxLevelRadius f H j z / l⁻¹ :=
          div_le_div_of_nonneg_left (hpos z j).le (inv_pos.mpr hl) hlC
        _ = l * maxLevelRadius f H j z := by rw [div_inv_eq_mul, mul_comm]
        _ ≤ twoLevelRadius f H i j w := hwLower
    · exact mul_le_mul_of_nonneg_right hhC (hpos z j).le

private theorem firstEntryGood_of_noBad (noBad : HiDoubleSpec.firstEntryNoBad_type)
    {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (x : S) (H : Fin 2 → Set S)
    (u : LimitSpec.FreeUltrafilter) (b : ℕ → ℕ) (μ : CoefficientSpec.SphereCoefficient univ)
    (kStar : SphereCoordinate) (vStar : ℂ) {σ aStar R : ℝ}
    (hsetup : IsFirstEntrySetup f x H b σ aStar R)
    (hμ : FieldsSpec.NormalizedJuliaField hd f μ) (hx : x ∈ juliaSet f)
    (havoid : ∀ j, ratIterate f j x ∉ criticalSet univ f.val)
    (hleb : coefficientLebesgueValue kStar μ x vStar) (hv : ‖vStar‖ = 1) :
    activeCriticalSet f x ⊆ firstEntryGood f x H u b := by
  classical
  intro p hp
  by_contra hnotGood
  have hbad : (HiTestsSpec.firstEntryBad f x H u b).Nonempty := ⟨p, hp, hnotGood⟩
  let k := DegreeDefsSpec.degreeCoordinate
  let phase : S → UnitPhase := fun _ => ⟨1, norm_one⟩
  have hcharts : ∀ c ∈ activeCriticalSet f x, c ∈ (sphereCoordinate (k c)).source := by
    intro c _
    exact Germs.chart_valid .sphere c
  obtain ⟨t, ht⟩ := firstEntryTestSizes f x H u b μ k phase σ aStar R kStar vStar
    hsetup hμ hx havoid hleb hv hcharts
  have haStar := hsetup.2.2.2.1
  let a : ℝ := aStar / 8
  have ha : 0 < a := div_pos haStar (by norm_num)
  have ha' : a < aStar / 4 := by dsimp [a]; linarith
  obtain ⟨δ, hδ⟩ := firstEntrySlack hd f x H u b μ k phase aStar a t haStar ht ha ha'
  obtain ⟨_, _, D, hD⟩ := firstEntryVisitDepths hd f x H u b σ aStar R a
    hsetup hx havoid hbad ha ha'
  have hempty := noBad hd f x H u b μ k phase σ aStar R kStar vStar a δ t D
    hsetup hμ hx havoid hleb hv ht hδ hD
  exact Set.not_nonempty_empty (hempty ▸ hbad)

theorem ind_all_conditional (noBad : HiDoubleSpec.firstEntryNoBad_type) :
    IndAllSpec.ind_all_type := by
  classical
  intro d hd f μ x kStar vStar H hμ _ _ hx hleb hv hmark hH
  obtain ⟨σ, aStar, R, hsetup⟩ := firstEntrySetup_of_twoLevels f x H hH
  obtain ⟨C, hC, _⟩ := rat_total_ramification hd f
  have hfinite : (activeCriticalSet f x).Finite :=
    C.finite_toSet.subset fun c hc => (hC c).2 hc.2
  let admissible (p : S) (b : ℕ) (B : ℝ) :=
    ∃ (L : ℕ) (I : S → S), TrDefWitnessSpec.WeakWitness f x p (maxLevelRadius f H b p) B L I
  have hmono : ∀ p b, Monotone (admissible p b) := by
    rintro p b B B' hle ⟨L, I, hw⟩
    exact ⟨L, I, weakWitnessMono hw hle⟩
  by_contra hfail
  have hchoose (n : ℕ) : ∃ b ≥ n, ¬ ∀ p ∈ activeCriticalSet f x,
      admissible p b (max 8 (n : ℝ)) := by
    by_contra! h
    exact hfail ⟨max 8 (n : ℝ), le_max_left _ _, eventually_atTop.2 ⟨n, h⟩⟩
  choose b hbn hbBad using hchoose
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun m hm => hm.trans (hbn m)
  let u : LimitSpec.FreeUltrafilter := ⟨hyperfilter ℕ, Nat.hyperfilter_le_atTop⟩
  let : NeBot (LimitSpec.freeFilter u) := inferInstanceAs (NeBot u.val.toFilter)
  have hgood := firstEntryGood_of_noBad noBad hd f x H u b μ kStar vStar
    (hsetup b hb) hμ hx (fun j => (hmark j).1) hleb hv
  have hlocal : ∀ p ∈ activeCriticalSet f x, ∃ B : ℝ,
      ∀ᶠ n in LimitSpec.freeFilter u, admissible p (b n) B :=
    fun p hp => (hgood hp).2
  choose B hB using hlocal
  let : Finite (activeCriticalSet f x) := hfinite.to_subtype
  obtain ⟨B₀, hB₀⟩ := (finite_range (fun p : activeCriticalSet f x => B p p.property)).bddAbove
  have huniform : ∀ᶠ n in LimitSpec.freeFilter u,
      ∀ p ∈ activeCriticalSet f x, admissible p (b n) B₀ :=
    (eventually_all_finite hfinite).2 fun p hp =>
      (hB p hp).mono fun n hn => hmono p (b n) (hB₀ ⟨⟨p, hp⟩, rfl⟩) hn
  obtain ⟨N, hN⟩ := exists_nat_ge B₀
  have hlarge : ∀ᶠ n in LimitSpec.freeFilter u, N ≤ n :=
    u.property (eventually_ge_atTop N)
  obtain ⟨n, hn, hNn⟩ := (huniform.and hlarge).exists
  exact hbBad n fun p hp =>
    hmono p (b n) (le_max_of_le_right (hN.trans (Nat.cast_le.mpr hNn))) (hn p hp)

end YeChenII

theorem _root_.«YeChenII».«ind_all» : _root_.«YeChenII».«IndAllSpec».«ind_all_type» :=
  @_root_.«YeChenII».«ind_all_conditional» (@_root_.«YeChenII».«firstEntryNoBad»)
