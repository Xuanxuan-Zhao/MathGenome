import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiWitnessScale
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrDefWitness
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter
open scoped Topology

namespace YeChenII

open HiWitnessScaleSpec
open DiskSpec (S sphericalDisk sphericalDist sphereSphericalDeriv)

private theorem isOpen_witnessDisk (p : S) (r : ℝ) : IsOpen (sphericalDisk p r) := by
  have hChordal : Continuous (fun q => D12Complex.Chordal.chordal p q) := by
    simp only [D12Complex.Chordal.chordal_half_chord]
    exact (continuous_const.dist D12Complex.Chordal.continuous_stereographic).div_const 2
  exact isOpen_lt hChordal.arcsin continuous_const

private theorem witnessDeriv_nonneg (I : S → S) (p : S) : 0 ≤ sphereSphericalDeriv I p := by
  have h (c : D12Complex.SphereCoordinate) : 0 ≤ DiskSpec.sphereSphericalDerivIn c I p := by
    apply div_nonneg (D12Complex.SphericalDerivative.sphericalDeriv_nonneg _ _)
    unfold DiskSpec.sphericalDensity
    positivity
  unfold DiskSpec.sphereSphericalDeriv
  split
  · exact h .reciprocal
  · exact h .finite

private theorem restrictWeakWitness {d : ℕ} {f : Rat d} {xStar p : S} {u v B B' : ℝ}
    {L : ℕ} {I : S → S}
    (hw : WeakWitness f xStar p u B L I) (hv : 0 < v) (hB' : 8 ≤ B')
    (hradius : v / B' ≤ u / B) (hdistance : B * u ≤ B' * v) :
    WeakWitness f xStar p v B' L I := by
  obtain ⟨hd, hcrit, hJulia, _, _, hL, ⟨⟨_, hHol⟩, hInj⟩, hInv, hdist⟩ := hw
  have hsub : sphericalDisk p (v / B') ⊆ sphericalDisk p (u / B) :=
    fun _ hq => lt_of_lt_of_le hq hradius
  exact ⟨hd, hcrit, hJulia, hv, hB', hL,
    ⟨⟨isOpen_witnessDisk p (v / B'), fun q hq => hHol q (hsub hq)⟩, hInj.mono hsub⟩,
    hInv.mono hsub, hdist.trans (mul_le_mul_of_nonneg_right hdistance (witnessDeriv_nonneg I p))⟩

private theorem rescaledWitnessBounds {u v B : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hB : 8 ≤ B) :
    let B' := B * max (u / v) (v / u)
    B ≤ B' ∧ v / B' ≤ u / B ∧ B * u ≤ B' * v := by
  dsimp only
  have hBpos : 0 < B := by linarith
  have hmax : 1 ≤ max (u / v) (v / u) := by
    rcases le_total u v with huv | hvu
    · exact ((le_div_iff₀ hu).2 (by simpa using huv)).trans (le_max_right _ _)
    · exact ((le_div_iff₀ hv).2 (by simpa using hvu)).trans (le_max_left _ _)
  have hle : B ≤ B * max (u / v) (v / u) := by
    simpa using mul_le_mul_of_nonneg_left hmax hBpos.le
  have hpos := hBpos.trans_le hle
  have hleft : u ≤ max (u / v) (v / u) * v := (div_le_iff₀ hv).1 (le_max_left _ _)
  have hright : v ≤ max (u / v) (v / u) * u := (div_le_iff₀ hu).1 (le_max_right _ _)
  refine ⟨hle, (div_le_div_iff₀ hpos hBpos).2 ?_, ?_⟩
  · simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right hright hBpos.le
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hleft hBpos.le

theorem weakWitnessRescale : WeakWitnessRescale := by
  intro d f xStar p u v B L I hw hv
  obtain ⟨hB, hrad, hdist⟩ := rescaledWitnessBounds hw.2.2.2.1 hv hw.2.2.2.2.1
  exact restrictWeakWitness hw hv (hw.2.2.2.2.1.trans hB) hrad hdist

private theorem clearance_of_le {d : ℕ} {f : Rat d} {xStar p : S} {u B B' : ℝ}
    {units : S → ℝ} {L : ℕ} {I : S → S}
    (hw : StrongWitness f xStar p u units B L I) (hB : B ≤ B') :
    ∀ l < L, ∀ c ∈ DegreeDefsSpec.criticalSet Set.univ f.val,
      units c / B' ≤ sphericalDist (RatdefsSpec.ratIterate f l (I p)) c := by
  have hpos : 0 < B := by
    have h8 := hw.1.2.2.2.2.1
    linarith
  intro l hl c hc
  exact (div_le_div_of_nonneg_left (hw.2.1 c hc).le hpos hB).trans (hw.2.2 l hl c hc)

theorem strongWitnessRescale : StrongWitnessRescale := by
  intro d f xStar p u v B units L I hw hv
  have hB := (rescaledWitnessBounds hw.1.2.2.2.1 hv hw.1.2.2.2.2.1).1
  exact ⟨weakWitnessRescale hw.1 hv, hw.2.1, clearance_of_le hw hB⟩

theorem weakWitnessMono : WeakWitnessMono := by
  intro d f xStar p s B B' L I hw hB
  have hs : 0 < s := hw.2.2.2.1
  have h8 : 8 ≤ B := hw.2.2.2.2.1
  have hpos : 0 < B := by linarith
  exact restrictWeakWitness hw hs (h8.trans hB)
    (div_le_div_of_nonneg_left hs.le hpos hB) (mul_le_mul_of_nonneg_right hB hs.le)

theorem strongWitnessMono : StrongWitnessMono := by
  intro d f xStar p s B B' units L I hw hB
  exact ⟨weakWitnessMono hw.1 hB, hw.2.1, clearance_of_le hw hB⟩

private theorem leastWitnessConstant_le_iff {admissible : ℝ → Prop}
    (hmono : Monotone admissible) (C : ℕ) :
    leastAdmissibleWitnessConstant admissible ≤ (C : WithTop ℕ) ↔ admissible (C : ℝ) := by
  classical
  unfold leastAdmissibleWitnessConstant TrDefWitnessSpec.leastAdmissibleWitnessConstant
  split
  next h =>
    exact ⟨fun hle => hmono (Nat.cast_le.mpr (WithTop.coe_le_coe.mp hle)) (Nat.find_spec h),
      fun hC => WithTop.coe_le_coe.mpr (Nat.find_min' h hC)⟩
  next h =>
    exact ⟨fun hle => (WithTop.not_top_le_coe C hle).elim, fun hC => (h ⟨C, hC⟩).elim⟩

private theorem eventuallyAdmissible_iff_bounded (U : FreeUltrafilter)
    (admissible : ℕ → ℝ → Prop) (hmono : ∀ n, Monotone (admissible n)) :
    (∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter U, admissible n B) ↔
    ∃ C : ℕ, ∀ᶠ n in freeFilter U,
      leastAdmissibleWitnessConstant (admissible n) ≤ (C : WithTop ℕ) := by
  constructor
  · rintro ⟨B, _, hB⟩
    obtain ⟨C, hC⟩ := exists_nat_ge B
    exact ⟨C, hB.mono fun n hn => (leastWitnessConstant_le_iff (hmono n) C).2 (hmono n hC hn)⟩
  · rintro ⟨C, hC⟩
    refine ⟨max 8 (C : ℝ), le_max_left _ _, hC.mono ?_⟩
    intro n hn
    exact hmono n (le_max_right _ _) ((leastWitnessConstant_le_iff (hmono n) C).1 hn)

theorem weakWitnessSequenceIffBounded : WeakWitnessSequenceIffBounded := by
  intro d U f xStar p s
  refine and_congr_right fun _ => eventuallyAdmissible_iff_bounded U
    (fun n B => ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p (s n) B L I) ?_
  · rintro n B B' hB ⟨L, I, hw⟩
    exact ⟨L, I, weakWitnessMono hw hB⟩

theorem strongWitnessSequenceIffBounded : StrongWitnessSequenceIffBounded := by
  intro d U f xStar p s units
  refine and_congr_right fun _ => eventuallyAdmissible_iff_bounded U
    (fun n B => ∃ (L : ℕ) (I : S → S), StrongWitness f xStar p (s n) (units n) B L I) ?_
  · rintro n B B' hB ⟨L, I, hw⟩
    exact ⟨L, I, strongWitnessMono hw hB⟩

private theorem uniformAdmissible_of_choices (U : FreeUltrafilter)
    (choices : ℕ → Finset ℕ) (admissible : ℕ → ℕ → ℝ → Prop)
    (hne : ∀ n, (choices n).Nonempty) (hmono : ∀ n a, Monotone (admissible n a))
    (htest : ∀ a : ℕ → ℕ, (∀ n, a n ∈ choices n) →
      ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter U, admissible n (a n) B) :
    ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter U, ∀ a ∈ choices n, admissible n a B := by
  have hmax (n : ℕ) := Finset.exists_max_image (choices n)
    (fun a => leastAdmissibleWitnessConstant (admissible n a)) (hne n)
  choose a ha hbound using hmax
  obtain ⟨B, hB, hEvent⟩ := htest a ha
  obtain ⟨C, hC⟩ := exists_nat_ge B
  refine ⟨(C : ℝ), hB.trans hC, hEvent.mono ?_⟩
  intro n hn b hb
  have haC := (leastWitnessConstant_le_iff (hmono n (a n)) C).2 (hmono n (a n) hC hn)
  exact (leastWitnessConstant_le_iff (hmono n b) C).1 ((hbound n b hb).trans haC)

theorem weakWitnessUniformOfChoices : WeakWitnessUniformOfChoices := by
  intro d U f xStar p choices s hne htest
  refine uniformAdmissible_of_choices U choices
    (fun n a B => ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p (s n a) B L I) hne ?_ htest
  rintro n a B B' hB ⟨L, I, hw⟩
  exact ⟨L, I, weakWitnessMono hw hB⟩

theorem strongWitnessUniformOfChoices : StrongWitnessUniformOfChoices := by
  intro d U f xStar p choices s units hne htest
  refine uniformAdmissible_of_choices U choices
    (fun n a B => ∃ (L : ℕ) (I : S → S),
      StrongWitness f xStar p (s n a) (units n a) B L I) hne ?_ htest
  rintro n a B B' hB ⟨L, I, hw⟩
  exact ⟨L, I, strongWitnessMono hw hB⟩

end YeChenII
