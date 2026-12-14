import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Partition
import Mathlib.Data.List.Nodup
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Refinement
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Fiber
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Controlled
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Center
open Filter MeasureTheory
open scoped BigOperators Topology

namespace LocalUniformity.Partition

open PartitionSpec QuantSpec WeightMomSpec PairingSpec StateSpec FiberSpec RefinementSpec

noncomputable section

private theorem residueBounds (I : ShortInterval) (p : ℕ) (hp : 0 < p) :
    1 ≤ (p : ℤ) * gridOffset I p - ⌊I.v⌋ ∧
      (p : ℤ) * gridOffset I p - ⌊I.v⌋ ≤ p := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have h₀ := Int.emod_nonneg ⌊I.v⌋ (ne_of_gt hp')
  have h₁ := Int.emod_lt_of_pos ⌊I.v⌋ hp'
  have he := Int.emod_add_mul_ediv ⌊I.v⌋ (p : ℤ)
  rw [gridOffset, Int.floor_div_natCast, mul_add, mul_one]
  omega

/-- The positive representative of the progression after translating by
the integer part of the left endpoint. -/
private theorem translatedWindow (I : ShortInterval) (P : ℝ) (band : Finset ℕ)
    (ν : ℕ → ℝ) (hP : 0 < P) (hI : 0 < I.length) (hlaw : PrimeBandLaw P band ν) :
    ∃ T, GridsAt I P band T := by
  let r (p : ↑band) : ℤ := (p.val : ℤ) * gridOffset I p.val - ⌊I.v⌋
  have hr (p : ↑band) := residueBounds I p.val (hlaw.2 p.val p.property).1.pos
  have hrCast (p : ↑band) : ((r p).toNat : ℤ) = r p :=
    Int.toNat_of_nonneg (le_trans (by norm_num) (hr p).1)
  let T : TranslatedGrids :=
    { labels := band
      P := P
      V := I.length
      N := I.integers.card
      r := fun p => (r p).toNat
      positiveP := hP
      positiveV := hI
      prime := fun p => (hlaw.2 p.val p.property).1
      band := fun p => ⟨(hlaw.2 p.val p.property).2.1, (hlaw.2 p.val p.property).2.2.1⟩
      residue := fun p => by
        have hlo := (hr p).1
        have hhi := (hr p).2
        change 1 ≤ r p at hlo
        change r p ≤ p.val at hhi
        rw [← hrCast p] at hlo hhi
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩ }
  refine ⟨T, rfl, rfl, rfl, rfl, fun p => ?_⟩
  change ((r p).toNat : ℤ) + ⌊I.v⌋ = _
  rw [hrCast]
  exact sub_add_cancel _ _

private theorem gridWindow_iff_mem {I : ShortInterval} {P : ℝ} {band : Finset ℕ}
    {T : TranslatedGrids} (hT : GridsAt I P band T) (p : ↑T.labels) (m : ℤ) :
    gridWindow T p m ↔ m + gridOffset I p.val ∈ (I.divide p.val).integers := by
  obtain ⟨_, _, hV, hN, hr⟩ := hT
  have hp : (0 : ℝ) < p.val := by exact_mod_cast (T.prime p).pos
  have hlen : 0 < I.length := hV ▸ T.positiveV
  have hfloor : ⌊I.v⌋ ≤ ⌊I.v + I.length⌋ :=
    Int.floor_mono (le_add_of_nonneg_right hlen.le)
  have hcard : (T.N : ℤ) = ⌊I.v + I.length⌋ - ⌊I.v⌋ := by
    rw [hN, ShortInterval.integers, Int.card_Ioc_of_le _ _ hfloor]
  have hadd : I.v / (p.val : ℝ) + I.length / (p.val : ℝ) =
      (I.v + I.length) / (p.val : ℝ) := (add_div _ _ _).symm
  have he : (p.val : ℤ) * (m + gridOffset I p.val) =
      (T.r p : ℤ) + (p.val : ℤ) * m + ⌊I.v⌋ := by
    rw [mul_add, ← hr p]
    abel
  calc
    gridWindow T p m ↔ ⌊I.v⌋ < (p.val : ℤ) * (m + gridOffset I p.val) ∧
        (p.val : ℤ) * (m + gridOffset I p.val) ≤ ⌊I.v + I.length⌋ := by
      rw [he, gridWindow, hcard]
      omega
    _ ↔ m + gridOffset I p.val ∈ (I.divide p.val).integers := by
      simp only [ShortInterval.integers, ShortInterval.divide, Finset.mem_Ioc, hadd,
        Int.floor_lt, Int.le_floor, Int.cast_mul, Int.cast_natCast]
      rw [div_lt_iff₀ hp, le_div_iff₀ hp, mul_comm _ (p.val : ℝ)]

private theorem average_sum {α : Type*} [Fintype α] (I : ShortInterval)
    (W : ℤ → ℝ) (x : α → IntegerSequence) :
    I.average (fun n => ∑ i, x i n) W = ∑ i, I.average (x i) W := by
  classical
  simp only [ShortInterval.average, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_comm

private theorem weightedAverage_sum {α β : Type*} [Fintype α] (s : Finset β)
    (ν : β → ℝ) (x : α → β → ℂ) :
    weightedAverage s ν (fun p => ∑ i, x i p) = ∑ i, weightedAverage s ν (x i) := by
  classical
  simp only [weightedAverage, Finset.smul_sum]
  apply Finset.sum_comm

/-- The two pairings distribute over the union of the retained residual
arrays. All estimates of a piece use the original label law. -/
private theorem oneGrid_sum {α : Type*} [Fintype α] (I : ShortInterval) (s : Finset ℕ)
    (ν : ℕ → ℝ) (W : ℤ → ℝ) (x : α → GridArray) (C : IntegerSequence) :
    oneGrid I s ν W (fun p n => ∑ i, x i p n) C =
      ∑ i, oneGrid I s ν W (x i) C := by
  unfold oneGrid
  simp_rw [Finset.sum_mul, average_sum]
  exact weightedAverage_sum s ν _

private theorem twoGrid_sum {α : Type*} [Fintype α] (I : ShortInterval) (s : Finset ℕ)
    (ν : ℕ → ℝ) (W : ℤ → ℝ) (x : α → GridArray) (b : GridArray) :
    twoGrid I s ν W (fun p n => ∑ i, x i p n) b =
      ∑ i, twoGrid I s ν W (x i) b := by
  unfold twoGrid twoGridTerm
  simp_rw [Finset.sum_mul, average_sum, weightedAverage_sum]

private theorem atomSamples {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ) (I : ShortInterval) :
    sampleOn I '' originalAtoms F = AtomSpec.atomSet F I := by
  rw [originalAtoms, Set.image_union, Set.image_singleton]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨c, g, hc, rfl⟩, rfl⟩
    exact ⟨c, g, hc, rfl⟩
  · rintro ⟨c, g, hc, rfl⟩
    exact ⟨_, ⟨c, g, hc, rfl⟩, rfl⟩

private theorem atomHull {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ) (I : ShortInterval) :
    CenterSpec.SampleHull (originalAtoms F) I = AtomSpec.closedAtomHull F I := by
  simp only [CenterSpec.SampleHull, AtomSpec.closedAtomHull, AtomSpec.atomConvexHull, atomSamples]

private theorem oneGrid_sub (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (x y : GridArray) (C : IntegerSequence) :
    oneGrid I s ν W (fun p n => x p n - y p n) C =
      oneGrid I s ν W x C - oneGrid I s ν W y C := by
  simp only [oneGrid, weightedAverage, ShortInterval.average, Complex.real_smul,
    sub_mul, mul_sub, Finset.sum_sub_distrib, sub_div]

private theorem twoGrid_sub (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (x y b : GridArray) :
    twoGrid I s ν W (fun p n => x p n - y p n) b =
      twoGrid I s ν W x b - twoGrid I s ν W y b := by
  simp only [twoGrid, twoGridTerm, weightedAverage, ShortInterval.average, Complex.real_smul,
    sub_mul, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- The adjoint estimates for the two hull arrays pass to their difference.
The bound lets the one-grid test be detected by the same two-grid criterion. -/
private theorem adjointForDifference (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (x y : GridArray) (C : IntegerSequence) (e : ℝ)
    (hx : ‖twoGrid I s ν W (CenterSpec.liftSequence C) x -
      conjugate (oneGrid I s ν W x C)‖ ≤ e)
    (hy : ‖twoGrid I s ν W (CenterSpec.liftSequence C) y -
      conjugate (oneGrid I s ν W y C)‖ ≤ e)
    (hhermitian : PairingSpec.twoGridHermitianStatement) :
    ‖oneGrid I s ν W (fun p n => x p n - y p n) C‖ ≤
      ‖twoGrid I s ν W (fun p n => x p n - y p n) (CenterSpec.liftSequence C)‖ + 2 * e := by
  rw [oneGrid_sub, twoGrid_sub]
  let L := CenterSpec.liftSequence C
  let x₁ := oneGrid I s ν W x C
  let y₁ := oneGrid I s ν W y C
  let x₂ := twoGrid I s ν W x L
  let y₂ := twoGrid I s ν W y L
  have hconj (u v : ℂ) : ‖conjugate u - conjugate v‖ = ‖u - v‖ := by
    change ‖(starRingEnd ℂ) u - (starRingEnd ℂ) v‖ = ‖u - v‖
    rw [← map_sub]
    exact Complex.norm_conj _
  have hx' : ‖x₂ - x₁‖ ≤ e := by
    have he : conjugate x₂ = twoGrid I s ν W L x := hhermitian I s ν W x L
    rw [← hconj x₂ x₁, he]
    exact hx
  have hy' : ‖y₂ - y₁‖ ≤ e := by
    have he : conjugate y₂ = twoGrid I s ν W L y := hhermitian I s ν W y L
    rw [← hconj y₂ y₁, he]
    exact hy
  change ‖x₁ - y₁‖ ≤ ‖x₂ - y₂‖ + 2 * e
  have heq : x₁ - y₁ = (x₂ - y₂) + ((y₂ - y₁) - (x₂ - x₁)) := by abel
  calc
    ‖x₁ - y₁‖ ≤ ‖x₂ - y₂‖ + ‖(y₂ - y₁) - (x₂ - x₁)‖ := by
      rw [heq]
      exact norm_add_le _ _
    _ ≤ ‖x₂ - y₂‖ + 2 * e := by linarith [norm_sub_le (y₂ - y₁) (x₂ - x₁)]

/-- The refinement estimate is uniform over all choices of the state, test,
length and subset at a given scale. To see this apply the family version
of Lemma 6.1 to one counterexample at each bad scale. -/
private theorem uniformRefinement
    (refineState : refinementStatement.{0,0}) (k l a₀ j : ℕ) (hj : 1 ≤ j)
    (c d : ℝ) (hc : 0 < c) (hcd : c ≤ d) :
    ∃ C : ℕ, ∀ {ι : Type*} (𝓕 : Filter ι) (t h P : ι → ℝ),
      GrowthRegime 𝓕 t h P →
      ∀ᶠ i in 𝓕, ∀ D : Input.{0,0} k l,
        D.T.P = P i →
        c * (h i * (P i) ^ j) ≤ D.T.V →
        D.T.V ≤ d * (h i * (P i) ^ j) →
        D.HasLargeResidual (t i) a₀ → D.HasRefinement (t i) C := by
  classical
  obtain ⟨C, hC⟩ := refineState k l a₀ j hj c d hc hcd
  refine ⟨C, ?_⟩
  intro ι 𝓕 t h P hg
  let key := fun i => (t i, h i, P i)
  let Bad : Set (ℝ × ℝ × ℝ) := {s | ∃ D : Input k l, D.T.P = s.2.2 ∧
    c * (s.2.1 * s.2.2 ^ j) ≤ D.T.V ∧ D.T.V ≤ d * (s.2.1 * s.2.2 ^ j) ∧
      D.HasLargeResidual s.1 a₀ ∧ ¬D.HasRefinement s.1 C}
  let F := comap (Subtype.val : Bad → ℝ × ℝ × ℝ) (map key 𝓕)
  have hsub : Tendsto (Subtype.val : Bad → ℝ × ℝ × ℝ) F (map key 𝓕) := tendsto_comap
  choose D hPrime hV₁ hV₂ hRes hFail using fun s : Bad => s.property
  have ht : Tendsto (fun s : Bad => s.val.1) F atTop :=
    (show Tendsto (fun s : ℝ × ℝ × ℝ => s.1) (map key 𝓕) atTop from
      tendsto_map'_iff.mpr hg.1).comp hsub
  have hpos : ∀ᶠ s : Bad in F, 1 < s.val.2.1 ∧ 1 < (D s).T.P := by
    simp_rw [hPrime]
    exact hsub.eventually (show ∀ᶠ s in map key 𝓕, 1 < s.2.1 ∧ 1 < s.2.2 from
      eventually_map.mpr hg.2.1)
  have hlog : Tendsto
      (fun s : Bad => Real.log (Real.log s.val.2.1) / (Real.log s.val.1) ^ (2 : ℕ))
      F (𝓝 1) :=
    (show Tendsto (fun s : ℝ × ℝ × ℝ =>
        Real.log (Real.log s.2.1) / (Real.log s.1) ^ (2 : ℕ)) (map key 𝓕) (𝓝 1) from
      tendsto_map'_iff.mpr hg.2.2.1).comp hsub
  obtain ⟨K, hK, hLogP⟩ := hg.2.2.2
  have hlogP : ∀ᶠ s : Bad in F,
      |Real.log (Real.log (D s).T.P) - s.val.1| ≤ K * (Real.sqrt s.val.1 + 1) := by
    simp_rw [hPrime]
    exact hsub.eventually (show ∀ᶠ s in map key 𝓕,
      |Real.log (Real.log s.2.2) - s.1| ≤ K * (Real.sqrt s.1 + 1) from
      eventually_map.mpr hLogP)
  have hout := hC F (fun s => s.val.1) (fun s => s.val.2.1) D
    ⟨ht, hpos, hlog, K, hK, hlogP⟩
    (Eventually.of_forall fun s => by rw [hPrime]; exact ⟨hV₁ s, hV₂ s⟩)
    (Eventually.of_forall hRes)
  have hEmpty : (∅ : Set Bad) ∈ F :=
    hout.mono fun s hs => hFail s hs
  have hgood : Badᶜ ∈ map key 𝓕 := by
    rw [mem_comap_iff_compl] at hEmpty
    simpa only [Set.compl_empty, Set.image_univ, Subtype.range_val] using hEmpty
  filter_upwards [eventually_map.mp hgood] with i hi D hP hl hu hr
  exact Classical.byContradiction fun hFalse =>
    hi ⟨D, hP, hl, hu, hr, hFalse⟩

private def restrictedLabel {T : TranslatedGrids} {S U : Finset ↑T.labels}
    (hUS : U ⊆ S) (p : ↑(restrictGrids T U).labels) : ↑(restrictGrids T S).labels :=
  ⟨p.val, by
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp p.property
    exact Finset.mem_image.mpr ⟨q, hUS hq, he⟩⟩

/-- Restrict the state itself to a smaller set of labels, with the quotient
polynomial, rational subgroup, bounds and denominator kept throughout. -/
private def restrictFamily {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {T : TranslatedGrids} {S U : Finset ↑T.labels}
    {a : ℕ → IntegerSequence} {Q : ℕ} (hUS : U ⊆ S)
    (A : Family (restrictGrids T S) B F (fun p => a p.val) Q) :
    Family (restrictGrids T U) B F (fun p => a p.val) Q where
  model := A.model
  K := A.K
  normal := A.normal
  rationalK := A.rationalK
  heightK := A.heightK
  c p := A.c (restrictedLabel hUS p)
  scalarBound p := A.scalarBound (restrictedLabel hUS p)
  E p := A.E (restrictedLabel hUS p)
  γ p := A.γ (restrictedLabel hUS p)
  h p := A.h (restrictedLabel hUS p)
  β := A.β
  adaptedβ := A.adaptedβ
  projects p := A.projects (restrictedLabel hUS p)
  smooth p := A.smooth (restrictedLabel hUS p)
  denominator := A.denominator
  denominator_pos := A.denominator_pos
  denominator_bound := A.denominator_bound
  rationalγ p := A.rationalγ (restrictedLabel hUS p)
  represents p := A.represents (restrictedLabel hUS p)

/-- The same lattice cover works on all remainders of an entering set. -/
private def restrictCover {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {T : TranslatedGrids} {S U : Finset ↑T.labels}
    {a : ℕ → IntegerSequence} {Q : ℕ} {hUS : U ⊆ S}
    {A : Family (restrictGrids T S) B F (fun p => a p.val) Q} (L : Cover A) :
    Cover (restrictFamily hUS A) where
  star := L.star
  plus := L.plus
  starLattice := L.starLattice
  star_le := L.star_le
  le_plus := L.le_plus
  normal := L.normal
  period := L.period
  period_pos := L.period_pos
  samples p := L.samples (restrictedLabel hUS p)
  periodic p := L.periodic (restrictedLabel hUS p)
  modulus := L.modulus
  modulus_pos := L.modulus_pos
  code p := L.code (restrictedLabel hUS p)
  decode := L.decode
  decode_code p := L.decode_code (restrictedLabel hUS p)

/-- A piece before or after finalization. In the extraction loop its data
restrict to a remainder without increasing any height or changing its Haar
average on the retained rows. -/
private def restrictPiece {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {I : ShortInterval} {T : TranslatedGrids}
    {a : GridArray} (D : Piece I T B F a) {U : Finset ↑T.labels} (hU : U ⊆ D.labels) :
    Piece I T B F a := by
  let A := restrictFamily (a := fun p m => a p (m + gridOffset I p)) hU D.state
  let L : Cover A := restrictCover (hUS := hU) D.cover
  exact ⟨U, D.bound, A, L, D.haar, D.haar_probability⟩

private theorem restrictPiece_residual {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {I : ShortInterval} {T : TranslatedGrids}
    {a : GridArray} (D : Piece I T B F a) {U : Finset ↑T.labels} (hU : U ⊆ D.labels)
    (p : ℕ) (m : ℤ) :
    (restrictPiece D hU).residual p m =
      if p ∈ (restrictGrids T U).labels then D.residual p m else 0 := by
  unfold Piece.residual
  by_cases hp : p ∈ (restrictGrids T U).labels
  · rw [dite_eq_left (show p ∈ (restrictGrids T (restrictPiece D hU).labels).labels from hp),
      ite_eq_left hp]
    have hp' : p ∈ (restrictGrids T D.labels).labels :=
      (restrictedLabel hU ⟨p, hp⟩).property
    rw [dite_eq_left hp']
    rfl
  · rw [dite_eq_right (show p ∉ (restrictGrids T (restrictPiece D hU).labels).labels from hp),
      ite_eq_right hp]

/-- A measurable exceptional set for a pointwise majorant given only with
Bochner integrability. The measurable hull retains the outer-measure bound. -/
private theorem excludeLargeMajorant {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) (hfinite : m s ≠ ⊤)
    {e : Ω → ℝ} (he : IntegrableOn e s m) (hpos : ∀ x, 0 ≤ e x)
    {η M : ℝ} (hη : 0 < η) (hM : (∫ x in s, e x ∂m) ≤ η * M) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ bad ⊆ s ∧ m bad ≤ ENNReal.ofReal M ∧
      ∀ x ∈ s, x ∉ bad → e x < η := by
  let S : Set Ω := {x | η ≤ e x}
  let m' := m.restrict s
  let U := toMeasurable m' S
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  have hSU : S ⊆ U := subset_toMeasurable _ _
  have ht : m' S ≠ ⊤ := by
    have h : m' S ≤ m s := by
      calc
        m' S ≤ m' Set.univ := measure_mono (Set.subset_univ S)
        _ = m s := by simp [m']
    exact ne_top_of_le_ne_top hfinite h
  have hmarkov : η * (m' S).toReal ≤ η * M :=
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all m' hpos) he η).trans hM
  have hle : m' S ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal ht]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_iff_right₀ hη).mp hmarkov)
  refine ⟨U ∩ s, hU.inter hs, Set.inter_subset_right, ?_, ?_⟩
  · rw [← Measure.restrict_apply hU]
    change m' U ≤ _
    rw [measure_toMeasurable]
    exact hle
  · intro x hx hbad
    exact lt_of_not_ge fun h => hbad ⟨hSU h, hx⟩

/-- Equality of the raw samples in the translated interval and in the
physical prime grid. -/
private theorem gridSamples_iff_window (T : TranslatedGrids) (p : ↑T.labels) (m : ℤ) :
    m ∈ VerticalSpec.gridSamples T p ↔ gridWindow T p m := by
  classical
  simp only [VerticalSpec.gridSamples, Finset.mem_filter, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  obtain ⟨hlo, hhi⟩ := h
  have hp : 1 ≤ (p.val : ℤ) := by exact_mod_cast (T.prime p).one_lt.le
  have hr₀ : 1 ≤ (T.r p : ℤ) := by exact_mod_cast (T.residue p).1
  have hr₁ : (T.r p : ℤ) ≤ p.val := by exact_mod_cast (T.residue p).2
  have hm : 0 ≤ m := by
    by_contra! h
    have hpm := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (show 0 ≤ (p.val : ℤ) by omega)
    simp only [mul_neg, mul_one] at hpm
    omega
  have hpm := mul_le_mul_of_nonneg_right hp hm
  simp only [one_mul] at hpm
  exact ⟨hm, by omega⟩

private theorem GridsAt.restrict {I : ShortInterval} {P : ℝ} {band : Finset ℕ}
    {T : TranslatedGrids} (hT : GridsAt I P band T) (S : Finset ↑T.labels) :
    GridsAt I P (restrictGrids T S).labels (restrictGrids T S) :=
  ⟨rfl, hT.2.1, hT.2.2.1, hT.2.2.2.1, fun p => hT.2.2.2.2 (originalLabel p)⟩

private theorem pieceResidual_eq_unweighted {G G' : NilpotentLieGroup.{0,0}} {k d l : ℕ}
    {X : FilteredNilmanifold G k} {X' : FilteredNilmanifold G' l}
    {I : ShortInterval} {P : ℝ} {band : Finset ℕ} {T : TranslatedGrids}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ} {a : GridArray}
    (hT : GridsAt I P band T) (ν : ℕ → ℝ) (D : Piece I T B F a)
    (Φ : X'.Quotient → ℂ) (g' : X'.AdaptedPolynomial) (C : IntegerSequence)
    (hC : ∀ n : ℤ, C (⌊I.v⌋ + n) = AtomSpec.nilsequence Φ g' n) :
    oneGrid I band ν (fun _ => 1) D.residual C =
      VerticalSpec.residualPairing D.state D.cover D.haar ν Φ g' := by
  classical
  let T' := restrictGrids T D.labels
  have hT' : GridsAt I P T'.labels T' := GridsAt.restrict hT D.labels
  have hsub : T'.labels ⊆ band := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact hT.1 ▸ q.property
  unfold oneGrid weightedAverage VerticalSpec.residualPairing
  rw [← Finset.sum_subset hsub (f := fun p => ν p • (I.divide p).average
      (fun n => D.residual p n * conjugate (C ((p : ℤ) * n))) (fun _ => 1)) (by
      intro p _ hp
      simp [ShortInterval.average, Piece.residual, T', hp])]
  rw [Finset.sum_subtype T'.labels (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro p _
  have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast (T'.prime p).ne_zero
  have hv : (I.length : ℂ) ≠ 0 := by
    exact_mod_cast (hT'.2.2.1 ▸ T'.positiveV).ne'
  have heq (m : ℤ) : (p.val : ℤ) * (m + gridOffset I p.val) =
      ⌊I.v⌋ + ((T'.r p : ℤ) + (p.val : ℤ) * m) := by
    rw [mul_add, ← hT'.2.2.2.2 p]
    abel
  have hsum :
      (∑ n ∈ (I.divide p.val).integers, D.residual p.val n * conjugate (C ((p.val : ℤ) * n))) =
        ∑ m ∈ VerticalSpec.gridSamples T' p,
          (a p.val (m + gridOffset I p.val) -
            averagedAtom D.state D.cover.star D.cover.plus D.cover.samples D.haar p m) *
          conjugate (Φ (QuotientGroup.mk
            (FilteredLieGroup.AdaptedPolynomial.eval g' (gridSubstitution T' p m)))) := by
    apply Eq.symm
    refine Finset.sum_bij' (fun m _ => m + gridOffset I p.val)
      (fun n _ => n - gridOffset I p.val) ?_ ?_ (by simp) (by simp) ?_
    · intro m hm
      exact (gridWindow_iff_mem hT' p m).mp ((gridSamples_iff_window T' p m).mp hm)
    · intro n hn
      exact (gridSamples_iff_window T' p _).mpr
        ((gridWindow_iff_mem hT' p _).mpr (by simpa using hn))
    · intro m _
      rw [heq, hC]
      simp only [Piece.residual, add_sub_cancel_right]
      simp [AtomSpec.nilsequence, gridSubstitution, Int.cast_add, Int.cast_mul]
  have hcast : ((I.divide p.val).length : ℂ) = (I.length : ℂ) / (p.val : ℂ) := by
    simp [ShortInterval.divide, Complex.ofReal_div]
  have hlen : (restrictGrids T D.labels).V = I.length := hT'.2.2.1
  simp only [ShortInterval.average, Complex.ofReal_one, one_mul, Complex.real_smul,
    hcast, hlen, hsum, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp
  rfl

private theorem uniquePieceOfCount {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    {Final : Finset α → Type*} (L : List (Sigma Final)) (p : α)
    (h : (L.flatMap (fun D => D.1.toList)).count p = 1) :
    ∃! i : Fin L.length, p ∈ (L.get i).1 := by
  classical
  have hcnt (S : Finset α) : S.toList.count p = if p ∈ S then 1 else 0 := by
    by_cases hp : p ∈ S
    · simp [hp, List.count_eq_one_of_mem (Finset.nodup_toList S) (Finset.mem_toList.mpr hp)]
    · simp [hp, List.count_eq_zero_of_not_mem (Finset.mem_toList.not.mpr hp)]
  have hsum : (∑ i : Fin L.length, if p ∈ (L.get i).1 then (1 : ℕ) else 0) = 1 := by
    rw [List.count_flatMap] at h
    rw [← List.ofFn_get L, List.map_ofFn, List.sum_ofFn] at h
    simpa only [Function.comp_apply, hcnt] using h
  rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one] at hsum
  obtain ⟨j, hj⟩ := hsum
  have hj' (i : Fin L.length) : p ∈ (L.get i).1 ↔ i = j := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      using (Finset.ext_iff.mp hj i)
  exact ⟨j, (hj' j).mpr rfl, fun i hi => (hj' i).mp hi⟩

private theorem originalAtoms_affine {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} {F : X.Quotient → ℂ}
    (affine : WordSpec.affineStatement.{0,0}) {C : IntegerSequence}
    (hC : C ∈ originalAtoms F) (a b : ℤ) :
    (fun n => C (a * n + b)) ∈ originalAtoms F := by
  rcases hC with h | ⟨c, g, hc, rfl⟩
  · rw [Set.mem_singleton_iff.mp h]
    exact Or.inl rfl
  · obtain ⟨g', hg'⟩ := affine G k X.toFilteredLieGroup a b g.eval ⟨g, rfl⟩
    right
    refine ⟨c, g', hc, ?_⟩
    funext n
    simp only [AtomSpec.nilsequence, hg', Int.cast_add, Int.cast_mul]

/-- Affine reindexing on a subset of the samples preserves the closed
convex hull, since it sends each original atom to an original atom. -/
private theorem inHull_affine {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} {F : X.Quotient → ℂ}
    (affine : WordSpec.affineStatement.{0,0}) {I J : ShortInterval}
    (a b : ℤ) (h : ∀ n ∈ J.integers, a * n + b ∈ I.integers)
    {C : IntegerSequence} (hC : CenterSpec.InHull (originalAtoms F) I C) :
    CenterSpec.InHull (originalAtoms F) J (fun n => C (a * n + b)) := by
  let P : IntervalSample I →ₗ[ℝ] IntervalSample J :=
    { toFun := fun v n => v ⟨a * n.val + b, h n.val n.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hP : Continuous P := continuous_pi fun n => continuous_apply _
  let K := CenterSpec.SampleHull (originalAtoms F) J
  have hclosed : IsClosed (P ⁻¹' K) := isClosed_closure.preimage hP
  have hconv : Convex ℝ (P ⁻¹' K) := (convex_convexHull ℝ _).closure.linear_preimage P
  change sampleOn I C ∈ P ⁻¹' K
  apply closure_minimal _ hclosed hC
  apply convexHull_min _ hconv
  rintro _ ⟨A, hA, rfl⟩
  apply subset_closure
  apply subset_convexHull ℝ
  exact ⟨_, originalAtoms_affine affine hA a b, rfl⟩

private theorem originalAtom_inHull {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} {F : X.Quotient → ℂ} (I : ShortInterval)
    {C : IntegerSequence} (hC : C ∈ originalAtoms F) :
    CenterSpec.InHull (originalAtoms F) I C :=
  subset_closure (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hC))

private def HasAtomRows {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ)
    (I : ShortInterval) (band : Finset ℕ) (a : GridArray) : Prop :=
  ∀ p ∈ band, ∃ C ∈ originalAtoms F, sampleOn (I.divide p) (a p) = sampleOn (I.divide p) C

/-- Away from the adjoint error event, failure of either original-atom
test is detected by an unweighted controlled test. -/
private theorem detectEitherTest {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} {F : X.Quotient → ℂ}
    (affine : WordSpec.affineStatement.{0,0}) (hermitian : twoGridHermitianStatement)
    (I : ShortInterval) (band : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (x y : GridArray)
    (hx : CenterSpec.InGridHull (originalAtoms F) I band x)
    (hy : CenterSpec.InGridHull (originalAtoms F) I band y)
    (e ρ ε η : ℝ) (hGap : ρ + 2 * e ≤ ε) (he : 0 ≤ e)
    (hAdjoint : ∀ C ∈ originalAtoms F, ∀ u, CenterSpec.InGridHull (originalAtoms F) I band u →
      ‖twoGrid I band ν W (CenterSpec.liftSequence C) u -
        conjugate (oneGrid I band ν W u C)‖ ≤ e)
    (Test : IntegerSequence → Prop)
    (detect : ∀ r b, CenterSpec.InGridDifference (originalAtoms F) I band r →
      HasAtomRows F I band b → ρ ≤ ‖twoGrid I band ν W r b‖ →
      ∃ C, Test C ∧ η ≤ ‖oneGrid I band ν (fun _ => 1) r C‖) :
    let r : GridArray := fun p m => x p m - y p m
    ((∀ C ∈ originalAtoms F, ‖oneGrid I band ν W r C‖ ≤ ε) ∧
      (∀ b, HasAtomRows F I band b → ‖twoGrid I band ν W r b‖ ≤ ε)) ∨
      ∃ C, Test C ∧ η ≤ ‖oneGrid I band ν (fun _ => 1) r C‖ := by
  classical
  let r : GridArray := fun p m => x p m - y p m
  have hr : CenterSpec.InGridDifference (originalAtoms F) I band r := by
    intro p hp
    exact ⟨_, hx p hp, _, hy p hp, rfl⟩
  by_cases hB : ∀ b, HasAtomRows F I band b → ‖twoGrid I band ν W r b‖ < ρ
  · left
    refine ⟨?_, fun b hb => (hB b hb).le.trans (by linarith)⟩
    intro C hC
    have hL : HasAtomRows F I band (CenterSpec.liftSequence C) := by
      intro p _
      exact ⟨_, originalAtoms_affine affine hC (p : ℤ) 0, by
        funext n
        simp [sampleOn, CenterSpec.liftSequence]⟩
    have h := adjointForDifference I band ν W x y C e
      (hAdjoint C hC x hx) (hAdjoint C hC y hy) hermitian
    exact h.trans ((add_le_add (hB _ hL).le le_rfl).trans hGap)
  · obtain ⟨b, hb, h⟩ : ∃ b, HasAtomRows F I band b ∧ ρ ≤ ‖twoGrid I band ν W r b‖ := by
      apply Classical.byContradiction
      intro hall
      exact hB fun b hb => lt_of_not_ge fun ht => hall ⟨b, hb, ht⟩
    exact Or.inr (detect r b hr hb h)

/-- A masked piece residual is a difference of array entries in the original
closed hulls. The exact fibre extension supplies the average on its physical
grid after the fixed integer translation. -/
private theorem pieceHullDifference {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {I : ShortInterval} {P : ℝ} {band : Finset ℕ}
    {T : TranslatedGrids} {a : GridArray}
    (extend : FiberSpec.extensionStatement.{0,0})
    (affine : WordSpec.affineStatement.{0,0})
    (hT : GridsAt I P band T) (hFc : Continuous F) (hF : ∀ w, ‖F w‖ ≤ 1)
    (D : Piece I T B F a) (hperiod : (D.cover.period : ℝ) < T.P)
    (ha : HasAtomRows F I band a) :
    ∃ x y, CenterSpec.InGridHull (originalAtoms F) I band x ∧
      CenterSpec.InGridHull (originalAtoms F) I band y ∧
      D.residual = fun p m => x p m - y p m := by
  classical
  let T' := restrictGrids T D.labels
  have hT' := GridsAt.restrict hT D.labels
  obtain ⟨haar, lift, b, hhaar, _, _, _, hext, heval⟩ :=
    extend hFc hF D.state D.cover hperiod
  have hEq : haar = D.haar :=
    D.haar_probability.2 _ hhaar.1
  subst haar
  let x : GridArray := fun p m => if p ∈ T'.labels then a p m else 0
  let y : GridArray := fun p m => if hp : p ∈ T'.labels then
    averagedAtom D.state D.cover.star D.cover.plus D.cover.samples D.haar ⟨p, hp⟩
      (m - gridOffset I p)
    else 0
  have hzero (J : ShortInterval) : CenterSpec.InHull (originalAtoms F) J (fun _ => 0) :=
    originalAtom_inHull J (Or.inl (by funext n; rfl))
  refine ⟨x, y, ?_, ?_, ?_⟩
  · intro p hp
    by_cases h : p ∈ T'.labels
    · obtain ⟨C, hC, hsample⟩ := ha p hp
      simpa only [x, ite_eq_left h, CenterSpec.InHull, hsample] using originalAtom_inHull (I.divide p) hC
    · simpa only [x, ite_eq_right h] using hzero (I.divide p)
  · intro p hp
    by_cases h : p ∈ T'.labels
    · let u : ↑T'.labels := ⟨p, h⟩
      have hEq (n : ℤ) : (p : ℤ) * n + (-⌊I.v⌋) =
          (T'.r u : ℤ) + (p : ℤ) * (n - gridOffset I p) := by
        rw [mul_sub, show (p : ℤ) * gridOffset I p = (T'.r u : ℤ) + ⌊I.v⌋ from
          (hT'.2.2.2.2 u).symm]
        abel
      have hfull : ∀ n ∈ (I.divide p).integers, (p : ℤ) * n + (-⌊I.v⌋) ∈
          (fullWindow T').integers := by
        intro n hn
        have hw : gridWindow T' u (n - gridOffset I p) :=
          (gridWindow_iff_mem hT' u _).mpr (by simpa [u] using hn)
        rw [hEq]
        simpa [fullWindow, ShortInterval.integers, gridWindow, Finset.mem_Ioc,
          Int.lt_iff_add_one_le] using hw
      have hExt : CenterSpec.InHull (originalAtoms F) (fullWindow T')
          (FiberSpec.extension D.state D.cover D.haar lift b u) := by
        simpa only [CenterSpec.InHull, atomHull] using hext u
      have he := inHull_affine affine (p : ℤ) (-⌊I.v⌋) hfull hExt
      have hsamp : sampleOn (I.divide p) (y p) = sampleOn (I.divide p)
          (fun n => FiberSpec.extension D.state D.cover D.haar lift b u ((p : ℤ) * n + (-⌊I.v⌋))) := by
        funext n
        simp only [sampleOn, y, dite_eq_left h]
        rw [hEq]
        exact (heval u _).symm
      simpa only [CenterSpec.InHull, hsamp] using he
    · simpa only [y, dite_eq_right h] using hzero (I.divide p)
  · funext p m
    by_cases h : p ∈ T'.labels <;> simp [Piece.residual, x, y, T', h]

/-- Reindex identical progressions without changing the state. -/
private def reindexFamily {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {T U : TranslatedGrids}
    {a : ℕ → IntegerSequence} {Q : ℕ}
    (f : ↑U.labels → ↑T.labels) (hval : ∀ p, (f p).val = p.val)
    (hP : U.P = T.P) (hV : U.V = T.V) (hN : U.N = T.N) (hr : ∀ p, U.r p = T.r (f p))
    (A : Family T B F (fun p => a p.val) Q) :
    Family U B F (fun p => a p.val) Q where
  model := A.model
  K := A.K
  normal := A.normal
  rationalK := A.rationalK
  heightK := A.heightK
  c p := A.c (f p)
  scalarBound p := A.scalarBound (f p)
  E p := A.E (f p)
  γ p := A.γ (f p)
  h p := A.h (f p)
  β := A.β
  adaptedβ := A.adaptedβ
  projects p m := by simpa only [gridSubstitution, hval, hr] using A.projects (f p) m
  smooth p := by simpa only [hV, hP] using A.smooth (f p)
  denominator := A.denominator
  denominator_pos := A.denominator_pos
  denominator_bound := A.denominator_bound
  rationalγ p := A.rationalγ (f p)
  represents p m hm := by
    have hp : gridWindow T (f p) m := by
      simpa only [gridWindow, hval, ← hN, ← hr] using hm
    simpa only [hval] using A.represents (f p) m hp

/-- Lemma 6.1 labels the child inside the parent. This transports its state
to the child's labels inside the full band, which remains fixed. -/
private theorem flattenChild {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {T : TranslatedGrids} {a : ℕ → IntegerSequence}
    {S : Finset ↑T.labels} {Q : ℕ}
    (A : Family (restrictGrids T S) B F (fun p => a p.val) Q)
    (U : Finset ↑(restrictGrids T S).labels) (R : ℕ)
    (A' : Family (restrictGrids (restrictGrids T S) U) B F (fun p => a p.val) R)
    (hdrop : subgroupDimension A'.K < subgroupDimension A.K) :
    ∃ V ⊆ S, V.card = U.card ∧
      ∃ D : Family (restrictGrids T V) B F (fun p => a p.val) R,
        subgroupDimension D.K < subgroupDimension A.K := by
  let e : ↑(restrictGrids T S).labels ↪ ↑T.labels :=
    ⟨originalLabel, fun p q h => Subtype.ext (congrArg (fun z : ↑T.labels => z.val) h)⟩
  let V := U.map e
  have hVS : V ⊆ S := by
    intro p hp
    obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hp
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp q.property
    have : z = p := Subtype.ext (he.trans (congrArg Subtype.val hq))
    exact this ▸ hz
  let f (p : ↑(restrictGrids T V).labels) : ↑(restrictGrids (restrictGrids T S) U).labels :=
    ⟨p.val, by
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp p.property
      obtain ⟨q, hq, he'⟩ := Finset.mem_map.mp hz
      exact Finset.mem_image.mpr ⟨q, hq, (congrArg Subtype.val he').trans he⟩⟩
  let D := reindexFamily f (fun _ => rfl) rfl rfl rfl (fun _ => rfl) A'
  exact ⟨V, hVS, Finset.card_map _, D, hdrop⟩

private structure FinalPiece {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {I : ShortInterval} {T : TranslatedGrids}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ} {a : GridArray}
    (band : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (Q : ℝ) (S : Finset ↑T.labels) where
  piece : Piece I T B F a
  labels_eq : piece.labels = S
  state_bound : (piece.bound : ℝ) ≤ Q
  period_bound : (piece.cover.period : ℝ) ≤ Q
  modulus_bound : (((piece.cover.modulus ^ (d * (k + 1))) : ℕ) : ℝ) ≤ Q
  error : ℝ
  oneGrid_bound : ∀ C ∈ originalAtoms F, ‖oneGrid I band ν W piece.residual C‖ ≤ error
  twoGrid_bound : ∀ b, HasAtomRows F I band b → ‖twoGrid I band ν W piece.residual b‖ ≤ error

private theorem assembleFinalPieces {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {I : ShortInterval} {P : ℝ} {T : TranslatedGrids}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ} {a : GridArray}
    {band : Finset ℕ} {ν : ℕ → ℝ} {W : ℤ → ℝ} {Q δ : ℝ} (hT : GridsAt I P band T)
    (L : List (Sigma (FinalPiece (I := I) (T := T) (B := B) (F := F) (a := a) band ν W Q)))
    (hL : (L.length : ℝ) ≤ Q) (he : (L.map fun D => D.2.error).sum ≤ δ)
    (hne : ∀ D ∈ L, D.1.Nonempty)
    (hcount : ∀ p : ↑T.labels, (L.flatMap (fun D => D.1.toList)).count p = 1) :
    HasPartition I P band ν W B F a Q δ := by
  classical
  let m := L.length
  let D : Fin m → Piece I T B F a := fun i => (L.get i).2.piece
  have hlabels (i : Fin m) : (D i).labels = (L.get i).1 := (L.get i).2.labels_eq
  refine ⟨T, hT, m, D, hL, ?_, ?_, ?_, ?_⟩
  · intro p
    simpa only [hlabels] using uniquePieceOfCount L p (hcount p)
  · intro i
    refine ⟨?_, (L.get i).2.state_bound, (L.get i).2.period_bound, (L.get i).2.modulus_bound⟩
    rw [hlabels]
    exact hne _ (List.get_mem L i)
  · intro C hC
    rw [oneGrid_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      (L.get i).2.oneGrid_bound C hC).trans ?_)
    rw [← List.ofFn_get L, List.map_ofFn, List.sum_ofFn] at he
    exact he
  · intro b hb
    rw [twoGrid_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      (L.get i).2.twoGrid_bound b hb).trans ?_)
    rw [← List.ofFn_get L, List.map_ofFn, List.sum_ofFn] at he
    exact he

/-- Start on the entire band with the translated original atoms, including
zero rows. The source's trivial initial decorations are kept. -/
private theorem initialFamilyOnBand {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {I : ShortInterval} {P : ℝ} {band : Finset ℕ}
    {T : TranslatedGrids} {a : GridArray}
    (initial : StateSpec.initialStatement.{0,0})
    (affine : WordSpec.affineStatement.{0,0}) (hzero : G.exp 0 = 1)
    (hT : GridsAt I P band T) (ha : HasAtomRows F I band a) :
    let U := restrictGrids T Finset.univ
    ∃ A : Family U B F (fun p m => a p.val (m + gridOffset I p.val)) 1,
      A.model.incl.range = ⊤ ∧ A.K = ⊤ ∧
      (∀ i, (A.model.Y.layer i).map A.model.incl = X.layer i) ∧
      (∀ p t, FilteredLieGroup.AdaptedPolynomial.eval (A.E p) t = 1) ∧
      (∀ p t, FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) t = 1) := by
  classical
  let U := restrictGrids T Finset.univ
  have hU := GridsAt.restrict hT Finset.univ
  let zeroPoly : X.AdaptedPolynomial :=
    ⟨fun _ => 0, fun i => by
      change G.exp 0 ∈ X.layer i
      rw [hzero]
      exact (X.layer i).one_mem⟩
  have hr (p : ↑U.labels) : ∃ (c : ℂ) (g : X.AdaptedPolynomial),
      ‖c‖ ≤ 1 ∧ ∀ m, gridWindow U p m →
        a p.val (m + gridOffset I p.val) = c * AtomSpec.nilsequence F g m := by
    have hp : p.val ∈ band := hT.1 ▸ (originalLabel p).property
    obtain ⟨C, hC, hsamp⟩ := ha p.val hp
    have heq (m : ℤ) (hm : gridWindow U p m) :
        a p.val (m + gridOffset I p.val) = C (m + gridOffset I p.val) :=
      congrFun hsamp ⟨_, (gridWindow_iff_mem hU p m).mp hm⟩
    rcases hC with h | ⟨c, g, hc, rfl⟩
    · refine ⟨0, zeroPoly, by simp, fun m hm => ?_⟩
      rw [heq m hm, Set.mem_singleton_iff.mp h, zero_mul]
      rfl
    · obtain ⟨g', hg'⟩ := affine G k X.toFilteredLieGroup 1 (gridOffset I p.val) g.eval ⟨g, rfl⟩
      refine ⟨c, g', hc, fun m hm => ?_⟩
      rw [heq m hm]
      simp only [AtomSpec.nilsequence, hg', Int.cast_add, one_mul]
  choose c g hc ha' using hr
  exact initial U B F _ 1 le_rfl c g hc ha'

universe w
open InvSizeSpec

private theorem entryHeightMono {x R M : ℝ} (h : R ≤ M)
    (hx : RationalEntryHeightAtMost x R) : RationalEntryHeightAtMost x M := by
  obtain ⟨r, hr, hb⟩ := hx
  exact ⟨r, hr, hb.trans h⟩

set_option linter.style.haveILetI false in
private theorem boundedCover (s k : ℕ) :
    ∃ e : ℕ, ∀ {G : NilpotentLieGroup.{0,0}} {d Q₀ M : ℕ} {X : FilteredNilmanifold G k}
      {B : AdaptedIntegralBasis X d} {T : TranslatedGrids} {F : X.Quotient → ℂ}
      {a : ↑T.labels → IntegerSequence},
      G.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ∀ A : Family T B F a Q₀,
      let H := GridsSpec.budget d (M * A.denominator) e
      ∃ L : Cover A, L.period ≤ H ∧ L.modulus ^ (d * (k + 1)) ≤ H ∧
        ∃ outer inner : ℕ, outer ≤ H ∧ inner ≤ H ∧
          GridsSpec.HasLogarithmicGrids B.basis L.star outer inner := by
  classical
  obtain ⟨c, hcover⟩ := NormalSublattice.cover.{0,0} s k
  obtain ⟨g, hgrids⟩ := Grids.ambientGrids.{0,0} s k
  refine ⟨c + g + 3, ?_⟩
  intro G d Q₀ M X B T F a hnil hM hB A
  have hid (i j : Fin d) : RationalEntryHeightAtMost (B.basis.repr (B.basis i) j) M := by
    by_cases h : i = j
    · subst j
      exact ⟨1, by simp, by simpa [rationalHeight] using (show (1 : ℝ) ≤ M by exact_mod_cast hM)⟩
    · exact ⟨0, by simp [Ne.symm h], by simpa [rationalHeight] using (show (1 : ℝ) ≤ M by exact_mod_cast hM)⟩
  obtain ⟨Y, U, BY, BU, _, _, hY, hU, hnormal, hfin, hden, hchange, _, _, _,
      hBY, _, _, hperiod, hperiodic, _, m, hm, hmod, _, decode, hdecode⟩ :=
    hcover G d M X B B.basis hnil hM hB hid A.denominator A.denominator_pos
  let M₀ := M * A.denominator
  let H₀ := GridsSpec.budget d M₀ c
  let H₁ := GridsSpec.budget d H₀ g
  have h₀ : 1 ≤ M₀ := Nat.mul_pos hM A.denominator_pos
  have h₁ : 1 ≤ H₀ := h₀.trans (GridsInducedCoordinates.inputHeight_le_budget h₀)
  have h₂ : 1 ≤ H₁ := h₁.trans (GridsInducedCoordinates.inputHeight_le_budget h₁)
  have hH : H₀ ≤ H₁ := GridsInducedCoordinates.inputHeight_le_budget h₁
  have hFinal : GridsSpec.budget d H₁ 1 ≤ GridsSpec.budget d M₀ (c + g + 3) := by
    have hcomp := GridsInducedCoordinates.iteratedBudget_comp (d := d) (C := g) (D := 1) h₁
    exact hcomp.trans (by simpa [Nat.add_assoc] using
      GridsInducedCoordinates.iteratedBudget_comp (d := d) (C := c) (D := g + 2) h₀)
  obtain ⟨inner, outer, hi, ho, hGrid, _⟩ := hgrids G d H₀ Y BY hnil h₁ hBY
  let L := BY.basis.equivFun.symm.trans B.basis.equivFun
  have hHeight : (H₀ : ℝ) ≤ H₁ := by exact_mod_cast hH
  have hsingle (b : Module.Basis (Fin d) ℝ G.Algebra) (j : Fin d) :
      b.equivFun.symm (Pi.single j 1) = b j := by
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext i
    simp [Pi.single_apply, eq_comm]
  have hL (i j : Fin d) : RationalEntryHeightAtMost
      (L.toLinearMap (Pi.single j 1) i) H₁ :=
    entryHeightMono hHeight (by
      simpa [L, hsingle] using hchange.1 j i)
  have hJ (i j : Fin d) : RationalEntryHeightAtMost
      (L.symm.toLinearMap (Pi.single j 1) i) H₁ :=
    entryHeightMono hHeight (by
      simpa [L, hsingle] using hchange.2 j i)
  obtain ⟨q, r, hq, hr, hqr⟩ := GridsInducedCoordinates.logarithmicGrids_map
    BY.basis B.basis Y.lattice (MonoidHom.id G.G) L.toLinearMap L.symm.toLinearMap
    L.apply_symm_apply h₂ le_rfl hi ho hL hJ (by
      intro x
      simp [L, GridsInducedCoordinatesSpec.expCoords]) hGrid
  have hSamples (p : ↑T.labels) (n : ℤ) : FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) n ∈ U.lattice := by
    let x := ∑ j : Fin (k + 1), (n : ℝ) ^ (j : ℕ) • (A.γ p).coefficient j
    have hx : B.basis.equivFun x ∈ GridsSpec.DenominatorGrid d A.denominator := by
      intro i
      choose z hz using fun j => A.rationalγ p j i
      refine ⟨∑ j : Fin (k + 1), n ^ (j : ℕ) * z j, ?_⟩
      simp only [x, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Module.Basis.equivFun_apply, hz, Int.cast_sum, Int.cast_mul, Int.cast_pow,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [show (A.denominator : ℝ) ≠ 0 by exact_mod_cast A.denominator_pos.ne']
    simpa [GridsSpec.expCoords, x, FilteredLieGroup.AdaptedPolynomial.eval] using
      (hden _ hx).1
  have hc' (p : ↑T.labels) := hdecode (A.γ p) (Or.inl (A.rationalγ p))
  choose codes _ hc' using hc'
  letI := hfin
  let C : Cover A :=
    { star := Y.lattice
      plus := U.lattice
      starLattice := Y.isLattice
      star_le := hY
      le_plus := hU
      normal := hnormal
      period := k.factorial * (Y.lattice.subgroupOf U.lattice).index
      period_pos := Nat.mul_pos (Nat.factorial_pos _)
        (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      samples := hSamples
      periodic := fun p => hperiodic _ ⟨⟨A.γ p, rfl⟩, fun n => by simpa using hSamples p n⟩
      modulus := m
      modulus_pos := hm
      code := fun p j i => (codes p j i : ZMod m)
      decode := decode
      decode_code := fun p n => congrFun (hc' p) n }
  have hBig := hH.trans ((GridsInducedCoordinates.inputHeight_le_budget (C := 1) h₂).trans hFinal)
  exact ⟨C, hperiod.trans hBig, hmod.trans hBig, r, q, hr.trans hFinal, hq.trans hFinal,
    by simpa [C] using hqr⟩

private theorem qPos (τ : ℝ) (e : ℕ) : 0 < Q τ e := Real.exp_pos _

private theorem rpow_le_power {τ C : ℝ} {e : ℕ} (hτ : 1 ≤ τ) (he : C ≤ e) :
    τ ^ C ≤ power τ e := by
  rw [power, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hτ he

private theorem qMono {τ : ℝ} {e e' : ℕ} (hτ : 1 ≤ τ) (he : e ≤ e') :
    Q τ e ≤ Q τ e' :=
  Real.exp_le_exp.mpr (pow_le_pow_right₀ hτ he)

private theorem qProduct {τ : ℝ} (hτ : 2 ≤ τ) (e f : ℕ) :
    Q τ e * Q τ f ≤ Q τ (max e f + 1) := by
  unfold Q power
  rw [← Real.exp_add, pow_succ]
  apply Real.exp_le_exp.mpr
  have h₁ := pow_le_pow_right₀ (show 1 ≤ τ by linarith) (le_max_left e f)
  have h₂ := pow_le_pow_right₀ (show 1 ≤ τ by linarith) (le_max_right e f)
  nlinarith [mul_nonneg (sub_nonneg.mpr hτ) (pow_nonneg (show 0 ≤ τ by linarith) (max e f))]

private theorem qBelowPrimes {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hs : GrowthRegime l t h P) (e : ℕ) : ∀ᶠ i in l, Q (t i) e < P i := by
  have h₁ := (Quant.exponential_subpower l t h P hs (e : ℝ)).2
  have h₂ := Quant.comparison_length l t h P hs
  filter_upwards [hs.2.1, h₁.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1),
    h₂.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1)] with i hp hi hhi
  have hQ : Q (t i) e < h i := by
    apply (Real.log_lt_log_iff (qPos _ _) (zero_lt_one.trans hp.1)).mp
    have H := (div_lt_iff₀ (Real.log_pos hp.1)).mp hi
    simpa [Q, power, Real.rpow_natCast] using H
  exact hQ.trans (by simpa using (div_lt_iff₀ (zero_lt_one.trans hp.2)).mp hhi)

private structure PieceBounds {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {I : ShortInterval} {T : TranslatedGrids}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ} {a : GridArray}
    (τ : ℝ) (e : ℕ) (D : Piece I T B F a) : Prop where
  state : (D.bound : ℝ) ≤ Q τ e
  period : (D.cover.period : ℝ) ≤ Q τ e
  modulus : (((D.cover.modulus ^ (d * (k + 1))) : ℕ) : ℝ) ≤ Q τ e
  grids : ∃ outer inner : ℕ, (outer : ℝ) ≤ Q τ e ∧ (inner : ℝ) ≤ Q τ e ∧
    GridsSpec.HasLogarithmicGrids B.basis D.cover.star outer inner

/-- The same single cover furnishes the Haar fibre and the logarithmic
grids required by the refinement input. -/
private theorem eventuallyPreparePiece {G : NilpotentLieGroup.{0,0}} {k d M : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    (hFc : Continuous F) (hF : ∀ z, ‖F z‖ ≤ 1) (s : ℕ)
    (hnil : G.lowerCentral (s + 1) = ⊥) (hM : 1 ≤ M) (hB : ChartSpec.RationalBasis B.basis M)
    (e : ℕ) :
    ∃ b : ℕ, ∀ {ι : Type*} (l : Filter ι) (t h P : ι → ℝ), GrowthRegime l t h P →
      ∀ᶠ i in l, ∀ (I : ShortInterval) (T : TranslatedGrids) (a : GridArray)
        (S : Finset ↑T.labels) (r : ℕ)
        (A : Family (restrictGrids T S) B F (fun p m => a p.val (m + gridOffset I p.val)) r),
        T.P = P i → (r : ℝ) ≤ Q (t i) e →
        ∃ D : Piece I T B F a, D.labels = S ∧ PieceBounds (t i) b D ∧
          subgroupDimension D.state.K = subgroupDimension A.K := by
  obtain ⟨g, hcover⟩ := boundedCover s k
  obtain ⟨c, hc⟩ := Grids.budget.2.2 g 1 (max 1 e + 1)
  let b := max e c
  refine ⟨b, ?_⟩
  intro ι l t h P hs
  filter_upwards [hs.1.eventually_ge_atTop (max 2 (max (M : ℝ) d)),
    qBelowPrimes hs b] with i hi hP I T a S r A hTP hr
  have ht : 2 ≤ t i := (le_max_left _ _).trans hi
  have ht₁ : 1 ≤ t i := by linarith
  have hDim : (d : ℝ) ≤ (t i) ^ (1 : ℕ) := by
    simpa using (le_max_right (M : ℝ) (d : ℝ)).trans ((le_max_right _ _).trans hi)
  have hHeight : (M : ℝ) ≤ Q (t i) 1 := by
    exact ((le_max_left (M : ℝ) (d : ℝ)).trans ((le_max_right _ _).trans hi)).trans
      (by simpa [Q, power] using (show t i ≤ Real.exp (t i) from (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)).trans (Real.add_one_le_exp (t i))))
  have hd : (A.denominator : ℝ) ≤ Q (t i) e := by
    exact (by exact_mod_cast A.denominator_bound : (A.denominator : ℝ) ≤ r).trans hr
  have hMul : ((M * A.denominator : ℕ) : ℝ) ≤ Q (t i) (max 1 e + 1) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hHeight hd (by positivity) (qPos _ _).le).trans (qProduct ht _ _)
  have hBig : (GridsSpec.budget d (M * A.denominator) g : ℝ) ≤ Q (t i) b :=
    (hc (t i) d _ ht (Nat.mul_pos hM A.denominator_pos) hDim hMul).trans
      (qMono ht₁ (le_max_right e c))
  obtain ⟨L, hp, hm, out, inn, ho, hn, hgrid⟩ := hcover hnil hM hB A
  have hp' : (L.period : ℝ) ≤ ↑(GridsSpec.budget d (M * A.denominator) g) := by exact_mod_cast hp
  have hper : (L.period : ℝ) < T.P := hTP.symm ▸ hp'.trans_lt (hBig.trans_lt hP)
  obtain ⟨haar, _, _, hh, _⟩ := Fiber.extend.{0,0} hFc hF A L hper
  let D : Piece I T B F a := ⟨S, r, A, L, haar, hh⟩
  exact ⟨D, rfl, ⟨hr.trans (qMono ht₁ (le_max_left e c)),
    (by exact_mod_cast hp : (L.period : ℝ) ≤ _).trans hBig,
    (by exact_mod_cast hm : ((L.modulus ^ (d * (k + 1)) : ℕ) : ℝ) ≤ _).trans hBig,
    out, inn, (by exact_mod_cast ho : (out : ℝ) ≤ _).trans hBig,
      (by exact_mod_cast hn : (inn : ℝ) ≤ _).trans hBig, hgrid⟩, rfl⟩

open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem lipschitz_of_controlling_norm {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    (hF : B.LipschitzObservable F) (hUnit : ∀ x, ‖F x‖ ≤ 1)
    {L : ℝ} (hL : B.lipschitzNorm F ≤ L) :
    ∀ x y, ‖F x - F y‖ ≤ L * B.quotientDistance x y := by
  intro x y
  let S := {c : ℝ | 0 ≤ c ∧ ∀ z w, ‖F z - F w‖ ≤ c * B.quotientDistance z w}
  have hs : S.Nonempty := hF
  have hsup : 0 ≤ ⨆ z, ‖F z‖ :=
    (norm_nonneg (F x)).trans (le_ciSup ⟨1, Set.forall_mem_range.mpr hUnit⟩ x)
  have hInf : sInf S ≤ L := by
    change (⨆ z, ‖F z‖) + sInf S ≤ L at hL
    linarith
  have hd := quotientDistance_nonneg B x y
  rcases eq_or_lt_of_le hd with hz | hp
  · obtain ⟨c, _, hc⟩ := hF
    simpa only [← hz, mul_zero] using hc x y
  · exact (mul_le_mul_of_nonneg_right hInf hp.le).trans' ((div_le_iff₀ hp).mp
      (le_csInf hs fun c hc => (div_le_iff₀ hp).mpr (hc.2 x y)))

private theorem card_length_error (I : ShortInterval) (hI : 0 ≤ I.length) :
    |(I.integers.card : ℝ) - I.length| ≤ 1 := by
  have hcard : (I.integers.card : ℤ) = ⌊I.v + I.length⌋ - ⌊I.v⌋ :=
    Int.card_Ioc_of_le _ _ (Int.floor_mono (le_add_of_nonneg_right hI))
  rw [← Int.cast_natCast, hcard, Int.cast_sub]
  have h₁ := Int.floor_le I.v
  have h₂ := Int.lt_floor_add_one I.v
  have h₃ := Int.floor_le (I.v + I.length)
  have h₄ := Int.lt_floor_add_one (I.v + I.length)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem qCeil {τ : ℝ} (hτ : 2 ≤ τ) (e : ℕ) :
    (⌈Q τ e⌉₊ : ℝ) ≤ Q τ (e + 1) := by
  have h1 : 1 ≤ τ ^ e := one_le_pow₀ (by linarith)
  have h2 : 2 ≤ Q τ e := by
    exact (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]).trans
      (Real.exp_le_exp.mpr h1)
  calc
    _ ≤ Q τ e + 1 := (Nat.ceil_lt_add_one (qPos _ _).le).le
    _ ≤ Q τ e * Q τ e := by nlinarith
    _ ≤ Q τ (e + 1) := by simpa using qProduct hτ e e

set_option maxHeartbeats 1200000 in
private theorem refineFromUnweighted {G : NilpotentLieGroup.{0,0}} {k d M : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    {I : ShortInterval} {P : ℝ} {band : Finset ℕ} {T : TranslatedGrids}
    {a : GridArray} (hT : GridsAt I P band T) (ν : ℕ → ℝ)
    (D : Piece I T B F a) {τ D₀ C₀ : ℝ} {e l₀ c : ℕ}
    (ht : 2 ≤ τ) (hL : D₀ ≤ e) (hC : C₀ ≤ e)
    (hM : (M : ℝ) ≤ Q τ e) (hB : ChartSpec.RationalBasis B.basis M)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ (M : ℝ) * B.quotientDistance x y)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hd : (d : ℝ) ≤ power τ e)
    (hLaw : PrimeBandLaw P band ν) (hCard : P * Real.exp (-(τ ^ C₀)) ≤ (band.card : ℝ))
    (hD : PieceBounds τ e D)
    (href : ∀ l ≤ l₀, ∀ E : Input.{0,0} k l, E.T.P = P → E.T.V = I.length →
      E.HasLargeResidual τ (e + 1) → E.HasRefinement τ c)
    {C : IntegerSequence} (hTest : ControlledSpec.IsTestAt.{0,0} l₀ τ D₀ C)
    (hCorr : Real.exp (-(τ ^ D₀)) ≤ ‖oneGrid I band ν (fun _ => 1) D.residual C‖) :
    ∃ S ⊆ D.labels, P / Q τ c ≤ (S.card : ℝ) ∧
      ∃ (R : ℕ) (A' : Family (restrictGrids T S) B F (fun p m => a p.val (m + gridOffset I p.val)) R),
        (R : ℝ) ≤ Q τ c ∧ subgroupDimension A'.K < subgroupDimension D.state.K := by
  have ht₁ : 1 ≤ τ := by linarith
  obtain ⟨G', l, hl, X', f, B', Φ, hf, hB', hNorm, hLip', hUnit, g', hg'⟩ :=
    Controlled.test_translate.{0,0} l₀ (τ ^ D₀) (Real.exp (τ ^ D₀))
      (Real.exp (τ ^ D₀)) C ⌊I.v⌋ hTest
  let E : Input.{0,0} k l :=
    { G := G, G' := G', d := d, f := f, X := X, X' := X', B := B, B' := B',
      F := F, Φ := Φ, g' := g', T := restrictGrids T D.labels,
      a := fun p m => a p.val (m + gridOffset I p.val), Q₀ := D.bound,
      A := D.state, L := D.cover, μ := D.haar, band := band, ν := ν }
  have hP : E.T.P = P := hT.2.1
  have hV : E.T.V = I.length := hT.2.2.1
  have hN : E.T.N = I.integers.card := hT.2.2.2.1
  let M' := ⌈Q τ e⌉₊
  have hM' : Q τ e ≤ (M' : ℝ) := Nat.le_ceil _
  have hM'pos : 1 ≤ M' := Nat.one_le_ceil_iff.mpr (qPos _ _)
  have hReal : Real.exp (τ ^ D₀) ≤ Q τ e :=
    Real.exp_le_exp.mpr (rpow_le_power ht₁ hL)
  have hDim : power τ e ≤ power τ (e + 1) := pow_le_pow_right₀ ht₁ (Nat.le_succ _)
  have hQ := qMono ht₁ (Nat.le_succ e)
  have hPrec {C₁ : ℝ} (h : C₁ ≤ e) : precision τ (e + 1) ≤ Real.exp (-(τ ^ C₁)) := by
    unfold precision Q
    rw [one_div, ← Real.exp_neg, Real.exp_le_exp]
    exact neg_le_neg ((rpow_le_power ht₁ h).trans hDim)
  have hflip : ∀ n : ℤ, C (⌊I.v⌋ + n) = AtomSpec.nilsequence Φ g' n := by
    intro n
    simpa only [ControlledSpec.translate, ControlledSpec.orbit, AtomSpec.nilsequence, add_comm]
      using (congrFun hg' n).symm
  have hResid : E.HasLargeResidual τ (e + 1) := by
    refine ⟨⟨M', hM'pos, by exact_mod_cast hD.state.trans hM', qCeil ht e, ?_, ?_, ?_, ?_⟩,
      hd.trans hDim, hf.trans ((rpow_le_power ht₁ hL).trans hDim), hF, hUnit,
      ?_, ?_, hP.symm ▸ hLaw, ?_, hD.period.trans hQ, ?_, D.haar_probability, ?_⟩
    · exact fun i j r => entryHeightMono (hM.trans hM') (hB i j r)
    · exact fun i j r => entryHeightMono (hReal.trans hM') (hB' i j r)
    · exact fun x y => (hLip x y).trans
        (mul_le_mul_of_nonneg_right (hM.trans hM') (quotientDistance_nonneg B x y))
    · exact lipschitz_of_controlling_norm hLip' hUnit (hNorm.trans (hReal.trans hM'))
    · rw [hN, hV]
      exact card_length_error I (hV ▸ E.T.positiveV.le)
    · intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact hT.1 ▸ q.property
    · rw [hP, div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_left (hPrec hC) (hP ▸ E.T.positiveP.le)).trans hCard
    · obtain ⟨out, inn, ho, hi, hg⟩ := hD.grids
      exact ⟨out, inn, ho.trans hQ, hi.trans hQ, hg⟩
    · exact (hPrec hL).trans (hCorr.trans_eq (congrArg norm
        (pieceResidual_eq_unweighted hT ν D Φ g' C hflip)))
  obtain ⟨U, R, A', hU, hR, hdrop⟩ := href l hl E hP hV hResid
  change Family (restrictGrids (restrictGrids T D.labels) U) B F
    (fun p m => a p.val (m + gridOffset I p.val)) R at A'
  change subgroupDimension A'.K < subgroupDimension D.state.K at hdrop
  obtain ⟨S, hS, hEq, A'', hf⟩ := flattenChild (T := T) (S := D.labels)
    (a := fun p m => a p (m + gridOffset I p)) D.state U R A' hdrop
  exact ⟨S, hS, by simpa [hEq, hP] using hU, R, A'', hR, hf⟩

private structure Scales (ι : Type*) where
  t : ι → ℝ
  h : ι → ℝ
  P : ι → ℝ
  X : ι → ℝ
  R : ι → ℝ
  Z : ι → ℝ
  band : ι → Finset ℕ
  old : ι → Finset ℕ
  ν : ι → ℕ → ℝ
  μ : ι → ℕ → ℝ
  useOld : Bool
  a : ℝ
  b : ℝ
  J : ℕ
  V : ι → ℕ → ℝ → ℝ

private def Scales.range {ι : Type*} (s : Scales ι) (i : ι) :=
  locationRange (s.Z i) s.a s.b

private def Scales.window {ι : Type*} (s : Scales ι) (i : ι) (j : ℕ) (z : ℝ) :
    ShortInterval := ⟨z, s.V i j z⟩

private def Scales.weight {ι : Type*} (s : Scales ι) (i : ι) :=
  previousGridWeight (oldLaw s.useOld s.old s.μ i)

private def Scales.valid {ι : Type*} (s : Scales ι) (l : Filter ι) : Prop :=
  LocalScale l s.t s.h s.P s.X s.band s.ν ∧
  (s.useOld = true → PreviousPrimeBand l s.t s.h s.R s.old s.μ) ∧
  IntervalRegime l s.h s.P s.X s.Z s.a s.b s.J s.V

private def Scales.almostEveryLocation {ι : Type*} (s : Scales ι) (l : Filter ι)
    (P : ι → ℕ → ℝ → Prop) : Prop :=
  ∀ E : ℝ, 0 < E → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l,
    ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ s.range i ∧
      locationMeasure bad ≤ ENNReal.ofReal (K * Real.exp (-(s.t i ^ E))) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ s.J → ∀ z ∈ s.range i, z ∉ bad → P i j z

private theorem Scales.almostEveryLocation.mp {ι : Type*} {s : Scales ι} {l : Filter ι}
    {P R : ι → ℕ → ℝ → Prop} (hP : s.almostEveryLocation l P)
    (hPR : ∀ᶠ i in l, ∀ j, 1 ≤ j → j ≤ s.J → ∀ z ∈ s.range i, P i j z → R i j z) :
    s.almostEveryLocation l R := by
  intro E hE
  obtain ⟨K, hK, hk⟩ := hP E hE
  refine ⟨K, hK, ?_⟩
  filter_upwards [hk, hPR] with i hi himp
  obtain ⟨B, hm, hsub, hmeas, hgood⟩ := hi
  exact ⟨B, hm, hsub, hmeas, fun j hj hJ z hz hzB => himp j hj hJ z hz (hgood j hj hJ z hz hzB)⟩

private theorem Scales.almostEveryLocation.and {ι : Type*} {s : Scales ι} {l : Filter ι}
    {P R : ι → ℕ → ℝ → Prop} (hP : s.almostEveryLocation l P)
    (hR : s.almostEveryLocation l R) : s.almostEveryLocation l (fun i j z => P i j z ∧ R i j z) := by
  intro E hE
  obtain ⟨K, hK, hk⟩ := hP E hE
  obtain ⟨L, hL, hl⟩ := hR E hE
  refine ⟨K + L, add_pos hK hL, ?_⟩
  filter_upwards [hk, hl] with i hi hj
  obtain ⟨B, hmB, hsubB, hmeasB, hGoodB⟩ := hi
  obtain ⟨C, hmC, hsubC, hmeasC, hGoodC⟩ := hj
  refine ⟨B ∪ C, hmB.union hmC, Set.union_subset hsubB hsubC, ?_, ?_⟩
  · rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le B C).trans (add_le_add hmeasB hmeasC)
  · intro j hj hJ z hz hzBad
    exact ⟨hGoodB j hj hJ z hz (fun h => hzBad (Or.inl h)),
      hGoodC j hj hJ z hz (fun h => hzBad (Or.inr h))⟩

private theorem locationRange_finite {a b Z : ℝ} (ha : 0 < a) (hZ : 0 < Z) :
    locationMeasure (locationRange Z a b) ≠ ⊤ := by
  rw [locationMeasure, withDensity_apply _ (show MeasurableSet (locationRange Z a b) from measurableSet_Icc)]
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal (a * Z)⁻¹ *
    volume (locationRange Z a b))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_Icc.measure_ne_top
  · rw [← setLIntegral_const]
    apply lintegral_mono_ae
    exact ae_restrict_of_forall_mem measurableSet_Icc fun z hz =>
      ENNReal.ofReal_le_ofReal (inv_anti₀ (mul_pos ha hZ) hz.1)

private def SmallResidual {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ)
    (I : ShortInterval) (band : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (r : GridArray) (ε : ℝ) : Prop :=
  (∀ C ∈ originalAtoms F, ‖oneGrid I band ν W r C‖ ≤ ε) ∧
  (∀ b, HasAtomRows F I band b → ‖twoGrid I band ν W r b‖ ≤ ε)

private theorem exponential_product {τ A E : ℝ} (ht : 2 ≤ τ) :
    Real.exp (-(τ ^ (max A E + 1))) ≤ Real.exp (-(τ ^ A)) * Real.exp (-(τ ^ E)) := by
  rw [← Real.exp_add, Real.exp_le_exp, Real.rpow_add (by linarith : 0 < τ), Real.rpow_one]
  have h₀ := Real.rpow_nonneg (by linarith : 0 ≤ τ) (max A E)
  have h₁ := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ τ) (le_max_left A E)
  have h₂ := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ τ) (le_max_right A E)
  nlinarith [mul_nonneg h₀ (sub_nonneg.mpr ht)]

private theorem centeredAdjointOutside {ι : Type w} {s : Scales ι} {l : Filter ι}
    (centering : CenterSpec.centeredEstimationsStatement.{w}) (hs : s.valid l)
    {G : NilpotentLieGroup.{0,0}} {k : ℕ} {X : FilteredNilmanifold G k}
    (F : X.Quotient → ℂ)
    (hf : MeanRestrictionSpec.ControlledFamily l s.t (fun _ => originalAtoms F))
    {A : ℝ} (hA : 0 < A) :
    s.almostEveryLocation l (fun i j z =>
      let I := s.window i j z
      let W := s.weight i
      ∀ C ∈ originalAtoms F, ∀ x, CenterSpec.InGridHull (originalAtoms F) I (s.band i) x →
        ‖twoGrid I (s.band i) (s.ν i) W (CenterSpec.liftSequence C) x -
          conjugate (oneGrid I (s.band i) (s.ν i) W x C)‖ ≤ Real.exp (-(s.t i ^ A))) := by
  classical
  intro E hE
  obtain ⟨K, hK, hk⟩ := centering l s.t s.h s.P s.X s.R s.Z s.band s.old s.ν s.μ s.useOld
    s.a s.b s.J s.V _ _ _ hs.1 hs.2.1 hs.2.2 hf hf hf (max A E + 1) (by positivity)
  obtain ⟨ha, -, -, c, d, B, hc, hcd, hB, hreg⟩ := hs.2.2
  refine ⟨(s.J + 1 : ℝ) * K, by positivity, ?_⟩
  filter_upwards [hk, hreg, hs.1.1.1.eventually_ge_atTop 2] with i hi hri ht
  let ρ := Real.exp (-(s.t i ^ A))
  let β := K * Real.exp (-(s.t i ^ E))
  have haux : ∀ j : Fin s.J, ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ s.range i ∧
      locationMeasure bad ≤ ENNReal.ofReal β ∧
      ∀ z ∈ s.range i, z ∉ bad →
        ∀ C ∈ originalAtoms F, ∀ x,
          CenterSpec.InGridHull (originalAtoms F) (s.window i (j.val + 1) z) (s.band i) x →
          ‖twoGrid (s.window i (j.val + 1) z) (s.band i) (s.ν i) (s.weight i)
              (CenterSpec.liftSequence C) x -
            conjugate (oneGrid (s.window i (j.val + 1) z) (s.band i) (s.ν i) (s.weight i) x C)‖ ≤ ρ := by
    intro j
    obtain ⟨e, he, hInt, hMean, hAdj⟩ := hi (j.val + 1) (by omega) j.isLt
    have hMean' : (∫ z in s.range i, e z ∂locationMeasure) ≤ ρ * β := hMean.trans (by
      dsimp [ρ, β]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (exponential_product (A := A) (E := E) ht) hK.le)
    obtain ⟨bad, hbm, hbs, hbμ, hb⟩ := excludeLargeMajorant locationMeasure measurableSet_Icc
      (locationRange_finite ha hri.2.1) hInt he (Real.exp_pos _) hMean'
    exact ⟨bad, hbm, hbs, hbμ, fun z hz hzb C hC x hx =>
      ((hAdj z hz C (originalAtom_inHull _ hC)).2 x hx).1.trans (hb z hz hzb).le⟩
  choose bad hbm hbs hbμ hb using haux
  refine ⟨⋃ j, bad j, MeasurableSet.iUnion hbm, Set.iUnion_subset hbs, ?_, ?_⟩
  · calc
      locationMeasure (⋃ j, bad j) ≤ ∑ j, locationMeasure (bad j) :=
        measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin s.J, ENNReal.ofReal β := Finset.sum_le_sum fun j _ => hbμ j
      _ = ENNReal.ofReal ((s.J : ℝ) * β) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (((s.J + 1 : ℝ) * K) * Real.exp (-(s.t i ^ E))) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [β]
        rw [mul_assoc]
        gcongr
        exact le_add_of_nonneg_right zero_le_one
  · intro j hj hJ z hz hzb
    let j' : Fin s.J := ⟨j - 1, by omega⟩
    have hjeq : j'.val + 1 = j := by dsimp [j']; omega
    simpa only [hjeq] using hb j' z hz (fun h => hzb (Set.mem_iUnion.mpr ⟨j', h⟩))

private theorem eventuallyEitherTest {ι : Type w} {s : Scales ι} {l : Filter ι}
    (detection : CenterSpec.hullDetectionStatement.{w})
    (centering : CenterSpec.centeredEstimationsStatement.{w}) (hs : s.valid l)
    {G : NilpotentLieGroup.{0,0}} {k : ℕ} {X : FilteredNilmanifold G k}
    (F : X.Quotient → ℂ)
    (hf : MeanRestrictionSpec.ControlledFamily l s.t (fun _ => originalAtoms F))
    {A : ℝ} (hA : 0 < A) :
    ∃ (d₀ : ℕ) (C₀ : ℝ), 0 < C₀ ∧ s.almostEveryLocation l (fun i j z =>
      let I := s.window i j z
      let W := s.weight i
      ∀ x y, CenterSpec.InGridHull (originalAtoms F) I (s.band i) x →
        CenterSpec.InGridHull (originalAtoms F) I (s.band i) y →
        let r : GridArray := fun p m => x p m - y p m
        SmallResidual F I (s.band i) (s.ν i) W r (Real.exp (-(s.t i ^ A))) ∨
        ∃ C, ControlledSpec.IsTestAt.{0,0} d₀ (s.t i) C₀ C ∧
          Real.exp (-(s.t i ^ C₀)) ≤ ‖oneGrid I (s.band i) (s.ν i) (fun _ => 1) r C‖) := by
  obtain ⟨d₀, C₀, hC, hdetect⟩ :=
    detection l s.t s.h s.P s.X s.R s.Z s.band s.old s.ν s.μ s.useOld s.a s.b s.J s.V
      _ _ hs.1 hs.2.1 hs.2.2 hf hf (A + 1) (by positivity)
  refine ⟨d₀, C₀, hC, ?_⟩
  have hAdj := centeredAdjointOutside centering hs F hf (A := A + 1) (by positivity)
  refine (Scales.almostEveryLocation.and (P := fun i j z =>
    ∀ x y, CenterSpec.InGridDifference (originalAtoms F) (s.window i j z) (s.band i) x →
      HasAtomRows F (s.window i j z) (s.band i) y →
      Real.exp (-(s.t i ^ (A + 1))) ≤
        ‖twoGrid (s.window i j z) (s.band i) (s.ν i) (s.weight i) x y‖ →
      ∃ C, ControlledSpec.IsTestAt.{0,0} d₀ (s.t i) C₀ C ∧
        Real.exp (-(s.t i ^ C₀)) ≤
          ‖oneGrid (s.window i j z) (s.band i) (s.ν i) (fun _ => 1) x C‖) ?_ hAdj).mp ?_
  · intro E hE
    obtain ⟨K, hK, hbad⟩ := hdetect E hE
    refine ⟨K, hK, ?_⟩
    filter_upwards [hbad] with i hi
    obtain ⟨bad, hm, hbs, hμ, hg⟩ := hi
    exact ⟨bad, hm, hbs, hμ, fun j hj hJ z hz hb x y hx hy hxy =>
      let ⟨C, hTest, _, hUnweighted⟩ := hg j hj hJ z hz hb x y hx hy hxy
      ⟨C, hTest, hUnweighted⟩⟩
  · filter_upwards [hs.1.1.1.eventually_ge_atTop (3 : ℝ)] with i ht
    intro j hj hJ z hz hGood
    dsimp only
    intro x y hx hy
    let ρ := Real.exp (-(s.t i ^ (A + 1)))
    have h₁ : 1 ≤ s.t i ^ A :=
      Real.one_le_rpow (by linarith) hA.le
    have hgap : ρ + 2 * ρ ≤ Real.exp (-(s.t i ^ A)) := by
      have hexp : (3 : ℝ) ≤ Real.exp ((s.t i ^ (A + 1)) - (s.t i ^ A)) := by
        rw [Real.rpow_add (by linarith : 0 < s.t i), Real.rpow_one]
        have h := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h₁)
        linarith [Real.add_one_le_exp ((s.t i ^ A) * s.t i - s.t i ^ A)]
      calc
        _ = 3 * ρ := by ring
        _ ≤ Real.exp ((s.t i ^ (A + 1)) - (s.t i ^ A)) * ρ :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
        _ = _ := by dsimp [ρ]; rw [← Real.exp_add]; congr 1; ring
    exact detectEitherTest Word.affine Pairing.two_grid_hermitian
      (s.window i j z) (s.band i) (s.ν i) (s.weight i) x y hx hy ρ ρ _ _ hgap
      (Real.exp_nonneg _) hGood.2 _ hGood.1

private theorem refinementAllLevels {ι : Type*} {s : Scales ι} {l : Filter ι}
    (hs : s.valid l) (refinement : refinementStatement.{0,0})
    (k d₀ e : ℕ) :
    ∃ C : ℕ, ∀ᶠ i in l, ∀ j, 1 ≤ j → j ≤ s.J → ∀ z ∈ s.range i,
      ∀ m ≤ d₀, ∀ D : Input.{0,0} k m, D.T.P = s.P i → D.T.V = s.V i j z →
        D.HasLargeResidual (s.t i) e → D.HasRefinement (s.t i) C := by
  classical
  obtain ⟨ha, hab, hJ, c, d, B, hc, hcd, hB, hreg⟩ := hs.2.2
  let Index := Fin s.J × Fin (d₀ + 1)
  have heach (u : Index) := uniformRefinement refinement k u.2.val e (u.1.val + 1)
    (by omega) c d hc hcd
  choose c' hc' using heach
  let C := Finset.univ.sup c'
  refine ⟨C, ?_⟩
  have hEach := Filter.eventually_all.mpr (fun u : Index => hc' u l s.t s.h s.P hs.1.1)
  filter_upwards [hEach, hreg, hs.1.1.1.eventually_ge_atTop 1] with i hi hri ht j hj hj' z hz m hm D hP hV hD
  let u : Index := (⟨j - 1, by omega⟩, ⟨m, by omega⟩)
  have hju : u.1.val + 1 = j := by dsimp [u]; omega
  have hu := hi u D hP (by simpa only [hju, hV] using (hri.2.2.2.2 j hj hj').1 z hz |>.1)
    (by simpa only [hju, hV] using (hri.2.2.2.2 j hj hj').1 z hz |>.2) hD
  have hC : c' u ≤ C := Finset.le_sup (f := c') (Finset.mem_univ u)
  have hQ := qMono ht hC
  obtain ⟨U, R, A', hU, hR, hdim⟩ := hu
  exact ⟨U, R, A', (div_le_div_of_nonneg_left D.T.positiveP.le (qPos _ _) hQ).trans hU,
    hR.trans hQ, hdim⟩

private def PackedPieces {α : Type*} [BEq α] [DecidableEq α]
    {Final : Finset α → Type*} (cost : Sigma Final → ℝ) (S : Finset α)
    (N E : ℝ) : Prop :=
  ∃ L : List (Sigma Final), (L.length : ℝ) ≤ N ∧ (L.map cost).sum ≤ E ∧
    (∀ D ∈ L, D.1.Nonempty) ∧
    ∀ p : α, (L.flatMap (fun D => D.1.toList)).count p = if p ∈ S then 1 else 0

private theorem PackedPieces.mono {α : Type*} [BEq α] [DecidableEq α]
    {Final : Finset α → Type*} {cost : Sigma Final → ℝ} {S : Finset α} {N E N' E' : ℝ}
    (h : PackedPieces cost S N E) (hn : N ≤ N') (he : E ≤ E') :
    PackedPieces cost S N' E' := by
  obtain ⟨L, hL, hE, hnL, hcount⟩ := h
  exact ⟨L, hL.trans hn, hE.trans he, hnL, hcount⟩

/-- Repeated extraction at one depth. Each recursive child has already been
partitioned at its own depth, with one count and error budget per child. -/
private theorem packRemainders {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    {State Final : Finset α → Type*}
    (cost : Sigma Final → ℝ) {q ε N E : ℝ}
    (hq : 0 < q) (hε : 0 ≤ ε) (hN : 0 ≤ N) (hE : 0 ≤ E)
    (step : ∀ S, S.Nonempty → State S →
      (∃ D : Final S, cost ⟨S, D⟩ ≤ ε) ∨
      ∃ U ⊆ S, q ≤ (U.card : ℝ) ∧ PackedPieces cost U N E ∧ Nonempty (State (S \ U)))
    (S : Finset α) (A : State S) :
    PackedPieces cost S (1 + (S.card : ℝ) / q * N) (ε + (S.card : ℝ) / q * E) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact ⟨[], by simp, by simpa using hε, by simp, by simp⟩
    rcases step S hn A with ⟨D, hD⟩ | ⟨U, hUS, hU, hChild, ⟨rem⟩⟩
    · have hS : 0 ≤ (S.card : ℝ) / q := div_nonneg (by positivity) hq.le
      refine ⟨[⟨S, D⟩], ?_, ?_, by simpa using hn, ?_⟩
      · simpa using le_add_of_nonneg_right (a := (1 : ℝ)) (mul_nonneg hS hN)
      · simpa using hD.trans (le_add_of_nonneg_right (mul_nonneg hS hE))
      · intro p
        by_cases hp : p ∈ S
        · simp [hp, List.count_eq_one_of_mem (Finset.nodup_toList S) (Finset.mem_toList.mpr hp)]
        · simp [hp, List.count_eq_zero_of_not_mem (Finset.mem_toList.not.mpr hp)]
    · have hUn : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast hq.trans_le hU)
      obtain ⟨L₁, hL₁c, hL₁e, hL₁n, hL₁⟩ := hChild
      obtain ⟨L₂, hL₂c, hL₂e, hL₂n, hL₂⟩ := ih (S \ U) (Finset.sdiff_ssubset hUS hUn) rem
      have hs : (U.card : ℝ) + (S \ U).card = S.card := by
        exact_mod_cast (show U.card + (S \ U).card = S.card by
          rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hUS)
      have hcharge {x v a b : ℝ} (hv : 0 ≤ v)
          (ha : a ≤ v) (hb : b ≤ x + ((S \ U).card : ℝ) / q * v) :
          a + b ≤ x + (S.card : ℝ) / q * v := by
        have hdiv : 1 ≤ (U.card : ℝ) / q := (le_div_iff₀ hq).mpr (by simpa)
        calc
          a + b ≤ (U.card : ℝ) / q * v + (x + ((S \ U).card : ℝ) / q * v) :=
            add_le_add (ha.trans (by simpa using mul_le_mul_of_nonneg_right hdiv hv)) hb
          _ = x + (S.card : ℝ) / q * v := by rw [← hs, add_div, add_mul]; abel
      refine ⟨L₁ ++ L₂, ?_, ?_, ?_, ?_⟩
      · simpa using hcharge hN hL₁c hL₂c
      · simpa using hcharge hE hL₁e hL₂e
      · intro D hD
        exact (List.mem_append.mp hD).elim (hL₁n D) (hL₂n D)
      · intro p
        rw [List.flatMap_append, List.count_append, hL₁, hL₂]
        by_cases hp : p ∈ U
        · simp [hp, hUS hp]
        · simp [hp]

private theorem PieceBounds.restrict {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {I : ShortInterval} {T : TranslatedGrids} {a : GridArray}
    {D : Piece I T B F a} {S : Finset ↑T.labels} (hS : S ⊆ D.labels)
    {τ : ℝ} {e : ℕ} (h : PieceBounds τ e D) : PieceBounds τ e (restrictPiece D hS) :=
  ⟨h.state, h.period, h.modulus, h.grids⟩


private theorem PieceBounds.increase {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {I : ShortInterval} {T : TranslatedGrids} {a : GridArray}
    {D : Piece I T B F a} {τ : ℝ} {e f : ℕ}
    (h : PieceBounds τ e D) (ht : 1 ≤ τ) (hef : e ≤ f) : PieceBounds τ f D := by
  have hQ := qMono ht hef
  obtain ⟨out, inn, ho, hi, hg⟩ := h.grids
  exact ⟨h.state.trans hQ, h.period.trans hQ, h.modulus.trans hQ,
    out, inn, ho.trans hQ, hi.trans hQ, hg⟩

private theorem eventuallyRefineOrStop {ι : Type w} {s : Scales ι} {l : Filter ι}
    (det : CenterSpec.hullDetectionStatement.{w})
    (center : CenterSpec.centeredEstimationsStatement.{w})
    (refinement : refinementStatement.{0,0}) (hs : s.valid l)
    {G : NilpotentLieGroup.{0,0}} {k d M : ℕ} {X : FilteredNilmanifold G k}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    (hFc : Continuous F) (hF : ∀ z, ‖F z‖ ≤ 1) (hB : ChartSpec.RationalBasis B.basis M)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ (M : ℝ) * B.quotientDistance x y)
    (hf : MeanRestrictionSpec.ControlledFamily l s.t (fun _ => originalAtoms F))
    (e : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ c : ℕ, s.almostEveryLocation l (fun i j z =>
      let I := s.window i j z
      let W := s.weight i
      ∀ (T : TranslatedGrids) (a : GridArray),
        GridsAt I (s.P i) (s.band i) T → HasAtomRows F I (s.band i) a →
        ∀ D : Piece I T B F a, PieceBounds (s.t i) e D →
        SmallResidual F I (s.band i) (s.ν i) W D.residual (Real.exp (-(s.t i ^ A))) ∨
          ∃ S ⊆ D.labels, s.P i / Q (s.t i) c ≤ (S.card : ℝ) ∧
            ∃ (R : ℕ) (A' : Family (restrictGrids T S) B F
              (fun p m => a p.val (m + gridOffset I p.val)) R),
              (R : ℝ) ≤ Q (s.t i) c ∧ subgroupDimension A'.K < subgroupDimension D.state.K) := by
  obtain ⟨l₀, C₀, hC, htest⟩ := eventuallyEitherTest det center hs F hf hA
  obtain ⟨Cb, hCb, hBand⟩ := hs.1.2
  let e' := max (max e 1) (max ⌈C₀⌉₊ ⌈Cb⌉₊)
  obtain ⟨c, href⟩ := refinementAllLevels hs refinement k l₀ (e' + 1)
  refine ⟨c, htest.mp ?_⟩
  filter_upwards [href, hBand, qBelowPrimes hs.1.1 e,
    hs.1.1.1.eventually_ge_atTop (max 2 (max (M : ℝ) d))] with i hri hbi hp ht
  intro j hj hJ z hz hout
  dsimp only at hout ⊢
  intro T a hT ha D hD
  have ht₂ : 2 ≤ s.t i := (le_max_left _ _).trans ht
  have ht₁ : 1 ≤ s.t i := by linarith
  have h₁ : 1 ≤ e' := (le_max_right _ _).trans (le_max_left _ _)
  have h₀ : e ≤ e' := (le_max_left _ _).trans (le_max_left _ _)
  have hAux : (D.cover.period : ℝ) < T.P := hT.2.1.symm ▸ hD.period.trans_lt hp
  obtain ⟨x, y, hx, hy, hxy⟩ := pieceHullDifference Fiber.extend Word.affine hT hFc hF D hAux ha
  rw [hxy]
  rcases hout x y hx hy with hSmall | ⟨C, hTest, hCorr⟩
  · exact Or.inl hSmall
  · right
    have hBoundM : (M : ℝ) ≤ Q (s.t i) e' := by
      apply ((le_max_left (M : ℝ) (d : ℝ)).trans ((le_max_right _ _).trans ht)).trans
      apply (show s.t i ≤ Real.exp (s.t i) by linarith [Real.add_one_le_exp (s.t i)]).trans
      simpa only [Q, power, pow_one] using qMono ht₁ h₁
    have hBoundd : (d : ℝ) ≤ power (s.t i) e' := by
      apply ((le_max_right (M : ℝ) (d : ℝ)).trans ((le_max_right _ _).trans ht)).trans
      simpa only [power, pow_one] using pow_le_pow_right₀ ht₁ (show 1 ≤ e' from h₁)
    exact refineFromUnweighted hT _ D ht₂
      ((Nat.le_ceil C₀).trans (by exact_mod_cast (le_max_left ⌈C₀⌉₊ ⌈Cb⌉₊).trans (le_max_right _ _)))
      ((Nat.le_ceil Cb).trans (by exact_mod_cast (le_max_right ⌈C₀⌉₊ ⌈Cb⌉₊).trans (le_max_right _ _)))
      hBoundM hB hLip hF hBoundd hbi.2.2.1 hbi.2.2.2 (hD.increase ht₁ h₀)
      (fun m hm A hP hV hLarge => hri j hj hJ z hz m hm A hP hV hLarge)
      hTest (hxy.symm ▸ hCorr)

private def delta (τ A : ℝ) : ℝ := Real.exp (-(τ ^ A))

private theorem tripleDelta {τ A : ℝ} (ht : 3 ≤ τ) (hA : 0 ≤ A) :
    3 * delta τ (A + 1) ≤ delta τ A := by
  change 3 * Real.exp (-(τ ^ (A + 1))) ≤ Real.exp (-(τ ^ A))
  have h₁ := Real.one_le_rpow (show 1 ≤ τ by linarith) hA
  have hdiff : 2 ≤ τ ^ (A + 1) - τ ^ A := by
    rw [Real.rpow_add (by linarith : 0 < τ), Real.rpow_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h₁)]
  have h3 : (3 : ℝ) ≤ Real.exp (τ ^ (A + 1) - τ ^ A) := by
    linarith [Real.add_one_le_exp (τ ^ (A + 1) - τ ^ A)]
  calc
    _ ≤ Real.exp (τ ^ (A + 1) - τ ^ A) * Real.exp (-(τ ^ (A + 1))) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem subsetCardBound {P : ℝ} {band : Finset ℕ} {ν : ℕ → ℝ}
    (hP : 1 ≤ P) (hLaw : PrimeBandLaw P band ν) :
    (band.card : ℝ) ≤ 3 * P := by
  have hsub : band ⊆ Finset.range (⌊2 * P⌋₊ + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor (hLaw.2 p hp).2.2.1))
  have hcard : (band.card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) + 1 := by
    have hnat := Finset.card_le_card hsub
    rw [Finset.card_range] at hnat
    exact_mod_cast hnat
  linarith [Nat.floor_le (show 0 ≤ 2 * P by positivity)]

private def StagePacked {ι : Type*} (s : Scales ι) {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    (rank input output : ℕ) (A : ℝ) (i : ι) (j : ℕ) (z : ℝ) : Prop :=
  let I := s.window i j z
  ∀ (T : TranslatedGrids) (a : GridArray),
    GridsAt I (s.P i) (s.band i) T → HasAtomRows F I (s.band i) a →
    ∀ (U : Finset ↑T.labels) (r : ℕ)
      (D : Family (restrictGrids T U) B F (fun p m => a p.val (m + gridOffset I p.val)) r),
      (r : ℝ) ≤ Q (s.t i) input → subgroupDimension D.K ≤ rank →
      ∀ H : ℝ, Q (s.t i) output ≤ H →
        PackedPieces (Final := FinalPiece (T := T) (B := B) (F := F) (I := I) (a := a)
          (s.band i) (s.ν i) (s.weight i) H) (fun D => D.2.error)
          U (Q (s.t i) output) (delta (s.t i) A)

set_option maxHeartbeats 1600000 in
private theorem stagePartition {ι : Type w} {s : Scales ι} {l : Filter ι}
    (det : CenterSpec.hullDetectionStatement.{w})
    (center : CenterSpec.centeredEstimationsStatement.{w})
    (refinement : refinementStatement.{0,0}) (hs : s.valid l)
    {G : NilpotentLieGroup.{0,0}} {k d M : ℕ} {X : FilteredNilmanifold G k}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    (hFc : Continuous F) (hF : ∀ z, ‖F z‖ ≤ 1) (hM : 1 ≤ M)
    (hB : ChartSpec.RationalBasis B.basis M)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ (M : ℝ) * B.quotientDistance x y)
    (hf : MeanRestrictionSpec.ControlledFamily l s.t (fun _ => originalAtoms F))
    (cl : ℕ) (hcl : G.lowerCentral (cl + 1) = ⊥) (rank e : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℕ, s.almostEveryLocation l (StagePacked s B F rank e C A) := by
  classical
  induction rank generalizing e A with
  | zero =>
    obtain ⟨b, hb⟩ := eventuallyPreparePiece hFc hF cl hcl hM hB e
    obtain ⟨c, hc⟩ := eventuallyRefineOrStop det center refinement hs hFc hF hB hLip hf b hA
    refine ⟨b, hc.mp ?_⟩
    filter_upwards [hb l s.t s.h s.P hs.1.1, hs.1.1.1.eventually_ge_atTop 1] with i hi ht
    intro j hj hJ z hz hstep T a hT ha U r D hr hD H hH
    obtain ⟨P, hP, hBound, hDim⟩ := hi _ T a U r D hT.2.1 hr
    have hRank : subgroupDimension P.state.K = 0 := Nat.eq_zero_of_le_zero (hDim.symm ▸ hD)
    have hsmall : SmallResidual F (s.window i j z) (s.band i) (s.ν i) (s.weight i) P.residual
        (delta (s.t i) A) := by
      rcases hstep T a hT ha P hBound with h | ⟨S, _, _, R, D', _, hlt⟩
      · exact h
      · simp [hRank] at hlt
    let D' : FinalPiece (T := T) (B := B) (F := F) (I := s.window i j z) (a := a)
        (s.band i) (s.ν i) (s.weight i) H U :=
      ⟨P, hP, hBound.state.trans hH, hBound.period.trans hH, hBound.modulus.trans hH,
        delta (s.t i) A, hsmall.1, hsmall.2⟩
    by_cases hu : U.Nonempty
    · refine ⟨[⟨U, D'⟩], ?_, by simp [D'], by simpa using hu, ?_⟩
      · simp only [List.length_singleton, Nat.cast_one]
        exact Real.one_le_exp (pow_nonneg (by linarith) _)
      · intro p
        by_cases hp : p ∈ U
        · simp [hp, List.count_eq_one_of_mem (Finset.nodup_toList U) (Finset.mem_toList.mpr hp)]
        · simp [hp, List.count_eq_zero_of_not_mem (Finset.mem_toList.not.mpr hp)]
    · have hu' := Finset.not_nonempty_iff_eq_empty.mp hu
      exact ⟨[], by simp [(qPos (s.t i) b).le], by simp [delta, Real.exp_nonneg], by simp,
        by simp [hu']⟩
  | succ rank ih =>
    obtain ⟨b, hb⟩ := eventuallyPreparePiece hFc hF cl hcl hM hB e
    obtain ⟨c, hc⟩ := eventuallyRefineOrStop det center refinement hs hFc hF hB hLip hf
      b (A := A + 1) (by positivity)
    let A' := max (A + 1) ((c : ℝ) + 1) + 1
    obtain ⟨u, hu⟩ := ih c (A := A') (by dsimp [A']; positivity)
    let C := max b (max 1 (max c u + 1) + 1)
    refine ⟨C, (hc.and hu).mp ?_⟩
    obtain ⟨Cb, hCb, hBand⟩ := hs.1.2
    filter_upwards [hb l s.t s.h s.P hs.1.1, hBand, hs.1.1.2.1,
      hs.1.1.1.eventually_ge_atTop 3] with i hi hbi hpos ht
    intro j hj hJ z hz hstep T a hT ha U r D hr hD H hH
    let τ := s.t i
    let P := s.P i
    let I := s.window i j z
    let W := s.weight i
    let ε := delta τ (A + 1)
    let q := P / Q τ c
    have ht₁ : 1 ≤ τ := by dsimp [τ]; linarith
    have ht₂ : 2 ≤ τ := by dsimp [τ]; linarith
    have hbC : b ≤ C := le_max_left _ _
    have huC : u ≤ C := by dsimp [C]; omega
    have hP : 0 < P := zero_lt_one.trans hpos.2
    have hq : 0 < q := div_pos hP (qPos _ _)
    let SType (S : Finset ↑T.labels) :=
      {D : Piece I T B F a // D.labels = S ∧ PieceBounds τ b D ∧ subgroupDimension D.state.K ≤ rank + 1}
    let FType := FinalPiece (T := T) (B := B) (F := F) (I := I) (a := a) (s.band i) (s.ν i) W H
    let cost : Sigma FType → ℝ := fun D => D.2.error
    have hlocal (S : Finset ↑T.labels) (D : SType S) :
        (∃ F : FType S, cost ⟨S, F⟩ ≤ ε) ∨
        ∃ U ⊆ S, q ≤ (U.card : ℝ) ∧ PackedPieces cost U (Q τ u) (delta τ A') ∧
          Nonempty (SType (S \ U)) := by
      rcases hstep.1 T a hT ha D.val D.property.2.1 with h | ⟨S', hS', hq', R, D', hR, hdrop⟩
      · have hbe := (qMono ht₁ hbC).trans hH
        have hBound := D.property.2.1
        exact Or.inl ⟨⟨D.val, D.property.1, hBound.state.trans hbe,
          hBound.period.trans hbe, hBound.modulus.trans hbe, ε, h.1, h.2⟩, le_rfl⟩
      · have hSU : S' ⊆ S := D.property.1 ▸ hS'
        have hRem : S \ S' ⊆ D.val.labels := D.property.1.symm ▸ Finset.sdiff_subset
        have hD' : subgroupDimension D'.K ≤ rank :=
          Nat.le_of_lt_succ (hdrop.trans_le D.property.2.2)
        refine Or.inr ⟨S', hSU, hq', hstep.2 T a hT ha S' R D' hR hD' H
          ((qMono ht₁ huC).trans hH), ?_⟩
        exact ⟨⟨restrictPiece D.val hRem, rfl, D.property.2.1.restrict hRem, D.property.2.2⟩⟩
    obtain ⟨Dp, hDp, hBp, hRank⟩ := hi I T a U r D hT.2.1 hr
    have hPack := packRemainders cost hq (Real.exp_nonneg _) (qPos _ _).le (Real.exp_nonneg _)
      (fun S _ D => hlocal S D) U (⟨Dp, hDp, hBp, hRank.symm ▸ hD⟩ : SType U)
    have hU : (U.card : ℝ) ≤ 3 * P := by
      have hh : U.card ≤ T.labels.card := by simpa using Finset.card_le_univ U
      have hcard : T.labels.card = (s.band i).card := congrArg Finset.card hT.1
      exact (by exact_mod_cast hh.trans_eq hcard : (U.card : ℝ) ≤ (s.band i).card).trans
        (subsetCardBound hpos.2.le hbi.2.2.1)
    have hNum : (U.card : ℝ) / q ≤ 3 * Q τ c := by
      apply (div_le_iff₀ hq).mpr
      dsimp [q]
      calc
        (U.card : ℝ) ≤ 3 * P := hU
        _ = 3 * Q τ c * (P / Q τ c) := by field_simp [(qPos τ c).ne']
    refine PackedPieces.mono hPack ?_ ?_
    · let v := max c u + 1
      have h4 : 4 ≤ Q τ 1 := by
        simpa [Q, power] using (show 4 ≤ Real.exp τ by linarith [Real.add_one_le_exp τ])
      have h1 : 1 ≤ Q τ v := Real.one_le_exp (pow_nonneg (by linarith) _)
      calc
        _ ≤ 1 + (3 * Q τ c) * Q τ u :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hNum (qPos _ _).le)
        _ ≤ 1 + 3 * Q τ v := by rw [mul_assoc]; gcongr; exact qProduct ht₂ c u
        _ ≤ Q τ 1 * Q τ v := by nlinarith [mul_nonneg (sub_nonneg.mpr h4) (qPos τ v).le]
        _ ≤ Q τ C := (qProduct ht₂ 1 v).trans (qMono ht₁ (le_max_right _ _))
    · have hexp : delta τ A' ≤ ε * delta τ ((c : ℝ) + 1) :=
        exponential_product (A := A + 1) (E := (c : ℝ) + 1) ht₂
      have hcδ : 3 * Q τ c * delta τ ((c : ℝ) + 1) ≤ 1 := by
        calc
          _ = Q τ c * (3 * delta τ ((c : ℝ) + 1)) := by ring
          _ ≤ Q τ c * delta τ (c : ℝ) :=
            mul_le_mul_of_nonneg_left (tripleDelta ht (by positivity)) (qPos _ _).le
          _ = 1 := by
            simp only [Q, power, delta, Real.rpow_natCast, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        _ ≤ ε + (3 * Q τ c) * delta τ A' :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hNum (Real.exp_nonneg _))
        _ ≤ ε + ε := by
          have hε₀ : 0 ≤ ε := Real.exp_nonneg _
          apply add_le_add le_rfl
          calc
            (3 * Q τ c) * delta τ A' ≤ (3 * Q τ c) * (ε * delta τ ((c : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hexp (mul_nonneg (by norm_num) (qPos _ _).le)
            _ = ε * (3 * Q τ c * delta τ ((c : ℝ) + 1)) := by ring
            _ ≤ ε := by simpa using mul_le_mul_of_nonneg_left hcδ hε₀
        _ ≤ delta τ A := by
          have hε₀ : 0 ≤ ε := Real.exp_nonneg _
          exact (show ε + ε ≤ 3 * ε by linarith).trans (tripleDelta ht hA.le)

set_option linter.style.haveILetI false in
private theorem originalGeometry {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {X : FilteredNilmanifold G k}
    (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    (hf : AtomSpec.IsFixedObservable B F) :
    ∃ M : ℕ, 1 ≤ M ∧ ChartSpec.RationalBasis B.basis M ∧ Continuous F ∧
      B.lipschitzNorm F ≤ M ∧ (∀ x y, ‖F x - F y‖ ≤ (M : ℝ) * B.quotientDistance x y) := by
  classical
  obtain ⟨L, hL, hLip⟩ := hf.2.1
  choose a ha using Basis.rationalBrackets.{0,0} B
  let J := Fin d × Fin d × Fin d
  let R := Finset.univ.sup (fun p : J => rationalHeight (a p.1 p.2.1 p.2.2))
  let M := max R (max 1 ⌈1 + L⌉₊)
  have hM : 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hLM : 1 + L ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈1 + L⌉₊).trans (le_max_right R _))
  have hR : ChartSpec.RationalBasis B.basis M := by
    intro i j v
    have hle : rationalHeight (a i j v) ≤ R :=
      Finset.le_sup (f := fun p : J => rationalHeight (a p.1 p.2.1 p.2.2)) (Finset.mem_univ (i,j,v))
    exact ⟨a i j v, ha i j v, by exact_mod_cast hle.trans (le_max_left _ _)⟩
  have hNorm : B.lipschitzNorm F ≤ M := by
    unfold AdaptedIntegralBasis.lipschitzNorm
    let S := {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y}
    have hS : BddBelow S := ⟨0, fun _ h => h.1⟩
    have hsup : (⨆ x, ‖F x‖) ≤ 1 := ciSup_le hf.2.2
    exact (add_le_add hsup (csInf_le hS (show L ∈ S from ⟨hL, hLip⟩))).trans hLM
  have hcont : Continuous F := by
    obtain ⟨m, hm, heq⟩ := (ChainMetric.quotientMetric G k d X B).1
    have h : @Continuous _ _ m.toUniformSpace.toTopologicalSpace _ F := by
      letI := m
      have hL' : LipschitzWith ⟨L, hL⟩ F := LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm]
        change ‖F x - F y‖ ≤ L * m.toDist.dist x y
        rw [heq]
        exact hLip x y
      exact hL'.continuous
    rwa [hm] at h
  exact ⟨M, hM, hR, hcont, hNorm, lipschitz_of_controlling_norm hf.2.1 hf.2.2 hNorm⟩

private theorem originalControlled {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {G : NilpotentLieGroup.{0,0}} {k d M : ℕ} {X : FilteredNilmanifold G k}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    (ht : Tendsto t l atTop) (hf : AtomSpec.IsFixedObservable B F)
    (hB : ChartSpec.RationalBasis B.basis M) (hNorm : B.lipschitzNorm F ≤ M) :
    MeanRestrictionSpec.ControlledFamily l t (fun _ => originalAtoms F) := by
  let g₀ : X.AdaptedPolynomial :=
    ⟨fun _ => 0, fun j => by
      change G.exp 0 ∈ X.layer j
      rw [(ExpDerivative.exponential G).1.1]
      exact (X.layer j).one_mem⟩
  refine ⟨k, 1, zero_lt_one, ?_⟩
  filter_upwards [ht.eventually_ge_atTop (max (d : ℝ) (M : ℝ))] with i hi
  intro C hC
  have hm : (M : ℝ) ≤ Real.exp (t i) := ((le_max_right _ _).trans hi).trans
    (by linarith [Real.add_one_le_exp (t i)])
  have hc (g : X.AdaptedPolynomial) : ControlledSpec.IsTestAt.{0,0} k (t i) 1 (AtomSpec.nilsequence F g) := by
    refine ⟨G, k, le_rfl, X, d, B, F, ?_, ?_, ?_, hf.2.1, hf.2.2, ⟨g, rfl⟩⟩
    · simpa using (le_max_left _ _).trans hi
    · exact fun i j q => entryHeightMono (by simpa using hm) (hB i j q)
    · simpa using hNorm.trans hm
  rcases hC with h | ⟨c, g, hBound, rfl⟩
  · rw [Set.mem_singleton_iff.mp h, show (0 : IntegerSequence) = (fun _ => 0) by funext n; rfl]
    simpa [ControlledSpec.IsTestAt] using Controlled.test_contract.{0,0} k _ _ _ (AtomSpec.nilsequence F g₀) 0 (by simp) (hc g₀)
  · exact Controlled.test_contract.{0,0} k _ _ _ (AtomSpec.nilsequence F g) c hBound (hc g)

private theorem familyRankLe {G : NilpotentLieGroup.{0,0}} {k d r : ℕ} {X : FilteredNilmanifold G k}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ} {T : TranslatedGrids}
    {a : ↑T.labels → IntegerSequence} (D : Family T B F a r) :
    subgroupDimension D.K ≤ d := by
  obtain ⟨L, hL⟩ := VerticalModels.exponentialCoordinatesHom D.model.H G D.model.incl
    D.model.embedding.continuous
  have hLi : Function.Injective L := by
    intro x y hxy
    apply (Bch.diffeomorphism D.model.H).1.injective
    apply D.model.embedding.injective
    rw [← hL, ← hL, hxy]
  calc
    _ ≤ Module.finrank ℝ D.model.H.Algebra := Submodule.finrank_le _
    _ ≤ Module.finrank ℝ G.Algebra :=
      LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hLi
    _ = d := by simpa using Module.finrank_eq_card_basis B.basis

/-- The residual partition, conditional on hull detection and the centered
adjoint estimate of the frozen interfaces. -/
theorem partition_conditional
    (detection : CenterSpec.hullDetectionStatement.{w})
    (centering : CenterSpec.centeredEstimationsStatement.{w}) :
    PartitionSpec.partitionStatement.{w} := by
  intro ι l t h P X R Z band old ν μ useOld a b J V G k d M B F hf hs ho hv A hA
  let s : Scales ι := ⟨t, h, P, X, R, Z, band, old, ν, μ, useOld, a, b, J, V⟩
  have hvalid : s.valid l := ⟨hs, ho, hv⟩
  obtain ⟨H, hH, hB, hFc, hNorm, hLip⟩ := originalGeometry B F hf
  have hcontrol := originalControlled hs.1.1 hf hB hNorm
  obtain ⟨cl, hcl⟩ := (LieModule.isNilpotent_iff ℝ G.Algebra G.Algebra).mp (ExpDerivative.nilpotentAlgebra G)
  have hnil : G.lowerCentral (cl + 1) = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hcl
  obtain ⟨C, hC⟩ := stagePartition (s := s) detection centering Refinement.refinement hvalid
    hFc hf.2.2 hH hB hLip hcontrol cl hnil d 0 hA
  let C' := C + 1
  refine ⟨(C' : ℝ), by dsimp [C']; positivity, ?_⟩
  apply Scales.almostEveryLocation.mp hC
  obtain ⟨_, _, _, c, D, E, hc, hcd, hE, hwin⟩ := hv
  obtain ⟨_, _, hband⟩ := hs.2
  filter_upwards [hwin, hband, hs.1.2.1, hs.1.1.eventually_ge_atTop 2] with i hwi hbi hpi ht
  intro j hj hJ z hz hg
  dsimp only
  intro x hx
  let I := s.window i j z
  let W := s.weight i
  have hP : 0 < P i := zero_lt_one.trans hpi.2
  have hI : 0 < I.length := (mul_pos hc (mul_pos (zero_lt_one.trans hpi.1)
    (pow_pos hP j))).trans_le ((hwi.2.2.2.2 j hj hJ).1 z hz).1
  obtain ⟨T, hT⟩ := translatedWindow I (P i) (band i) (ν i) hP hI hbi.2.2.1
  obtain ⟨Dd, _, _, _⟩ := initialFamilyOnBand State.initial Word.affine
    (ExpDerivative.exponential G).1.1 hT hx
  have hC' : Q (t i) C ≤ Q (t i) C' := qMono (by linarith) (Nat.le_succ _)
  obtain ⟨L, hL, he, hn, hcover⟩ := hg T x hT hx Finset.univ 1 Dd
    (by simp [Q, power]) (familyRankLe Dd) (Q (t i) C') hC'
  have h' := assembleFinalPieces hT L (hL.trans hC') he hn (fun p => by simpa using hcover p)
  simpa only [Q, power, Real.rpow_natCast, delta, I, s, Scales.window, Scales.weight] using h'

end
end LocalUniformity.Partition

universe v8_closure_a2e4ed889e087e66_u0
theorem _root_.«LocalUniformity».«Partition».«partition» : _root_.«LocalUniformity».«PartitionSpec».«partitionStatement».{v8_closure_a2e4ed889e087e66_u0} :=
  @_root_.«LocalUniformity».«Partition».«partition_conditional».{v8_closure_a2e4ed889e087e66_u0} (@_root_.«LocalUniformity».«Center».«hull_detection».{v8_closure_a2e4ed889e087e66_u0}) (@_root_.«LocalUniformity».«Center».«centered_estimations».{v8_closure_a2e4ed889e087e66_u0})
