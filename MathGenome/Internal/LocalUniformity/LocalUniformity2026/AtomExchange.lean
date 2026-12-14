import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.AtomExchange
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Partition
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Fiber
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Controlled
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Center
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Partition
open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.AtomExchange

open AtomExchangeSpec AtomSpec CenterSpec FiberSpec PairingSpec PartitionSpec
  QuantSpec RefinementSpec StateSpec WeightMomSpec

noncomputable section

open private observable_continuous from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sel
open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
open private log_h_ge_rpow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant

private theorem fullWindow_coordinate {I : ShortInterval} {P : ℝ} {band : Finset ℕ}
    {T : TranslatedGrids} (hT : GridsAt I P band T) (n : ℤ) :
    n - ⌊I.v⌋ ∈ (fullWindow T).integers ↔ n ∈ I.integers := by
  rw [Quant.residue_coordinate (fullWindow T), Quant.residue_coordinate I]
  have hcard : (fullWindow T).integers.card = I.integers.card := by
    calc
      _ = T.N := by
        simp only [fullWindow, ShortInterval.integers, Int.card_Ioc, Int.floor_zero, zero_add,
          Int.floor_natCast, sub_zero, Int.toNat_natCast]
      _ = _ := hT.2.2.2.1
  have hfloor : ⌊(fullWindow T).v⌋ = (0 : ℤ) := by simp [fullWindow]
  rw [hcard, hfloor]
  constructor <;> rintro ⟨j, hj, he⟩ <;> exact ⟨j, hj, by omega⟩

private theorem grid_coordinate {I : ShortInterval} {P : ℝ} {band : Finset ℕ}
    {T : TranslatedGrids} (hT : GridsAt I P band T) {S : Finset ↑T.labels}
    (p : ↑(restrictGrids T S).labels) (m : ℤ) :
    ((restrictGrids T S).r p : ℤ) + (p.val : ℤ) * (m - gridOffset I p.val) =
      (p.val : ℤ) * m - ⌊I.v⌋ := by
  have hr := hT.2.2.2.2 (originalLabel p)
  change ((restrictGrids T S).r p : ℤ) + ⌊I.v⌋ =
    (p.val : ℤ) * gridOffset I p.val at hr
  rw [mul_sub]
  omega

/-- The Haar probability in the finalized piece is the one appearing
in the extension theorem, by uniqueness on the same fibre. -/
private theorem piece_extension {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {I : ShortInterval} {P : ℝ} {band : Finset ℕ}
    {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : GridArray}
    (D : Piece I T B F a) (hT : GridsAt I P band T) (hFc : Continuous F)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hperiod : (D.cover.period : ℝ) < T.P) :
    ∃ (lift : D.state.model.Y.AdaptedPolynomial)
      (b : ↑(restrictGrids T D.labels).labels → ℤ),
      (∀ p, sampleOn (fullWindow (restrictGrids T D.labels))
        (extension D.state D.cover D.haar lift b p) ∈
          closedAtomHull F (fullWindow (restrictGrids T D.labels))) ∧
      ∀ p : ↑(restrictGrids T D.labels).labels, ∀ m : ℤ,
        extension D.state D.cover D.haar lift b p ((p.val : ℤ) * m - ⌊I.v⌋) =
          averagedAtom D.state D.cover.star D.cover.plus D.cover.samples D.haar
            p (m - gridOffset I p.val) := by
  obtain ⟨μ, lift, b, hμ, _, _, _, hhull, hext⟩ :=
    Fiber.extend hFc hF D.state D.cover hperiod
  have hμD : μ = D.haar := D.haar_probability.2 μ hμ.1
  subst μ
  refine ⟨lift, b, hhull, fun p m => ?_⟩
  rw [← grid_coordinate hT p m]
  exact hext p (m - gridOffset I p.val)

private theorem divide_mem {I : ShortInterval} {p : ℕ} (hp : 0 < p) {m : ℤ} :
    m ∈ (I.divide p).integers ↔ (p : ℤ) * m ∈ I.integers := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [mem_integers, mem_integers, mem_divide I _ _ hp']
  push_cast
  rw [mul_comm]

private theorem divide_pair_mem {I : ShortInterval} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {m : ℤ} (hm : m ∈ (I.divide ((p : ℝ) * q)).integers) :
    (q : ℤ) * m ∈ (I.divide p).integers ∧ (p : ℤ) * m ∈ (I.divide q).integers := by
  have hd : I.divide ((p : ℝ) * q) = (I.divide p).divide q := by
    cases I
    simp only [ShortInterval.divide, div_div]
  have he : I.divide ((p : ℝ) * q) = (I.divide q).divide p := by
    rw [mul_comm]
    cases I
    simp only [ShortInterval.divide, div_div]
  exact ⟨(divide_mem hq).mp (hd ▸ hm), (divide_mem hp).mp (he ▸ hm)⟩

private theorem windowPairing_conjugate (I : ShortInterval) (W : ℤ → ℝ)
    (f g : IntegerSequence) :
    conjugate (windowPairing I W g f) = windowPairing I W f g := by
  simp only [windowPairing, ShortInterval.average, conjugate, ← starRingEnd_apply, map_div₀, map_sum, map_mul,
    Complex.conj_ofReal, Complex.conj_conj]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- The last pairing estimate follows from the two estimates used for selection. -/
theorem exchange_error_of_pairings (I : ShortInterval) (s : Finset ℕ)
    (ν : ℕ → ℝ) (W : ℤ → ℝ) (x y : GridArray) (u v : IntegerSequence) (e : ℝ)
    (h₁ : ‖oneGrid I s ν W y u - windowPairing I W v u‖ ≤ e)
    (h₂ : ‖twoGrid I s ν W x y - conjugate (oneGrid I s ν W y u)‖ ≤ e) :
    ‖twoGrid I s ν W x y - windowPairing I W u v‖ ≤ 2 * e := by
  have hc :
      ‖conjugate (oneGrid I s ν W y u) - windowPairing I W u v‖ ≤ e := by
    rw [← windowPairing_conjugate I W u v]
    change ‖(starRingEnd ℂ) (oneGrid I s ν W y u) -
      (starRingEnd ℂ) (windowPairing I W v u)‖ ≤ e
    rwa [← map_sub, Complex.norm_conj]
  calc
    _ ≤ ‖twoGrid I s ν W x y - conjugate (oneGrid I s ν W y u)‖ +
        ‖conjugate (oneGrid I s ν W y u) - windowPairing I W u v‖ :=
      by simpa only [dist_eq_norm] using
        dist_triangle (twoGrid I s ν W x y) (conjugate (oneGrid I s ν W y u))
          (windowPairing I W u v)
    _ ≤ 2 * e := by linarith

/-- A closed convex feasibility relation with a compact output constraint
extends from the generators to the entire closed convex hull of inputs. -/
private theorem convexHull_feasible {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set X} {K : Set Y} {R : Set (X × Y)}
    (hK : IsCompact K) (hKconv : Convex ℝ K) (hR : IsClosed R) (hconv : Convex ℝ R)
    (hA : ∀ x ∈ A, ∃ y ∈ K, (x, y) ∈ R) :
    ∀ x ∈ closure (convexHull ℝ A), ∃ y, (x, y) ∈ R := by
  let S := Prod.fst '' (R ∩ (Set.univ ×ˢ K))
  have hclosed : IsClosed S := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have heq : S = Prod.fst '' ((fun xy : X × K => (xy.1, (xy.2 : Y))) ⁻¹' R) := by
      ext x
      constructor
      · rintro ⟨⟨x', y⟩, ⟨hr, -, hy⟩, rfl⟩
        exact ⟨(x', ⟨y, hy⟩), hr, rfl⟩
      · rintro ⟨⟨x', y⟩, hr, rfl⟩
        exact ⟨(x', y), ⟨hr, Set.mem_univ _, y.property⟩, rfl⟩
    rw [heq]
    exact isClosedMap_fst_of_compactSpace _ (hR.preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  suffices h : closure (convexHull ℝ A) ⊆ S by
    intro x hx
    obtain ⟨⟨x', y⟩, hy, rfl⟩ := h hx
    exact ⟨y, hy.1⟩
  apply closure_minimal _ hclosed
  apply convexHull_min
  · intro x hx
    obtain ⟨y, hy, hr⟩ := hA x hx
    exact ⟨(x, y), ⟨hr, Set.mem_univ _, hy⟩, rfl⟩
  · exact (hconv.inter (convex_univ.prod hKconv)).linear_image (LinearMap.fst ℝ X Y)

private theorem translated_hull {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ) (I J : ShortInterval)
    (c : ℤ) (hc : ∀ n ∈ I.integers, n + c ∈ J.integers)
    (f : IntegerSequence) (hf : sampleOn J f ∈ closedAtomHull F J) :
    sampleOn I (fun n => f (n + c)) ∈ closedAtomHull F I := by
  let j (n : I.integers) : J.integers := ⟨n.val + c, hc n n.property⟩
  let L : IntervalSample J →ₗ[ℝ] IntervalSample I :=
    { toFun := fun u n => u (j n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hLc : Continuous L := continuous_pi fun n => continuous_apply (j n)
  have hLa : L '' atomSet F J ⊆ atomSet F I := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu with hu | ⟨a, g, ha, rfl⟩
    · have hu' : u = 0 := hu
      rw [hu', map_zero]
      exact Set.mem_union_left _ rfl
    · obtain ⟨g', hg'⟩ := Word.affine G k X.toFilteredLieGroup 1 (c : ℝ)
        (FilteredLieGroup.AdaptedPolynomial.eval g) ⟨g, rfl⟩
      refine Set.mem_union_right _ ⟨a, g', ha, ?_⟩
      funext n
      change a * F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g (((n.val + c : ℤ) : ℝ)))) =
        a * F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g' (n.val : ℝ)))
      rw [hg']
      push_cast
      rw [one_mul]
  have himage : L (sampleOn J f) ∈ closure (L '' convexHull ℝ (atomSet F J)) :=
    image_closure_subset_closure_image hLc ⟨_, hf, rfl⟩
  rw [L.image_convexHull] at himage
  exact closure_mono (convexHull_mono hLa) himage

private theorem measurable_oneGrid {Z : Type*} [MeasurableSpace Z]
    (I : Z → ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (x : Z → GridArray) (C : Z → IntegerSequence)
    (hIv : Measurable fun z => (I z).v) (hIL : Measurable fun z => (I z).length)
    (hx : Measurable x) (hC : Measurable C) :
    Measurable (fun z => oneGrid (I z) s ν W (x z) (C z)) := by
  simp only [oneGrid, weightedAverage, Complex.real_smul]
  apply Finset.measurable_sum
  intro p _
  apply measurable_const.mul
  apply Sel.windowAverage (fun z => (I z).divide p) (fun _ => W)
  · exact hIv.div_const _
  · exact hIL.div_const _
  · exact fun _ => measurable_const
  · intro m
    change Measurable (fun z => x z p m * star (C z ((p : ℤ) * m)))
    exact (measurable_pi_apply m |>.comp ((measurable_pi_apply p).comp hx)).mul
      (Complex.continuous_conj.measurable.comp ((measurable_pi_apply _).comp hC))

private theorem measurable_twoGrid {Z : Type*} [MeasurableSpace Z]
    (I : Z → ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (x y : Z → GridArray)
    (hIv : Measurable fun z => (I z).v) (hIL : Measurable fun z => (I z).length)
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun z => twoGrid (I z) s ν W (x z) (y z)) := by
  simp only [twoGrid, weightedAverage, Complex.real_smul, twoGridTerm]
  apply Finset.measurable_sum
  intro p _
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro q _
  apply measurable_const.mul
  apply Sel.windowAverage (fun z => (I z).divide ((p : ℝ) * q)) (fun _ => W)
  · exact hIv.div_const _
  · exact hIL.div_const _
  · exact fun _ => measurable_const
  · intro m
    change Measurable (fun z => x z p ((q : ℤ) * m) * star (y z q ((p : ℤ) * m)))
    exact (measurable_pi_apply _ |>.comp ((measurable_pi_apply p).comp hx)).mul
      (Complex.continuous_conj.measurable.comp ((measurable_pi_apply _).comp ((measurable_pi_apply q).comp hy)))

/-- Apply the selection theorem on location-input pairs, so a single
measurable output function works for all measurable input families. -/
private theorem joint_selection {Z A U : Type*} [MeasurableSpace Z]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [TopologicalSpace U] [CompactSpace U] [MeasurableSpace U]
    (a₀ : ℕ → A) (u₀ : ℕ → U) (D : Z → A → U → ℝ)
    (ha : DenseRange a₀) (hu : DenseRange u₀)
    (hc : ∀ z, Continuous (fun p : A × U => D z p.1 p.2))
    (hm : ∀ j, Measurable (fun p : Z × A => D p.1 p.2 (u₀ j)))
    (ε : ℝ) (hε : 0 < ε) (S : Set (Z × A)) (uZero : U)
    (hS : MeasurableSet S) (hzero : ∀ p ∈ S, D p.1 p.2 uZero = ⨅ u, D p.1 p.2 u) :
    ∃ Usel : Z × A → U, Measurable Usel ∧ (∀ p ∈ S, Usel p = uZero) ∧
      ∀ p, D p.1 p.2 (Usel p) < (⨆ a, ⨅ u, D p.1 a u) + ε := by
  let D' (p : Z × A) (a : A) (u : U) := D p.1 a u
  have hDc (p : Z × A) : Continuous (fun q : A × U => D' p q.1 q.2) := hc p.1
  have hDm (j : ℕ) : Measurable (fun p : (Z × A) × A => D' p.1 p.2 (u₀ j)) :=
    (hm j).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨_, _, _, _, hsel⟩ := Sel.selection a₀ u₀ D' ha hu hDc hDm
  obtain ⟨_, Usel, _, hU, _, hUzero, _, hUbound⟩ :=
    hsel Prod.snd measurable_snd ε hε S uZero hS hzero
  exact ⟨Usel, hU, hUzero, fun p => (hUbound p).2⟩

private def subsetMass (s S : Finset ℕ) (ν : ℕ → ℝ) : ℝ :=
  ∑ p ∈ s.filter (· ∈ S), ν p

private def centeredIndicator (s S : Finset ℕ) (ν : ℕ → ℝ) (p : ℕ) : ℂ :=
  ((if p ∈ S then 1 else 0) : ℝ) - subsetMass s S ν

private theorem centeredIndicator_centered (s S : Finset ℕ) (ν : ℕ → ℝ)
    (hν : IsProbabilityWeight s ν) : LabelCentered s ν (centeredIndicator s S ν) := by
  have h₀ : 0 ≤ subsetMass s S ν :=
    Finset.sum_nonneg fun p hp => hν.1 p (Finset.mem_filter.mp hp).1
  have h₁ : subsetMass s S ν ≤ 1 := by
    rw [← hν.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => hν.1 p hp
  constructor
  · intro p _
    simp only [centeredIndicator, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    split <;> rw [abs_le] <;> constructor <;> linarith
  · have hsum : ∑ p ∈ s, ν p * (if p ∈ S then (1 : ℝ) else 0) = subsetMass s S ν := by
      simp [subsetMass, Finset.sum_filter, mul_ite]
    have h : ∑ p ∈ s, ν p * ((if p ∈ S then (1 : ℝ) else 0) - subsetMass s S ν) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hsum, ← Finset.sum_mul, hν.2, one_mul, sub_self]
    simp only [weightedAverage, Complex.real_smul, centeredIndicator, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_eq_zero]
    exact h

private theorem restricted_lift_decomposition (s S : Finset ℕ) (ν : ℕ → ℝ)
    (C : IntegerSequence) (p : ℕ) (m : ℤ) :
    (if p ∈ S then liftSequence C p m else 0) =
      (subsetMass s S ν : ℂ) * liftSequence C p m +
        labelMultiple (centeredIndicator s S ν) C p m := by
  unfold labelMultiple centeredIndicator
  split <;> push_cast <;> ring

/-- The original array equals the piece residual sum plus the restrictions
of full-window hull elements. -/
private theorem partition_extensions {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {I : ShortInterval} {P : ℝ} {band : Finset ℕ}
    {T : TranslatedGrids} {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    {a : GridArray} {count : ℕ} (D : Fin count → Piece I T B F a)
    (hT : GridsAt I P band T) (hFc : Continuous F) (hF : ∀ x, ‖F x‖ ≤ 1)
    (hperiod : ∀ i, ((D i).cover.period : ℝ) < T.P)
    (hs : ∀ p : ↑T.labels, ∃! i, p ∈ (D i).labels) :
    ∃ C : ℕ → IntegerSequence,
      (∀ p ∈ band, sampleOn I (C p) ∈ closedAtomHull F I) ∧
      ∀ p ∈ band, ∀ m,
        a p m = (∑ i, (D i).residual p m) + C p ((p : ℤ) * m) := by
  classical
  let located (p : ↑T.labels) := (hs p).exists.choose
  have hlocated (p : ↑T.labels) : p ∈ (D (located p)).labels :=
    (hs p).exists.choose_spec
  have hunique (p : ↑T.labels) (i : Fin count) (hi : p ∈ (D i).labels) :
      i = located p := (hs p).unique hi (hlocated p)
  let q (p : ↑T.labels) : ↑(restrictGrids T (D (located p)).labels).labels :=
    ⟨p, Finset.mem_image.mpr ⟨p, hlocated p, rfl⟩⟩
  choose lift b hhull hext using fun i => piece_extension (D i) hT hFc hF (hperiod i)
  let extend (p : ↑T.labels) : IntegerSequence := fun n =>
    extension (D (located p)).state (D (located p)).cover (D (located p)).haar
      (lift (located p)) (b (located p)) (q p) (n - ⌊I.v⌋)
  let C (p : ℕ) : IntegerSequence := if hp : p ∈ T.labels then extend ⟨p, hp⟩ else 0
  have hlabel (p : ℕ) (hp : p ∈ band) : p ∈ T.labels := hT.1.symm ▸ hp
  refine ⟨C, ?_, ?_⟩
  · intro p hp
    simp only [C, dite_eq_left (hlabel p hp)]
    apply translated_hull F I (fullWindow T) (-⌊I.v⌋)
    · intro n hn
      simpa only [← sub_eq_add_neg] using (fullWindow_coordinate hT n).mpr hn
    · exact hhull (located ⟨p, hlabel p hp⟩) (q ⟨p, hlabel p hp⟩)
  · intro p hp m
    let x : ↑T.labels := ⟨p, hlabel p hp⟩
    have hsum : (∑ i, (D i).residual p m) = (D (located x)).residual p m := by
      refine Finset.sum_eq_single (located x) (fun i _ hi => ?_) (fun hi => ?_)
      · apply dite_eq_right
        intro hmem
        obtain ⟨y, hy, hval⟩ := Finset.mem_image.mp hmem
        have he : y = x := Subtype.ext hval
        exact hi (hunique x i (he ▸ hy))
      · exact (hi (Finset.mem_univ _)).elim
    rw [hsum]
    unfold Piece.residual C
    rw [dite_eq_left (q x).property, dite_eq_left (hlabel p hp)]
    change a p m = a p m - _ + extend x ((p : ℤ) * m)
    dsimp only [extend]
    rw [hext (located x) (q x) m]
    abel

private theorem grouped_exchange_error {ι : Type*} (groups : Finset ι)
    (s : Finset ℕ) (ν : ℕ → ℝ) (S : ι → Finset ℕ) (C : ι → IntegerSequence)
    (L : GridArray →ₗ[ℂ] ℂ) (R : IntegerSequence →ₗ[ℂ] ℂ) (e : ℝ)
    (hν : IsProbabilityWeight s ν)
    (hmass : ∑ i ∈ groups, subsetMass s (S i) ν = 1)
    (hmodule : ∀ i ∈ groups, ‖L (liftSequence (C i)) - R (C i)‖ ≤ e)
    (hcenter : ∀ i ∈ groups, ‖L (labelMultiple (centeredIndicator s (S i) ν) (C i))‖ ≤ e) :
    ‖L (∑ i ∈ groups, fun p m => if p ∈ S i then liftSequence (C i) p m else 0) -
      R (∑ i ∈ groups, (subsetMass s (S i) ν : ℂ) • C i)‖ ≤
        ((groups.card : ℝ) + 1) * e := by
  classical
  let w i := subsetMass s (S i) ν
  have hw (i : ι) : 0 ≤ w i :=
    Finset.sum_nonneg fun p hp => hν.1 p (Finset.mem_filter.mp hp).1
  have hsplit (i : ι) :
      (fun p m => if p ∈ S i then liftSequence (C i) p m else 0) =
        (w i : ℂ) • liftSequence (C i) +
          labelMultiple (centeredIndicator s (S i) ν) (C i) := by
    funext p m
    exact restricted_lift_decomposition s (S i) ν (C i) p m
  simp_rw [hsplit, map_sum, map_add, map_smul,
    ← Finset.sum_sub_distrib, smul_eq_mul]
  calc
    _ ≤ ∑ i ∈ groups,
        ‖(w i : ℂ) * L (liftSequence (C i)) +
          L (labelMultiple (centeredIndicator s (S i) ν) (C i)) -
          (w i : ℂ) * R (C i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ groups, (w i * e + e) := by
      apply Finset.sum_le_sum
      intro i hi
      have heq :
          (w i : ℂ) * L (liftSequence (C i)) +
              L (labelMultiple (centeredIndicator s (S i) ν) (C i)) -
              (w i : ℂ) * R (C i) =
            (w i : ℂ) * (L (liftSequence (C i)) - R (C i)) +
              L (labelMultiple (centeredIndicator s (S i) ν) (C i)) := by ring
      rw [heq]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hcenter i hi))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hmodule i hi) (hw i)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      change (∑ i ∈ groups, subsetMass s (S i) ν) * e + _ = _
      rw [hmass]
      simp [add_mul, add_comm]

private theorem weighted_hull {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ) (I : ShortInterval)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (C : ι → IntegerSequence)
    (h₀ : ∀ i ∈ s, 0 ≤ w i) (h₁ : ∑ i ∈ s, w i = 1)
    (hC : ∀ i ∈ s, sampleOn I (C i) ∈ closedAtomHull F I) :
    sampleOn I (∑ i ∈ s, (w i : ℂ) • C i) ∈ closedAtomHull F I := by
  have h := (convex_convexHull ℝ (atomSet F I)).closure.sum_mem h₀ h₁ hC
  have heq : sampleOn I (∑ i ∈ s, (w i : ℂ) • C i) =
      ∑ i ∈ s, w i • sampleOn I (C i) := by
    funext n
    simp only [sampleOn, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [heq]
  exact h

private def weightedPairingLinear (I : ShortInterval) (W : ℤ → ℝ)
    (f : IntegerSequence) : IntegerSequence →ₗ[ℂ] ℂ where
  toFun u := windowPairing I W u f
  map_add' u v := by
    simp only [windowPairing, ShortInterval.average, Pi.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib, add_div]
  map_smul' r u := by
    simp only [windowPairing, ShortInterval.average, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring

private def rowLinear (p : ℕ) (q : ℤ) : GridArray →ₗ[ℂ] IntegerSequence where
  toFun a m := a p (q * m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def oneGridLinear (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (C : IntegerSequence) : GridArray →ₗ[ℂ] ℂ :=
  ∑ p ∈ s, (ν p : ℂ) •
    ((weightedPairingLinear (I.divide p) W (liftSequence C p)).comp (rowLinear p 1))

private theorem oneGridLinear_apply (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (C : IntegerSequence) (x : GridArray) :
    oneGridLinear I s ν W C x = oneGrid I s ν W x C := by
  simp only [oneGridLinear, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul, weightedPairingLinear, LinearMap.coe_mk,
    AddHom.coe_mk, rowLinear, one_mul, windowPairing, liftSequence,
    oneGrid, weightedAverage, Complex.real_smul]

private def twoGridLinear (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (y : GridArray) : GridArray →ₗ[ℂ] ℂ :=
  ∑ p ∈ s, (ν p : ℂ) • ∑ q ∈ s, (ν q : ℂ) •
    ((weightedPairingLinear (I.divide ((p : ℝ) * q)) W (fun m => y q ((p : ℤ) * m))).comp
      (rowLinear p (q : ℤ)))

private theorem twoGridLinear_apply (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (y x : GridArray) :
    twoGridLinear I s ν W y x = twoGrid I s ν W x y := by
  simp only [twoGridLinear, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul, weightedPairingLinear, LinearMap.coe_mk,
    AddHom.coe_mk, rowLinear, windowPairing, twoGrid, twoGridTerm, weightedAverage,
    Complex.real_smul]

private def sequenceDilation (p : ℕ) : IntegerSequence →ₗ[ℂ] IntegerSequence where
  toFun u m := u ((p : ℤ) * m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def oneGridConjLinear (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (y : GridArray) : IntegerSequence →ₗ[ℂ] ℂ :=
  ∑ p ∈ s, (ν p : ℂ) •
    ((weightedPairingLinear (I.divide p) W (y p)).comp (sequenceDilation p))

private theorem oneGridConjLinear_apply (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (y : GridArray) (C : IntegerSequence) :
    oneGridConjLinear I s ν W y C = conjugate (oneGrid I s ν W y C) := by
  unfold oneGridConjLinear oneGrid weightedAverage
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul,
    weightedPairingLinear, LinearMap.coe_mk, AddHom.coe_mk, sequenceDilation,
    Complex.real_smul, conjugate, ← starRingEnd_apply, map_sum, map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro p _
  have h := windowPairing_conjugate (I.divide p) W (liftSequence C p) (y p)
  exact congrArg ((ν p : ℂ) * ·) h.symm

private theorem grouped_oneGrid_error {ι : Type*} (groups : Finset ι)
    (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (S : ι → Finset ℕ) (C : ι → IntegerSequence) (G : IntegerSequence) (e : ℝ)
    (hν : IsProbabilityWeight s ν)
    (hmass : ∑ i ∈ groups, subsetMass s (S i) ν = 1)
    (hmodule : ∀ i ∈ groups,
      ‖oneGrid I s ν W (liftSequence (C i)) G - windowPairing I W (C i) G‖ ≤ e)
    (hcenter : ∀ i ∈ groups,
      ‖oneGrid I s ν W (labelMultiple (centeredIndicator s (S i) ν) (C i)) G‖ ≤ e) :
    ‖oneGrid I s ν W (∑ i ∈ groups,
      fun p m => if p ∈ S i then liftSequence (C i) p m else 0) G -
      windowPairing I W (∑ i ∈ groups, (subsetMass s (S i) ν : ℂ) • C i) G‖ ≤
      ((groups.card : ℝ) + 1) * e := by
  simpa only [oneGridLinear_apply, weightedPairingLinear, LinearMap.coe_mk, AddHom.coe_mk] using
    (grouped_exchange_error groups s ν S C (oneGridLinear I s ν W G)
      (weightedPairingLinear I W G) e hν hmass (by simpa only [oneGridLinear_apply, weightedPairingLinear, LinearMap.coe_mk, AddHom.coe_mk] using hmodule)
      (by simpa only [oneGridLinear_apply] using hcenter))

private theorem grouped_twoGrid_error {ι : Type*} (groups : Finset ι)
    (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (S : ι → Finset ℕ) (C : ι → IntegerSequence) (y : GridArray) (e : ℝ)
    (hν : IsProbabilityWeight s ν)
    (hmass : ∑ i ∈ groups, subsetMass s (S i) ν = 1)
    (hmodule : ∀ i ∈ groups,
      ‖twoGrid I s ν W (liftSequence (C i)) y - conjugate (oneGrid I s ν W y (C i))‖ ≤ e)
    (hcenter : ∀ i ∈ groups,
      ‖twoGrid I s ν W (labelMultiple (centeredIndicator s (S i) ν) (C i)) y‖ ≤ e) :
    ‖twoGrid I s ν W (∑ i ∈ groups,
      fun p m => if p ∈ S i then liftSequence (C i) p m else 0) y -
      conjugate (oneGrid I s ν W y (∑ i ∈ groups, (subsetMass s (S i) ν : ℂ) • C i))‖ ≤
      ((groups.card : ℝ) + 1) * e := by
  simpa only [twoGridLinear_apply, oneGridConjLinear_apply] using
    (grouped_exchange_error groups s ν S C (twoGridLinear I s ν W y)
      (oneGridConjLinear I s ν W y) e hν hmass
      (by simpa only [twoGridLinear_apply, oneGridConjLinear_apply] using hmodule)
      (by simpa only [twoGridLinear_apply] using hcenter))

/-- A fixed integral basis has a single bound on the heights of all its
structure constants. -/
private theorem fixed_basis_bound {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) :
    ∃ H : ℕ, 1 ≤ H ∧ ChartSpec.RationalBasis B.basis H := by
  choose q hq using Basis.rationalBrackets B
  let Q := (Finset.univ : Finset (Fin d × Fin d × Fin d)).sup
    (fun x => rationalHeight (q x.1 x.2.1 x.2.2))
  refine ⟨Q + 1, Nat.succ_le_succ (Nat.zero_le _), fun i j l => ⟨q i j l, hq i j l, ?_⟩⟩
  have hQ : rationalHeight (q i j l) ≤ Q :=
    Finset.le_sup (f := fun x : Fin d × Fin d × Fin d =>
      rationalHeight (q x.1 x.2.1 x.2.2)) (Finset.mem_univ (i, j, l))
  exact_mod_cast hQ.trans (Nat.le_succ Q)

private theorem original_atoms_controlled {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {X : FilteredNilmanifold G k}
    (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    (hF : IsFixedObservable B F) (ht : Tendsto t l atTop) :
    MeanRestrictionSpec.ControlledFamily l t (fun _ => originalAtoms F) := by
  obtain ⟨H, _, hH⟩ := fixed_basis_bound B
  obtain ⟨D, hD, hLip⟩ := hF.2.1
  have hnorm : B.lipschitzNorm F ≤ 1 + D := by
    unfold AdaptedIntegralBasis.lipschitzNorm
    have : Nonempty X.Quotient := ⟨QuotientGroup.mk 1⟩
    exact add_le_add (ciSup_le hF.2.2)
      (csInf_le ⟨0, fun _ h => h.1⟩ ⟨hD, hLip⟩)
  refine ⟨k, 1, zero_lt_one, ?_⟩
  filter_upwards [ht.eventually_ge_atTop (max (d : ℝ) (max (H : ℝ) (1 + D)))] with i hi
  have hdim := (le_max_left (d : ℝ) _).trans hi
  have hheight : (H : ℝ) ≤ Real.exp (t i) :=
    (le_max_left (H : ℝ) (1 + D)).trans
      ((le_max_right (d : ℝ) _).trans (hi.trans (show t i ≤ Real.exp (t i) from by linarith [Real.add_one_le_exp (t i)])))
  have hnorm' : B.lipschitzNorm F ≤ Real.exp (t i) :=
    hnorm.trans ((le_max_right (H : ℝ) (1 + D)).trans
      ((le_max_right (d : ℝ) _).trans (hi.trans (show t i ≤ Real.exp (t i) from by linarith [Real.add_one_le_exp (t i)]))))
  have htest (p : X.AdaptedPolynomial) :
      ControlledSpec.HasTestBounds.{0,0} k (t i) (Real.exp (t i)) (Real.exp (t i))
        (nilsequence F p) :=
    ⟨G, k, le_rfl, X, d, B, F, hdim,
      fun i j r => by
        obtain ⟨q, hq, hq'⟩ := hH i j r
        exact ⟨q, hq, hq'.trans hheight⟩,
      hnorm', hF.2.1, hF.2.2, p, rfl⟩
  intro u hu
  rw [ControlledSpec.IsTestAt, Real.rpow_one]
  rcases hu with hu | ⟨c, p, hc, rfl⟩
  · have hzero : u = 0 := hu
    let p : X.AdaptedPolynomial :=
      ⟨fun _ => 0, fun i => by
        change G.exp 0 ∈ X.layer i
        rw [show G.exp 0 = 1 by
          simpa [NilpotentLieGroup.realPower] using Bch.integerPower G 1 0]
        exact (X.layer i).one_mem⟩
    rw [hzero]
    change ControlledSpec.HasTestBounds k (t i) (Real.exp (t i)) (Real.exp (t i)) (fun _ => 0)
    simpa using Controlled.test_contract k (t i) (Real.exp (t i)) (Real.exp (t i))
      (nilsequence F p) 0 (by simp) (htest p)
  · exact Controlled.test_contract k (t i) (Real.exp (t i)) (Real.exp (t i))
      (nilsequence F p) c hc (htest p)

/-- Transfer the net of a final piece to physical full-window coordinates.
The representatives are extensions of labels from that same piece. -/
private theorem piece_extension_net (s k : ℕ) :
    ∃ c₁ c₂ : ℕ, ∀ {G : NilpotentLieGroup.{0,0}} {d : ℕ}
    {X : FilteredNilmanifold G k} {I : ShortInterval} {P : ℝ} {band : Finset ℕ}
    {T : TranslatedGrids} {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    {a : GridArray} (D : Piece I T B F a), GridsAt I P band T →
    Continuous F → (∀ x, ‖F x‖ ≤ 1) → (D.cover.period : ℝ) < T.P →
    ∀ {M J : ℕ}, G.lowerCentral (s + 1) = ⊥ → 1 ≤ M → D.bound ≤ M →
    1 ≤ J → (T.N : ℝ) ≤ T.V + 1 → 1 ≤ T.V → T.P ≤ T.V →
    ChartSpec.RationalBasis B.basis M →
    (∀ x y, ‖F x - F y‖ ≤ (M : ℝ) * B.quotientDistance x y) →
    let H := M * ChainMetricSpec.budget d ((k + 2) * 2 ^ (k + 1) * M) c₁ *
      ChainMetricSpec.budget d M c₂
    let mesh := ⌈(1 + H) * (J : ℝ) * (M : ℝ) * (k + 2) ^ 2 * 2 ^ (k + 5)⌉₊
    ∃ (C : ↑(restrictGrids T D.labels).labels → IntegerSequence)
      (R : Finset ↑(restrictGrids T D.labels).labels),
      R.card ≤ (2 * M * mesh + 1) ^ (d * (k + 1) + 4) *
        D.cover.modulus ^ (d * (k + 1)) * D.cover.period ^ 2 ∧
      (∀ p, sampleOn I (C p) ∈ closedAtomHull F I) ∧
      (∀ p : ↑(restrictGrids T D.labels).labels, ∀ m : ℤ,
        C p ((p.val : ℤ) * m) = averagedAtom D.state D.cover.star D.cover.plus
          D.cover.samples D.haar p (m - gridOffset I p.val)) ∧
      ∀ p, ∃ q ∈ R, ∀ n ∈ I.integers, ‖C p n - C q n‖ ≤ 1 / (J : ℝ) := by
  obtain ⟨c₁, c₂, hnet⟩ := Fiber.net.{0,0} s k
  refine ⟨c₁, c₂, ?_⟩
  intro G d X I P band T B F a D hT hFc hF hperiod M J hG hM hQ hJ hN hV hP hB hLip
  dsimp only
  obtain ⟨lift, b, hhull, hext⟩ := piece_extension D hT hFc hF hperiod
  obtain ⟨R, hR, happrox⟩ := hnet (T := restrictGrids T D.labels) hG hM hQ hJ hN hV hP hB hF hLip
    D.state D.cover D.haar D.haar_probability lift b
  let C p n := extension D.state D.cover D.haar lift b p (n - ⌊I.v⌋)
  refine ⟨C, R, hR, ?_, hext, ?_⟩
  · intro p
    apply translated_hull F I (fullWindow T) (-⌊I.v⌋)
    · intro n hn
      simpa only [← sub_eq_add_neg] using (fullWindow_coordinate hT n).mpr hn
    · exact hhull p
  · intro p
    obtain ⟨q, hq, hclose⟩ := happrox p
    refine ⟨q, hq, fun n hn => ?_⟩
    exact hclose ⟨n - ⌊I.v⌋, (fullWindow_coordinate hT n).mpr hn⟩

/-- A choice of one net label per prime gives a partition of the band and
therefore preserves the total label mass. -/
private theorem group_partition {ι : Type*} [Fintype ι] (s : Finset ℕ)
    (ν : ℕ → ℝ) (hν : IsProbabilityWeight s ν) (g : ↑s → ι) :
    ∃ S : ι → Finset ℕ, (∀ p : ↑s, ∀ i, p.val ∈ S i ↔ g p = i) ∧
      ∑ i : ι, subsetMass s (S i) ν = 1 := by
  classical
  let S i := (s.attach.filter (fun p => g p = i)).image Subtype.val
  have hS (p : ↑s) (i : ι) : p.val ∈ S i ↔ g p = i := by
    constructor
    · intro h
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h
      have hqp : q = p := Subtype.ext heq
      exact (congrArg g hqp.symm).trans (Finset.mem_filter.mp hq).2
    · intro h
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, rfl⟩
  refine ⟨S, hS, ?_⟩
  have hmass (i : ι) :
      subsetMass s (S i) ν = ∑ p ∈ s.attach.filter (fun p => g p = i), ν p.val := by
    symm
    rw [← Finset.sum_image (fun p _ q _ h => Subtype.ext h)]
    unfold subsetMass
    congr 1
    change S i = s.filter (· ∈ S i)
    ext n
    rw [Finset.mem_filter]
    constructor
    · intro hn
      have hn' : n ∈ s := by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hn
        exact p.property
      exact ⟨hn', hn⟩
    · exact And.right
  simp only [hmass]
  calc
    _ = ∑ p ∈ s.attach, ν p.val :=
      Finset.sum_fiberwise s.attach g (fun p : ↑s => ν p.val)
    _ = 1 := by rw [Finset.sum_attach, hν.2]

private theorem chosen_group_eval {ι : Type*} [Fintype ι] {s : Finset ℕ}
    (g : ↑s → ι) (S : ι → Finset ℕ)
    (hS : ∀ p : ↑s, ∀ i, p.val ∈ S i ↔ g p = i)
    (C : ι → IntegerSequence) (p : ↑s) (m : ℤ) :
    (∑ i : ι, (fun p m => if p ∈ S i then liftSequence (C i) p m else 0) : GridArray)
      p m = C (g p) ((p.val : ℤ) * m) := by
  classical
  simp only [Finset.sum_apply, hS, liftSequence]
  simp

/-- Scale the pairing mass estimate to an arbitrary positive sup-norm
bound for the first array. -/
private theorem twoGrid_le_scaled_mass (hmass : pairingMassStatement)
    (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (hI : 0 < I.length) (hp : ∀ p ∈ s, p.Prime) (hν : ∀ p ∈ s, 0 ≤ ν p)
    (hW : ∀ n, 0 ≤ W n) (hW' : ∀ p ∈ s, ∀ n : ℤ, W ((p : ℤ) * n) = W n)
    (x y : GridArray) (ε : ℝ) (hε : 0 < ε)
    (hx : ∀ p ∈ s, ∀ m ∈ (I.divide p).integers, ‖x p m‖ ≤ ε) (hy : GridUnit I s y) :
    ‖twoGrid I s ν W x y‖ ≤ ε * (firstMass I s ν W + diagonalMass I s ν W) := by
  let x' : GridArray := ((ε : ℂ)⁻¹) • x
  have hunit : GridUnit I s x' := by
    intro p hp m hm
    change ‖(ε : ℂ)⁻¹ * x p m‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε.le, ← div_eq_inv_mul]
    exact (div_le_one hε).mpr (hx p hp m hm)
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have heq : (ε : ℂ) • x' = x := by
    simp [x', smul_smul, hε']
  have hEqPairing : twoGrid I s ν W x y = (ε : ℂ) * twoGrid I s ν W x' y := by
    simpa only [twoGridLinear_apply, smul_eq_mul] using
      (congrArg (twoGridLinear I s ν W y) heq).symm.trans (map_smul _ _ _)
  rw [hEqPairing, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  exact mul_le_mul_of_nonneg_left (hmass I s ν W hI hp hν hW hW' x' y hunit hy) hε.le

private theorem hullArray_unit {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) {F : X.Quotient → ℂ}
    (hF : IsFixedObservable B F) {I : ShortInterval} {s : Finset ℕ} {x : GridArray}
    (hx : IsAtomArray F I s x) : GridUnit I s x := by
  intro p hp m hm
  exact Atoms.closedAtomHullUnitBound B F (I.divide p) hF _ (hx p hp) ⟨m, hm⟩

private def extendSample {s : Finset ℤ} (x : s → ℂ) : IntegerSequence :=
  fun n => if hn : n ∈ s then x ⟨n, hn⟩ else 0

private theorem extendSample_eval {s : Finset ℤ} (x : s → ℂ) (n : s) :
    extendSample x n = x n := by simp [extendSample, n.property]

private theorem extendSample_continuous {s : Finset ℤ} :
    Continuous (extendSample (s := s)) := by
  apply continuous_pi
  intro n
  by_cases hn : n ∈ s
  · simpa [extendSample, hn] using
      (continuous_apply (⟨n, hn⟩ : s) : Continuous (fun x : s → ℂ => x ⟨n, hn⟩))
  · simp [extendSample, hn, continuous_const]

private def extendGrid {s : Finset ℕ} {J : s → Finset ℤ}
    (x : ∀ p : s, J p → ℂ) : GridArray :=
  fun p => if hp : p ∈ s then extendSample (x ⟨p, hp⟩) else 0

private theorem extendGrid_eval {s : Finset ℕ} {J : s → Finset ℤ}
    (x : ∀ p : s, J p → ℂ) (p : s) (m : J p) :
    extendGrid x p m = x p m := by simp [extendGrid, p.property, extendSample_eval]

private theorem extendGrid_continuous {s : Finset ℕ} {J : s → Finset ℤ} :
    Continuous (extendGrid (J := J)) := by
  apply continuous_pi
  intro p
  by_cases hp : p ∈ s
  · simp only [extendGrid, dite_eq_left hp]
    exact (extendSample_continuous (s := J ⟨p, hp⟩)).comp (continuous_apply (⟨p, hp⟩ : s))
  · simp [extendGrid, hp, continuous_const]

private theorem oneGrid_congr_samples (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (hp : ∀ p ∈ s, 0 < p) {x x' : GridArray} {C C' : IntegerSequence}
    (hx : ∀ p ∈ s, sampleOn (I.divide p) (x p) = sampleOn (I.divide p) (x' p))
    (hC : sampleOn I C = sampleOn I C') :
    oneGrid I s ν W x C = oneGrid I s ν W x' C' := by
  unfold oneGrid weightedAverage
  apply Finset.sum_congr rfl
  intro p hp'
  try dsimp only
  apply congrArg (fun z : ℂ => ν p • z)
  unfold ShortInterval.average
  apply congrArg (fun z : ℂ => z / ((I.divide p).length : ℂ))
  apply Finset.sum_congr rfl
  intro m hm
  have h₁ : x p m = x' p m := congrFun (hx p hp') ⟨m, hm⟩
  have h₂ : C ((p : ℤ) * m) = C' ((p : ℤ) * m) :=
    congrFun hC ⟨_, (divide_mem (hp p hp')).mp hm⟩
  dsimp only
  rw [h₁, h₂]

private theorem twoGrid_congr_samples (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (hp : ∀ p ∈ s, 0 < p) {x x' y y' : GridArray}
    (hx : ∀ p ∈ s, sampleOn (I.divide p) (x p) = sampleOn (I.divide p) (x' p))
    (hy : ∀ p ∈ s, sampleOn (I.divide p) (y p) = sampleOn (I.divide p) (y' p)) :
    twoGrid I s ν W x y = twoGrid I s ν W x' y' := by
  unfold twoGrid weightedAverage
  apply Finset.sum_congr rfl
  intro p hp'
  try dsimp only
  apply congrArg (fun z : ℂ => ν p • z)
  apply Finset.sum_congr rfl
  intro q hq
  apply congrArg (fun z : ℂ => ν q • z)
  unfold twoGridTerm ShortInterval.average
  apply congrArg (fun z : ℂ => z / ((I.divide ((p : ℝ) * q)).length : ℂ))
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hpm, hqm⟩ := divide_pair_mem (hp p hp') (hp q hq) hm
  have h₁ : x p ((q : ℤ) * m) = x' p ((q : ℤ) * m) :=
    congrFun (hx p hp') ⟨_, hpm⟩
  have h₂ : y q ((p : ℤ) * m) = y' q ((p : ℤ) * m) :=
    congrFun (hy q hq) ⟨_, hqm⟩
  dsimp only
  rw [h₁, h₂]

private theorem windowPairing_congr_samples (I : ShortInterval) (W : ℤ → ℝ)
    {x y u v : IntegerSequence} (hx : sampleOn I x = sampleOn I y)
    (hu : sampleOn I u = sampleOn I v) :
    windowPairing I W x u = windowPairing I W y v := by
  unfold windowPairing ShortInterval.average
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have h₁ : x n = y n := congrFun hx ⟨n, hn⟩
  have h₂ : u n = v n := congrFun hu ⟨n, hn⟩
  dsimp only
  rw [h₁, h₂]

private theorem continuous_windowAverage {Z : Type*} [TopologicalSpace Z]
    (I : ShortInterval) (W : ℤ → ℝ) (f : Z → IntegerSequence)
    (hf : ∀ n, Continuous (fun z => f z n)) :
    Continuous (fun z => I.average (f z) W) := by
  unfold ShortInterval.average
  exact (continuous_finsetSum _ fun n _ => continuous_const.mul (hf n)).div_const _

private theorem continuous_windowPairing {Z : Type*} [TopologicalSpace Z]
    (I : ShortInterval) (W : ℤ → ℝ) (x y : Z → IntegerSequence)
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => windowPairing I W (x z) (y z)) := by
  apply continuous_windowAverage
  intro n
  exact ((continuous_apply n).comp hx).mul
    (Complex.continuous_conj.comp ((continuous_apply n).comp hy))

private theorem continuous_oneGrid {Z : Type*} [TopologicalSpace Z]
    (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (x : Z → GridArray) (y : Z → IntegerSequence)
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => oneGrid I s ν W (x z) (y z)) := by
  unfold oneGrid weightedAverage
  apply continuous_finsetSum
  intro p _
  simp only [Complex.real_smul]
  refine continuous_const.mul ?_
  apply continuous_windowAverage
  intro m
  exact ((continuous_apply m).comp ((continuous_apply p).comp hx)).mul
    (Complex.continuous_conj.comp ((continuous_apply _).comp hy))

private theorem continuous_twoGrid {Z : Type*} [TopologicalSpace Z]
    (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (x y : Z → GridArray) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => twoGrid I s ν W (x z) (y z)) := by
  unfold twoGrid weightedAverage twoGridTerm
  apply continuous_finsetSum
  intro p _
  simp only [Complex.real_smul]
  refine continuous_const.mul ?_
  apply continuous_finsetSum
  intro q _
  refine continuous_const.mul ?_
  apply continuous_windowAverage
  intro m
  exact ((continuous_apply _).comp ((continuous_apply p).comp hx)).mul
    (Complex.continuous_conj.comp ((continuous_apply _).comp ((continuous_apply q).comp hy)))

private theorem closedAtomHull_zero {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ) (I : ShortInterval) :
    0 ∈ closedAtomHull F I :=
  subset_closure (subset_convexHull ℝ _ (Atoms.zeroAtom F I))

private theorem originalAtoms_sample_image {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ) (I : ShortInterval) :
    sampleOn I '' originalAtoms F = atomSet F I := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases hv with hv | ⟨c, p, hc, rfl⟩
    · rw [show v = 0 from hv]
      exact Atoms.zeroAtom F I
    · exact Set.mem_union_right _ ⟨c, p, hc, rfl⟩
  · intro hu
    rcases hu with hu | ⟨c, p, hc, rfl⟩
    · exact ⟨0, Set.mem_union_left _ rfl, (show u = 0 from hu).symm⟩
    · exact ⟨_, Set.mem_union_right _ ⟨c, p, hc, rfl⟩, rfl⟩

private theorem extendSample_linear {s : Finset ℤ} :
    ∃ L : (s → ℂ) →ₗ[ℂ] IntegerSequence, ∀ x, L x = extendSample x := by
  refine ⟨⟨⟨extendSample, ?_⟩, ?_⟩, fun _ => rfl⟩
  · intro x y
    funext n
    by_cases hn : n ∈ s <;> simp [extendSample, hn]
  · intro c x
    funext n
    by_cases hn : n ∈ s <;> simp [extendSample, hn]

private theorem extendGrid_linear {s : Finset ℕ} {J : s → Finset ℤ} :
    ∃ L : (∀ p : s, J p → ℂ) →ₗ[ℂ] GridArray, ∀ x, L x = extendGrid x := by
  refine ⟨⟨⟨extendGrid, ?_⟩, ?_⟩, fun _ => rfl⟩
  · intro x y
    funext p n
    by_cases hp : p ∈ s
    · by_cases hn : n ∈ J ⟨p, hp⟩ <;> simp [extendGrid, extendSample, hp, hn]
    · simp [extendGrid, hp]
  · intro c x
    funext p n
    by_cases hp : p ∈ s
    · by_cases hn : n ∈ J ⟨p, hp⟩ <;> simp [extendGrid, extendSample, hp, hn]
    · simp [extendGrid, hp]

private theorem closedHull_norm_le {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] {S : Set E}
    (L : E →ₗ[ℂ] ℂ) (hL : Continuous L) (e : ℝ)
    (hS : ∀ x ∈ S, ‖L x‖ ≤ e) :
    ∀ x ∈ closure (convexHull ℝ S), ‖L x‖ ≤ e := by
  have hc : IsClosed (L ⁻¹' Metric.closedBall 0 e) :=
    Metric.isClosed_closedBall.preimage hL
  have hv : Convex ℝ (L ⁻¹' Metric.closedBall 0 e) :=
    (convex_closedBall (0 : ℂ) e).linear_preimage (L.restrictScalars ℝ)
  have hsub : S ⊆ L ⁻¹' Metric.closedBall 0 e :=
    fun x hx => mem_closedBall_zero_iff.mpr (hS x hx)
  exact fun x hx => mem_closedBall_zero_iff.mp
    (closure_minimal (convexHull_min hsub hv) hc hx)

private theorem residual_oneGrid_hull {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ) (I : ShortInterval)
    (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (hp : ∀ p ∈ s, 0 < p) (x : GridArray) (e : ℝ)
    (he : ∀ C ∈ originalAtoms F, ‖oneGrid I s ν W x C‖ ≤ e) :
    ∀ C, sampleOn I C ∈ closedAtomHull F I → ‖oneGrid I s ν W x C‖ ≤ e := by
  obtain ⟨E, hE⟩ := extendSample_linear (s := I.integers)
  let L := (oneGridConjLinear I s ν W x).comp E
  have hL (C : IntegerSequence) :
      L (sampleOn I C) = conjugate (oneGrid I s ν W x C) := by
    rw [LinearMap.comp_apply, hE, oneGridConjLinear_apply]
    congr 1
    apply oneGrid_congr_samples I s ν W hp (fun _ _ => rfl)
    funext n
    exact extendSample_eval (sampleOn I C) n
  have hcont : Continuous L := by
    change Continuous (fun y => oneGridConjLinear I s ν W x (E y))
    simp_rw [hE, oneGridConjLinear_apply]
    exact Complex.continuous_conj.comp
      (continuous_oneGrid I s ν W (fun _ => x) extendSample continuous_const extendSample_continuous)
  have h₀ : ∀ u ∈ atomSet F I, ‖L u‖ ≤ e := by
    rw [← originalAtoms_sample_image]
    rintro u ⟨C, hC, rfl⟩
    rw [hL, conjugate, norm_star]
    exact he C hC
  intro C hC
  have h := closedHull_norm_le L hcont e h₀ _ hC
  rwa [hL, conjugate, norm_star] at h

private theorem residual_twoGrid_hull {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ) (I : ShortInterval)
    (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (hp : ∀ p ∈ s, 0 < p) (x : GridArray) (e : ℝ)
    (he : ∀ y : GridArray,
      (∀ p ∈ s, ∃ C ∈ originalAtoms F, sampleOn (I.divide p) (y p) =
        sampleOn (I.divide p) C) → ‖twoGrid I s ν W x y‖ ≤ e) :
    ∀ y, IsAtomArray F I s y → ‖twoGrid I s ν W x y‖ ≤ e := by
  let J (p : s) := (I.divide (p.val : ℝ)).integers
  obtain ⟨E, hE⟩ := extendGrid_linear (J := J)
  let L := (twoGridLinear I s ν W x).comp E
  have hconj (y : GridArray) :
      ‖twoGrid I s ν W y x‖ = ‖twoGrid I s ν W x y‖ := by
    rw [← Pairing.two_grid_hermitian I s ν W x y, conjugate, norm_star]
  have hcont : Continuous L := by
    change Continuous (fun y => twoGridLinear I s ν W x (E y))
    simp_rw [hE, twoGridLinear_apply]
    exact continuous_twoGrid I s ν W extendGrid (fun _ => x) extendGrid_continuous continuous_const
  let A := Set.pi Set.univ (fun p : s => atomSet F (I.divide p.val))
  have h₀ : ∀ u ∈ A, ‖L u‖ ≤ e := by
    intro u hu
    rw [LinearMap.comp_apply, hE, twoGridLinear_apply, hconj]
    apply he
    intro p hp'
    have hup : u ⟨p, hp'⟩ ∈ atomSet F (I.divide p) :=
      hu ⟨p, hp'⟩ (Set.mem_univ _)
    rw [← originalAtoms_sample_image] at hup
    obtain ⟨C, hC, heq⟩ := hup
    refine ⟨C, hC, ?_⟩
    rw [heq]
    funext n
    exact extendGrid_eval (J := J) u ⟨p, hp'⟩ n
  intro y hy
  let u : ∀ p : s, J p → ℂ := fun p => sampleOn (I.divide p.val) (y p.val)
  have hu : u ∈ closure (convexHull ℝ A) := by
    rw [show A = Set.pi Set.univ (fun p : s => atomSet F (I.divide p.val)) from rfl,
      convexHull_pi, closure_pi_set]
    exact fun p _ => hy p p.property
  have h := closedHull_norm_le L hcont e h₀ u hu
  rw [LinearMap.comp_apply, hE, twoGridLinear_apply, hconj] at h
  refine (twoGrid_congr_samples I s ν W hp (fun _ _ => rfl) ?_).symm ▸ h
  intro p hp'
  funext n
  exact (extendGrid_eval (J := J) u ⟨p, hp'⟩ n).symm

/-- Group labels belonging to the same final piece by the same nearest net point. -/
private theorem group_piece_nets {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} {I : ShortInterval} {P : ℝ} {s : Finset ℕ}
    {T : TranslatedGrids} {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ}
    {a : GridArray} {count : ℕ} (D : Fin count → Piece I T B F a)
    (hT : GridsAt I P s T) (hs : ∀ p : ↑T.labels, ∃! i, p ∈ (D i).labels)
    (ν : ℕ → ℝ) (hν : IsProbabilityWeight s ν) (hp : ∀ p ∈ s, 0 < p)
    (ε : ℝ) (N : ℕ)
    (C : ∀ i, ↑(restrictGrids T (D i).labels).labels → IntegerSequence)
    (R : ∀ i, Finset ↑(restrictGrids T (D i).labels).labels)
    (hR : ∀ i, (R i).card ≤ N)
    (hhull : ∀ i p, sampleOn I (C i p) ∈ closedAtomHull F I)
    (hext : ∀ i (p : ↑(restrictGrids T (D i).labels).labels) (m : ℤ),
      C i p ((p.val : ℤ) * m) = averagedAtom (D i).state (D i).cover.star (D i).cover.plus
        (D i).cover.samples (D i).haar p (m - gridOffset I p.val))
    (hnet : ∀ i p, ∃ q ∈ R i, ∀ n ∈ I.integers, ‖C i p n - C i q n‖ ≤ ε) :
    ∃ (ι : Type) (groups : Finset ι) (S : ι → Finset ℕ) (c : ι → IntegerSequence),
      groups.card ≤ count * N ∧
      (∀ i ∈ groups, sampleOn I (c i) ∈ closedAtomHull F I) ∧
      (∑ i ∈ groups, subsetMass s (S i) ν = 1) ∧
      ∀ p ∈ s, ∀ m ∈ (I.divide p).integers,
        ‖a p m - (∑ i, (D i).residual p m) -
          (∑ i ∈ groups, (fun p m => if p ∈ S i then liftSequence (c i) p m else 0) :
            GridArray) p m‖ ≤ ε := by
  classical
  let loc (p : ↑T.labels) := (hs p).exists.choose
  have hloc (p : ↑T.labels) : p ∈ (D (loc p)).labels := (hs p).exists.choose_spec
  let inPiece (p : ↑T.labels) : ↑(restrictGrids T (D (loc p)).labels).labels :=
    ⟨p.val, Finset.mem_image.mpr ⟨p, hloc p, rfl⟩⟩
  choose near hnear hclose using hnet
  let ι := (i : Fin count) × ↑(R i)
  let tj (p : s) : ↑T.labels := ⟨p.val, hT.1.symm ▸ p.property⟩
  let g (p : s) : ι :=
    ⟨loc (tj p), ⟨near _ (inPiece (tj p)), hnear _ (inPiece (tj p))⟩⟩
  let c (i : ι) := C i.1 i.2.val
  obtain ⟨S, hS, hmass⟩ := group_partition s ν hν g
  refine ⟨ι, Finset.univ, S, c, ?_, fun i _ => hhull i.1 i.2.val, hmass, ?_⟩
  · rw [Finset.card_univ, Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin count, N := Finset.sum_le_sum fun i _ => by
        rw [Fintype.card_coe]
        exact hR i
      _ = count * N := by simp
  · intro p hp' m hm
    let p' : s := ⟨p, hp'⟩
    let q := inPiece (tj p')
    have hsum : (∑ i, (D i).residual p m) = (D (loc (tj p'))).residual p m := by
      apply Finset.sum_eq_single (loc (tj p'))
      · intro i _ hi
        unfold Piece.residual
        apply dite_eq_right
        intro hmem
        obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp hmem
        have he : y = tj p' := Subtype.ext hy'
        exact hi ((hs (tj p')).unique (he ▸ hy) (hloc _))
      · simp
    have hres : a p m - (∑ i, (D i).residual p m) =
        C (loc (tj p')) q ((p : ℤ) * m) := by
      rw [hsum]
      unfold Piece.residual
      rw [dite_eq_left q.property]
      rw [hext (loc (tj p')) q m]
      abel
    rw [hres, chosen_group_eval g S hS c p' m]
    exact hclose (loc (tj p')) q _ ((divide_mem (hp p hp')).mp hm)

/-- On its support the current weight has a constant lower bound. This lets
the first mass moment also control the mass of the one-grid pairing. -/
private theorem currentWeight_le_sq {P : ℝ} {s : Finset ℕ} {ν : ℕ → ℝ}
    (hP : 1 ≤ P) (hband : PrimeBandLaw P s ν) (n : ℕ) :
    currentWeight s ν n ≤ 6 * currentWeight s ν n ^ 2 := by
  have hcard : (s.card : ℝ) ≤ 3 * P := by
    have hsubset : s ⊆ Finset.range (⌊2 * P⌋₊ + 1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff (by linarith)).mpr
        (hband.2 p hp).2.2.1))
    have h := Finset.card_le_card hsubset
    rw [Finset.card_range] at h
    have h' : (s.card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) + 1 := by exact_mod_cast h
    linarith [Nat.floor_le (show 0 ≤ 2 * P by linarith)]
  rw [Quant.current_weight_formula]
  by_cases hex : ∃ p ∈ s, p ∣ n
  · obtain ⟨p, hp, hpn⟩ := hex
    have hbound : 1 / 6 ≤ ν p * (p : ℝ) := by
      have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
      have hw : (1 : ℝ) ≤ ν p * (2 * s.card) :=
        (div_le_iff₀ (by positivity)).mp (hband.2 p hp).2.2.2.1
      have hp' := (hband.2 p hp).2.1
      have hn := mul_le_mul_of_nonneg_left (show 2 * (s.card : ℝ) ≤ 6 * p by linarith)
        (hband.1.1 p hp)
      linarith
    have hterm : ν p * (p : ℝ) ≤ ∑ q ∈ s, ν q * (if q ∣ n then (q : ℝ) else 0) := by
      simpa only [ite_eq_left hpn] using Finset.single_le_sum (f := fun q => ν q * (if q ∣ n then (q : ℝ) else 0))
        (fun q hq => mul_nonneg (hband.1.1 q hq) (by split <;> positivity)) hp
    have hlow := hbound.trans hterm
    nlinarith [mul_nonneg (show 0 ≤ (∑ q ∈ s, ν q * (if q ∣ n then (q : ℝ) else 0)) by linarith)
      (show 0 ≤ 6 * (∑ q ∈ s, ν q * (if q ∣ n then (q : ℝ) else 0)) - 1 by linarith)]
  · have h (p : ℕ) (hp : p ∈ s) : ¬p ∣ n := fun hpn => hex ⟨p, hp, hpn⟩
    rw [Finset.sum_eq_zero (fun p hp => by rw [ite_eq_right (h p hp), mul_zero])]
    simp

private theorem oneGrid_le_scaled_mass {P : ℝ} (I : ShortInterval) (s : Finset ℕ)
    (ν : ℕ → ℝ) (W : ℤ → ℝ) (hI : 0 < I.length) (hP : 1 ≤ P)
    (hband : PrimeBandLaw P s ν) (hW : ∀ n, 0 ≤ W n)
    (hW' : ∀ p ∈ s, ∀ n : ℤ, W ((p : ℤ) * n) = W n)
    (x : GridArray) (C : IntegerSequence) (ε : ℝ) (hε : 0 ≤ ε)
    (hx : ∀ p ∈ s, ∀ m ∈ (I.divide p).integers, ‖x p m‖ ≤ ε)
    (hC : ∀ n ∈ I.integers, ‖C n‖ ≤ 1) :
    ‖oneGrid I s ν W x C‖ ≤ 6 * ε * firstMass I s ν W := by
  rw [Pairing.one_grid_transport I s ν W x C (fun p hp => (hband.2 p hp).1) hW']
  have hpoint (n : ℤ) (hn : n ∈ I.integers) :
      ‖transport s ν x n‖ ≤ ε * currentWeight s ν n.natAbs := by
    rw [transport, weightedAverage, Quant.current_weight_formula, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hband.1.1 p hp)]
    unfold gridComponent
    split
    · rename_i hdiv
      have hnat : p ∣ n.natAbs := by exact Int.natCast_dvd.mp (by simpa using hdiv)
      have hm : n / (p : ℤ) ∈ (I.divide p).integers := by
        rw [divide_mem (hband.2 p hp).1.pos, Int.mul_ediv_cancel' hdiv]
        exact hn
      rw [ite_eq_left hnat, norm_mul, Complex.norm_natCast]
      calc
        _ ≤ ν p * ((p : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx p hp _ hm) (by positivity))
            (hband.1.1 p hp)
        _ = _ := by ring
    · rename_i hndiv
      have hnat : ¬ p ∣ n.natAbs := fun h => hndiv (Int.natCast_dvd.mpr h)
      simp [hnat]
  unfold firstMass ShortInterval.average
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hI.le]
  have hreal : (∑ n ∈ I.integers, (W n : ℂ) * (currentWeight s ν n.natAbs : ℂ)^2) /
      (I.length : ℂ) =
        (((∑ n ∈ I.integers, W n * (currentWeight s ν n.natAbs)^2) / I.length : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal, Complex.ofReal_re]
  rw [← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right hI).mpr
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW n), conjugate, norm_star]
  have h₁ := mul_le_mul_of_nonneg_left (hC n hn) (norm_nonneg (transport s ν x n))
  rw [mul_one] at h₁
  refine (mul_le_mul_of_nonneg_left (h₁.trans (hpoint n hn)) (hW n)).trans ?_
  calc
    _ ≤ W n * (ε * (6 * currentWeight s ν n.natAbs ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (currentWeight_le_sq hP hband n.natAbs) hε)
        (hW n)
    _ = _ := by ring

private def PairingBounds {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ) (I : ShortInterval)
    (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (x : GridArray)
    (u : IntegerSequence) (e : ℝ) : Prop :=
  (∀ C, sampleOn I C ∈ closedAtomHull F I →
    ‖oneGrid I s ν W x C - windowPairing I W u C‖ ≤ e) ∧
  ∀ y, IsAtomArray F I s y →
    ‖twoGrid I s ν W x y - conjugate (oneGrid I s ν W y u)‖ ≤ e

private theorem sample_feasibility {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    (hF : IsFixedObservable B F) (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (hp : ∀ p ∈ s, 0 < p) (e : ℝ)
    (he : ∀ x : GridArray,
      (∀ p ∈ s, sampleOn (I.divide p) (x p) ∈ atomSet F (I.divide p)) →
      ∃ u, sampleOn I u ∈ closedAtomHull F I ∧ PairingBounds F I s ν W x u e) :
    ∀ x : GridArray, IsAtomArray F I s x →
      ∃ u, sampleOn I u ∈ closedAtomHull F I ∧ PairingBounds F I s ν W x u e := by
  let S := ∀ p : ↑s, IntervalSample (I.divide p.val)
  let U := IntervalSample I
  obtain ⟨E, hE⟩ := extendGrid_linear (s := s) (J := fun p => (I.divide p.val).integers)
  obtain ⟨L, hL⟩ := extendSample_linear (s := I.integers)
  let K : Set U := closedAtomHull F I
  let A : Set S := Set.pi Set.univ (fun p => atomSet F (I.divide p.val))
  let R : Set (S × U) := {xu | xu.2 ∈ K ∧ PairingBounds F I s ν W (E xu.1) (L xu.2) e}
  have hK : IsCompact K := by
    apply (isCompact_closedBall (0 : U) 1).of_isClosed_subset isClosed_closure
    intro v hv
    exact mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (Atoms.closedAtomHullUnitBound B F I hF _ hv))
  have hKconv : Convex ℝ K := (convex_convexHull ℝ (atomSet F I)).closure
  let f (C : IntegerSequence) : S × U →ₗ[ℂ] ℂ :=
    ((oneGridLinear I s ν W C).comp E).comp (LinearMap.fst ℂ S U) -
      ((weightedPairingLinear I W C).comp L).comp (LinearMap.snd ℂ S U)
  let g (y : GridArray) : S × U →ₗ[ℂ] ℂ :=
    ((twoGridLinear I s ν W y).comp E).comp (LinearMap.fst ℂ S U) -
      ((oneGridConjLinear I s ν W y).comp L).comp (LinearMap.snd ℂ S U)
  have hf (C : IntegerSequence) (xu : S × U) :
      f C xu = oneGrid I s ν W (E xu.1) C - windowPairing I W (L xu.2) C := by
    simp [f, oneGridLinear_apply, weightedPairingLinear]
  have hg (y : GridArray) (xu : S × U) :
      g y xu = twoGrid I s ν W (E xu.1) y - conjugate (oneGrid I s ν W y (L xu.2)) := by
    simp [g, twoGridLinear_apply, oneGridConjLinear_apply]
  have hEc : Continuous E := by
    rw [show (E : S → GridArray) = extendGrid from funext hE]
    exact extendGrid_continuous
  have hLc : Continuous L := by
    rw [show (L : U → IntegerSequence) = extendSample from funext hL]
    exact extendSample_continuous
  have hfc (C : IntegerSequence) : Continuous (f C) := by
    change Continuous (fun xu => f C xu)
    simp_rw [hf]
    exact (continuous_oneGrid I s ν W _ _ (hEc.comp continuous_fst) continuous_const).sub
      (continuous_windowPairing I W _ _ (hLc.comp continuous_snd) continuous_const)
  have hgc (y : GridArray) : Continuous (g y) := by
    change Continuous (fun xu => g y xu)
    simp_rw [hg]
    exact (continuous_twoGrid I s ν W _ _ (hEc.comp continuous_fst) continuous_const).sub
      (Complex.continuous_conj.comp
        (continuous_oneGrid I s ν W _ _ continuous_const (hLc.comp continuous_snd)))
  have hR : R = (Prod.snd ⁻¹' K) ∩
      (⋂ (C : IntegerSequence) (_ : sampleOn I C ∈ K), f C ⁻¹' Metric.closedBall 0 e) ∩
      (⋂ (y : GridArray) (_ : IsAtomArray F I s y), g y ⁻¹' Metric.closedBall 0 e) := by
    ext xu
    simp only [R, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      mem_closedBall_zero_iff, hf, hg, PairingBounds, and_assoc]
    rfl
  have hc : IsClosed R := by
    rw [hR]
    exact ((isClosed_closure.preimage continuous_snd).inter
      (isClosed_iInter fun C => isClosed_iInter fun _ => Metric.isClosed_closedBall.preimage (hfc C))).inter
      (isClosed_iInter fun y => isClosed_iInter fun _ => Metric.isClosed_closedBall.preimage (hgc y))
  have hv : Convex ℝ R := by
    rw [hR]
    exact ((hKconv.linear_preimage (LinearMap.snd ℝ S U)).inter
      (convex_iInter fun C => convex_iInter fun _ =>
        (convex_closedBall (0 : ℂ) e).linear_preimage ((f C).restrictScalars ℝ))).inter
      (convex_iInter fun y => convex_iInter fun _ =>
        (convex_closedBall (0 : ℂ) e).linear_preimage ((g y).restrictScalars ℝ))
  have hsampleE (u : S) (p : ↑s) : sampleOn (I.divide p.val) (E u p.val) = u p := by
    rw [hE]
    funext n
    exact extendGrid_eval u p n
  have hsampleL (u : U) : sampleOn I (L u) = u := by
    rw [hL]
    funext n
    exact extendSample_eval u n
  have hA (x : S) (hx : x ∈ A) : ∃ u ∈ K, (x, u) ∈ R := by
    obtain ⟨u, hu, hpair⟩ := he (E x) (fun p hp' => hsampleE x ⟨p, hp'⟩ ▸
      hx ⟨p, hp'⟩ (Set.mem_univ _))
    refine ⟨sampleOn I u, hu, hu, ?_, ?_⟩
    · intro C hC
      rw [windowPairing_congr_samples I W (hsampleL _) rfl]
      exact hpair.1 C hC
    · intro y hy
      rw [oneGrid_congr_samples I s ν W hp (fun _ _ => rfl) (hsampleL _)]
      exact hpair.2 y hy
  intro x hx
  let v : S := fun p => sampleOn (I.divide p.val) (x p.val)
  have hv' : v ∈ closure (convexHull ℝ A) := by
    change v ∈ closure (convexHull ℝ (Set.pi Set.univ _))
    rw [convexHull_pi, closure_pi_set]
    exact fun p _ => hx p.val p.property
  obtain ⟨u, hu, hpair⟩ := convexHull_feasible hK hKconv hc hv hA v hv'
  have hx' (p : ℕ) (hp' : p ∈ s) :
      sampleOn (I.divide p) (x p) = sampleOn (I.divide p) (E v p) :=
    (hsampleE v ⟨p, hp'⟩).symm
  refine ⟨L u, ?_, ?_, ?_⟩
  · rw [hsampleL]
    exact hu
  · intro C hC
    rw [oneGrid_congr_samples I s ν W hp hx' rfl]
    exact hpair.1 C hC
  · intro y hy
    rw [twoGrid_congr_samples I s ν W hp hx' (fun _ _ => rfl)]
    exact hpair.2 y hy

private def CenteredBounds {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ) (I : ShortInterval)
    (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (e : ℝ) : Prop :=
  ∀ C, sampleOn I C ∈ closedAtomHull F I →
    (∀ G, sampleOn I G ∈ closedAtomHull F I →
      ‖oneGrid I s ν W (liftSequence C) G - windowPairing I W C G‖ ≤ e ∧
      ∀ c, LabelCentered s ν c → ‖oneGrid I s ν W (labelMultiple c C) G‖ ≤ e) ∧
    (∀ y, IsAtomArray F I s y →
      ‖twoGrid I s ν W (liftSequence C) y - conjugate (oneGrid I s ν W y C)‖ ≤ e ∧
      ∀ c, LabelCentered s ν c → ‖twoGrid I s ν W (labelMultiple c C) y‖ ≤ e)

private theorem norm_linear_decomposition {A : Type*} [AddCommGroup A] [Module ℂ A]
    (L : A →ₗ[ℂ] ℂ) (x r v : A) (c : ℂ) :
    ‖L x - c‖ ≤ ‖L r‖ + ‖L (x - r - v)‖ + ‖L v - c‖ := by
  have heq : L x - c = L r + L (x - r - v) + (L v - c) := by
    simp only [map_sub]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

private theorem grouped_feasibility {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    (hF : IsFixedObservable B F) (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (P : ℝ) (hP : 1 ≤ P) (hI : 0 < I.length)
    (hband : PrimeBandLaw P s ν) (hW : ∀ n, 0 ≤ W n)
    (hW' : ∀ p ∈ s, ∀ n : ℤ, W ((p : ℤ) * n) = W n)
    (hmass : pairingMassStatement) (x r : GridArray) (δ ε e : ℝ) (hε : 0 < ε)
    (hcenter : CenteredBounds F I s ν W e)
    (hr₁ : ∀ C ∈ originalAtoms F, ‖oneGrid I s ν W r C‖ ≤ δ)
    (hr₂ : ∀ y : GridArray,
      (∀ p ∈ s, ∃ C ∈ originalAtoms F, sampleOn (I.divide p) (y p) =
        sampleOn (I.divide p) C) → ‖twoGrid I s ν W r y‖ ≤ δ)
    {ι : Type*} (groups : Finset ι) (S : ι → Finset ℕ) (C : ι → IntegerSequence)
    (hC : ∀ i ∈ groups, sampleOn I (C i) ∈ closedAtomHull F I)
    (hgroups : ∑ i ∈ groups, subsetMass s (S i) ν = 1)
    (hclose : ∀ p ∈ s, ∀ m ∈ (I.divide p).integers,
      ‖x p m - r p m -
        (∑ i ∈ groups, (fun p m => if p ∈ S i then liftSequence (C i) p m else 0) :
          GridArray) p m‖ ≤ ε) :
    ∃ u, sampleOn I u ∈ closedAtomHull F I ∧ PairingBounds F I s ν W x u
      (δ + ε * max (6 * firstMass I s ν W) (firstMass I s ν W + diagonalMass I s ν W) +
        ((groups.card : ℝ) + 1) * e) := by
  let u : IntegerSequence := ∑ i ∈ groups, (subsetMass s (S i) ν : ℂ) • C i
  let v : GridArray := ∑ i ∈ groups, fun p m => if p ∈ S i then liftSequence (C i) p m else 0
  have hp (p : ℕ) (hp' : p ∈ s) : p.Prime := (hband.2 p hp').1
  have hpos (p : ℕ) (hp' : p ∈ s) : 0 < p := (hp p hp').pos
  refine ⟨u, weighted_hull F I groups _ C (fun i _ => ?_) hgroups hC, ?_, ?_⟩
  · exact Finset.sum_nonneg fun p hp' => hband.1.1 p (Finset.mem_filter.mp hp').1
  · intro G hG
    have hres := residual_oneGrid_hull F I s ν W hpos r δ hr₁ G hG
    have hpert := oneGrid_le_scaled_mass I s ν W hI hP hband hW hW' (x - r - v) G ε hε.le
      hclose (fun n hn => Atoms.closedAtomHullUnitBound B F I hF _ hG ⟨n, hn⟩)
    have hgrp := grouped_oneGrid_error groups I s ν W S C G e hband.1 hgroups
      (fun i hi => (hcenter (C i) (hC i hi)).1 G hG |>.1)
      (fun i hi => (hcenter (C i) (hC i hi)).1 G hG |>.2 _
        (centeredIndicator_centered s (S i) ν hband.1))
    have h := norm_linear_decomposition (oneGridLinear I s ν W G) x r v (windowPairing I W u G)
    simp only [oneGridLinear_apply] at h
    refine h.trans (add_le_add (add_le_add hres (hpert.trans ?_)) hgrp)
    rw [show 6 * ε * firstMass I s ν W = ε * (6 * firstMass I s ν W) by ring]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
  · intro y hy
    have hres := residual_twoGrid_hull F I s ν W hpos r δ hr₂ y hy
    have hpert := twoGrid_le_scaled_mass hmass I s ν W hI hp hband.1.1 hW hW'
      (x - r - v) y ε hε hclose (hullArray_unit B hF hy)
    have hgrp := grouped_twoGrid_error groups I s ν W S C y e hband.1 hgroups
      (fun i hi => (hcenter (C i) (hC i hi)).2 y hy |>.1)
      (fun i hi => (hcenter (C i) (hC i hi)).2 y hy |>.2 _
        (centeredIndicator_centered s (S i) ν hband.1))
    have h := norm_linear_decomposition (twoGridLinear I s ν W y) x r v
      (conjugate (oneGrid I s ν W y u))
    simp only [twoGridLinear_apply] at h
    exact h.trans (add_le_add (add_le_add hres (hpert.trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le))) hgrp)

private theorem optimalSelection {Z A U : Type*} [MeasurableSpace Z]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    (a₀ : ℕ → A) (u₀ : ℕ → U) (D : Z → A → U → ℝ)
    (ha : DenseRange a₀) (hu : DenseRange u₀)
    (hc : ∀ z, Continuous (fun p : A × U => D z p.1 p.2))
    (hm : ∀ j, Measurable (fun p : Z × A => D p.1 p.2 (u₀ j)))
    (hpos : ∀ z a u, 0 ≤ D z a u)
    (ε : ℝ) (hε : 0 < ε) (S : Set (Z × A)) (uZero : U)
    (hS : MeasurableSet S) (hzero : ∀ p ∈ S, D p.1 p.2 uZero = 0) :
    ∃ (e : Z → ℝ) (sel : Z × A → U),
      Measurable e ∧ Measurable sel ∧ (∀ z, 0 ≤ e z) ∧
      (∀ p ∈ S, sel p = uZero) ∧ (∀ p, D p.1 p.2 (sel p) ≤ e p.1 + ε) ∧
      ∀ z M, (∀ a, ∃ u, D z a u ≤ M) → e z ≤ M := by
  let infD := fun z a => ⨅ u, D z a u
  let e := fun z => ⨆ a, infD z a
  obtain ⟨_, _, _, he, _⟩ := Sel.selection a₀ u₀ D ha hu hc hm
  have hlow (z : Z) (a : A) : BddBelow (Set.range (D z a)) :=
    ⟨0, by rintro r ⟨u, hu⟩; rw [← hu]; exact hpos z a u⟩
  have hinf (z : Z) (a : A) : 0 ≤ infD z a := le_ciInf (hpos z a)
  have hb (z : Z) : BddAbove (Set.range (infD z)) := by
    let u : U := u₀ 0
    have h : Continuous (fun a => D z a u) := (hc z).comp (continuous_id.prodMk continuous_const)
    obtain ⟨M, hM⟩ := (isCompact_range h).bddAbove
    refine ⟨M, ?_⟩
    rintro r ⟨a, ha'⟩
    rw [← ha']
    exact (ciInf_le (hlow z a) u).trans (hM ⟨a, rfl⟩)
  have hz (p : Z × A) (hp : p ∈ S) : D p.1 p.2 uZero = infD p.1 p.2 := by
    rw [hzero p hp]
    exact le_antisymm (hinf _ _) ((ciInf_le (hlow _ _) uZero).trans_eq (hzero p hp))
  obtain ⟨sel, hsel, hsz, hbound⟩ := joint_selection a₀ u₀ D ha hu hc hm ε hε S uZero hS hz
  refine ⟨e, sel, he, hsel, fun z => (hinf z (a₀ 0)).trans (le_ciSup (hb z) _),
    hsz, fun p => (hbound p).le, ?_⟩
  intro z M hM
  apply ciSup_le
  intro a
  obtain ⟨u, hu⟩ := hM a
  exact (ciInf_le (hlow z a) u).trans hu

private theorem measurable_windowPairing {Z : Type*} [MeasurableSpace Z]
    (I : Z → ShortInterval) (W : ℤ → ℝ) (f g : Z → IntegerSequence)
    (hf : Measurable f) (hg : Measurable g)
    (hIv : Measurable (fun z => (I z).v)) (hIL : Measurable (fun z => (I z).length)) :
    Measurable (fun z => windowPairing (I z) W (f z) (g z)) := by
  apply Sel.windowAverage I (fun _ => W) _ hIv hIL (fun _ => measurable_const)
  intro n
  exact ((measurable_pi_apply n).comp hf).mul (Complex.continuous_conj.measurable.comp
    ((measurable_pi_apply n).comp hg))

private def samplesOn (J : Finset ℤ) (u : IntegerSequence) : J → ℂ := fun n => u n

private def hullOn {G : NilpotentLieGroup.{0,0}} {k : ℕ} {X : FilteredNilmanifold G k}
    (F : X.Quotient → ℂ) (J : Finset ℤ) : Set (J → ℂ) :=
  closure (convexHull ℝ (samplesOn J '' originalAtoms F))

private theorem hullOn_eq {G : NilpotentLieGroup.{0,0}} {k : ℕ} {X : FilteredNilmanifold G k}
    (F : X.Quotient → ℂ) (I : ShortInterval) :
    hullOn F I.integers = closedAtomHull F I := by
  unfold hullOn closedAtomHull atomConvexHull
  exact congrArg (fun S => closure (convexHull ℝ S)) (originalAtoms_sample_image F I)

private theorem hullOn_zero {G : NilpotentLieGroup.{0,0}} {k : ℕ} {X : FilteredNilmanifold G k}
    (F : X.Quotient → ℂ) (J : Finset ℤ) : 0 ∈ hullOn F J :=
  subset_closure (subset_convexHull ℝ _ ⟨0, Set.mem_union_left _ rfl, rfl⟩)

private theorem hullOn_compact {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
    (F : X.Quotient → ℂ) (hF : IsFixedObservable B F) (J : Finset ℤ) :
    IsCompact (hullOn F J) := by
  apply (isCompact_closedBall (0 : J → ℂ) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  apply convexHull_min _ (convex_closedBall 0 1)
  rintro _ ⟨f, hf, rfl⟩
  apply mem_closedBall_zero_iff.mpr
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro n
  rcases hf with hf | ⟨c, p, hc, rfl⟩
  · have he : f = 0 := hf
    simp [he, samplesOn]
  · change ‖c * nilsequence F p n‖ ≤ 1
    rw [norm_mul]
    have hunit : ‖nilsequence F p n‖ ≤ 1 := hF.2.2 _
    simpa using mul_le_mul hc hunit (norm_nonneg _) zero_le_one

private def RestrictedBounds {A U : Type*} (I : ShortInterval) (s : Finset ℕ)
    (ν : ℕ → ℝ) (W : ℤ → ℝ) (ar : A → GridArray) (ur : U → IntegerSequence)
    (a : A) (u : U) (e : ℝ) : Prop :=
  (∀ c, ‖oneGrid I s ν W (ar a) (ur c) - windowPairing I W (ur u) (ur c)‖ ≤ e) ∧
  ∀ b, ‖twoGrid I s ν W (ar a) (ar b) - conjugate (oneGrid I s ν W (ar b) (ur u))‖ ≤ e

private def firstDiscrepancy {Z A U : Type*} (I : Z → ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (ar : A → GridArray) (ur : U → IntegerSequence)
    (z : Z) (p : A × U) (c : U) : ℝ :=
    ‖oneGrid (I z) s ν W (ar p.1) (ur c) - windowPairing (I z) W (ur p.2) (ur c)‖

private def secondDiscrepancy {Z A U : Type*} (I : Z → ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (ar : A → GridArray) (ur : U → IntegerSequence)
    (z : Z) (p : A × U) (b : A) : ℝ :=
    ‖twoGrid (I z) s ν W (ar p.1) (ar b) - conjugate (oneGrid (I z) s ν W (ar b) (ur p.2))‖

private theorem discrepancy_data {Z A U : Type*} [MeasurableSpace Z]
    [TopologicalSpace A] [SecondCountableTopology A] [CompactSpace A] [MeasurableSpace A]
    [Nonempty A] [TopologicalSpace U] [SecondCountableTopology U] [CompactSpace U]
    [MeasurableSpace U] [Nonempty U]
    (I : Z → ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (hIv : Measurable (fun z => (I z).v)) (hIL : Measurable (fun z => (I z).length))
    (ar : A → GridArray) (ur : U → IntegerSequence)
    (har : Continuous ar) (hur : Continuous ur)
    (harm : Measurable ar) (hurm : Measurable ur) :
    (∀ z, Continuous (fun r : (A × U) × U =>
      firstDiscrepancy I s ν W ar ur z r.1 r.2)) ∧
    (∀ z, Continuous (fun r : (A × U) × A =>
      secondDiscrepancy I s ν W ar ur z r.1 r.2)) ∧
    (∀ z, Continuous (fun p => max (⨆ c, firstDiscrepancy I s ν W ar ur z p c)
      (⨆ b, secondDiscrepancy I s ν W ar ur z p b))) ∧
    Measurable (fun p : Z × (A × U) => max (⨆ c, firstDiscrepancy I s ν W ar ur p.1 p.2 c)
      (⨆ b, secondDiscrepancy I s ν W ar ur p.1 p.2 b)) := by
  let D₁ := firstDiscrepancy I s ν W ar ur
  let D₂ := secondDiscrepancy I s ν W ar ur
  have hD₁ (z : Z) : Continuous (fun r : (A × U) × U => D₁ z r.1 r.2) :=
    ((continuous_oneGrid _ s ν W _ _ (har.comp (continuous_fst.comp continuous_fst))
      (hur.comp continuous_snd)).sub
      (continuous_windowPairing _ W _ _ (hur.comp (continuous_snd.comp continuous_fst))
        (hur.comp continuous_snd))).norm
  have hD₂ (z : Z) : Continuous (fun r : (A × U) × A => D₂ z r.1 r.2) :=
    ((continuous_twoGrid _ s ν W _ _ (har.comp (continuous_fst.comp continuous_fst))
      (har.comp continuous_snd)).sub (Complex.continuous_conj.comp
      (continuous_oneGrid _ s ν W _ _ (har.comp continuous_snd)
        (hur.comp (continuous_snd.comp continuous_fst))))).norm
  obtain ⟨hcont₁, hm₁⟩ := Sel.discrepancy D₁ hD₁ (fun c => by
    exact ((measurable_oneGrid _ s ν W _ _ (hIv.comp measurable_fst) (hIL.comp measurable_fst)
      (harm.comp (measurable_fst.comp measurable_snd)) measurable_const).sub
        (measurable_windowPairing _ W _ _ (hurm.comp (measurable_snd.comp measurable_snd))
          measurable_const (hIv.comp measurable_fst) (hIL.comp measurable_fst))).norm)
  obtain ⟨hcont₂, hm₂⟩ := Sel.discrepancy D₂ hD₂ (fun b => by
    exact ((measurable_twoGrid _ s ν W _ _ (hIv.comp measurable_fst) (hIL.comp measurable_fst)
      (harm.comp (measurable_fst.comp measurable_snd)) measurable_const).sub
      (Complex.continuous_conj.measurable.comp (measurable_oneGrid _ s ν W _ _
        (hIv.comp measurable_fst) (hIL.comp measurable_fst) measurable_const
        (hurm.comp (measurable_snd.comp measurable_snd))))).norm)
  exact ⟨hD₁, hD₂, fun z => (hcont₁ z).max (hcont₂ z), hm₁.max hm₂⟩

private theorem select_of_discrepancy {Z A U : Type*} [MeasurableSpace Z]
    [TopologicalSpace A] [SecondCountableTopology A] [CompactSpace A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A]
    [TopologicalSpace U] [SecondCountableTopology U] [CompactSpace U] [MeasurableSpace U]
    [Nonempty U]
    (D : Z → A → U → ℝ) (P : Z → A → U → ℝ → Prop)
    (hP : ∀ z a u M, P z a u M ↔ D z a u ≤ M)
    (hc : ∀ z, Continuous (fun p : A × U => D z p.1 p.2))
    (hm : Measurable (fun p : Z × (A × U) => D p.1 p.2.1 p.2.2))
    (hpos : ∀ z a u, 0 ≤ D z a u)
    (aZero : A) (uZero : U) (hzero : ∀ z, P z aZero uZero 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (e : Z → ℝ) (sel : Z × A → U),
      Measurable e ∧ Measurable sel ∧ (∀ z, 0 ≤ e z) ∧
      (∀ z, sel (z, aZero) = uZero) ∧
      (∀ p, P p.1 p.2 (sel p) (e p.1 + ε)) ∧
      ∀ z M, (∀ a, ∃ u, P z a u M) → e z ≤ M := by
  let S := {p : Z × A | p.2 = aZero}
  have hS : MeasurableSet S := measurable_snd (measurableSet_singleton _)
  have hz (p : Z × A) (hp : p ∈ S) : D p.1 p.2 uZero = 0 := by
    have h : p.2 = aZero := hp
    rw [h]
    exact le_antisymm ((hP _ _ _ _).mp (hzero p.1)) (hpos _ _ _)
  obtain ⟨e, sel, he, hsel, hpos', hsel₀, hselopt, hele⟩ :=
    optimalSelection (TopologicalSpace.denseSeq A) (TopologicalSpace.denseSeq U) D
      (TopologicalSpace.denseRange_denseSeq A) (TopologicalSpace.denseRange_denseSeq U)
      hc (fun _ => hm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      hpos ε hε S uZero hS hz
  exact ⟨e, sel, he, hsel, hpos', fun z => hsel₀ (z, aZero) rfl,
    fun p => (hP _ _ _ _).mpr (hselopt p),
    fun z M hM => hele z M (fun a => (hM a).imp fun u hu => (hP z a u M).mp hu)⟩

set_option maxHeartbeats 900000 in
private theorem select_representatives {Z A U : Type*} [MeasurableSpace Z]
    [TopologicalSpace A] [SecondCountableTopology A] [CompactSpace A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A]
    [TopologicalSpace U] [SecondCountableTopology U] [CompactSpace U] [MeasurableSpace U]
    [Nonempty U]
    (I : Z → ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (hIv : Measurable (fun z => (I z).v)) (hIL : Measurable (fun z => (I z).length))
    (ar : A → GridArray) (ur : U → IntegerSequence)
    (har : Continuous ar) (hur : Continuous ur)
    (harm : Measurable ar) (hurm : Measurable ur)
    (aZero : A) (uZero : U) (har₀ : ar aZero = 0) (hur₀ : ur uZero = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (e : Z → ℝ) (sel : Z × A → U),
      Measurable e ∧ Measurable sel ∧ (∀ z, 0 ≤ e z) ∧
      (∀ z, sel (z, aZero) = uZero) ∧
      (∀ p, RestrictedBounds (I p.1) s ν W ar ur p.2 (sel p) (e p.1 + ε)) ∧
      ∀ z M, (∀ a, ∃ u, RestrictedBounds (I z) s ν W ar ur a u M) → e z ≤ M := by
  let D₁ := firstDiscrepancy I s ν W ar ur
  let D₂ := secondDiscrepancy I s ν W ar ur
  let D (z : Z) (a : A) (u : U) := max (⨆ c, D₁ z (a, u) c) (⨆ b, D₂ z (a, u) b)
  obtain ⟨hD₁, hD₂, hcont, hm⟩ := discrepancy_data I s ν W hIv hIL ar ur har hur harm hurm
  have hDpos (z : Z) (a : A) (u : U) : 0 ≤ D z a u := by
    have hb : BddAbove (Set.range (D₁ z (a,u))) :=
      (isCompact_range ((hD₁ z).comp (continuous_const.prodMk continuous_id))).bddAbove
    exact (norm_nonneg _).trans ((le_ciSup hb uZero).trans (le_max_left _ _))
  have hpair (z : Z) (a : A) (u : U) (M : ℝ) :
      RestrictedBounds (I z) s ν W ar ur a u M ↔ D z a u ≤ M := by
    constructor
    · intro h
      exact max_le (ciSup_le h.1) (ciSup_le h.2)
    · intro h
      have hb₁ : BddAbove (Set.range (D₁ z (a,u))) :=
        (isCompact_range ((hD₁ z).comp (continuous_const.prodMk continuous_id))).bddAbove
      have hb₂ : BddAbove (Set.range (D₂ z (a,u))) :=
        (isCompact_range ((hD₂ z).comp (continuous_const.prodMk continuous_id))).bddAbove
      exact ⟨fun c => (le_ciSup hb₁ c).trans ((le_max_left _ _).trans h),
        fun b => (le_ciSup hb₂ b).trans ((le_max_right _ _).trans h)⟩
  apply select_of_discrepancy D (fun z => RestrictedBounds (I z) s ν W ar ur)
    hpair hcont hm hDpos aZero uZero _ ε hε
  intro z
  unfold RestrictedBounds
  rw [har₀, hur₀]
  constructor
  · intro C
    simp [oneGrid, windowPairing, ShortInterval.average, weightedAverage]
  · intro y
    simp [oneGrid, twoGrid, twoGridTerm, ShortInterval.average, weightedAverage, conjugate]

set_option maxHeartbeats 900000 in
private theorem cell_selection {Z : Type*} [MeasurableSpace Z]
    {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
    (F : X.Quotient → ℂ) (hF : IsFixedObservable B F)
    (I : Z → ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (hIv : Measurable (fun z => (I z).v)) (hIL : Measurable (fun z => (I z).length))
    (hp : ∀ p ∈ s, 0 < p) (J₀ : Finset ℤ) (J : ↑s → Finset ℤ)
    (h₀ : ∀ z, (I z).integers = J₀) (hJ : ∀ z (p : ↑s), ((I z).divide p.val).integers = J p)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (e : Z → ℝ) (U : Z → GridArray → IntegerSequence),
      Measurable e ∧ (∀ z, 0 ≤ e z) ∧
      (∀ z x, IsAtomArray F (I z) s x →
        sampleOn (I z) (U z x) ∈ closedAtomHull F (I z) ∧
        (IsZeroArray (I z) s x → U z x = 0) ∧
        PairingBounds F (I z) s ν W x (U z x) (e z + ε)) ∧
      (∀ x : Z → GridArray, Measurable x → (∀ z, IsAtomArray F (I z) s (x z)) →
        Measurable fun z => U z (x z)) ∧
      ∀ z M,
        (∀ x, IsAtomArray F (I z) s x →
          ∃ u, sampleOn (I z) u ∈ closedAtomHull F (I z) ∧ PairingBounds F (I z) s ν W x u M) →
        e z ≤ M := by
  classical
  let AS := Set.pi Set.univ (fun p => hullOn F (J p))
  let US := hullOn F J₀
  let A := ↥AS
  let U := ↥US
  have hAS : IsCompact AS := isCompact_univ_pi fun p => hullOn_compact B F hF (J p)
  have : CompactSpace A := isCompact_iff_compactSpace.mp hAS
  have : CompactSpace U := isCompact_iff_compactSpace.mp (hullOn_compact B F hF J₀)
  let aZero : A := ⟨0, fun p _ => hullOn_zero F (J p)⟩
  let uZero : U := ⟨0, hullOn_zero F J₀⟩
  have : Nonempty A := ⟨aZero⟩
  have : Nonempty U := ⟨uZero⟩
  let ar (a : A) := extendGrid a.val
  let ur (u : U) := extendSample u.val
  have har : Continuous ar := extendGrid_continuous.comp continuous_subtype_val
  have hur : Continuous ur := extendSample_continuous.comp continuous_subtype_val
  have harm : Measurable ar := har.measurable
  have hurm : Measurable ur := hur.measurable
  let πA (x : GridArray) : ∀ p : ↑s, J p → ℂ := fun p n => x p n
  let πU : IntegerSequence → (J₀ → ℂ) := samplesOn J₀
  have hπA : Measurable πA :=
    Measurable.of_eval fun p => Measurable.of_eval fun n =>
      (measurable_pi_apply n.val).comp (measurable_pi_apply p.val)
  have hA (z : Z) (x : GridArray) : πA x ∈ AS ↔ IsAtomArray F (I z) s x := by
    as_aux_lemma =>
      change (∀ p : ↑s, p ∈ Set.univ → samplesOn (J p) (x p) ∈ hullOn F (J p)) ↔ _
      simp only [Set.mem_univ, true_implies]
      constructor
      · intro hx p hp'
        have h := hx ⟨p, hp'⟩
        rwa [← hJ z ⟨p, hp'⟩, hullOn_eq] at h
      · intro hx p
        rw [← hJ z p, hullOn_eq]
        exact hx p.val p.property
  have hU (z : Z) (u : IntegerSequence) :
      πU u ∈ US ↔ sampleOn (I z) u ∈ closedAtomHull F (I z) := by
    as_aux_lemma =>
      change samplesOn J₀ u ∈ hullOn F J₀ ↔ _
      rw [← h₀ z, hullOn_eq]
      rfl
  have harA (a : A) : πA (ar a) = a.val := by
    funext p n
    exact extendGrid_eval a.val p n
  have hurU (u : U) : πU (ur u) = u.val := by
    funext n
    exact extendSample_eval u.val n
  have haRep (z : Z) {x x' : GridArray} (h : πA x = πA x') :
      ∀ p ∈ s, sampleOn ((I z).divide p) (x p) = sampleOn ((I z).divide p) (x' p) := by
    intro p hp'
    funext n
    exact congrFun (congrFun h ⟨p, hp'⟩) ⟨n.val, hJ z ⟨p, hp'⟩ ▸ n.property⟩
  have huRep (z : Z) {u u' : IntegerSequence} (h : πU u = πU u') :
      sampleOn (I z) u = sampleOn (I z) u' := by
    funext n
    exact congrFun h ⟨n.val, h₀ z ▸ n.property⟩
  have hpair (z : Z) (a : A) (u : U) (M : ℝ) :
      PairingBounds F (I z) s ν W (ar a) (ur u) M ↔
        RestrictedBounds (I z) s ν W ar ur a u M := by
    constructor
    · intro h
      exact ⟨fun c => h.1 (ur c) ((hU z _).mp (hurU c ▸ c.property)),
        fun b => h.2 (ar b) ((hA z _).mp (harA b ▸ b.property))⟩
    · intro h
      constructor
      · intro C hC
        let c : U := ⟨πU C, (hU z _).mpr hC⟩
        have hrep := huRep z (hurU c : πU (ur c) = πU C)
        rw [← oneGrid_congr_samples (I z) s ν W hp (fun _ _ => rfl) hrep,
          ← windowPairing_congr_samples (I z) W rfl hrep]
        exact h.1 c
      · intro y hy
        let b : A := ⟨πA y, (hA z _).mpr hy⟩
        have hrep := haRep z (harA b : πA (ar b) = πA y)
        rw [← twoGrid_congr_samples (I z) s ν W hp (fun _ _ => rfl) hrep,
          ← oneGrid_congr_samples (I z) s ν W hp hrep rfl]
        exact h.2 b
  have har₀ : ar aZero = 0 := by
    funext p n
    by_cases hp : p ∈ s
    · by_cases hn : n ∈ J ⟨p, hp⟩ <;> simp [ar, aZero, extendGrid, extendSample, hp, hn]
    · simp [ar, aZero, extendGrid, extendSample, hp]
  have hur₀ : ur uZero = 0 := by
    funext n
    simp [ur, uZero, extendSample]
  obtain ⟨e, sel, he, hsel, hpos, hsel₀, hselopt, hele⟩ :=
    select_representatives I s ν W hIv hIL ar ur har hur harm hurm aZero uZero har₀ hur₀ ε hε
  let select (z : Z) (x : GridArray) : IntegerSequence :=
    if hx : πA x ∈ AS then ur (sel (z, ⟨πA x, hx⟩)) else 0
  refine ⟨e, select, he, hpos, ?_, ?_, ?_⟩
  · as_aux_lemma =>
      intro z x hx
      let a : A := ⟨πA x, (hA z _).mpr hx⟩
      let u := sel (z, a)
      rw [show select z x = ur u from dite_eq_left a.property]
      refine ⟨(hU z _).mp (hurU u ▸ u.property), ?_, ?_⟩
      · intro hzero
        have haeq : a = aZero := by
          apply Subtype.ext
          funext p n
          exact congrFun (hzero p.val p.property) ⟨n.val, (hJ z p).symm ▸ n.property⟩
        have hu₀ : u = uZero := by
          change sel (z, a) = uZero
          rw [haeq]
          exact hsel₀ z
        rw [hu₀, hur₀]
      · have h := (hpair z a u _).mpr (hselopt (z, a))
        have hrep := haRep z (harA a : πA (ar a) = πA x)
        exact ⟨fun C hC => by
          rw [← oneGrid_congr_samples (I z) s ν W hp hrep rfl]
          exact h.1 C hC, fun y hy => by
          rw [← twoGrid_congr_samples (I z) s ν W hp hrep (fun _ _ => rfl)]
          exact h.2 y hy⟩
  · intro x hxm hx
    let a (z : Z) : A := ⟨πA (x z), (hA z _).mpr (hx z)⟩
    have ham : Measurable a := (hπA.comp hxm).subtype_mk
    have hsel' := hurm.comp (hsel.comp (measurable_id.prodMk ham))
    convert hsel' using 1
    funext z
    exact dite_eq_left (a z).property
  · intro z M hM
    apply hele z M
    intro a
    obtain ⟨u, hu, hpair'⟩ := hM (ar a) ((hA z _).mp (harA a ▸ a.property))
    let u' : U := ⟨πU u, (hU z _).mpr hu⟩
    refine ⟨u', (hpair z a u' M).mp ⟨?_, ?_⟩⟩
    · intro C hC
      rw [windowPairing_congr_samples (I z) W (huRep z (hurU u' : πU (ur u') = πU u)) rfl]
      exact hpair'.1 C hC
    · intro y hy
      rw [oneGrid_congr_samples (I z) s ν W hp (fun _ _ => rfl)
        (huRep z (hurU u' : πU (ur u') = πU u))]
      exact hpair'.2 y hy

private theorem moving_selection {Z : Type*} [MeasurableSpace Z]
    {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
    (F : X.Quotient → ℂ) (hF : IsFixedObservable B F)
    (I : Z → ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (hIv : Measurable (fun z => (I z).v)) (hIL : Measurable (fun z => (I z).length))
    (hp : ∀ p ∈ s, 0 < p) (ε : ℝ) (hε : 0 < ε) :
    ∃ (e : Z → ℝ) (U : Z → GridArray → IntegerSequence),
      Measurable e ∧ (∀ z, 0 ≤ e z) ∧
      (∀ z x, IsAtomArray F (I z) s x →
        sampleOn (I z) (U z x) ∈ closedAtomHull F (I z) ∧
        (IsZeroArray (I z) s x → U z x = 0) ∧
        PairingBounds F (I z) s ν W x (U z x) (e z + ε)) ∧
      (∀ x : Z → GridArray, Measurable x → (∀ z, IsAtomArray F (I z) s (x z)) →
        Measurable fun z => U z (x z)) ∧
      ∀ z M,
        (∀ x, IsAtomArray F (I z) s x →
          ∃ u, sampleOn (I z) u ∈ closedAtomHull F (I z) ∧ PairingBounds F (I z) s ν W x u M) →
        e z ≤ M := by
  classical
  let ι := Option ↑s
  let intervals : Z → ι → ShortInterval := fun z p =>
    p.elim (I z) (fun p => (I z).divide p.val)
  let J : Z → (ι → Finset ℤ) := fun z p => (intervals z p).integers
  have hJ : Measurable J := Sel.measurableWindows intervals
    (fun p => by cases p with
      | none => exact hIv
      | some p => exact hIv.div_const _)
    (fun p => by cases p with
      | none => exact hIL
      | some p => exact hIL.div_const _)
  have hcell (j : ι → Finset ℤ) :=
    cell_selection B F hF (fun z : {z // J z = j} => I z.val) s ν W
      (hIv.comp measurable_subtype_coe) (hIL.comp measurable_subtype_coe) hp (j none)
      (fun p => j (some p))
      (fun z => congrFun z.property none) (fun z p => congrFun z.property (some p)) ε hε
  choose e U he hp' hpair hmeas hbound using hcell
  refine ⟨fun z => e (J z) ⟨z, rfl⟩, fun z x => U (J z) ⟨z, rfl⟩ x,
    ?_, fun z => hp' (J z) ⟨z, rfl⟩, fun z x => hpair (J z) ⟨z, rfl⟩ x, ?_,
    fun z M => hbound (J z) ⟨z, rfl⟩ M⟩
  · apply Sel.fiberMeasurable J _ hJ
    intro j
    convert he j using 1
    funext z
    rcases z with ⟨z, rfl⟩
    rfl
  · intro x hx hxa
    apply Sel.fiberMeasurable J _ hJ
    intro j
    convert hmeas j (fun z => x z.val) (hx.comp measurable_subtype_coe) (fun z => hxa z.val) using 1
    funext z
    rcases z with ⟨z, rfl⟩
    rfl

private theorem card_integers_le (I : ShortInterval) (hI : 0 ≤ I.length) :
    (I.integers.card : ℝ) ≤ I.length + 1 := by
  have hn : 0 ≤ ⌊I.v + I.length⌋ - ⌊I.v⌋ :=
    sub_nonneg.mpr (Int.floor_mono (le_add_of_nonneg_right hI))
  rw [ShortInterval.integers, Int.card_Ioc, ← Int.cast_natCast, Int.toNat_of_nonneg hn]
  push_cast
  linarith [Int.floor_le (I.v + I.length), Int.lt_floor_add_one I.v]

private theorem locationRange_measure_le (a b Z : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hZ : 0 < Z) :
    locationMeasure (locationRange Z a b) ≤ ENNReal.ofReal ((b - a) / a) := by
  rw [locationMeasure, withDensity_apply _ (show MeasurableSet (locationRange Z a b) from measurableSet_Icc)]
  calc
    _ ≤ ∫⁻ _ in locationRange Z a b, ENNReal.ofReal (a * Z)⁻¹ := by
      apply lintegral_mono_ae
      exact ae_restrict_of_forall_mem measurableSet_Icc (fun z hz =>
        ENNReal.ofReal_le_ofReal (inv_anti₀ (mul_pos ha hZ) hz.1))
    _ = _ := by
      rw [setLIntegral_const, locationRange, Real.volume_Icc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
      congr 1
      field_simp

private theorem windowAverage_bounded (I : ShortInterval) (L : ℝ)
    (hL : 0 < L) (hI : L ≤ I.length) (f : IntegerSequence) (W : ℤ → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hf : ∀ n, ‖(W n : ℂ) * f n‖ ≤ K) :
    ‖I.average f W‖ ≤ (1 + L⁻¹) * K := by
  have hi : 0 < I.length := hL.trans_le hI
  rw [ShortInterval.average, norm_div, Complex.norm_real, Real.norm_of_nonneg hi.le]
  calc
    _ ≤ ((I.integers.card : ℝ) * K) / I.length := by
      apply div_le_div_of_nonneg_right _ hi.le
      exact (norm_sum_le _ _).trans (by
        simpa using Finset.sum_le_sum (s := I.integers) (fun n _ => hf n))
    _ ≤ _ := by
      rw [mul_div_right_comm]
      apply mul_le_mul_of_nonneg_right _ hK
      calc
        _ ≤ (I.length + 1) / I.length :=
          div_le_div_of_nonneg_right (card_integers_le I hi.le) hi.le
        _ = 1 + I.length⁻¹ := by rw [add_div, div_self hi.ne', one_div]
        _ ≤ _ := add_le_add le_rfl (inv_anti₀ hL hI)

private theorem previousGridWeight_bounded (o : Option (Finset ℕ × (ℕ → ℝ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, |previousGridWeight o n| ≤ K := by
  cases o with
  | none => exact ⟨1, zero_le_one, by simp [previousGridWeight, previousWeight]⟩
  | some o =>
    obtain ⟨s, ν⟩ := o
    let K := ∑ p ∈ s, ∑ q ∈ s, |ν p * ν q| * ((p * q : ℕ) : ℝ)
    refine ⟨K, Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)), ?_⟩
    intro n
    rw [previousGridWeight, Quant.previous_weight_formula.2]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro p _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro q _
    split <;> simp [abs_mul] <;> positivity

private theorem currentWeight_bounded (s : Finset ℕ) (ν : ℕ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, |currentWeight s ν n| ≤ K := by
  let K := ∑ p ∈ s, |ν p| * p
  refine ⟨K, Finset.sum_nonneg (fun p _ => by positivity), ?_⟩
  intro n
  rw [Quant.current_weight_formula]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro p _
  split <;> simp [abs_mul] <;> positivity

private theorem mass_integrable (E : Set ℝ) (hE : MeasurableSet E)
    (hμ : locationMeasure E < ⊤) (V : ℝ → ℝ) (hV : Measurable V)
    (s : Finset ℕ) (ν : ℕ → ℝ) (o : Option (Finset ℕ × (ℕ → ℝ))) (L : ℝ)
    (hL : 0 < L) (hI : ∀ z ∈ E, L ≤ V z) (hp : ∀ p ∈ s, 0 < p) :
    let W := previousGridWeight o
    IntegrableOn (fun z => (firstMass ⟨z, V z⟩ s ν W)^2) E locationMeasure ∧
      IntegrableOn (fun z => diagonalMass ⟨z, V z⟩ s ν W) E locationMeasure := by
  let μ := locationMeasure.restrict E
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ, Measure.restrict_apply MeasurableSet.univ] using hμ⟩
  obtain ⟨K, hK, hbound⟩ := previousGridWeight_bounded o
  obtain ⟨M, hM, hm⟩ := currentWeight_bounded s ν
  let W := previousGridWeight o
  constructor
  · have hm₁ : Measurable (fun z => firstMass ⟨z, V z⟩ s ν W) := by
      apply Complex.continuous_re.measurable.comp
      exact Sel.windowAverage (fun z => ⟨z, V z⟩) (fun _ => W)
        (fun _ n => (currentWeight s ν n.natAbs : ℂ)^2) measurable_id hV
        (fun _ => measurable_const) (fun _ => measurable_const)
    apply (integrable_const (((1 + L⁻¹) * (K * M^2))^2)).mono'
      (hm₁.pow_const 2).aestronglyMeasurable
    apply ae_restrict_of_forall_mem hE
    intro z hz
    rw [Real.norm_eq_abs, abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact (Complex.abs_re_le_norm _).trans (windowAverage_bounded _ L hL (hI z hz)
      _ W (K * M^2) (by positivity) (fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hbound n) (pow_le_pow_left₀ (abs_nonneg _) (hm _) 2)
          (by positivity) hK))
  · unfold diagonalMass
    apply integrable_finsetSum
    intro p hp'
    have hpp : (0 : ℝ) < p := by exact_mod_cast hp p hp'
    refine Integrable.const_mul ?_ _
    have hm₂ : Measurable (fun z =>
        (((⟨z, V z⟩ : ShortInterval).divide ((p : ℝ)^2)).average (fun _ => 1) W).re) := by
      apply Complex.continuous_re.measurable.comp
      exact Sel.windowAverage (fun z => (⟨z, V z⟩ : ShortInterval).divide ((p : ℝ)^2))
        (fun _ => W) (fun _ _ => 1) (measurable_id.div_const _) (hV.div_const _)
        (fun _ => measurable_const) (fun _ => measurable_const)
    apply (integrable_const ((1 + (L / (p : ℝ)^2)⁻¹) * K)).mono' hm₂.aestronglyMeasurable
    apply ae_restrict_of_forall_mem hE
    intro z hz
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans (windowAverage_bounded _ _ (by positivity)
      (div_le_div_of_nonneg_right (hI z hz) (by positivity)) _ W K hK ?_)
    intro n
    simpa [Complex.norm_real, Real.norm_eq_abs] using hbound n

private theorem zero_feasible {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    (hF : IsFixedObservable B F) (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (P : ℝ) (hP : 1 ≤ P) (hI : 0 < I.length)
    (hband : PrimeBandLaw P s ν) (hW : ∀ n, 0 ≤ W n)
    (hW' : ∀ p ∈ s, ∀ n : ℤ, W ((p : ℤ) * n) = W n)
    (hmass : pairingMassStatement) (x : GridArray) (hx : IsAtomArray F I s x) :
    PairingBounds F I s ν W x 0
      (max (6 * firstMass I s ν W) (firstMass I s ν W + diagonalMass I s ν W)) := by
  constructor
  · intro C hC
    have h := oneGrid_le_scaled_mass I s ν W hI hP hband hW hW'
      x C 1 zero_le_one (hullArray_unit B hF hx)
      (fun n hn => Atoms.closedAtomHullUnitBound B F I hF _ hC ⟨n, hn⟩)
    have hz : windowPairing I W 0 C = 0 := by simp [windowPairing, ShortInterval.average]
    rw [hz, sub_zero]
    have hb : ‖oneGrid I s ν W x C‖ ≤ 6 * firstMass I s ν W := by simpa using h
    exact hb.trans (le_max_left _ _)
  · intro y hy
    have hz : oneGrid I s ν W y 0 = 0 := by
      simp [oneGrid, ShortInterval.average, weightedAverage, conjugate]
    rw [hz, show conjugate (0 : ℂ) = 0 by simp [conjugate], sub_zero]
    exact (hmass I s ν W hI (fun p hp => (hband.2 p hp).1) hband.1.1 hW hW'
      x y (hullArray_unit B hF hx) (hullArray_unit B hF hy)).trans (le_max_right _ _)

private theorem previousGridWeight_nonneg {o : Option (Finset ℕ × (ℕ → ℝ))}
    (ho : ∀ s ν, o = some (s, ν) → ∀ p ∈ s, 0 ≤ ν p) (n : ℤ) :
    0 ≤ previousGridWeight o n := by
  cases o with
  | none => simp [previousGridWeight, previousWeight]
  | some o =>
    obtain ⟨s, ν⟩ := o
    rw [previousGridWeight, Quant.previous_weight_formula.2]
    exact Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq =>
      mul_nonneg (mul_nonneg (ho s ν rfl p hp) (ho s ν rfl q hq)) (by split <;> positivity)

private theorem masses_nonneg (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (hI : 0 ≤ I.length) (hW : ∀ n, 0 ≤ W n) :
    0 ≤ firstMass I s ν W ∧ 0 ≤ diagonalMass I s ν W := by
  have h (J : ShortInterval) (hJ : 0 ≤ J.length) (f : ℤ → ℝ) (hf : ∀ n, 0 ≤ f n) :
      0 ≤ (J.average (fun n => (f n : ℂ)) W).re := by
    have heq : J.average (fun n => (f n : ℂ)) W =
        (((∑ n ∈ J.integers, W n * f n) / J.length : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [heq, Complex.ofReal_re]
    exact div_nonneg (Finset.sum_nonneg fun n _ => mul_nonneg (hW n) (hf n)) hJ
  constructor
  · simpa only [firstMass, Complex.ofReal_pow] using
      h I hI (fun n => currentWeight s ν n.natAbs ^ 2) (fun _ => sq_nonneg _)
  · unfold diagonalMass
    apply Finset.sum_nonneg
    intro p _
    refine mul_nonneg (sq_nonneg _) ?_
    simpa only [Complex.ofReal_one] using h (I.divide ((p : ℝ)^2))
      (div_nonneg hI (sq_nonneg _)) (fun _ => 1) (fun _ => zero_le_one)

private theorem integrated_optimum (E bad : Set ℝ) (hE : MeasurableSet E)
    (hbad : MeasurableSet bad) (hsub : bad ⊆ E) (hμ : locationMeasure E < ⊤)
    (e c m₀ m₁ : ℝ → ℝ) (he : Measurable e)
    (hc : IntegrableOn c E locationMeasure) (hm₀ : IntegrableOn (fun z => m₀ z ^ 2) E locationMeasure)
    (hm₁ : IntegrableOn m₁ E locationMeasure)
    (hpos : ∀ z ∈ E, 0 ≤ e z ∧ 0 ≤ c z ∧ 0 ≤ m₀ z ∧ 0 ≤ m₁ z)
    (r D N : ℝ) (hr : 1 ≤ r) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hgood : ∀ z ∈ E, z ∉ bad → e z ≤ D + 6 / r * m₀ z + m₁ z + N * c z)
    (hbad' : ∀ z ∈ bad, e z ≤ 6 * m₀ z + m₁ z) :
    IntegrableOn e E locationMeasure ∧
      (∫ z in E, e z ∂locationMeasure) ≤
        (D + 6 / r) * (locationMeasure E).toReal +
        6 / r * (∫ z in E, m₀ z ^ 2 ∂locationMeasure) +
        (∫ z in E, m₁ z ∂locationMeasure) +
        N * (∫ z in E, c z ∂locationMeasure) +
        6 * r * (locationMeasure bad).toReal := by
  let μ := locationMeasure.restrict E
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ, Measure.restrict_apply MeasurableSet.univ] using hμ⟩
  have hr' : 0 < r := zero_lt_one.trans_le hr
  let g (z : ℝ) := (D + 6 / r) + (6 / r * m₀ z ^ 2) + m₁ z + N * c z +
    bad.indicator (fun _ => 6 * r) z
  have hg : Integrable g μ :=
    ((((integrable_const _).add (hm₀.const_mul _)).add hm₁).add (hc.const_mul _)).add
      ((integrable_const _).indicator hbad)
  have hle (z : ℝ) (hz : z ∈ E) : e z ≤ g z := by
    obtain ⟨_, hcz, hm₀z, hm₁z⟩ := hpos z hz
    by_cases hzb : z ∈ bad
    · have h := hbad' z hzb
      have hineq : 6 * m₀ z ≤ 6 / r * m₀ z ^ 2 + 6 * r := by
        have h' : (6 * m₀ z ^ 2 + 6 * r^2) / r = 6 / r * m₀ z ^ 2 + 6 * r := by
          field_simp
        rw [← h']
        apply (le_div_iff₀ hr').mpr
        nlinarith [sq_nonneg (m₀ z - r)]
      dsimp only [g]
      rw [Set.indicator_of_mem hzb]
      linarith [mul_nonneg hN hcz, div_nonneg (show (0 : ℝ) ≤ 6 by norm_num) hr'.le]
    · have h := hgood z hz hzb
      have hineq : 6 / r * m₀ z ≤ 6 / r * (1 + m₀ z ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (m₀ z - 1)]) (by positivity)
      dsimp only [g]
      rw [Set.indicator_of_notMem hzb]
      linarith
  have hae : e ≤ᵐ[μ] g := ae_restrict_of_forall_mem hE hle
  have hei : Integrable e μ := hg.mono' he.aestronglyMeasurable
    (ae_restrict_of_forall_mem hE fun z hz => by
      simpa only [Real.norm_of_nonneg (hpos z hz).1] using hle z hz)
  refine ⟨hei, (integral_mono_ae hei hg hae).trans_eq ?_⟩
  have hind : (∫ z, bad.indicator (fun _ => 6 * r) z ∂μ) = 6 * r * (locationMeasure bad).toReal := by
    rw [integral_indicator hbad, setIntegral_const]
    have hm : μ bad = locationMeasure bad := by
      dsimp [μ]
      rw [Measure.restrict_apply hbad, Set.inter_eq_left.mpr hsub]
    rw [Measure.real, hm]
    simp [μ, Measure.real, mul_comm]
  have h₁ : Integrable (fun _ : ℝ => D + 6 / r) μ := integrable_const _
  have h₂ : Integrable (fun z => 6 / r * m₀ z ^ 2) μ := hm₀.const_mul _
  have h₃ : Integrable (fun z => (D + 6 / r) + 6 / r * m₀ z ^ 2) μ := h₁.add h₂
  have h₄ : Integrable (fun z => (D + 6 / r) + 6 / r * m₀ z ^ 2 + m₁ z) μ := h₃.add hm₁
  have h₅ : Integrable (fun z => (D + 6 / r) + 6 / r * m₀ z ^ 2 + m₁ z + N * c z) μ :=
    h₄.add (hc.const_mul _)
  dsimp only [g]
  rw [integral_add h₅ ((integrable_const (6 * r)).indicator hbad), hind,
    integral_add h₄ (hc.const_mul N), integral_add h₃ hm₁, integral_add h₁ h₂,
    integral_const, integral_const_mul, integral_const_mul]
  simp [μ, Measure.real, mul_comm]

private def netMesh (k d c₁ c₂ M J : ℕ) : ℕ :=
  let H := M * ChainMetricSpec.budget d ((k + 2) * 2 ^ (k + 1) * M) c₁ *
    ChainMetricSpec.budget d M c₂
  ⌈(1 + H) * (J : ℝ) * (M : ℝ) * (k + 2) ^ 2 * 2 ^ (k + 5)⌉₊

private def netCount (k d c₁ c₂ M J : ℕ) : ℕ :=
  (2 * M * netMesh k d c₁ c₂ M J + 1) ^ (d * (k + 1) + 4) * M ^ 4

private theorem partition_feasible (s k : ℕ) :
    ∃ c₁ c₂ : ℕ, ∀ {G : NilpotentLieGroup.{0,0}} {d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    (hF : IsFixedObservable B F) (I : ShortInterval) (band : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (P : ℝ) (hP : 1 ≤ P) (hPI : P ≤ I.length)
    (hband : PrimeBandLaw P band ν) (hW : ∀ n, 0 ≤ W n)
    (hW' : ∀ p ∈ band, ∀ n : ℤ, W ((p : ℤ) * n) = W n)
    (hmass : pairingMassStatement) (x : GridArray) (Q δ e : ℝ)
    (he : 0 ≤ e) (hcenter : CenteredBounds F I band ν W e)
    (hpart : HasPartition I P band ν W B F x Q δ)
    (hQ : Q < P) (M J : ℕ) (hM : 1 ≤ M) (hQM : Q ≤ M) (hJ : 1 ≤ J)
    (hs : G.lowerCentral (s + 1) = ⊥)
    (hB : ChartSpec.RationalBasis B.basis M)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ (M : ℝ) * B.quotientDistance x y),
    ∃ u, sampleOn I u ∈ closedAtomHull F I ∧ PairingBounds F I band ν W x u
      (δ + 1 / (J : ℝ) * max (6 * firstMass I band ν W)
        (firstMass I band ν W + diagonalMass I band ν W) +
        ((netCount k d c₁ c₂ M J : ℝ) + 1) * e) := by
  obtain ⟨c₁, c₂, hnet⟩ := piece_extension_net s k
  refine ⟨c₁, c₂, ?_⟩
  intro G d X B F hF I band ν W P hP hPI hband hW hW' hmass x Q δ e he hcenter hpart
    hQ M J hM hQM hJ hs hB hLip
  obtain ⟨T, hT, count, D, hcount, hlabels, hD, hr₁, hr₂⟩ := hpart
  have hI : 0 < I.length := zero_lt_one.trans_le (hP.trans hPI)
  have hTV : 1 ≤ T.V := hT.2.2.1.symm ▸ hP.trans hPI
  have hN : (T.N : ℝ) ≤ T.V + 1 := by
    rw [hT.2.2.2.1, hT.2.2.1]
    exact card_integers_le I hI.le
  have hTP : T.P ≤ T.V := by rwa [hT.2.1, hT.2.2.1]
  have hperiod (i : Fin count) : ((D i).cover.period : ℝ) < T.P := by
    rw [hT.2.1]
    exact (hD i).2.2.1.trans_lt hQ
  have hbound (i : Fin count) : (D i).bound ≤ M := by exact_mod_cast (hD i).2.1.trans hQM
  have hFc := observable_continuous hF.2.1
  choose C R hR hC hExt hclose using fun i =>
    hnet (D i) hT hFc hF.2.2 (hperiod i) hs hM (hbound i) hJ hN hTV hTP hB hLip
  let N := (2 * M * netMesh k d c₁ c₂ M J + 1) ^ (d * (k + 1) + 4) * M ^ 3
  have hRN (i : Fin count) : (R i).card ≤ N := by
    refine (hR i).trans ?_
    have hm : (D i).cover.modulus ^ (d * (k + 1)) ≤ M := by
      exact_mod_cast (hD i).2.2.2.trans hQM
    have hp : (D i).cover.period ≤ M := by
      exact_mod_cast (hD i).2.2.1.trans hQM
    change (2 * M * netMesh k d c₁ c₂ M J + 1) ^ (d * (k + 1) + 4) *
      (D i).cover.modulus ^ (d * (k + 1)) * (D i).cover.period ^ 2 ≤ N
    calc
      _ ≤ (2 * M * netMesh k d c₁ c₂ M J + 1) ^ (d * (k + 1) + 4) * M * M ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (Nat.pow_le_pow_left hp _)
      _ = N := by dsimp [N]; ring
  obtain ⟨ι, groups, S, c, hgroups, hc, hmg, hclose'⟩ :=
    group_piece_nets D hT hlabels ν hband.1 (fun p hp => (hband.2 p hp).1.pos)
      (1 / (J : ℝ)) N C R hRN hC hExt hclose
  have hε : 0 < 1 / (J : ℝ) := one_div_pos.mpr (by exact_mod_cast (Nat.zero_lt_one.trans_le hJ))
  obtain ⟨u, hu, hpair⟩ := grouped_feasibility B F hF I band ν W P hP hI hband hW hW'
    hmass x _ δ _ e hε hcenter hr₁ hr₂ groups S c hc hmg hclose'
  have hcM : count ≤ M := by exact_mod_cast hcount.trans hQM
  have hgM : groups.card ≤ netCount k d c₁ c₂ M J := by
    refine hgroups.trans ((Nat.mul_le_mul_right N hcM).trans_eq ?_)
    simp only [netCount, N]
    ring
  have hmono : ((groups.card : ℝ) + 1) * e ≤ ((netCount k d c₁ c₂ M J : ℝ) + 1) * e :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hgM) he
  exact ⟨u, hu, fun C hC => (hpair.1 C hC).trans (by linarith),
    fun y hy => (hpair.2 y hy).trans (by linarith)⟩

section Scales

universe w

variable {ι : Type w} {l : Filter ι} {t : ι → ℝ}

private theorem exp_rpow_eventually_le (ht : Tendsto t l atTop) {A C : ℝ} (hAC : A ≤ C) :
    ∀ᶠ i in l, Real.exp (t i ^ A) ≤ Real.exp (t i ^ C) :=
  (ht.eventually_ge_atTop 1).mono fun _ hi =>
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hi hAC)

private theorem qbound_const (ht : Tendsto t l atTop) (K : ℝ) :
    QBound l t (fun _ => K) := by
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [ht.eventually_ge_atTop |K|] with i hi
  rw [Real.rpow_one]
  linarith [Real.add_one_le_exp (t i)]

private theorem qbound_exp (A : ℝ) (hA : 0 < A) :
    QBound l t (fun i => Real.exp (t i ^ A)) :=
  ⟨A, hA, Filter.Eventually.of_forall (fun _ => (abs_of_pos (Real.exp_pos _)).le)⟩

private theorem qbound_mul (ht : Tendsto t l atTop) {a b : ι → ℝ}
    (ha : QBound l t a) (hb : QBound l t b) :
    QBound l t (fun i => a i * b i) := by
  obtain ⟨A, hA, ha⟩ := ha
  obtain ⟨B, hB, hb⟩ := hb
  let C := max A B
  refine ⟨C + 1, by dsimp [C]; positivity, ?_⟩
  filter_upwards [ha, hb, ht.eventually_ge_atTop 2] with i ha hb hi
  rw [abs_mul]
  refine (mul_le_mul ha hb (abs_nonneg _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, Real.rpow_add (by linarith : 0 < t i), Real.rpow_one]
  have h₁ := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t i) (le_max_left A B)
  have h₂ := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t i) (le_max_right A B)
  linarith [mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg (by linarith : 0 ≤ t i) C)]

private theorem qbound_add (ht : Tendsto t l atTop) {a b : ι → ℝ}
    (ha : QBound l t a) (hb : QBound l t b) :
    QBound l t (fun i => a i + b i) := by
  obtain ⟨A, hA, ha⟩ := ha
  obtain ⟨B, hB, hb⟩ := hb
  let C := max A B
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  obtain ⟨D, hD, h⟩ := qbound_mul ht (qbound_const ht 2) (qbound_exp C hC)
  refine ⟨D, hD, ?_⟩
  filter_upwards [ha, hb, h, exp_rpow_eventually_le ht (le_max_left A B),
    exp_rpow_eventually_le ht (le_max_right A B)] with i ha hb h hA' hB'
  exact (abs_add_le _ _).trans ((add_le_add (ha.trans hA') (hb.trans hB')).trans (by
    rwa [← two_mul, ← abs_of_nonneg (by positivity : 0 ≤ 2 * Real.exp (t i ^ C))]))

private theorem qbound_of_le {a b : ι → ℝ} (hb : QBound l t b)
    (hab : ∀ᶠ i in l, |a i| ≤ |b i|) : QBound l t a := by
  obtain ⟨C, hC, h⟩ := hb
  exact ⟨C, hC, (hab.and h).mono fun _ hh => hh.1.trans hh.2⟩

private theorem qbound_ceil (ht : Tendsto t l atTop) {a : ι → ℝ}
    (ha : QBound l t a) : QBound l t (fun i => (⌈a i⌉₊ : ℝ)) := by
  apply qbound_of_le (qbound_add ht (a := fun i => |a i|) (b := fun _ => 1)
    (by simpa only [QBound, abs_abs] using ha) (qbound_const ht 1))
  apply Filter.Eventually.of_forall
  intro i
  rw [abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (⌈a i⌉₊ : ℝ)),
    abs_of_nonneg (add_nonneg (abs_nonneg (a i)) zero_le_one)]
  exact (Nat.ceil_mono (le_abs_self (a i)) |> Nat.cast_le.mpr).trans
    (Nat.ceil_lt_add_one (abs_nonneg _)).le

private theorem qbound_pow (ht : Tendsto t l atTop) {a : ι → ℝ}
    (ha : QBound l t a) (n : ℕ) : QBound l t (fun i => a i ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using qbound_const ht 1
  | succ n ih => simpa only [pow_succ] using qbound_mul ht ih ha

private theorem qbound_net (ht : Tendsto t l atTop) (k d c₁ c₂ : ℕ)
    (M J : ι → ℕ) (hM : QBound l t (fun i => (M i : ℝ))) (hJ : QBound l t (fun i => (J i : ℝ))) :
    QBound l t (fun i => (netCount k d c₁ c₂ (M i) (J i) : ℝ) + 1) := by
  have hb (N : ι → ℕ) (hN : QBound l t (fun i => (N i : ℝ))) (c : ℕ) :
      QBound l t (fun i => ChainMetricSpec.budget d (N i) c) := by
    simp only [ChainMetricSpec.budget, RationalOpsSpec.iteratedBudget, Nat.cast_pow,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact qbound_pow ht (qbound_mul ht (qbound_const ht ((d : ℝ) + 2)) hN) _
  have hb₁ : QBound l t (fun i => ChainMetricSpec.budget d ((k + 2) * 2 ^ (k + 1) * M i) c₁) :=
    hb _ (by
      push_cast
      exact qbound_mul ht (qbound_const ht (((k : ℝ) + 2) * 2 ^ (k + 1))) hM) _
  have hmesh : QBound l t (fun i => (netMesh k d c₁ c₂ (M i) (J i) : ℝ)) := by
    unfold netMesh
    apply qbound_ceil ht
    exact qbound_mul ht (qbound_mul ht (qbound_mul ht (qbound_mul ht
      (qbound_add ht (qbound_const ht 1)
        (qbound_mul ht (qbound_mul ht hM hb₁) (hb M hM c₂))) hJ) hM)
      (qbound_const ht (((k : ℝ) + 2)^2))) (qbound_const ht (2 ^ (k + 5)))
  simp only [netCount, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact qbound_add ht (qbound_mul ht (qbound_pow ht (qbound_add ht
    (qbound_mul ht (qbound_mul ht (qbound_const ht 2) hM) hmesh) (qbound_const ht 1)) _)
    (qbound_pow ht hM 4)) (qbound_const ht 1)

private theorem qbound_const_mul_decay (ht : Tendsto t l atTop) {A C : ℝ} (hA : 0 < A)
    (C' : ℝ) (hC' : max A C + 1 ≤ C') :
    ∀ᶠ i in l, Real.exp (t i ^ C) * Real.exp (-(t i ^ C')) ≤ Real.exp (-(t i ^ A)) := by
  filter_upwards [ht.eventually_ge_atTop 2] with i hi
  rw [← Real.exp_add, Real.exp_le_exp]
  have ht0 : 0 < t i := by linarith
  have ht1 : 1 ≤ t i := by linarith
  have hA' := Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left A C)
  have hC := Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right A C)
  have hd := Real.rpow_le_rpow_of_exponent_le ht1 hC'
  rw [Real.rpow_add ht0, Real.rpow_one] at hd
  have hmul := mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg ht0.le (max A C))
  linarith

end Scales

private def OptimalExchange {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ) (E : Set ℝ) (I : ℝ → ShortInterval)
    (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (ε : ℝ)
    (e : ℝ → ℝ) (U : ℝ → GridArray → IntegerSequence) : Prop :=
  IsExchangeSelection F E I s ν W (fun z => e z + ε) U ∧ Measurable e ∧
  (∀ z ∈ E, 0 ≤ e z) ∧
  ∀ z ∈ E, ∀ M, (∀ x, IsAtomArray F (I z) s x →
      ∃ u, sampleOn (I z) u ∈ closedAtomHull F (I z) ∧ PairingBounds F (I z) s ν W x u M) →
    e z ≤ M

private theorem measurable_optimum {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    (hF : IsFixedObservable B F) (E : Set ℝ) (hE : MeasurableSet E) (hμ : locationMeasure E < ⊤)
    (V : ℝ → ℝ) (s : Finset ℕ) (ν : ℕ → ℝ) (o : Option (Finset ℕ × (ℕ → ℝ)))
    (P L : ℝ) (hP : 1 ≤ P) (hL : 0 < L) (hI : ∀ z ∈ E, L ≤ V z)
    (hband : PrimeBandLaw P s ν)
    (hW : ∀ n, 0 ≤ previousGridWeight o n)
    (hW' : ∀ p ∈ s, ∀ n : ℤ, previousGridWeight o ((p : ℤ) * n) = previousGridWeight o n)
    (hmass : pairingMassStatement) (ε : ℝ) (hε : 0 < ε)
    (hV : Measurable (fun z : E => V z.val)) :
    ∃ e U, OptimalExchange F E (fun z => ⟨z, V z⟩) s ν (previousGridWeight o) ε e U := by
  classical
  let I (z : ℝ) : ShortInterval := ⟨z, V z⟩
  let W := previousGridWeight o
  have hp (p : ℕ) (hp' : p ∈ s) : 0 < p := (hband.2 p hp').1.pos
  obtain ⟨e₀, U₀, he₀, hp₀, hpair, hmeas, hopt⟩ := moving_selection B F hF
    (fun z : E => I z) s ν W measurable_subtype_coe hV hp ε hε
  let e : ℝ → ℝ := Function.extend ((↑) : E → ℝ) e₀ (fun _ => 0)
  let U (z : ℝ) := if hz : z ∈ E then U₀ ⟨z, hz⟩ else fun _ => 0
  let V' : ℝ → ℝ := Function.extend ((↑) : E → ℝ) (fun z => V z.val) (fun _ => 0)
  have he : Measurable e := (MeasurableEmbedding.subtype_coe hE).measurable_extend he₀ measurable_const
  have hV' : Measurable V' :=
    (MeasurableEmbedding.subtype_coe hE).measurable_extend hV measurable_const
  have heval (z : ℝ) (hz : z ∈ E) : e z = e₀ ⟨z, hz⟩ :=
    Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩
  have hVeval (z : ℝ) (hz : z ∈ E) : V' z = V z :=
    Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩
  have hpos (z : ℝ) : 0 ≤ e z := by
    by_cases hz : z ∈ E
    · rw [heval z hz]
      exact hp₀ _
    · rw [show e z = 0 from Function.extend_apply' _ _ _ (by simpa using hz)]
  have hex (z : ℝ) (hz : z ∈ E) (M : ℝ)
      (h : ∀ x, IsAtomArray F (I z) s x →
        ∃ u, sampleOn (I z) u ∈ closedAtomHull F (I z) ∧ PairingBounds F (I z) s ν W x u M) :
      e z ≤ M := by rw [heval z hz]; exact hopt ⟨z, hz⟩ M h
  let m₀ z := firstMass ⟨z, V' z⟩ s ν W
  let m₁ z := diagonalMass ⟨z, V' z⟩ s ν W
  obtain ⟨hm₀, hm₁⟩ := mass_integrable E hE hμ V' hV' s ν o L hL
    (fun z hz => (hVeval z hz).symm ▸ hI z hz) hp
  have hbound (z : ℝ) (hz : z ∈ E) : e z ≤ 6 * m₀ z + m₁ z := by
    have hz' : 0 < (I z).length := hL.trans_le (hI z hz)
    obtain ⟨hp₁, hp₂⟩ := masses_nonneg (I z) s ν W hz'.le hW
    apply hex z hz
    intro x hx
    refine ⟨0, closedAtomHull_zero F (I z), ?_⟩
    have hb := zero_feasible B F hF (I z) s ν W P hP hz' hband hW hW' hmass x hx
    have hle : max (6 * firstMass (I z) s ν W) (firstMass (I z) s ν W + diagonalMass (I z) s ν W)
        ≤ 6 * m₀ z + m₁ z := by
      simp only [m₀, m₁, hVeval z hz]
      exact max_le (by change _ ≤ _ + diagonalMass (I z) s ν W; linarith)
        (by change _ ≤ 6 * firstMass (I z) s ν W + _; linarith)
    exact ⟨fun C hC => (hb.1 C hC).trans hle, fun y hy => (hb.2 y hy).trans hle⟩
  have hpos' (z : ℝ) (hz : z ∈ E) : 0 ≤ e z ∧ 0 ≤ (0 : ℝ) ∧ 0 ≤ m₀ z ∧ 0 ≤ m₁ z :=
    ⟨hpos z, le_rfl, masses_nonneg _ s ν W (by dsimp; rw [hVeval z hz]; exact hL.le.trans (hI z hz)) hW⟩
  have hInt := (integrated_optimum E E hE hE (fun _ h => h) hμ e (fun _ => 0) m₀ m₁ he
    (integrable_zero _ _ _) hm₀ hm₁ hpos' 1 0 0 le_rfl le_rfl le_rfl
    (fun _ hz hn => (hn hz).elim) hbound).1
  refine ⟨e, U, ?_, he, fun z _ => hpos z, hex⟩
  have : IsFiniteMeasure (locationMeasure.restrict E) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine ⟨fun z => add_nonneg (hpos z) hε.le, he.add measurable_const,
    hInt.add (integrable_const _), ?_, ?_⟩
  · intro z hz x hx
    dsimp only
    rw [heval z hz, show U z = U₀ ⟨z, hz⟩ from dite_eq_left hz]
    obtain ⟨hu, hz₀, h⟩ := hpair ⟨z, hz⟩ x hx
    refine ⟨hu, hz₀, h.1, ?_⟩
    intro y hy
    have ⟨hv, _, h'⟩ := hpair ⟨z, hz⟩ y hy
    exact ⟨h.2 y hy, exchange_error_of_pairings (I z) s ν W x y _ _ _
      (h'.1 _ hu) (h.2 y hy)⟩
  · intro x hx hxa
    have h := hmeas x hx hxa
    convert h using 1
    funext z
    simp only [U, dite_eq_left z.property]

private theorem originalAtoms_hull {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {X : FilteredNilmanifold G k} (F : X.Quotient → ℂ) (I : ShortInterval) :
    SampleHull (originalAtoms F) I = closedAtomHull F I := by
  unfold SampleHull closedAtomHull atomConvexHull
  rw [originalAtoms_sample_image]

private theorem fixed_geometry {G : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    (hF : IsFixedObservable B F) :
    G.lowerCentral (k + 1) = ⊥ ∧
    ∃ H : ℕ, 1 ≤ H ∧ ∀ M : ℕ, H ≤ M → ChartSpec.RationalBasis B.basis M ∧
      ∀ x y, ‖F x - F y‖ ≤ (M : ℝ) * B.quotientDistance x y := by
  obtain ⟨L, _⟩ := Bch.logarithmFiltration G k X.toFilteredLieGroup
  obtain ⟨H, hH, hrat⟩ := fixed_basis_bound B
  obtain ⟨C, hC, hLip⟩ := hF.2.1
  refine ⟨lowerCentral_trivial L, max H ⌈C⌉₊, hH.trans (le_max_left _ _), ?_⟩
  intro M hM
  have hCM : C ≤ (M : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast (le_max_right H ⌈C⌉₊).trans hM)
  constructor
  · intro i j l
    obtain ⟨q, hq, hq'⟩ := hrat i j l
    refine ⟨q, hq, hq'.trans ?_⟩
    exact_mod_cast (le_max_left H ⌈C⌉₊).trans hM
  · intro x y
    refine (hLip x y).trans (mul_le_mul_of_nonneg_right hCM ?_)
    obtain ⟨m, _, hm⟩ := (ChainMetric.quotientMetric G k d X B).1
    rw [← hm]
    letI := m
    exact dist_nonneg

private theorem eventually_Q_lt_prime {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hs : GrowthRegime l t h P) (C : ℝ) :
    ∀ᶠ i in l, Real.exp (t i ^ C) < P i := by
  have hhP := (tendsto_order.mp (Quant.comparison_length l t h P hs)).2 1 zero_lt_one
  filter_upwards [hs.1.eventually_gt_atTop 1, hs.2.1, log_h_ge_rpow hs C, hhP]
    with i ht hp hlog hrat
  have hle := (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (zero_lt_one.trans hp.1))
  exact hle.trans_lt (by
    have h := (div_lt_iff₀ (zero_lt_one.trans hp.2)).mp hrat
    simpa using h)

private theorem eventually_h_large {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hs : GrowthRegime l t h P) (K : ℝ) : ∀ᶠ i in l, K ≤ h i := by
  filter_upwards [hs.1.eventually_ge_atTop K, hs.2.1, log_h_ge_rpow hs 1]
    with i ht hp hlog
  rw [Real.rpow_one] at hlog
  rw [← Real.exp_log (zero_lt_one.trans hp.1)]
  linarith [Real.add_one_le_exp (Real.log (h i))]

private theorem eventually_weight_laws {ι : Type*} {l : Filter ι} {t h P X R : ι → ℝ}
    {band old : ι → Finset ℕ} {ν μ : ι → ℕ → ℝ} {useOld : Bool}
    (hs : LocalScale l t h P X band ν)
    (hold : useOld = true → PreviousPrimeBand l t h R old μ) :
    ∀ᶠ i in l,
      (∀ n, 0 ≤ previousGridWeight (oldLaw useOld old μ i) n) ∧
      ∀ p ∈ band i, ∀ n : ℤ,
        previousGridWeight (oldLaw useOld old μ i) ((p : ℤ) * n) =
          previousGridWeight (oldLaw useOld old μ i) n := by
  obtain ⟨C, _, hC⟩ := hs.2
  have hband := hC.mono fun _ hi => hi.2.2.1
  cases useOld with
  | false => exact Filter.Eventually.of_forall fun i =>
      ⟨fun n => by simp [oldLaw, previousGridWeight, previousWeight],
        fun p hp n => by simp [oldLaw, previousGridWeight, previousWeight]⟩
  | true =>
    have hprev := hold rfl
    have hdis := Quant.previous_band_disjoint l t h P R band old ν μ hs.1 hprev hband
    filter_upwards [hband, hdis, hprev.1] with i hi hd ho
    refine ⟨previousGridWeight_nonneg (fun s v he p hp => ?_), ?_⟩
    · have he' : old i = s ∧ μ i = v := by simpa [oldLaw] using he
      rcases he' with ⟨rfl, rfl⟩
      exact ho.2.2.1.1 p hp
    · apply Pairing.previous_grid_weight_dilation (P i) (band i) (ν i) _ hi
      intro s v he
      have he' : old i = s ∧ μ i = v := by simpa [oldLaw] using he
      rcases he' with ⟨rfl, rfl⟩
      exact ⟨hd, fun p hp => (ho.2.2.2 p hp).1⟩

private theorem eventually_interval_data {ι : Type*} {l : Filter ι}
    {t h P X Z : ι → ℝ} {a b : ℝ} {J : ℕ} {V : ι → ℕ → ℝ → ℝ}
    (hs : GrowthRegime l t h P) (hR : IntervalRegime l h P X Z a b J V) :
    ∀ᶠ i in l, 1 < P i ∧ 0 < Z i ∧ ∀ j : ℕ, 1 ≤ j → j ≤ J →
      (∀ z ∈ locationRange (Z i) a b, P i ≤ V i j z) ∧
      Measurable (fun z : locationRange (Z i) a b => V i j z.val) := by
  obtain ⟨ha, hab, hJ, c, d, C, hc, hcd, hC, hwindows⟩ := hR
  filter_upwards [hs.2.1, hwindows, eventually_h_large hs c⁻¹] with i hpos hi hh
  refine ⟨hpos.2, hi.2.1, fun j hj hj' => ?_⟩
  obtain ⟨hbound, v, hv, hcases⟩ := hi.2.2.2.2 j hj hj'
  constructor
  · intro z hz
    apply le_trans _ (hbound z hz).1
    have hch : 1 ≤ c * h i := by
      simpa [hc.ne'] using mul_le_mul_of_nonneg_left hh hc.le
    have hp : P i ≤ P i ^ j := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [pow_add, pow_one]
      exact le_mul_of_one_le_right (zero_lt_one.trans hpos.2).le (one_le_pow₀ hpos.2.le)
    calc
      _ ≤ 1 * P i ^ j := by simpa using hp
      _ ≤ c * h i * P i ^ j := mul_le_mul_of_nonneg_right hch (pow_nonneg (zero_lt_one.trans hpos.2).le _)
      _ = _ := by ring
  · rcases hcases with h | h
    · rw [show (fun z : locationRange (Z i) a b => V i j z.val) = fun _ => v from funext fun z => h z z.property]
      exact measurable_const
    · rw [show (fun z : locationRange (Z i) a b => V i j z.val) = fun z => v * z.val from funext fun z => h z z.property]
      exact measurable_const.mul measurable_subtype_coe

universe w

set_option maxHeartbeats 1200000 in
/-- The exchange proposition follows from the frozen partition, centered pairing,
and mass estimates. The selector is fixed before choosing the mean precision. -/
theorem exchange_conditional
    (center : centeredEstimationsStatement.{w}) (moments : massMomentsStatement.{w})
    (mass : pairingMassStatement) (partition : partitionStatement.{w}) :
    exchangeStatement.{w} := by
  classical
  intro ι l t h P X R Z band old ν μ useOld a b J V G k d M B F hF hs hold hr
  let E i := locationRange (Z i) a b
  let o i := oldLaw useOld old μ i
  let W i := previousGridWeight (o i)
  let ε i := (P i)⁻¹
  let I i j (z : ℝ) : ShortInterval := ⟨z, V i j z⟩
  let L := (b - a) / a
  have hL : 0 ≤ L := div_nonneg (sub_nonneg.mpr hr.2.1) hr.1.le
  have hE (i : ι) : MeasurableSet (E i) := measurableSet_Icc
  have hμ (i : ι) (hz : 0 < Z i) : locationMeasure (E i) ≤ ENNReal.ofReal L :=
    locationRange_measure_le a b (Z i) hr.1 hr.2.1 hz
  have hfinite (i : ι) (hz : 0 < Z i) : locationMeasure (E i) < ⊤ :=
    (hμ i hz).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨C₀, _, hscale⟩ := hs.2
  have hband := hscale.mono fun i hi => hi.2.2.1
  have hw := eventually_weight_laws hs hold
  have hI := eventually_interval_data hs.1 hr
  have ht := hs.1.1
  let Good (i : ι) (j : ℕ) (eU : (ℝ → ℝ) × (ℝ → GridArray → IntegerSequence)) :=
    OptimalExchange F (E i) (I i j) (band i) (ν i) (W i) (ε i) eU.1 eU.2
  let selected (i : ι) (j : ℕ) := Classical.epsilon (Good i j)
  let e (i : ι) (j : ℕ) := (selected i j).1
  let U (i : ι) (j : ℕ) := (selected i j).2
  have hopt : ∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j → j ≤ J → Good i j (selected i j) := by
    filter_upwards [hband, hw, hI] with i hb hw hi
    intro j hj hj'
    obtain ⟨he, hU, hopt⟩ := measurable_optimum B F hF (E i) (hE i) (hfinite i hi.2.1)
      (V i j) (band i) (ν i) (o i) (P i) (P i) hi.1.le (zero_lt_one.trans hi.1)
      (hi.2.2 j hj hj').1 hb hw.1 hw.2 mass (ε i) (inv_pos.mpr (zero_lt_one.trans hi.1))
      (hi.2.2 j hj hj').2
    exact Classical.epsilon_spec (p := Good i j) ⟨(he, hU), hopt⟩
  refine ⟨fun i j z => e i j z + ε i, U, hopt.mono (fun i hi j hj hj' => (hi j hj hj').1), ?_⟩
  obtain ⟨hnil, H, hH, hgeom⟩ := fixed_geometry B F hF
  obtain ⟨c₁, c₂, hlocal⟩ := partition_feasible k k
  obtain ⟨Cm, hCm, hmom⟩ := moments l t h P X R Z band old ν μ useOld a b J V hs hold hr
  have hctrl := original_atoms_controlled B F hF ht
  intro A hA
  obtain ⟨Cpart, hCpart, hpart⟩ := partition l t h P X R Z band old ν μ useOld a b J V
    B F hF hs hold hr A hA
  let D := max A Cm + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let Gc := max A D + 1
  have hGc : 0 < Gc := by dsimp [Gc]; positivity
  let Q i := Real.exp (t i ^ Cpart)
  let r i := Real.exp (t i ^ D)
  let N i : ℕ := H + ⌈Q i⌉₊
  let mesh i : ℕ := ⌈r i⌉₊
  let count i := (netCount k d c₁ c₂ (N i) (mesh i) : ℝ) + 1
  obtain ⟨Cn, hCn, hc⟩ := qbound_net ht k d c₁ c₂ N mesh
    (by
      simpa only [N, Nat.cast_add, Q] using
        qbound_add ht (qbound_const ht (H : ℝ)) (qbound_ceil ht (qbound_exp Cpart hCpart)))
    (qbound_ceil ht (qbound_exp D hD))
  let Ac := max A Cn + 1
  have hAc : 0 < Ac := by dsimp [Ac]; positivity
  obtain ⟨Kc, hKc, hcent⟩ := center l t h P X R Z band old ν μ useOld a b J V
    (fun _ => originalAtoms F) (fun _ => originalAtoms F) (fun _ => originalAtoms F)
    hs hold hr hctrl hctrl hctrl Ac hAc
  obtain ⟨Kb, hKb, hpart⟩ := hpart Gc hGc
  obtain ⟨Km, hKm, hmom⟩ := hmom A hA
  obtain ⟨Ki, hKi, hinv⟩ := (Quant.inverse_powers_negligible l t h P hs.1 1 zero_lt_one).2 A hA
  refine ⟨7 * L + 6 + Km + Kc + 6 * Kb + Ki * L, by positivity, ?_⟩
  filter_upwards [hopt, hband, hw, hI, hc, hcent, hpart, hmom, hinv,
    eventually_Q_lt_prime hs.1 Cpart, exp_rpow_eventually_le ht (show A ≤ D from by
      dsimp [D]; linarith [le_max_left A Cm]),
    qbound_const_mul_decay ht (C := Cm) hA D (show max A Cm + 1 ≤ D from le_rfl),
    qbound_const_mul_decay ht (C := Cn) hA Ac (show max A Cn + 1 ≤ Ac from le_rfl),
    qbound_const_mul_decay ht (C := D) hA Gc (show max A D + 1 ≤ Gc from le_rfl),
    ht.eventually_ge_atTop 0] with
    i hopt hband hw hI hc hcent hpart hmom hinv hQ hdec hrm hrc hrb ht0
  intro j hj hj'
  let δ := Real.exp (-(t i ^ A))
  have hδ : 0 < δ := Real.exp_pos _
  have hrpos : 0 < r i := Real.exp_pos _
  have hr' : 1 ≤ r i := Real.one_le_exp (Real.rpow_nonneg ht0 _)
  obtain ⟨bad, hbad, hbadE, hbadμ, hpart⟩ := hpart
  obtain ⟨c, hcpos, hcint, hcmean, hcenter⟩ := hcent j hj hj'
  have hcenter' (z : ℝ) (hz : z ∈ E i) : CenteredBounds F (I i j z) (band i) (ν i) (W i) (c z) := by
    have h := hcenter z hz
    simpa only [CenteredBounds, IsAtomArray, windowPairing, InHull, InGridHull, originalAtoms_hull] using h
  let m₀ z := firstMass (I i j z) (band i) (ν i) (W i)
  let m₁ z := diagonalMass (I i j z) (band i) (ν i) (W i)
  have hN : 1 ≤ N i := hH.trans (Nat.le_add_right _ _)
  have hHN : H ≤ N i := Nat.le_add_right _ _
  have hQM : Q i ≤ (N i : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left _ _)
  have hJ : 1 ≤ mesh i := by
    exact_mod_cast (hr'.trans (Nat.le_ceil _) : (1 : ℝ) ≤ (mesh i : ℝ))
  have hmeshε : 1 / (mesh i : ℝ) ≤ (r i)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hrpos (Nat.le_ceil _)
  have hnorm (z : ℝ) (hz : z ∈ E i) : 0 ≤ m₀ z ∧ 0 ≤ m₁ z := masses_nonneg
    (I i j z) (band i) (ν i) (W i)
    ((zero_lt_one.trans hI.1).le.trans ((hI.2.2 j hj hj').1 z hz)) hw.1
  have hgood (z : ℝ) (hz : z ∈ E i) (hzb : z ∉ bad) :
      e i j z ≤ δ + 6 / r i * m₀ z + m₁ z + count i * c z := by
    apply (hopt j hj hj').2.2.2 z hz
    apply sample_feasibility B F hF (I i j z) (band i) (ν i) (W i)
      (fun p hp => (hband.2 p hp).1.pos)
    intro x hx
    have hx' (p : ℕ) (hp : p ∈ band i) :
        ∃ C ∈ originalAtoms F, sampleOn ((I i j z).divide p) (x p) = sampleOn ((I i j z).divide p) C := by
      have hh := hx p hp
      rw [← originalAtoms_sample_image] at hh
      obtain ⟨C, hC, heq⟩ := hh
      exact ⟨C, hC, heq.symm⟩
    obtain ⟨u, hu, hpair⟩ := hlocal B F hF (I i j z) (band i) (ν i) (W i) (P i)
      hI.1.le ((hI.2.2 j hj hj').1 z hz) hband hw.1 hw.2 mass x (Q i) δ (c z)
      (hcpos z) (hcenter' z hz) (hpart j hj hj' z hz hzb x hx') hQ (N i) (mesh i)
      hN hQM hJ hnil (hgeom (N i) hHN).1 (hgeom (N i) hHN).2
    obtain ⟨hm₀, hm₁⟩ := hnorm z hz
    have hmax : max (6 * m₀ z) (m₀ z + m₁ z) ≤ 6 * m₀ z + m₁ z :=
      max_le (by linarith) (by linarith)
    have hscaled : 1 / (mesh i : ℝ) * max (6 * m₀ z) (m₀ z + m₁ z) ≤
        6 / r i * m₀ z + m₁ z := by
      calc
        _ ≤ (r i)⁻¹ * (6 * m₀ z + m₁ z) :=
          mul_le_mul hmeshε hmax ((mul_nonneg (by norm_num) hm₀).trans (le_max_left _ _))
            (inv_nonneg.mpr hrpos.le)
        _ ≤ _ := by
          rw [mul_add, div_eq_mul_inv]
          nlinarith [mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hr') hm₁]
    have hb : δ + 1 / (mesh i : ℝ) * max (6 * m₀ z) (m₀ z + m₁ z) + count i * c z ≤
        δ + 6 / r i * m₀ z + m₁ z + count i * c z := by linarith
    exact ⟨u, hu, fun C hC => (hpair.1 C hC).trans hb, fun y hy => (hpair.2 y hy).trans hb⟩
  have hbad' (z : ℝ) (hz : z ∈ bad) : e i j z ≤ 6 * m₀ z + m₁ z := by
    have hz' := hbadE hz
    obtain ⟨hm₀, hm₁⟩ := hnorm z hz'
    apply (hopt j hj hj').2.2.2 z hz'
    intro x hx
    have h := zero_feasible B F hF (I i j z) (band i) (ν i) (W i) (P i) hI.1.le
      ((zero_lt_one.trans hI.1).trans_le ((hI.2.2 j hj hj').1 z hz')) hband hw.1 hw.2 mass x hx
    have hb : max (6 * m₀ z) (m₀ z + m₁ z) ≤ 6 * m₀ z + m₁ z :=
      max_le (by linarith) (by linarith)
    exact ⟨0, closedAtomHull_zero F (I i j z), fun C hC => (h.1 C hC).trans hb,
      fun y hy => (h.2 y hy).trans hb⟩
  let V' : ℝ → ℝ := Function.extend ((↑) : E i → ℝ) (fun z => V i j z.val) (fun _ => 0)
  have hV' : Measurable V' := (MeasurableEmbedding.subtype_coe (hE i)).measurable_extend
    (hI.2.2 j hj hj').2 measurable_const
  have hVeval (z : ℝ) (hz : z ∈ E i) : V' z = V i j z :=
    Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩
  obtain ⟨hm₀', hm₁'⟩ := mass_integrable (E i) (hE i) (hfinite i hI.2.1) V' hV'
    (band i) (ν i) (o i) (P i) (zero_lt_one.trans hI.1)
    (fun z hz => (hVeval z hz).symm ▸ (hI.2.2 j hj hj').1 z hz) (fun p hp => (hband.2 p hp).1.pos)
  have hm₀ : IntegrableOn (fun z => m₀ z ^ 2) (E i) locationMeasure := hm₀'.congr_fun
    (fun z hz => by simp [m₀, I, W, hVeval z hz]) (hE i)
  have hm₁ : IntegrableOn m₁ (E i) locationMeasure := hm₁'.congr_fun
    (fun z hz => by simp [m₁, I, W, hVeval z hz]) (hE i)
  obtain ⟨heint, hemean⟩ := integrated_optimum (E i) bad (hE i) hbad hbadE (hfinite i hI.2.1)
    (e i j) c m₀ m₁ (hopt j hj hj').2.1 hcint hm₀ hm₁
    (fun z hz => ⟨(hopt j hj hj').2.2.1 z hz, hcpos z, hnorm z hz⟩)
    (r i) δ (count i) hr' hδ.le (by dsimp [count]; positivity) hgood hbad'
  obtain ⟨hm₀mean, hm₁mean⟩ := hmom j hj hj' (E i) (hE i) (fun _ h => h)
  have hVol : (locationMeasure (E i)).toReal ≤ L := by
    simpa only [ENNReal.toReal_ofReal hL] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hμ i hI.2.1)
  have hBadVol : (locationMeasure bad).toReal ≤ Kb * Real.exp (-(t i ^ Gc)) := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hKb.le (Real.exp_nonneg _))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbadμ
  have hcount : count i ≤ Real.exp (t i ^ Cn) := by
    exact (le_abs_self _).trans hc
  have hε : 0 ≤ ε i := inv_nonneg.mpr (zero_lt_one.trans hI.1).le
  have hε' : ε i ≤ Ki * δ := by
    exact (le_abs_self _).trans (by simpa only [Real.rpow_neg (zero_lt_one.trans hI.1).le,
      Real.rpow_one] using hinv)
  have hdec' : (r i)⁻¹ ≤ δ := by
    dsimp [r, δ]
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mp hdec))
  have hm0 : 6 / r i * (∫ z in E i, m₀ z ^ 2 ∂locationMeasure) ≤ 6 * δ := by
    calc
      _ ≤ 6 / r i * Real.exp (t i ^ Cm) :=
        mul_le_mul_of_nonneg_left hm₀mean (by positivity)
      _ = 6 * (Real.exp (t i ^ Cm) * Real.exp (-(t i ^ D))) := by
        dsimp [r]
        rw [Real.exp_neg, div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrm (by norm_num)
  have hc' : count i * (∫ z in E i, c z ∂locationMeasure) ≤ Kc * δ := by
    calc
      _ ≤ Real.exp (t i ^ Cn) * (Kc * Real.exp (-(t i ^ Ac))) :=
        mul_le_mul hcount hcmean (integral_nonneg_of_ae
          (Filter.Eventually.of_forall hcpos)) (Real.exp_nonneg _)
      _ = Kc * (Real.exp (t i ^ Cn) * Real.exp (-(t i ^ Ac))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrc hKc.le
  have hb' : 6 * r i * (locationMeasure bad).toReal ≤ 6 * Kb * δ := by
    calc
      _ ≤ 6 * r i * (Kb * Real.exp (-(t i ^ Gc))) := mul_le_mul_of_nonneg_left hBadVol (by positivity)
      _ = 6 * Kb * (r i * Real.exp (-(t i ^ Gc))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrb (by positivity)
  have hVterm : (δ + 6 / r i) * (locationMeasure (E i)).toReal ≤ 7 * L * δ := by
    have h₁ : δ + 6 / r i ≤ 7 * δ := by rw [div_eq_mul_inv]; linarith
    calc
      _ ≤ (7 * δ) * L := mul_le_mul h₁ hVol ENNReal.toReal_nonneg (by positivity)
      _ = _ := by ring
  have : IsFiniteMeasure (locationMeasure.restrict (E i)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hfinite i hI.2.1⟩
  have hepsilon : ε i * (locationMeasure (E i)).toReal ≤ Ki * L * δ := by
    exact (mul_le_mul hε' hVol ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring)
  rw [integral_add heint (integrable_const (ε i)), integral_const, Measure.real, Measure.restrict_apply_univ]
  have hm1 : (∫ z in E i, m₁ z ∂locationMeasure) ≤ Km * δ := hm₁mean
  change (∫ z in E i, e i j z ∂locationMeasure) + _ ≤ _
  simp only [smul_eq_mul]
  nlinarith only [hemean, hVterm, hm0, hm1, hc', hb', hepsilon]

end
end LocalUniformity.AtomExchange

universe v8_closure_c5069edd0a21ff4a_u0
theorem _root_.«LocalUniformity».«AtomExchange».«exchange» : _root_.«LocalUniformity».«AtomExchangeSpec».«exchangeStatement».{v8_closure_c5069edd0a21ff4a_u0} :=
  @_root_.«LocalUniformity».«AtomExchange».«exchange_conditional».{v8_closure_c5069edd0a21ff4a_u0} (@_root_.«LocalUniformity».«Center».«centered_estimations».{v8_closure_c5069edd0a21ff4a_u0}) (@_root_.«LocalUniformity».«Center».«mass_moments».{v8_closure_c5069edd0a21ff4a_u0}) (@_root_.«LocalUniformity».«Center».«pairing_mass») (@_root_.«LocalUniformity».«Partition».«partition».{v8_closure_c5069edd0a21ff4a_u0})
