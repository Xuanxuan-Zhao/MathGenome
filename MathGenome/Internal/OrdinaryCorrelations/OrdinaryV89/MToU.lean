import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.MToU
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FiniteInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NilOrbitEntropy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrbitDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
import Batteries.Tactic.OpenPrivate

open Filter Finset
open scoped Topology BigOperators

namespace OrdinaryV89

noncomputable section

private abbrev positivePrefix := LocalUniformity.initialSegment

private theorem mem_prefix {n N : ℕ} : n ∈ positivePrefix N ↔ 1 ≤ n ∧ n ≤ N :=
  Finset.mem_Icc

/-- Group the prefix indices by a monotone label and represent each nonempty
fiber by its endpoints. -/
private def partitionByLabel (N : ℕ) (label : ℕ → ℕ) (hl : Monotone label) :
    IntervalPartition N := by
  classical
  let labels := (positivePrefix N).image label
  let fiber := fun k => (positivePrefix N).filter (fun n => label n = k)
  have hn (k : {k // k ∈ labels}) : (fiber k).Nonempty := by
    obtain ⟨n, hn, he⟩ := mem_image.mp k.property
    exact ⟨n, mem_filter.mpr ⟨hn, he⟩⟩
  let interval (k : {k // k ∈ labels}) : IntegerInterval :=
    ⟨(fiber k).min' (hn k), (fiber k).max' (hn k),
      min'_le _ _ (max'_mem _ (hn k))⟩
  have hi (k : {k // k ∈ labels}) : (interval k).indices = fiber k := by
    ext n
    rw [IntegerInterval.indices, mem_Icc]
    change ((fiber k).min' (hn k) ≤ n ∧ n ≤ (fiber k).max' (hn k)) ↔ _
    have hlo := mem_filter.mp (min'_mem _ (hn k))
    have hhi := mem_filter.mp (max'_mem _ (hn k))
    constructor
    · intro h
      refine mem_filter.mpr ⟨mem_prefix.mpr
        ⟨(mem_prefix.mp hlo.1).1.trans h.1, h.2.trans (mem_prefix.mp hhi.1).2⟩, ?_⟩
      exact le_antisymm ((hl h.2).trans_eq hhi.2) (hlo.2.symm.trans_le (hl h.1))
    · intro h
      exact ⟨min'_le _ _ h, le_max' _ _ h⟩
  refine ⟨labels.attach.image interval, ?_, ?_⟩
  · intro I hI J hJ hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp (show I ∈ labels.attach.image interval from hI)
    obtain ⟨j, _, rfl⟩ := mem_image.mp (show J ∈ labels.attach.image interval from hJ)
    change Disjoint (interval i).indices (interval j).indices
    rw [hi, hi]
    apply Finset.disjoint_left.mpr
    intro n hni hnj
    exact hne (congrArg interval (Subtype.ext
      ((mem_filter.mp hni).2.symm.trans (mem_filter.mp hnj).2)))
  · ext n
    rw [mem_biUnion]
    constructor
    · rintro ⟨I, hI, hnI⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp hI
      rw [hi] at hnI
      exact (mem_filter.mp hnI).1
    · intro hn
      let k : {k // k ∈ labels} := ⟨label n, mem_image_of_mem label hn⟩
      exact ⟨interval k, mem_image_of_mem _ (mem_attach _ _), (hi k).symm ▸
        mem_filter.mpr ⟨hn, rfl⟩⟩

private theorem partitionByLabel_card (N : ℕ) (label : ℕ → ℕ) (hl : Monotone label)
    (B : ℕ) (hB : ∀ n ∈ positivePrefix N, label n < B) :
    (partitionByLabel N label hl).intervals.card ≤ B := by
  classical
  unfold partitionByLabel
  refine card_image_le.trans ?_
  rw [card_attach, ← card_range B]
  exact card_le_card fun k hk => by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (hB n hn)

private theorem partitionByLabel_contains (N : ℕ) (label : ℕ → ℕ) (hl : Monotone label)
    (I : IntegerInterval) (k : ℕ)
    (hI : ∀ n, n ∈ I.indices ↔ n ∈ positivePrefix N ∧ label n = k) :
    I ∈ (partitionByLabel N label hl).intervals := by
  classical
  have hlo : I.lower ∈ I.indices := mem_Icc.mpr ⟨le_rfl, I.lower_le_upper⟩
  have hhi : I.upper ∈ I.indices := mem_Icc.mpr ⟨I.lower_le_upper, le_rfl⟩
  have hk : k ∈ (positivePrefix N).image label :=
    mem_image.mpr ⟨I.lower, (hI _ |>.mp hlo).1, (hI _ |>.mp hlo).2⟩
  unfold partitionByLabel
  refine mem_image.mpr ⟨⟨k, hk⟩, mem_attach _ _, ?_⟩
  have hf : ((positivePrefix N).filter fun n => label n = k) = I.indices := by
    ext n
    exact mem_filter.trans (hI n).symm
  cases I with
  | mk l u h =>
    have hfne : ({n ∈ positivePrefix N | label n = k} : Finset ℕ).Nonempty :=
      ⟨l, hf.symm ▸ hlo⟩
    congr 1
    · change ({n ∈ positivePrefix N | label n = k} : Finset ℕ).min' _ = l
      apply le_antisymm
      · apply min'_le
        rwa [hf]
      · have hm := min'_mem _ hfne
        exact (mem_Icc.mp (show _ ∈ Finset.Icc l u from hf.subset hm)).1
    · change ({n ∈ positivePrefix N | label n = k} : Finset ℕ).max' _ = u
      apply le_antisymm
      · have hm := max'_mem _ hfne
        exact (mem_Icc.mp (show _ ∈ Finset.Icc l u from hf.subset hm)).2
      · apply le_max'
        rwa [hf]

private def fullWindow (n m : ℕ) : IntegerInterval := ⟨n, n + (m - 1), by omega⟩

private def residuePartition (N m r : ℕ) : IntervalPartition N :=
  partitionByLabel N (fun n => (n + (m - r)) / m)
    (fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_right h _))

private theorem fullWindow_mem_residuePartition {N m r n : ℕ} (hm : 0 < m)
    (hn : 1 ≤ n) (hN : n + (m - 1) ≤ N) (hr : n % m = r) :
    fullWindow n m ∈ (residuePartition N m r).intervals := by
  have hr' := Nat.mod_lt n hm
  rw [hr] at hr'
  have hn' := Nat.div_add_mod n m
  rw [hr] at hn'
  have he : (n / m + 1) * m = n + (m - r) := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm (n / m) m]
    omega
  apply partitionByLabel_contains N _ _ _ (n / m + 1)
  intro x
  rw [Nat.div_eq_iff hm, he, mem_prefix, IntegerInterval.indices, mem_Icc]
  change (n ≤ x ∧ x ≤ n + (m - 1)) ↔
    (1 ≤ x ∧ x ≤ N) ∧ (n + (m - r) ≤ x + (m - r) ∧
      x + (m - r) ≤ n + (m - r) + m - 1)
  omega

private theorem residuePartition_card_mul (N : ℕ) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (residuePartition N m r).intervals.card * m ≤ N + 2 * m := by
  apply le_trans (Nat.mul_le_mul_right m
    (partitionByLabel_card N _ _ ((N + (m - r)) / m + 1) (by
      intro n hn
      exact Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.add_le_add_right (mem_prefix.mp hn).2 _)))))
  rw [Nat.add_mul, one_mul, Nat.mul_comm ((N + (m - r)) / m) m]
  have := Nat.div_add_mod (N + (m - r)) m
  omega

private def singlePartition (N : ℕ) : IntervalPartition N :=
  partitionByLabel N (fun _ => 0) (fun _ _ _ => le_rfl)

private theorem singlePartition_card (N : ℕ) :
    (singlePartition N).intervals.card ≤ 1 :=
  partitionByLabel_card N _ _ 1 (fun _ _ => Nat.zero_lt_one)

/-- Convergence for every sublinear family gives a bound uniform in partitions
with sufficiently small interval count relative to the cutoff. -/
private theorem uniform_partition_bound (F : {N : ℕ} → IntervalPartition N → ℝ)
    (hF : ∀ P, SublinearPartitionCount P → Tendsto (fun n => F (P n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ N (P : IntervalPartition N), K ≤ N →
      P.intervals.card * K ≤ N → F P < ε := by
  classical
  by_contra! h
  have bad (k : ℕ) : ∃ (N : ℕ) (P : IntervalPartition N), k + 1 ≤ N ∧
      P.intervals.card * (k + 1) ≤ N ∧ ε ≤ F P := by
    obtain ⟨N, P, hN, hP, hbad⟩ := h (k + 1) (by omega)
    exact ⟨N, P, hN, hP, hbad⟩
  choose next part hnext hpart hbad using bad
  let cut : ℕ → ℕ := fun j => Nat.rec 0 (fun _ n => next n) j
  have cut_succ (j : ℕ) : cut (j + 1) = next (cut j) := by
    rfl
  have hmono : StrictMono cut := strictMono_nat_of_lt_succ fun j => by
    rw [cut_succ]
    exact hnext _
  have hcut (j : ℕ) : j ≤ cut j := by
    induction j with
    | zero => simp
    | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (hmono (Nat.lt_succ_self j)))
  let P (n : ℕ) : IntervalPartition n :=
    if he : ∃ j, cut (j + 1) = n then
      he.choose_spec ▸ (show IntervalPartition (cut (he.choose + 1)) from part (cut he.choose))
    else singlePartition n
  have hP (j : ℕ) : P (cut (j + 1)) = part (cut j) := by
    let he : ∃ k, cut (k + 1) = cut (j + 1) := ⟨j, rfl⟩
    have hj : he.choose = j := Nat.succ.inj (hmono.injective he.choose_spec)
    unfold P
    rw [dite_eq_left he]
    apply eq_of_heq
    refine (eqRec_heq _ _).trans ?_
    have aux (i j : ℕ) (hij : i = j) : HEq (part (cut i)) (part (cut j)) := by
      subst j
      rfl
    exact aux _ _ hj
  have hsub : SublinearPartitionCount P := by
    unfold SublinearPartitionCount
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
    rw [eventually_atTop]
    refine ⟨cut (k + 1), fun n hn => ?_⟩
    have hn' : k + 1 ≤ n := (hcut _).trans hn
    have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) hnr.le)]
    refine lt_of_le_of_lt ?_ hk
    apply (div_le_div_iff₀ hnr (by positivity : 0 < (k : ℝ) + 1)).mpr
    rw [one_mul, ← Nat.cast_succ, ← Nat.cast_mul]
    exact_mod_cast (show (P n).intervals.card * (k + 1) ≤ n by
      by_cases he : ∃ j, cut (j + 1) = n
      · obtain ⟨j, rfl⟩ := he
        have hkj : k ≤ j := by
          by_contra! hlt
          exact (not_lt_of_ge hn) (hmono (Nat.succ_lt_succ hlt))
        rw [hP]
        exact (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hkj.trans (hcut j)))).trans
          (hpart (cut j))
      · dsimp only [P]
        rw [dite_eq_right he]
        exact (Nat.mul_le_mul_right _ (singlePartition_card n)).trans (by simpa using hn'))
  have ht := (hF P hsub).eventually (gt_mem_nhds hε)
  have ht' := hmono.tendsto_atTop.eventually ht
  obtain ⟨j, hj⟩ := eventually_atTop.mp ht'
  have hj' := hj (j + 1) (Nat.le_succ j)
  change F (P (cut (j + 1))) < ε at hj'
  rw [hP] at hj'
  exact (not_lt_of_ge (hbad (cut j))) hj'

private def orbitSumNorm {Y : Type} (T : Y → Y) (b : ArithmeticSequence)
    (f : Y → ℂ) (I : IntegerInterval) : ℝ :=
  ⨆ y : Y, ‖∑ n ∈ I.indices, b n * f ((T^[n - I.lower]) y)‖

private theorem orbitSumNorm_nonneg {Y : Type} [Nonempty Y] (T : Y → Y)
    (b : ArithmeticSequence) (f : Y → ℂ) (I : IntegerInterval) :
    0 ≤ orbitSumNorm T b f I :=
  Real.iSup_nonneg fun _ => norm_nonneg _

private theorem uniform_orbit_sum {Y : Type} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (hT : Continuous T) (he : LocalUniformity.HasZeroOrbitBallEntropy T)
    (b : ArithmeticSequence) (hM : M.{0} b) (f : C(Y, ℂ))
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ N (P : IntervalPartition N), K ≤ N →
      P.intervals.card * K ≤ N →
      ∑ I ∈ P.intervals, orbitSumNorm T b f I < η * (N : ℝ) := by
  have hone : BoundedPeriodic (fun _ => (1 : ℂ)) :=
    ⟨⟨1, zero_le_one, by simp⟩, ⟨1, Nat.zero_lt_one, by simp⟩⟩
  obtain ⟨K, hK, hb⟩ := uniform_partition_bound
    (fun {_} P => piecewiseAverage T (fun _ => 1) (fun n y => b n * f y) P)
    (hM Y T hT he f _ hone) hη
  refine ⟨K, hK, fun N P hN hcard => ?_⟩
  have hp : 0 < (N : ℝ) := by exact_mod_cast (hK.trans hN)
  have h := (div_lt_iff₀ hp).mp (hb N P hN hcard)
  simpa only [piecewiseAverage, one_mul, orbitSumNorm] using h

open LocalUniformity.AtomSpec (nilsequence)
open FiniteInverse (FixedTest)

private def nilSum {k : ℕ} (test : FixedTest k) (b : ArithmeticSequence)
    (I : IntegerInterval) (p : test.space.AdaptedPolynomial) : ℂ :=
  ∑ x ∈ I.indices, b x * nilsequence test.observable p ((x - I.lower : ℕ) : ℤ)

private def nilScore {k : ℕ} (test : FixedTest k) (b : ArithmeticSequence)
    (I : IntegerInterval) : ℝ :=
  ⨆ p : test.space.AdaptedPolynomial, ‖nilSum test b I p‖

private theorem nilScore_nonneg {k : ℕ} (test : FixedTest k) (b : ArithmeticSequence)
    (I : IntegerInterval) : 0 ≤ nilScore test b I :=
  Real.iSup_nonneg fun _ => norm_nonneg _

private theorem norm_nilSum_le_score {k : ℕ} (test : FixedTest k)
    {b : ArithmeticSequence} (hb : OneBounded b) (I : IntegerInterval) (hI : 1 ≤ I.lower)
    (p : test.space.AdaptedPolynomial) : ‖nilSum test b I p‖ ≤ nilScore test b I := by
  refine le_ciSup (f := fun q => ‖nilSum test b I q‖) ?_ p
  refine ⟨(I.indices.card : ℝ), ?_⟩
  rintro _ ⟨q, rfl⟩
  calc
    ‖nilSum test b I q‖ ≤ ∑ x ∈ I.indices,
        ‖b x * nilsequence test.observable q ((x - I.lower : ℕ) : ℤ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _x ∈ I.indices, (1 : ℝ) := by
      apply sum_le_sum
      intro x hx
      rw [norm_mul, ← one_mul (1 : ℝ)]
      exact mul_le_mul (hb x (hI.trans (mem_Icc.mp hx).1)) (test.fixed.2.2 _)
        (norm_nonneg _) zero_le_one
    _ = _ := by simp

private theorem uniform_nil_sum {k : ℕ} (test : FixedTest k) (b : ArithmeticSequence)
    (hM : M.{0} b) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ N (P : IntervalPartition N), K ≤ N →
      P.intervals.card * K ≤ N → ∑ I ∈ P.intervals, nilScore test b I < η * (N : ℝ) := by
  obtain ⟨metric, _, hdist, hsys⟩ := NilOrbitEntropy.orbitEntropy.{0,0}
  have hmetric : metric = ShiftClosure.wordMetric := by
    apply MetricSpace.ext
    cases h₁ : metric.toDist with
    | mk dist₁ =>
      cases h₂ : ShiftClosure.wordMetric.toDist with
      | mk dist₂ =>
        congr 1
        funext x y
        have hd₁ := congrArg (fun D : Dist ShiftClosure.Word => @dist _ D x y) h₁
        have hd₂ := congrArg (fun D : Dist ShiftClosure.Word => @dist _ D x y) h₂
        exact hd₁.symm.trans ((hdist x y).trans hd₂)
  subst metric
  obtain ⟨hne, hcompact, T, _, hT, hE, hf, hpoint⟩ :=
    hsys test.basis test.observable test.fixed
  let := hne
  let := hcompact
  let f : C(_, ℂ) := ⟨_, hf⟩
  obtain ⟨K, hK, hbound⟩ := uniform_orbit_sum T hT hE b hM f hη
  refine ⟨K, hK, fun N P hN hcard => lt_of_le_of_lt ?_ (hbound N P hN hcard)⟩
  apply sum_le_sum
  intro I _
  apply Real.iSup_le _ (orbitSumNorm_nonneg T b f I)
  intro p
  obtain ⟨y, hy⟩ := hpoint p
  have hEq : nilSum test b I p = ∑ n ∈ I.indices, b n * f ((T^[n - I.lower]) y) := by
    apply sum_congr rfl
    intro n _
    exact congrArg (b n * ·) (hy (n - I.lower)).symm
  rw [hEq]
  refine le_ciSup (f := fun z => ‖∑ n ∈ I.indices, b n * f ((T^[n - I.lower]) z)‖) ?_ y
  simpa only [one_mul] using boundedOrbitRows_of_continuous T hT (fun _ => 1)
    (fun n z => b n * f z) (fun n => continuous_const.mul f.continuous) I

/-- Sum over the residue classes of the starting points, using one partition
for each class. -/
private theorem sum_nilScore_windows {k : ℕ} (test : FixedTest k) (b : ArithmeticSequence)
    {N m K : ℕ} (hm : 0 < m) (hK : K ≤ N) (hmK : 3 * K ≤ m) (hmN : m ≤ N)
    (η : ℝ) (hbound : ∀ (P : IntervalPartition N), K ≤ N →
      P.intervals.card * K ≤ N → ∑ I ∈ P.intervals, nilScore test b I < η * (N : ℝ))
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ n + (m - 1) ≤ N) :
    ∑ n ∈ S, nilScore test b (fullWindow n m) ≤ (m : ℝ) * (η * (N : ℝ)) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun n => n % m)
    (t := range m) (fun n (_ : n ∈ S) => mem_range.mpr (Nat.mod_lt n hm))]
  have hconst : (∑ _r ∈ range m, η * (N : ℝ)) = (m : ℝ) * (η * (N : ℝ)) := by
    simp [nsmul_eq_mul]
  rw [← hconst]
  apply sum_le_sum
  intro r _
  let P := residuePartition N m r
  have hcard : P.intervals.card * K ≤ N := by
    have hp := residuePartition_card_mul N hm r
    by_contra! h
    have h₁ := Nat.mul_le_mul_left P.intervals.card hmK
    have h₂ := Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 3)
    change P.intervals.card * m ≤ _ at hp
    nlinarith
  refine le_trans ?_ (hbound P hK hcard).le
  rw [← sum_image (g := fun n => fullWindow n m)
    (fun x _ y _ h => congrArg IntegerInterval.lower h)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro I hI
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hI
    obtain ⟨hnS, hnr⟩ := mem_filter.mp hn
    exact fullWindow_mem_residuePartition hm (hS n hnS).1 (hS n hnS).2 hnr
  · exact fun I _ _ => nilScore_nonneg test b I

open private mem_block from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FiniteInverse

private theorem nilSum_eq_block {k m n : ℕ} (test : FixedTest k)
    (b : ArithmeticSequence) (hm : 0 < m) (hn : 0 < n)
    (p : test.space.AdaptedPolynomial) :
    (∑ j ∈ (blockInterval m).integers,
      zeroExtend b ((n : ℤ) + j) * nilsequence test.observable p (j + 0)) =
      nilSum test b (fullWindow n m) p := by
  unfold nilSum
  refine sum_bij (fun j _ => n + j.toNat) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_block] at hj
    rw [IntegerInterval.indices, mem_Icc]
    change n ≤ n + j.toNat ∧ n + j.toNat ≤ n + (m - 1)
    omega
  · intro j hj l hl h
    rw [mem_block] at hj hl
    omega
  · intro x hx
    rw [IntegerInterval.indices, mem_Icc] at hx
    change n ≤ x ∧ x ≤ n + (m - 1) at hx
    refine ⟨((x - n : ℕ) : ℤ), (mem_block _ _).mpr ?_, ?_⟩ <;> omega
  · intro j hj
    rw [mem_block] at hj
    have hj' : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj.1
    have hnj : 0 < (n : ℤ) + j := by omega
    rw [zeroExtend_positive b _ hnj]
    simp [fullWindow, hj', Int.toNat_add (Int.natCast_nonneg n) hj.1]

theorem piecewiseOrthogonality_implies_ordinaryLocalUniformity : MToUSpec.statement := by
  classical
  intro b hb hM
  apply (ordinaryLocalUniformity_iff b).mpr
  intro s hs ε hε
  let δ := min (ε / 8) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε / 8 := min_le_left _ _
  have hδ' : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨c, m₀, hc, hm₀, L, tests, hdetect⟩ := FiniteInverse.detect s hs δ hδ hδ'
  let η := ε * c / (12 * ((L : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  choose K hK hbound using fun i : Fin L => uniform_nil_sum (tests i) b hM hη
  let Kmax := (univ : Finset (Fin L)).sup K
  have hKmax (i : Fin L) : K i ≤ Kmax := Finset.le_sup (mem_univ i)
  let cutoff := max m₀ (3 * Kmax)
  refine ⟨1, cutoff, (Nat.succ_le_of_lt hm₀).trans (le_max_left _ _), fun X m hX hm hmX => ?_⟩
  have hmm₀ : m₀ ≤ m := (le_max_left _ _).trans hm
  have hmpos := hm₀.trans_le hmm₀
  have hmK : ∀ i, 3 * K i ≤ m := fun i =>
    (Nat.mul_le_mul_left 3 (hKmax i)).trans ((le_max_right _ _).trans hm)
  let S := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  let N := ⌊2 * X⌋₊ + m
  have hN (i : Fin L) : K i ≤ N := by
    have hi := hmK i
    dsimp [N]
    omega
  have hmN : m ≤ N := Nat.le_add_left _ _
  have hS (n : ℕ) (hn : n ∈ S) : 1 ≤ n ∧ n + (m - 1) ≤ N := by
    have h := mem_Ioc.mp hn
    dsimp [N]
    omega
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hX2 : 0 ≤ 2 * X := by positivity
  have hNreal : (N : ℝ) ≤ 3 * X := by
    dsimp only [N]
    push_cast
    linarith [Nat.floor_le hX2]
  have hScard : (S.card : ℝ) ≤ 2 * X := by
    dsimp [S]
    rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hX2)
  have hA (n : ℕ) : 0 ≤ A s m b n ∧ A s m b n ≤ 1 :=
    AffineCubeCs.intervalGowers_bounds (blockInterval m) (fun j => zeroExtend b ((n : ℤ) + j))
      (by omega) (fun j _ => zeroExtend_mem_K b hb _)
  have hcm : 0 < c * (m : ℝ) := mul_pos hc (by exact_mod_cast hmpos)
  have hpoint (n : ℕ) (hn : n ∈ S) :
      A s m b n ≤ δ + (∑ i : Fin L, nilScore (tests i) b (fullWindow n m)) / (c * (m : ℝ)) := by
    have hscores : 0 ≤ ∑ i : Fin L, nilScore (tests i) b (fullWindow n m) :=
      sum_nonneg fun i _ => nilScore_nonneg (tests i) b _
    by_cases had : δ ≤ A s m b n
    · obtain ⟨i, p, hp⟩ := hdetect m hmm₀ (fun j => zeroExtend b ((n : ℤ) + j))
        (fun _ _ => zeroExtend_mem_K b hb _) had 0
      rw [nilSum_eq_block (tests i) b hmpos (hS n hn).1] at hp
      have hscore := norm_nilSum_le_score (tests i) hb (fullWindow n m) (hS n hn).1 p
      have hone : 1 ≤ (∑ i : Fin L, nilScore (tests i) b (fullWindow n m)) / (c * (m : ℝ)) := by
        rw [le_div_iff₀ hcm, one_mul]
        exact hp.trans (hscore.trans (single_le_sum
          (fun j _ => nilScore_nonneg (tests j) b _) (mem_univ i)))
      linarith [(hA n).2]
    · exact (le_of_lt (lt_of_not_ge had)).trans
        (le_add_of_nonneg_right (div_nonneg hscores hcm.le))
  have htot :
      (∑ i : Fin L, ∑ n ∈ S, nilScore (tests i) b (fullWindow n m)) ≤
        (L : ℝ) * ((m : ℝ) * (η * (N : ℝ))) := by
    calc
      _ ≤ ∑ _i : Fin L, (m : ℝ) * (η * (N : ℝ)) := by
        apply sum_le_sum
        intro i _
        exact sum_nilScore_windows (tests i) b hmpos (hN i) (hmK i) hmN η
          (hbound i N) S hS
      _ = _ := by simp [nsmul_eq_mul]
  have hratio : (L : ℝ) * η ≤ ε * c / 12 := by
    calc
      (L : ℝ) * η ≤ ((L : ℝ) + 1) * η :=
        mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = ε * c / 12 := by
        dsimp [η]
        field_simp
  have hweighted : (L : ℝ) * ((m : ℝ) * (η * (N : ℝ))) / (c * (m : ℝ)) ≤ ε * X / 4 := by
    have hmreal : 0 < (m : ℝ) := by exact_mod_cast hmpos
    calc
      _ = ((L : ℝ) * η) * (N : ℝ) / c := by
        field_simp
      _ ≤ (ε * c / 12) * (3 * X) / c :=
        div_le_div_of_nonneg_right
          (mul_le_mul hratio hNreal (by positivity) (by positivity)) hc.le
      _ = ε * X / 4 := by field_simp; ring
  have hsum : (∑ n ∈ S, A s m b n) ≤ ε * X / 2 := by
    calc
      _ ≤ ∑ n ∈ S,
          (δ + (∑ i : Fin L, nilScore (tests i) b (fullWindow n m)) / (c * (m : ℝ))) :=
        sum_le_sum hpoint
      _ = (S.card : ℝ) * δ +
          (∑ i : Fin L, ∑ n ∈ S, nilScore (tests i) b (fullWindow n m)) / (c * (m : ℝ)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, sum_comm (s := S)]
      _ ≤ (2 * X) * (ε / 8) + ε * X / 4 := add_le_add
        (mul_le_mul hScard hδε hδ.le (by positivity))
        ((div_le_div_of_nonneg_right htot hcm.le).trans hweighted)
      _ = _ := by ring
  change |(∑ n ∈ S, A s m b n) / X| < ε
  rw [abs_of_nonneg (div_nonneg (sum_nonneg fun n _ => (hA n).1) hXpos.le),
    div_lt_iff₀ hXpos]
  nlinarith [mul_pos hε hXpos]

end

end OrdinaryV89
