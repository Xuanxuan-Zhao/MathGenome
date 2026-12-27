import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_09
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.UniformGrid

open Filter MeasureTheory MeasurableSpace JointAnalysis.Loeb JointAnalysis.Loeb.Grid
namespace JointAnalysis.AN03.D05_09
noncomputable section
variable {U : Ultrafilter ℕ}

theorem spikeValues (N : StarNat U) :
    evalFun (spike N) 1 = toReal N ∧
    ∀ j : StarNat U, j ≠ 1 → evalFun (spike N) j = 0 := by
  obtain ⟨n, rfl⟩ := representative U _ N
  constructor
  · exact (mkEq U ℝ (fun i => if (1 : ℕ) = 1 then (n i : ℝ) else 0)
      (fun i => (n i : ℝ))).mpr (Eventually.of_forall fun _ => ite_eq_left rfl)
  intro j
  obtain ⟨x, rfl⟩ := representative U _ j
  intro hj
  have hx : ∀ᶠ i in (U : Filter ℕ), x i ≠ 1 :=
    Ultrafilter.eventually_not.mpr fun he => hj ((mkEq U ℕ x (fun _ => 1)).mpr he)
  exact (mkEq U ℝ (fun i => if x i = 1 then (n i : ℝ) else 0)
    (fun _ => 0)).mpr (hx.mono fun _ hi => ite_eq_right hi)

private theorem absEq (N : StarNat U) :
    weightedAbs (weight N) (spike N) = weight N * spike N := by
  obtain ⟨n, rfl⟩ := representative U _ N
  change starMk U (fun i (j : ℕ) => 1 / (n i : ℝ) * |if j = 1 then (n i : ℝ) else 0|) =
    starMk U (fun i (j : ℕ) => 1 / (n i : ℝ) * (if j = 1 then (n i : ℝ) else 0))
  congr 1
  funext i j
  rw [abs_of_nonneg (by split <;> positivity)]

private theorem supportedSum (n : ℕ → ℕ) (h : InfiniteSize (starMk U n))
    (s : ℕ → Finset ℕ) (hs : ∀ᶠ i in (U : Filter ℕ), 1 ∈ s i) :
    hfSum (starMk U (fun i => (↑(s i) : Set ℕ)))
      (weight (starMk U n) * spike (starMk U n)) = 1 := by
  have hn : ∀ᶠ i in (U : Filter ℕ), 0 < n i := Germ.coe_lt.mp (h 0)
  change hfSum _ (starMk U (fun i (j : ℕ) =>
    1 / (n i : ℝ) * (if j = 1 then (n i : ℝ) else 0))) = starMk U (fun _ => 1)
  rw [Hyperfinite.sumMk, mkEq]
  refine (hn.and hs).mono fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem 1 hi.2]
  · simp [Nat.cast_ne_zero.mpr hi.1.ne']
  · intro j _ hj
    simp [hj]

private def first (U : Ultrafilter ℕ) : InternalSet U ℕ :=
  starMk U (fun _ => (↑({1} : Finset ℕ) : Set ℕ))

theorem tailOne (N : StarNat U) (h : InfiniteSize N) (m : ℕ) :
    tailMass (H N) (weight N) (spike N) m = 1 := by
  obtain ⟨n, rfl⟩ := representative U _ N
  have hn : ∀ᶠ i in (U : Filter ℕ), m < n i := Germ.coe_lt.mp (h m)
  have he : tailSet (H (starMk U n)) (spike (starMk U n)) m = first U := by
    change starMk U (fun i => {j : ℕ | j ∈ Finset.Icc 1 (n i) ∧
      (m : ℝ) < |if j = 1 then (n i : ℝ) else 0|}) = _
    rw [first, mkEq]
    refine hn.mono fun i hi => ?_
    ext j
    by_cases hj : j = 1
    · subst j
      simp [Nat.one_le_iff_ne_zero.mpr (Nat.zero_lt_of_lt hi).ne', hi]
    · simp [hj]
  rw [tailMass, he, absEq]
  exact supportedSum n h (fun _ => {1}) (Eventually.of_forall fun _ => Finset.mem_singleton_self _)

private theorem memFirst (j : StarNat U) : j ∈ realize (first U) ↔ j = 1 := by
  obtain ⟨x, rfl⟩ := representative U _ j
  change (∀ᶠ i in (U : Filter ℕ), x i ∈ ({1} : Finset ℕ)) ↔
    starMk U x = starMk U (fun _ => 1)
  rw [mkEq]
  simp only [Finset.mem_singleton]
  rfl

theorem firstNull (N : StarNat U) (h : InfiniteSize N)
    (M : InternalMass U (H N)) (hm : M.family = subFamily (H N))
    (he : ∀ A ∈ realize M.family, evalFun M.map A = hfSum A (weight N))
    (ν : @Measure (realize (H N)) (generateFrom M.algebra))
    (agree : ∀ A ∈ M.algebra, ν A = M.cost A) :
    ν.completion {j | j.val = 1} = 0 := by
  have ha : first U ∈ realize M.family := by
    rw [hm, Hyperfinite.subsets, show realize (H N) = Set.Icc 1 N from UniformGrid.realize_grid N]
    intro j hj
    rw [(memFirst j).mp hj]
    exact ⟨le_rfl, (h 1).le⟩
  have ht : InternalMass.trace (H N) (first U) = {j | j.val = 1} :=
    Set.ext fun j => memFirst j.val
  have hv : hfSum (first U) (weight N) = 1 / toReal N := by
    obtain ⟨n, rfl⟩ := representative U _ N
    change hfSum (starMk U (fun _ => (↑({1} : Finset ℕ) : Set ℕ)))
      (starMk U (fun i (_ : ℕ) => 1 / (n i : ℝ))) = starMk U (fun i => 1 / (n i : ℝ))
    rw [Hyperfinite.sumMk]
    simp only [Finset.sum_singleton]
  have hs : IsStandardPart (evalFun M.map (first U)) 0 := by
    rw [he _ ha, hv]
    exact UniformGrid.infinitesimal N h
  change ν {j | j.val = 1} = 0
  rw [← ht, agree _ ⟨_, ha, rfl⟩, M.cost_trace ha,
    ← (stUnique (M.mass_finite ha)).2 0 hs, ENNReal.ofReal_zero]

theorem loss : Grid.Expected.loss := by
  intro U N hu h
  have hs : hfSum (H N) (weight N * spike N) = 1 := by
    obtain ⟨n, rfl⟩ := representative U _ N
    have hn : ∀ᶠ i in (U : Filter ℕ), 0 < n i := Germ.coe_lt.mp (h 0)
    exact supportedSum n h (fun i => Finset.Icc 1 (n i))
      (hn.mono fun i hi => Finset.mem_Icc.mpr ⟨le_rfl, hi⟩)
  have hone : st (1 : StarReal U) = 1 :=
    (finite_and_st_of_tendsto (V := U) (f := fun _ => (1 : ℝ)) tendsto_const_nhds).2
  obtain ⟨h1, hoff⟩ := spikeValues N
  refine ⟨h1, hoff, ?_, hs, by rw [hs, hone], ?_, ?_, ?_⟩
  · rw [absMass, absEq, hs]
  · intro m
    rw [tailOne N h, hone]
    exact ⟨rfl, rfl⟩
  · intro hi
    have ht := hi.2
    simp only [tailOne N h, hone] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  · obtain ⟨M, hm, he, ν, agree, hp⟩ := UniformGrid.probability N hu h
    have hz := firstNull N h M hm (fun A _ => he A) ν agree
    refine ⟨M, hm, he, ν, agree, hp, hz, ?_⟩
    have ha : ∀ᵐ j ∂ν.completion, j.val ≠ 1 := by
      rw [ae_iff]
      simp only [not_not]
      exact hz
    refine ha.mono fun j hj => ?_
    rw [hoff _ hj]
    exact finite_and_st_of_tendsto (V := U) (f := fun _ => (0 : ℝ)) tendsto_const_nhds

end
end JointAnalysis.AN03.D05_09
