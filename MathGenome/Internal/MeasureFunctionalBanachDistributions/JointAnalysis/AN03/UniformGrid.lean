import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.UniformGrid
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_04
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory MeasurableSpace JointAnalysis.Loeb
open JointAnalysis.Loeb.Grid (InfiniteSize toReal)
namespace JointAnalysis.AN03.UniformGrid
noncomputable section
variable {U : Ultrafilter ℕ}

def H (N : StarNat U) := Grid.H N
def weight (N : StarNat U) := Grid.weight N
def T (N : StarNat U) (j : realize (Grid.H N)) := Grid.T N j

theorem realize_grid (N : StarNat U) : realize (H N) = Set.Icc 1 N := by
  obtain ⟨n, rfl⟩ := representative U _ N
  ext j
  obtain ⟨x, rfl⟩ := representative U _ j
  change (∀ᶠ i in (U : Filter ℕ), x i ∈ Finset.Icc 1 (n i)) ↔
    (∀ᶠ i in (U : Filter ℕ), 1 ≤ x i) ∧ (∀ᶠ i in (U : Filter ℕ), x i ≤ n i)
  simp only [Finset.mem_Icc, eventually_and]

theorem total (N : StarNat U) (h : InfiniteSize N) : hfSum (H N) (weight N) = 1 := by
  obtain ⟨n, rfl⟩ := representative U _ N
  have hn : ∀ᶠ i in (U : Filter ℕ), 0 < n i := Germ.coe_lt.mp (h 0)
  change hfSum (starMk U (fun i => (↑(Finset.Icc 1 (n i)) : Set ℕ)))
    (starMk U (fun i (_ : ℕ) => 1 / (n i : ℝ))) = starMk U (fun _ => 1)
  rw [Hyperfinite.sumMk, mkEq]
  refine hn.mono fun i hi => ?_
  have hn' : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
  simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hn']

theorem infinitesimal (N : StarNat U) (h : InfiniteSize N) :
    IsStandardPart (1 / toReal N) 0 := by
  obtain ⟨n, rfl⟩ := representative U _ N
  have ht : Tendsto n (U : Filter ℕ) atTop :=
    tendsto_atTop.2 fun k => (show ∀ᶠ i in (U : Filter ℕ), k < n i from
      Germ.coe_lt.mp (h k)).mono fun _ hi => hi.le
  obtain ⟨hf, hs⟩ := finite_and_st_of_tendsto (V := U)
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht)
  exact hs ▸ (stUnique hf).1

theorem ratio (N : StarNat U) (j : realize (H N)) :
    IsFiniteReal (toReal j.val / toReal N) ∧ T N j ∈ Set.Icc 0 1 := by
  obtain ⟨n, rfl⟩ := representative U _ N
  rcases j with ⟨j,hj⟩
  obtain ⟨x, rfl⟩ := representative U _ j
  change ∀ᶠ i in (U : Filter ℕ), x i ∈ Finset.Icc 1 (n i) at hj
  let f := fun i => (x i : ℝ) / (n i : ℝ)
  have hb : ∀ᶠ i in (U : Filter ℕ), f i ∈ Set.Icc (0 : ℝ) 1 := by
    refine hj.mono fun i hi => ?_
    obtain ⟨hx, hxn⟩ := Finset.mem_Icc.mp hi
    have hp : (0 : ℝ) < n i := Nat.cast_pos.mpr (hx.trans hxn)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).mpr (Nat.cast_le.mpr hxn)⟩
  have hf : IsFiniteReal (starMk U f) := by
    refine ⟨1, ?_⟩
    rw [Germ.abs_def]
    exact hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2
  exact ⟨hf, isClosed_Icc.mem_of_tendsto (tendsto_st hf) hb⟩

theorem gridData (N : StarNat U) (h : InfiniteSize N) :
    realize (H N) = Set.Icc 1 N ∧ Hyperfinite (H N) ∧
    (∀ j ∈ realize (H N), evalFun (weight N) j = 1 / toReal N ∧
      0 ≤ evalFun (weight N) j) ∧ hfSum (H N) (weight N) = 1 ∧
    IsStandardPart (1 / toReal N) 0 ∧
    ∀ j : realize (H N), IsFiniteReal (toReal j.val / toReal N) ∧ T N j ∈ Set.Icc 0 1 := by
  refine ⟨realize_grid N, ?_, ?_, total N h, infinitesimal N h, ratio N⟩
  · obtain ⟨n, rfl⟩ := representative U _ N
    exact (Hyperfinite.finite_iff U (fun i => (↑(Finset.Icc 1 (n i)) : Set ℕ))).mpr
      (Eventually.of_forall fun _ => Finset.finite_toSet _)
  · intro j _
    obtain ⟨n, rfl⟩ := representative U _ N
    obtain ⟨x, rfl⟩ := representative U _ j
    refine ⟨rfl, ?_⟩
    change ∀ᶠ i in (U : Filter ℕ), (0 : ℝ) ≤ 1 / (n i : ℝ)
    exact Eventually.of_forall fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)

def unitMap (N : StarNat U) (j : realize (H N)) : Set.Icc (0 : ℝ) 1 :=
  ⟨T N j, (ratio N j).2⟩

theorem probability (N : StarNat U) (hu : IsFree U) (h : InfiniteSize N) :
    ∃ M : InternalMass U (H N), M.family = subFamily (H N) ∧
      (∀ A, evalFun M.map A = hfSum A (weight N)) ∧
      ∃ ν : @Measure (realize (H N)) (generateFrom M.algebra),
        (∀ A ∈ M.algebra, ν A = M.cost A) ∧ ν.completion Set.univ = 1 := by
  obtain ⟨_, hh, hw, ht, _⟩ := gridData N h
  have hone : IsFiniteReal (1 : StarReal U) ∧ st (1 : StarReal U) = 1 :=
    finite_and_st_of_tendsto (V := U) (f := fun _ => (1 : ℝ)) tendsto_const_nhds
  obtain ⟨M, hm, he⟩ := massExists (H N) (weight N) hh (fun j hj => (hw j hj).2)
    (ht.symm ▸ hone.1)
  obtain ⟨ν, _, agree, _⟩ := M.loebExtension hu
  refine ⟨M, hm, he, ν, agree, ?_⟩
  have hall : InternalMass.trace (H N) (H N) = Set.univ :=
    Set.eq_univ_of_forall fun j => j.property
  change ν Set.univ = 1
  rw [← hall, agree _ ⟨_, M.whole, rfl⟩, M.cost_trace M.whole, he, ht, hone.2,
    ENNReal.ofReal_one]

end
end JointAnalysis.AN03.UniformGrid
