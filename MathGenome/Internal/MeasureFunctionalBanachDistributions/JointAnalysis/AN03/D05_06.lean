import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.HyperfiniteData

open Filter
namespace JointAnalysis.Loeb
universe u
noncomputable section
variable {U : Ultrafilter ℕ} {X : Type u}

def sumMap (w : InternalFun U X ℝ) : InternalFun U (Set X) ℝ :=
  Germ.map (fun f A => (finitePart A).sum f) w

theorem eval_sumMap (w : InternalFun U X ℝ) (A : InternalSet U X) :
    evalFun (sumMap w) A = hfSum A w := by
  obtain ⟨f,rfl⟩ := representative U _ w
  obtain ⟨s,rfl⟩ := representative U _ A
  rfl

theorem Hyperfinite.of_subset [Nonempty X] {H A : InternalSet U X}
    (h : Hyperfinite H) (ha : realize A ⊆ realize H) : Hyperfinite A := by
  obtain ⟨s,rfl⟩ := representative U _ H
  obtain ⟨t,rfl⟩ := representative U _ A
  have hs : ∀ᶠ i in (U : Filter ℕ), (s i).Finite := (Hyperfinite.finite_iff U s).mp h
  exact (Hyperfinite.finite_iff U t).mpr
    ((hs.and ((inclusion U X t s).mp ha)).mono fun _ hi => hi.1.subset hi.2)

theorem hfSum_nonneg [Nonempty X] (A : InternalSet U X) (w : InternalFun U X ℝ)
    (hw : ∀ x ∈ realize A, 0 ≤ evalFun w x) : 0 ≤ hfSum A w := by
  have hz : hfSum A (standard U (fun _ : X => (0 : ℝ))) = 0 := by
    obtain ⟨s,rfl⟩ := representative U _ A
    exact (mkEq U ℝ (fun i => (finitePart (s i)).sum fun _ => 0) (fun _ => 0)).mpr
      (Eventually.of_forall fun _ => Finset.sum_const_zero)
  rw [← hz]
  apply Hyperfinite.sumMono
  intro x hx
  obtain ⟨a,rfl⟩ := representative U _ x
  exact hw _ hx

def weightedMass [Nonempty X] (H : InternalSet U X) (w : InternalFun U X ℝ)
    (hh : Hyperfinite H) (hw : ∀ x ∈ realize H, 0 ≤ evalFun w x)
    (ht : IsFiniteReal (hfSum H w)) : InternalMass U H where
  family := subFamily H
  map := sumMap w
  inside := fun {A} => (Hyperfinite.subsets H A).mp
  whole := (Hyperfinite.subsets H H).mpr Set.Subset.rfl
  compl := by
    intro A _
    obtain ⟨s,rfl⟩ := representative U _ H
    obtain ⟨t,rfl⟩ := representative U _ A
    have e : realize (starMk U (fun i => s i \ t i)) =
        realize (starMk U s) \ realize (starMk U t) := by
      ext z
      obtain ⟨x,rfl⟩ := representative U _ z
      exact eventually_and.trans (and_congr_right fun _ => Ultrafilter.eventually_not)
    refine ⟨_, (Hyperfinite.subsets _ _).mpr ?_, e⟩
    rw [e]
    exact Set.sdiff_subset
  union := by
    intro A B ha hb
    obtain ⟨s,rfl⟩ := representative U _ A
    obtain ⟨t,rfl⟩ := representative U _ B
    have e : realize (starMk U (fun i => s i ∪ t i)) =
        realize (starMk U s) ∪ realize (starMk U t) := by
      ext z
      obtain ⟨x,rfl⟩ := representative U _ z
      exact Ultrafilter.eventually_or
    refine ⟨_, (Hyperfinite.subsets _ _).mpr ?_, e⟩
    rw [e]
    exact Set.union_subset ((Hyperfinite.subsets _ _).mp ha) ((Hyperfinite.subsets _ _).mp hb)
  nonneg := by
    intro A ha
    rw [eval_sumMap]
    exact hfSum_nonneg A w fun x hx => hw x ((Hyperfinite.subsets H A).mp ha hx)
  additive := by
    intro A B C _ _ hc hd he
    simp only [eval_sumMap]
    exact Hyperfinite.sumUnion A B C w (hh.of_subset ((Hyperfinite.subsets H C).mp hc)) hd he
  finite_total := by rw [eval_sumMap]; exact ht

theorem massExists [Nonempty X] (H : InternalSet U X) (w : InternalFun U X ℝ)
    (hh : Hyperfinite H) (hw : ∀ x ∈ realize H, 0 ≤ evalFun w x)
    (ht : IsFiniteReal (hfSum H w)) :
    ∃ M : InternalMass U H, M.family = subFamily H ∧
      ∀ A : InternalSet U X, evalFun M.map A = hfSum A w :=
  ⟨weightedMass H w hh hw ht, rfl, eval_sumMap w⟩

theorem eval_weightedAbs (w F : InternalFun U X ℝ) (x : Star U X) :
    evalFun (weightedAbs w F) x = evalFun w x * |evalFun F x| := by
  obtain ⟨a,rfl⟩ := representative U _ w
  obtain ⟨f,rfl⟩ := representative U _ F
  obtain ⟨y,rfl⟩ := representative U _ x
  rw [Germ.abs_def]
  rfl

theorem mem_tailSet (H : InternalSet U X) (F : InternalFun U X ℝ) (m : ℕ)
    (x : Star U X) : x ∈ realize (tailSet H F m) ↔
      x ∈ realize H ∧ standard U (m : ℝ) < |evalFun F x| := by
  obtain ⟨s,rfl⟩ := representative U _ H
  obtain ⟨f,rfl⟩ := representative U _ F
  obtain ⟨y,rfl⟩ := representative U _ x
  rw [Germ.abs_def]
  exact eventually_and.trans (and_congr_right fun _ => Germ.coe_lt.symm)

theorem tailFinite [Nonempty X] (H : InternalSet U X) (w F : InternalFun U X ℝ)
    (hh : Hyperfinite H) (hw : ∀ x ∈ realize H, 0 ≤ evalFun w x)
    (ht : IsFiniteReal (absMass H w F)) (m : ℕ) :
    IsFiniteReal (tailMass H w F m) := by
  have hn : ∀ x ∈ realize H, 0 ≤ evalFun (weightedAbs w F) x := by
    intro x hx
    rw [eval_weightedAbs]
    exact mul_nonneg (hw x hx) (abs_nonneg _)
  obtain ⟨M,he,hs⟩ := massExists H (weightedAbs w F) hh hn ht
  unfold tailMass
  rw [← hs]
  apply M.mass_finite
  rw [he, Hyperfinite.subsets]
  exact fun x hx => ((mem_tailSet H F m x).mp hx).1

namespace Hyperfinite

def absMass (H : InternalSet U X) (w F : InternalFun U X ℝ) : StarReal U :=
  Loeb.absMass H w F

def tailMass (H : InternalSet U X) (w F : InternalFun U X ℝ) (m : ℕ) : StarReal U :=
  Loeb.tailMass H w F m

def SIntegrable (H : InternalSet U X) (w F : InternalFun U X ℝ) : Prop :=
  Loeb.SIntegrable H w F

end Hyperfinite
end
end JointAnalysis.Loeb
