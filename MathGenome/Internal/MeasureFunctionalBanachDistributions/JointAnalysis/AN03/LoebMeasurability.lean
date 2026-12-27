import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.LoebMeasurability
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_06
import Mathlib.Analysis.SpecificLimits.Basic

open Set MeasureTheory MeasurableSpace Filter
open scoped ENNReal Topology
namespace JointAnalysis.Loeb
universe u
variable {U : Ultrafilter ℕ} {X : Type u}

theorem finite_standard (a : ℝ) :
    IsFiniteReal (standard U a) ∧ st (standard U a) = a :=
  finite_and_st_of_tendsto (f := fun _ => a) tendsto_const_nhds

theorem lt_st_iff_rat {y : StarReal U} (hy : IsFiniteReal y) (a : ℝ) :
    a < st y ↔ ∃ q : ℚ, a < (q : ℝ) ∧ standard U (q : ℝ) < y := by
  constructor
  · obtain ⟨f,rfl⟩ := representative U _ y
    intro h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact ⟨q,hq,Germ.coe_lt.mpr ((tendsto_st hy).eventually (lt_mem_nhds hq'))⟩
  · rintro ⟨q,hq,hq'⟩
    have hs := finite_standard (U := U) (q : ℝ)
    exact hq.trans_le (hs.2 ▸ stMono hs.1 hy hq'.le : (q : ℝ) ≤ st y)

theorem infiniteSet_eq (H : InternalSet U X) (F : InternalFun U X ℝ) :
    infiniteSet H F =
      ⋂ m : ℕ, {x : realize H | standard U (m : ℝ) < |evalFun F x.val|} := by
  ext x
  rw [mem_iInter]
  constructor
  · exact fun h m => lt_of_not_ge fun hm => h ⟨m,hm⟩
  · rintro h ⟨r,hr⟩
    obtain ⟨n,hn⟩ := exists_nat_gt r
    exact (not_lt_of_ge (hr.trans (Germ.const_le hn.le))) (h n)

theorem measurable_standardPartOn (H : InternalSet U X) (F : InternalFun U X ℝ)
    [MeasurableSpace (realize H)]
    (htr : ∀ A : InternalSet U X, realize A ⊆ realize H →
      MeasurableSet (InternalMass.trace H A))
    (hi : MeasurableSet (infiniteSet H F)) : Measurable (standardPartOn H F) := by
  classical
  have cut (r : ℝ) : MeasurableSet {x : realize H | standard U r < evalFun F x.val} := by
    let A := Germ.map₂ (fun (s : Set X) (f : X → ℝ) => {x | x ∈ s ∧ r < f x}) H F
    have ha (x : Star U X) : x ∈ realize A ↔ x ∈ realize H ∧ standard U r < evalFun F x := by
      unfold A
      obtain ⟨s,rfl⟩ := representative U _ H
      obtain ⟨f,rfl⟩ := representative U _ F
      obtain ⟨y,rfl⟩ := representative U _ x
      exact eventually_and.trans (and_congr_right fun _ => Germ.coe_lt.symm)
    have he : InternalMass.trace H A = {x : realize H | standard U r < evalFun F x.val} := by
      ext x
      exact (ha x.val).trans (and_iff_right x.property)
    rw [← he]
    exact htr A fun x hx => ((ha x).mp hx).1
  apply measurable_of_Ioi
  intro a
  have e : standardPartOn H F ⁻¹' Ioi a =
      ((infiniteSet H F)ᶜ ∩ ⋃ q : ℚ, ⋃ (_ : a < (q : ℝ)),
        {x : realize H | standard U (q : ℝ) < evalFun F x.val}) ∪
      (if a < 0 then infiniteSet H F else ∅) := by
    ext x
    by_cases h : IsFiniteReal (evalFun F x.val)
    · by_cases ha : a < 0 <;> simp [ha, standardPartOn, infiniteSet, h, lt_st_iff_rat h]
    · by_cases ha : a < 0 <;> simp [ha, standardPartOn, infiniteSet, h]
  rw [e]
  exact (hi.compl.inter (MeasurableSet.iUnion fun (q : ℚ) => MeasurableSet.iUnion fun _ =>
    cut q)).union (by split <;> simp [hi])

theorem tail_sum_bound [Nonempty X] (H : InternalSet U X) (w F : InternalFun U X ℝ)
    (hh : Hyperfinite H) (hw : ∀ x ∈ realize H, 0 ≤ evalFun w x)
    (hf : IsFiniteReal (absMass H w F)) (m : ℕ) :
    hfSum (tailSet H F m) w * standard U (m : ℝ) ≤ absMass H w F := by
  let A := tailSet H F m
  have sub : realize A ⊆ realize H := fun x hx => ((mem_tailSet H F m x).mp hx).1
  have hn : ∀ x ∈ realize H, 0 ≤ evalFun (weightedAbs w F) x := by
    intro x hx
    rw [eval_weightedAbs]
    exact mul_nonneg (hw x hx) (abs_nonneg _)
  obtain ⟨N,hnf,hns⟩ := massExists H (weightedAbs w F) hh hn hf
  have ha : A ∈ realize N.family := by rwa [hnf, Hyperfinite.subsets]
  have hle := N.mass_mono ha N.whole sub
  rw [hns,hns] at hle
  refine le_trans ?_ hle
  rw [mul_comm, ← (Hyperfinite.sumLinear A w w (standard U (m : ℝ))).2]
  apply Hyperfinite.sumMono
  intro x hx
  rw [eval_weightedAbs]
  have he : evalFun (Germ.map₂ (fun c (k : X → ℝ) z => c * k z)
      (standard U (m : ℝ)) w) x = standard U (m : ℝ) * evalFun w x := by
    obtain ⟨f,rfl⟩ := representative U _ w
    obtain ⟨y,rfl⟩ := representative U _ x
    rfl
  rw [he, mul_comm]
  exact mul_le_mul_of_nonneg_left ((mem_tailSet H F m x).mp hx).2.le (hw x (sub hx))

theorem loebMeasurability :
  ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (w F : InternalFun U X ℝ),
    Hyperfinite H → (∀ x ∈ realize H, 0 ≤ evalFun w x) →
    IsFiniteReal (hfSum H w) → IsFiniteReal (absMass H w F) →
    ∀ (M : InternalMass U H), M.family = subFamily H →
    (∀ A ∈ realize M.family, evalFun M.map A = hfSum A w) →
    ∀ (ν : @Measure (realize H) (generateFrom M.algebra)),
    (∀ E ∈ M.algebra, ν E = M.cost E) →
    (∀ m : ℕ, 0 < m →
      ν.completion {x : realize H | standard U (m : ℝ) < |evalFun F x.val|} ≤
        ENNReal.ofReal (st (absMass H w F) / (m : ℝ))) ∧
    MeasurableSet[eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)] (infiniteSet H F) ∧
    ν.completion (infiniteSet H F) = 0 ∧
    @Measurable _ _ (eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)) _
      (standardPartOn H F) := by
  intro U X _ H w F hh hw _ht hf M hfamily hmap ν agree
  have extn := @JointAnalysis.AN03.C01_05.complete_extension _ (generateFrom M.algebra) ν
  let _ : MeasurableSpace (realize H) :=
    eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
  have member (A : InternalSet U X) (hs : realize A ⊆ realize H) :
      A ∈ realize M.family := by rwa [hfamily, Hyperfinite.subsets]
  have htr (A : InternalSet U X) (hs : realize A ⊆ realize H) :
      MeasurableSet (InternalMass.trace H A) :=
    extn.2.1 _ (measurableSet_generateFrom ⟨A,member A hs,rfl⟩)
  let T (m : ℕ) := {x : realize H | standard U (m : ℝ) < |evalFun F x.val|}
  have sub (m : ℕ) : realize (tailSet H F m) ⊆ realize H :=
    fun x hx => ((mem_tailSet H F m x).mp hx).1
  have tr (m : ℕ) : T m = InternalMass.trace H (tailSet H F m) := by
    ext x
    exact ((mem_tailSet H F m x.val).trans (and_iff_right x.property)).symm
  have hi : MeasurableSet (infiniteSet H F) := by
    rw [infiniteSet_eq]
    apply MeasurableSet.iInter
    intro m
    change MeasurableSet (T m)
    rw [tr]
    exact htr _ (sub m)
  have bound (m : ℕ) (hm : 0 < m) :
      ν.completion (T m) ≤ ENNReal.ofReal (st (absMass H w F) / (m : ℝ)) := by
    have ha := member _ (sub m)
    have he : T m ∈ M.algebra := ⟨_,ha,(tr m).symm⟩
    rw [extn.2.2 _ (measurableSet_generateFrom he), agree _ he, tr,
      M.cost_trace ha, hmap _ ha]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mpr
    have fin := M.mass_finite ha
    rw [hmap _ ha] at fin
    have hc := finite_standard (U := U) (m : ℝ)
    obtain ⟨hp,ep⟩ := stMul fin hc.1
    have hb := stMono hp hf (tail_sum_bound H w F hh hw hf m)
    rwa [ep,hc.2] at hb
  refine ⟨bound,hi,?_,measurable_standardPartOn H F htr hi⟩
  apply le_antisymm _ bot_le
  have lim := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (st (absMass H w F)))
  rw [ENNReal.ofReal_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  refine (measure_mono ?_).trans (bound m hm)
  rw [infiniteSet_eq]
  exact iInter_subset T m

end JointAnalysis.Loeb
