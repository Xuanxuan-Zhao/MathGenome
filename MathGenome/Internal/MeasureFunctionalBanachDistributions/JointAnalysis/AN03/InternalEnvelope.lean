import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.InternalEnvelope
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.InternalMass
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Saturation

open Filter Topology
open scoped ENNReal
namespace JointAnalysis.Loeb.InternalMass
universe u
variable {U : Ultrafilter ℕ} {S : Type u} [Nonempty S]
  {Ω : InternalSet U S} (M : InternalMass U Ω)

private theorem condition (A : InternalSet U S) (t : ℝ) :
    ∃ D : InternalFamily U S, ∀ B : InternalSet U S, B ∈ realize D ↔
      B ∈ realize M.family ∧ realize A ⊆ realize B ∧ evalFun M.map B < standard U t := by
  obtain ⟨a, rfl⟩ := representative U (Set S) A
  obtain ⟨f, hf⟩ := representative U (Set (Set S)) M.family
  obtain ⟨m, hm⟩ := representative U (Set S → ℝ) M.map
  refine ⟨starMk U (fun i => {b | b ∈ f i ∧ a i ⊆ b ∧ m i b < t}), ?_⟩
  intro B
  obtain ⟨b, rfl⟩ := representative U (Set S) B
  rw [← hf, ← hm, familyMembership, familyMembership, inclusion, application,
    (diagonal U ℝ).2 t, (arithmetic U ℝ _ _).2.2.2.2.2]
  change (∀ᶠ i in (U : Filter ℕ), b i ∈ f i ∧ a i ⊆ b i ∧ m i (b i) < t) ↔ _
  rw [eventually_and, eventually_and]
  rfl

private theorem finiteCover (A : ℕ → InternalSet U S) (ha : ∀ j, A j ∈ realize M.family)
    (F : Finset ℕ) :
    ∃ B ∈ realize M.family, (∀ j ∈ F, realize (A j) ⊆ realize B) ∧
      M.cost (trace Ω B) ≤ ∑ j ∈ F, M.cost (trace Ω (A j)) := by
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨B, hb, e⟩ := M.compl M.whole
    rw [Set.sdiff_self] at e
    have h := M.additive hb hb hb (by simp [e]) (by simp [e])
    have hs := (stAdd (M.mass_finite hb) (M.mass_finite hb)).2
    rw [← h] at hs
    have hz : st (evalFun M.map B) = 0 := by
      exact (add_left_cancel (hs.symm.trans (add_zero _).symm))
    refine ⟨B, hb, by simp, ?_⟩
    simp [M.cost_trace hb, hz]
  | @insert j F hj ih =>
    obtain ⟨B, hb, hsub, hcost⟩ := ih
    obtain ⟨C, hc, ec⟩ := M.diff hb (ha j)
    obtain ⟨D, hd, ed⟩ := M.union hc hb
    have eq : realize D = realize (A j) ∪ realize B := by
      rw [ed, ec]
      grind
    refine ⟨D, hd, ?_, ?_⟩
    · intro k hk
      rw [eq]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Set.subset_union_left
      · exact (hsub k hk).trans Set.subset_union_right
    · have hdis : Disjoint (realize C) (realize B) := by
        rw [ec]
        exact Set.disjoint_sdiff_left
      have hle := M.mass_mono hc (ha j) (by rw [ec]; exact Set.sdiff_subset)
      rw [Finset.sum_insert hj, M.cost_trace hd, M.additive hc hb hd hdis ed,
        (stAdd (M.mass_finite hc) (M.mass_finite hb)).2, M.cost_trace (ha j)]
      rw [M.cost_trace hb] at hcost
      exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal
        (stMono (M.mass_finite hc) (M.mass_finite (ha j)) hle)) hcost)

private theorem strict_of_st_lt {x : StarReal U} (hx : IsFiniteReal x)
    {t : ℝ} (h : st x < t) : x < standard U t := by
  obtain ⟨f, rfl⟩ := representative U ℝ x
  exact Germ.coe_lt.mpr ((tendsto_st hx).eventually (gt_mem_nhds h))

theorem internalEnvelope (hU : IsFree U) (A : ℕ → Set (realize Ω))
    (ha : ∀ j, A j ∈ M.algebra) (t : ℝ) (ht : (∑' j, M.cost (A j)) < ENNReal.ofReal t) :
    ∃ B ∈ realize M.family, (⋃ j, A j) ⊆ trace Ω B ∧
      evalFun M.map B < standard U t ∧ M.cost (trace Ω B) ≤ ENNReal.ofReal t := by
  change ∀ j, ∃ C ∈ realize M.family, trace Ω C = A j at ha
  choose C hc he using ha
  choose D hd using fun j => M.condition (C j) t
  have sub (j : ℕ) : realize (D j) ⊆ realize M.family :=
    fun B hb => ((hd j B).mp hb).1
  have fip (F : Finset ℕ) : ∃ B : InternalSet U S, ∀ j ∈ F, B ∈ realize (D j) := by
    obtain ⟨B, hb, hsub, hcost⟩ := M.finiteCover C hc F
    simp only [he] at hcost
    have hlt := ENNReal.toReal_lt_of_lt_ofReal
      (lt_of_le_of_lt (hcost.trans (ENNReal.sum_le_tsum F)) ht)
    rw [M.cost_toReal hb] at hlt
    exact ⟨B, fun j hj => (hd j B).mpr
      ⟨hb, hsub j hj, strict_of_st_lt (M.mass_finite hb) hlt⟩⟩
  obtain ⟨B, hb, hall⟩ := countableSaturation U hU (Set S) M.family D sub fip
  have hlt := ((hd 0 B).mp (hall 0)).2.2
  refine ⟨B, hb, Set.iUnion_subset ?_, hlt, ?_⟩
  · intro j
    rw [← he j]
    exact Set.preimage_mono ((hd j B).mp (hall j)).2.1
  · rw [M.cost_trace hb]
    have ht' : IsFiniteReal (standard U t) ∧ st (standard U t) = t :=
      finite_and_st_of_tendsto (f := fun _ => t) tendsto_const_nhds
    exact ENNReal.ofReal_le_ofReal ((stMono (M.mass_finite hb) ht'.1 hlt.le).trans_eq ht'.2)

end JointAnalysis.Loeb.InternalMass
