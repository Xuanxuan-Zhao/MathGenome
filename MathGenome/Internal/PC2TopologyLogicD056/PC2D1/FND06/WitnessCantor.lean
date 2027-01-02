import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WitnessCantor

namespace PC2D1.FND06.WitnessCantor
open PC2D1.FND05.SequenceTrees Set TopologicalSpace Filter CantorScheme
open scoped ENNReal Topology
universe u v

theorem split_open {Y : Type u} {X : Type v} [MetricSpace Y] [SecondCountableTopology Y]
    [TopologicalSpace X] [T2Space X] (p : Y → X) (hp : Continuous p)
    (U : Set Y) (ho : IsOpen U) (hu : ¬ (p '' U).Countable)
    (ε : ℝ≥0∞) (he : 0 < ε) :
    ∃ V : Bool → Set Y, (∀ b, IsOpen (V b) ∧ ¬ (p '' V b).Countable ∧
      closure (V b) ⊆ U ∧ Metric.ediam (V b) ≤ ε) ∧
      ∃ W : Bool → Set X, (∀ b, IsOpen (W b) ∧ p '' closure (V b) ⊆ W b) ∧
        Disjoint (W false) (W true) := by
  obtain ⟨B, hc, _, hb⟩ := exists_countable_basis Y
  let small := {s ∈ B | (p '' s).Countable}
  let bad := ⋃ s ∈ small, p '' s
  have hbad : bad.Countable :=
    (hc.mono (show small ⊆ B from sep_subset _ _)).biUnion fun s hs => hs.2
  have many : (p '' U \ bad).Nontrivial := by
    apply not_subsingleton_iff.mp
    intro h
    apply hu
    exact (h.countable.union hbad).mono (by grind)
  obtain ⟨a, ⟨⟨y, hy, rfl⟩, hya⟩, b, ⟨⟨z, hz, rfl⟩, hzb⟩, hne⟩ := many
  obtain ⟨S,T,hS,hT,ys,zt,hd⟩ := t2_separation hne
  let W : Bool → Set X := fun b => if b then T else S
  have shrink (x : Y) (hx : x ∈ U) (hg : p x ∉ bad)
      (A : Set X) (ha : IsOpen A) (hxa : p x ∈ A) :
      ∃ V : Set Y, (IsOpen V ∧ ¬ (p '' V).Countable ∧ closure V ⊆ U ∧
        Metric.ediam V ≤ ε) ∧ p '' closure V ⊆ A := by
    have hr : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨he.ne', by simp⟩
    obtain ⟨V, ⟨xv, vo⟩, hv⟩ := (hasBasis_opens_closure x).mem_iff.mp
      (inter_mem (ho.mem_nhds hx) (inter_mem ((ha.preimage hp).mem_nhds hxa)
        (Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self (x := x) hr))))
    refine ⟨V, ⟨vo, ?_, fun _ h => (hv h).1, ?_⟩, ?_⟩
    · intro hcV
      obtain ⟨s, hs, xs, sv⟩ := hb.exists_subset_of_mem_open xv vo
      exact hg (mem_iUnion₂.mpr ⟨s, ⟨hs, hcV.mono (image_mono sv)⟩, mem_image_of_mem p xs⟩)
    · apply le_trans (Metric.ediam_mono (show V ⊆ Metric.eball x (ε / 2) from
        fun _ h => (hv (subset_closure h)).2.2))
      convert Metric.ediam_eball_le (x := x) (r := ε / 2) using 1
      rw [mul_comm, ENNReal.div_mul_cancel] <;> simp
    · rintro _ ⟨w, hw, rfl⟩
      exact (hv hw).2.1
  obtain ⟨L,hl,ls⟩ := shrink y hy hya S hS ys
  obtain ⟨R,hr,rt⟩ := shrink z hz hzb T hT zt
  exact ⟨fun b => if b then R else L, by rintro (_|_) <;> assumption,
    W, by rintro (_|_); exact ⟨hS,ls⟩; exact ⟨hT,rt⟩, hd⟩

theorem branch_map {Y : Type u} {X : Type v} [MetricSpace Y] [CompleteSpace Y]
    (p : Y → X) (D : List Bool → Set Y) (ha : ClosureAntitone D)
    (hv : VanishingDiam D) (hn : ∀ l, (D l).Nonempty)
    (hd : CantorScheme.Disjoint (fun l => p '' D l)) :
    ∃ f : Cantor → Y, Continuous f ∧ Function.Injective (p ∘ f) ∧
      ∀ x n, f x ∈ D (PiNat.res x n) := by
  have dom : ∀ x : Cantor, x ∈ (inducedMap D).1 := by
    rw [ha.map_of_vanishingDiam hv hn]
    exact fun _ => mem_univ _
  let f : Cantor → Y := fun x => (inducedMap D).2 ⟨x, dom x⟩
  have mem (x : Cantor) (n : ℕ) : f x ∈ D (PiNat.res x n) :=
    map_mem (A := D) ⟨x, dom x⟩ n
  refine ⟨f, hv.map_continuous.comp (continuous_id.subtype_mk dom), ?_, mem⟩
  intro x y h
  change p (f x) = p (f y) at h
  apply PiNat.res_injective
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PiNat.res_succ, PiNat.res_succ, ih]
    suffices x n = y n by rw [this]
    by_contra ne
    apply not_disjoint_iff.mpr _ (hd (PiNat.res y n) ne)
    refine ⟨p (f x), ?_, ?_⟩
    · rw [← ih, ← PiNat.res_succ]
      exact mem_image_of_mem p (mem x _)
    · rw [h, ← PiNat.res_succ]
      exact mem_image_of_mem p (mem y _)

private theorem continuous_selection {Y : Type u} {X : Type v} [MetricSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [TopologicalSpace X] [T2Space X]
    (p : Y → X) (hp : Continuous p) (hu : ¬ (p '' univ).Countable) :
    ∃ f : Cantor → Y, Continuous f ∧ Function.Injective (p ∘ f) := by
  obtain ⟨r, -, pos, lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  let Cell := {U : Set Y // IsOpen U ∧ ¬ (p '' U).Countable}
  choose V good sep using fun (U : Cell) (n : ℕ) =>
    split_open p hp U.val U.property.1 U.property.2 (r n) (pos n).1
  let cells : List Bool → Cell := fun l => by
    induction l with
    | nil => exact ⟨univ, isOpen_univ, hu⟩
    | cons b l ih =>
      exact ⟨V ih (l.length + 1) b, (good ih _ b).1, (good ih _ b).2.1⟩
  let D : List Bool → Set Y := fun l => (cells l).val
  have ha : ClosureAntitone D := fun l b => (good (cells l) (l.length + 1) b).2.2.1
  have hv : VanishingDiam D := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    · simp
    rw [eventually_atTop]
    refine ⟨1, fun m hm => ?_⟩
    cases m with
    | zero => contradiction
    | succ n =>
      rw [PiNat.res_succ]
      have bound := (good (cells (PiNat.res x n)) ((PiNat.res x n).length + 1) (x n)).2.2.2
      exact bound.trans (by rw [PiNat.res_length])
  have hn (l) : (D l).Nonempty := by
    by_contra h
    apply (cells l).property.2
    change (p '' D l).Countable
    rw [not_nonempty_iff_eq_empty.mp h, image_empty]
    exact countable_empty
  have hd : CantorScheme.Disjoint (fun l => p '' D l) := by
    intro l
    obtain ⟨W, hw, dis⟩ := sep (cells l) (l.length + 1)
    have sub (b : Bool) : p '' D (b :: l) ⊆ W b :=
      (image_mono subset_closure).trans (hw b).2
    rintro (_|_) (_|_) ne <;> try contradiction
    · exact dis.mono (sub false) (sub true)
    · exact dis.symm.mono (sub true) (sub false)
  obtain ⟨f, hf, hi, -⟩ := branch_map p D ha hv hn hd
  exact ⟨f, hf, hi⟩

theorem exists_witness {X : Type u} {Z : Type v} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Z] [PolishSpace Z] (F : Set (X × Z)) (hc : IsClosed F)
    (hu : ¬ (Prod.fst '' F).Countable) :
    ∃ f : Cantor → F, Continuous f ∧ Function.Injective (fun x => (f x).val.1) := by
  let := hc.polishSpace
  let := upgradeIsCompletelyMetrizable F
  apply continuous_selection (fun y : F => y.val.1) (continuous_fst.comp continuous_subtype_val)
  intro h
  apply hu
  apply h.mono
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨⟨y, hy⟩, mem_univ _, rfl⟩

end PC2D1.FND06.WitnessCantor
