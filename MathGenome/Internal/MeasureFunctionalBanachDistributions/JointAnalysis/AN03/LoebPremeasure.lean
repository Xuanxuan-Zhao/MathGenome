import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.LoebPremeasure
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.InternalMass
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Saturation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C01_04

open Set MeasureTheory MeasurableSpace D11.Ch02.PremeasureAgreement
open scoped ENNReal
namespace JointAnalysis.Loeb.InternalMass
universe u
variable {U : Ultrafilter ℕ} {S : Type u} [Nonempty S] {Ω : InternalSet U S}
  (M : InternalMass U Ω)

theorem isSetAlgebra : IsSetAlgebra M.algebra := by
  obtain ⟨hu, hc, ha⟩ := M.algebra_laws
  exact ⟨by simpa using hc _ hu, fun _ h => hc _ h, fun _ _ h k => ha _ h _ k⟩

theorem finiteSubcover (hU : IsFree U) (E) (he : E ∈ M.algebra)
    (F : ℕ → Set (realize Ω)) (hf : ∀ n, F n ∈ M.algebra)
    (hc : E ⊆ ⋃ n, F n) : ∃ I : Finset ℕ, E ⊆ ⋃ n ∈ I, F n := by
  classical
  by_contra hn
  have rem (n : ℕ) : ∃ A ∈ realize M.family, trace Ω A = E \ F n :=
    M.isSetAlgebra.sdiff_mem he (hf n)
  choose B hb eq using rem
  have fip (I : Finset ℕ) : ∃ x : Star U S, ∀ n ∈ I, x ∈ realize (B n) := by
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (fun h => hn ⟨I, h⟩ :
      ¬ E ⊆ ⋃ n ∈ I, F n)
    refine ⟨x.val, fun n hi => ?_⟩
    change x ∈ trace Ω (B n)
    rw [eq]
    exact ⟨hx, fun h => hx' (mem_iUnion₂.mpr ⟨n, hi, h⟩)⟩
  obtain ⟨x, hx, hx'⟩ := countableSaturation U hU S Ω B (fun n => M.inside (hb n)) fip
  have hall (n : ℕ) : (⟨x, hx⟩ : realize Ω) ∈ E \ F n := by
    rw [← eq n]
    exact hx' n
  obtain ⟨n, h⟩ := mem_iUnion.mp (hc (hall 0).1)
  exact (hall n).2 h

theorem cost_union {E F} (he : E ∈ M.algebra) (hf : F ∈ M.algebra)
    (hd : Disjoint E F) : M.cost (E ∪ F) = M.cost E + M.cost F := by
  obtain ⟨A, ha, rfl⟩ := he
  obtain ⟨B, hb, rfl⟩ := hf
  obtain ⟨C, hc, eq⟩ := M.union ha hb
  have d : Disjoint (realize A) (realize B) :=
    Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp hd (show (⟨x, M.inside ha hx⟩ : realize Ω) ∈ trace Ω A from hx) hy
  have e : trace Ω C = trace Ω A ∪ trace Ω B := by
    unfold trace
    rw [eq]
    rfl
  rw [← e]
  apply (ENNReal.toReal_eq_toReal_iff' (M.cost_finite ⟨C, hc, rfl⟩).ne
    (ENNReal.add_ne_top.mpr ⟨(M.cost_finite ⟨A, ha, rfl⟩).ne,
      (M.cost_finite ⟨B, hb, rfl⟩).ne⟩)).mp
  rw [ENNReal.toReal_add (M.cost_finite ⟨A, ha, rfl⟩).ne (M.cost_finite ⟨B, hb, rfl⟩).ne,
    M.cost_toReal ha, M.cost_toReal hb, M.cost_toReal hc, M.additive ha hb hc d eq,
    (stAdd (M.mass_finite ha) (M.mass_finite hb)).2]

theorem cost_empty : M.cost ∅ = 0 := by
  have h := M.isSetAlgebra.empty_mem
  apply (ENNReal.add_right_inj (M.cost_finite h).ne).mp
  rw [← M.cost_union h h (by simp), union_self, add_zero]

theorem cost_biUnion (F : ℕ → Set (realize Ω)) (hf : ∀ i, F i ∈ M.algebra)
    (hd : Pairwise fun i j => Disjoint (F i) (F j)) (I : Finset ℕ) :
    M.cost (⋃ i ∈ I, F i) = ∑ i ∈ I, M.cost (F i) := by
  induction I using Finset.induction_on with
  | empty => simp [M.cost_empty]
  | @insert a I ha ih =>
    have ins : (⋃ i ∈ insert a I, F i) = F a ∪ ⋃ i ∈ I, F i := by
      ext x
      simp only [mem_iUnion, Finset.mem_insert, mem_union]
      grind
    rw [Finset.sum_insert ha, ← ih, ins]
    apply M.cost_union (hf a) (M.isSetAlgebra.biUnion_mem I (fun i _ => hf i))
    exact disjoint_iUnion_right.mpr fun i => disjoint_iUnion_right.mpr fun hi =>
      hd (fun e => ha (e.symm ▸ hi))

theorem costPremeasure (hU : IsFree U) :
    ∃ h : IsSetAlgebra M.algebra, ∃ p : Premeasure M.algebra h,
      ∀ A : M.algebra, p.value A = M.cost A.val := by
  refine ⟨M.isSetAlgebra, ⟨fun A => M.cost A.val, M.cost_empty, ?_⟩, fun _ => rfl⟩
  intro F hu hd
  let f := fun n => (F n).val
  have hf : ∀ n, f n ∈ M.algebra := fun n => (F n).property
  obtain ⟨I, hi⟩ := M.finiteSubcover hU _ hu f hf (Subset.rfl)
  have e : (⋃ n, f n) = ⋃ n ∈ I, f n :=
    hi.antisymm (iUnion₂_subset fun n _ => subset_iUnion f n)
  change M.cost (⋃ n, f n) = ∑' n, M.cost (f n)
  rw [e, M.cost_biUnion f hf hd, tsum_eq_sum (s := I)]
  intro n hn
  have z : f n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i, hI, hy⟩ := mem_iUnion₂.mp (hi (mem_iUnion.mpr ⟨n, hx⟩))
    exact disjoint_left.mp (hd (show n ≠ i from fun h => hn (h.symm ▸ hI))) hx hy
  rw [z, M.cost_empty]

theorem costExtension (hU : IsFree U) :
    ∃ ν : @Measure (realize Ω) (generateFrom M.algebra),
      ν univ < ∞ ∧ (∀ A ∈ M.algebra, ν A = M.cost A) ∧
      (∀ ρ : @Measure (realize Ω) (generateFrom M.algebra),
        (∀ A ∈ M.algebra, ρ A = M.cost A) → ρ = ν) ∧
      ∀ E : Set (realize Ω), ν E =
        ⨅ (F : ℕ → Set (realize Ω)) (_ : ∀ n, F n ∈ M.algebra)
          (_ : E ⊆ ⋃ n, F n), ∑' n, M.cost (F n) := by
  obtain ⟨h, p, hp⟩ := M.costPremeasure hU
  obtain ⟨m, hm, _, _, ν, hν, ha, hu⟩ :=
    JointAnalysis.AN03.C01_04.premeasure_extension p
  let _ : MeasurableSpace (realize Ω) := generateFrom M.algebra
  have agree (A) (hA : A ∈ M.algebra) : ν A = M.cost A :=
    (ha ⟨A, hA⟩).trans (hp _)
  have fin : ν univ < ∞ := (agree _ h.univ_mem).symm ▸ M.cost_finite h.univ_mem
  refine ⟨ν, fin, agree, ?_, ?_⟩
  · intro ρ hρ
    apply hu _ ρ (fun A => (hρ A.val A.property).trans (hp A).symm)
    refine ⟨fun _ => ⟨univ, h.univ_mem⟩, fun _ => ?_, by exact Set.eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0, mem_univ x⟩⟩
    rw [hp]
    exact M.cost_finite h.univ_mem
  intro E
  apply le_antisymm
  · refine le_iInf fun F => le_iInf fun hf => le_iInf fun he => ?_
    exact (measure_mono (μ := ν) he).trans ((measure_iUnion_le F).trans
      (le_of_eq (tsum_congr fun i => agree _ (hf i))))
  · obtain ⟨T, ht, hT, eq⟩ := exists_measurable_superset ν E
    rw [← eq, hν T hT]
    apply le_trans _ (measure_mono (μ := m) ht)
    rw [hm]
    simp only [hp]
    exact le_rfl

end JointAnalysis.Loeb.InternalMass
