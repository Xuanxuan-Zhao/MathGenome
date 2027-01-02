import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TreeOrder

namespace PC2D1.FND06.C02_06
open FND05.SequenceTrees TreeOrder Analytic TopologicalSpace Set
open scoped Classical
universe u

theorem trees_closed : IsClosed trees := TreeOrder.trees_closed
instance trees_polish : PolishSpace Tr := trees_closed.polishSpace

theorem if_analytic : analytic IF := by
  apply (C02_03.analytic_iff_closed_scheme IF).mpr
  refine ⟨fun t => {T : Tr | T.val t = true}, ?_, ?_⟩
  · intro t
    have h : Continuous (fun T : Tr => T.val t) :=
      (continuous_apply _).comp continuous_subtype_val
    exact isClosed_eq h continuous_const
  · ext T
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
    rfl

private noncomputable def encodeTree (T : FND05.SequenceTrees.Tree ℕ) : Tr :=
  ⟨fun t => decide (t ∈ T.val), by
    intro s t h ht
    change decide (s ∈ T.val) = true
    exact decide_eq_true (T.property h (of_decide_eq_true ht))⟩

private theorem encode_body (T : FND05.SequenceTrees.Tree ℕ) :
    encodeTree T ∈ IF ↔ (body T).Nonempty := by
  change (∃ a : Baire, ∀ n, decide (initial a n ∈ T.val) = true) ↔
    ∃ a : Baire, ∀ n, initial a n ∈ T.val
  simp

private theorem reduce_baire (A : Set Baire) (hA : analytic A) :
    ∃ f : Baire → Tr, Continuous f ∧ A = f ⁻¹' IF := by
  obtain ⟨T,hT,ha⟩ := (C02_03.analytic_iff_tree A).mp hA
  refine ⟨fun x => encodeTree (T x), ?_, ?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro t
    apply continuous_def.mpr
    intro U _
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply Filter.mem_of_superset
      ((PiNat.isOpen_cylinder (fun _ => ℕ) x t.length).mem_nhds
        (PiNat.self_mem_cylinder x t.length))
    intro y hy
    rw [← cylinder_initial] at hy
    change initial y (initial x t.length).length = _ at hy
    rw [length_initial] at hy
    change decide (t ∈ (T y).val) ∈ U
    simpa only [hT t y x hy] using (show decide (t ∈ (T x).val) ∈ U from hx)
  · ext x
    exact (ha x).trans (encode_body _).symm

theorem reduce_if {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [ZeroDimensionalSpace X] (A : Set X) (hA : analytic A) :
    ∃ f : X → Tr, Continuous f ∧ A = f ⁻¹' IF := by
  obtain ⟨s, _, ⟨e⟩⟩ := C01_01.closed_baire_model X
  let g : X → Baire := fun x => (e x).val
  have hg : Continuous g := continuous_subtype_val.comp e.continuous
  have hi : Function.Injective g := Subtype.val_injective.comp e.injective
  have him : analytic (g '' A) := by
    rcases A.eq_empty_or_nonempty with h | h
    · rw [h, image_empty]
      exact C02_01.analytic_empty
    obtain ⟨p,hp,rfl⟩ := (C02_01.analytic_iff_range h).mp hA
    exact (C02_01.analytic_iff_range (h.image g)).mpr
      ⟨g ∘ p, hg.comp hp, Set.range_comp g p⟩
  obtain ⟨f,hf,he⟩ := reduce_baire _ him
  refine ⟨f ∘ g, hf.comp hg, ?_⟩
  rw [preimage_comp, ← he, preimage_image_eq _ hi]

theorem if_complete [PolishSpace Tr] : analytic IF ∧
    ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [ZeroDimensionalSpace X]
      (A : Set X), analytic A → ∃ f : X → Tr, Continuous f ∧ A = f ⁻¹' IF :=
  ⟨if_analytic, @reduce_if⟩

theorem reduce_wf {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [ZeroDimensionalSpace X] (A : Set X) (hA : coanalytic A) :
    ∃ f : X → Tr, Continuous f ∧ A = f ⁻¹' WF := by
  obtain ⟨f,hf,he⟩ := reduce_if Aᶜ hA
  refine ⟨f,hf,?_⟩
  change A = f ⁻¹' IFᶜ
  rw [preimage_compl, ← he, compl_compl]

theorem wf_complete [PolishSpace Tr] : coanalytic WF ∧
    ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [ZeroDimensionalSpace X]
      (A : Set X), coanalytic A → ∃ f : X → Tr, Continuous f ∧ A = f ⁻¹' WF := by
  refine ⟨?_, @reduce_wf⟩
  change analytic (IFᶜ)ᶜ
  rw [compl_compl]
  exact if_analytic

theorem wo_complete : coanalytic WO ∧
    ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [ZeroDimensionalSpace X]
      (A : Set X), coanalytic A → ∃ f : X → Code, Continuous f ∧ A = f ⁻¹' WO := by
  refine ⟨wo_coanalytic, ?_⟩
  intro X _ _ _ A hA
  obtain ⟨f,hf,he⟩ := reduce_wf A hA
  refine ⟨code ∘ f, code_continuous.comp hf, ?_⟩
  rw [he]
  ext x
  exact (code_wo (f x)).symm

end PC2D1.FND06.C02_06
