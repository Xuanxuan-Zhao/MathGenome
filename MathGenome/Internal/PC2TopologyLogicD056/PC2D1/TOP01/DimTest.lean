import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimTest
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.DimValue

namespace PC2D1.TOP01.DimTest
open TopologicalSpace Covers DimValue JointGeometry
universe u v w
variable (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]

private theorem empty_test [IsEmpty X] (n : ℕ) : DimLE X n := by
  intro k U h
  exact ⟨0, Fin.elim0, isEmptyElim, isEmptyElim, isEmptyElim⟩

theorem dim_le_iff (n : ℕ) : Dim X ≤ ((n : ℤ) : WithTop ℤ) ↔ DimLE X n := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    rw [dim_empty, WithTop.coe_le_coe]
    exact iff_of_true (by omega) (empty_test X n)
  | inr h =>
    rw [dim_nonempty, dimLE_iff, ← coveringDimension_le_iff]
    cases coveringDimension X using ENat.recTopCoe with
    | top =>
      change (⊤ : WithTop ℤ) ≤ ↑(n : ℤ) ↔ (⊤ : ℕ∞) ≤ ↑n
      simp
    | coe k =>
      change ((↑(k : ℤ) : WithTop ℤ) ≤ ↑(n : ℤ)) ↔ (k : ℕ∞) ≤ ↑n
      rw [WithTop.coe_le_coe, ENat.natCast_le_natCast, Int.ofNat_le]

theorem dim_eq_iff_isLeast [Nonempty X] (n : ℕ) :
    Dim X = ((n : ℤ) : WithTop ℤ) ↔ IsLeast {k | DimLE X k} n := by
  rw [dim_nonempty]
  refine Iff.trans ?_ (coveringDimension_eq_iff_isLeast X n)
  cases coveringDimension X using ENat.recTopCoe with
  | top =>
    change (⊤ : WithTop ℤ) = ↑(n : ℤ) ↔ (⊤ : ℕ∞) = ↑n
    simp
  | coe k =>
    change ((↑(k : ℤ) : WithTop ℤ) = ↑(n : ℤ)) ↔ (k : ℕ∞) = ↑n
    rw [WithTop.coe_inj, ENat.natCast_inj, Int.ofNat_inj]

theorem dim_eq_top_iff [Nonempty X] : Dim X = ⊤ ↔ ¬ ∃ n, DimLE X n := by
  rw [dim_nonempty]
  refine Iff.trans ?_ (coveringDimension_eq_top_iff X)
  cases coveringDimension X using ENat.recTopCoe with
  | top => exact iff_of_true rfl rfl
  | coe k =>
    change (↑(k : ℤ) : WithTop ℤ) = ⊤ ↔ (k : ℕ∞) = ⊤
    exact iff_of_false WithTop.coe_ne_top (ENat.natCast_ne_top k)

theorem dimLE_iff_finite_refinements (n : ℕ) :
    DimLE X n ↔ ∀ (ι : Type v) (U : ι → Set X), OpenCover U →
      ∃ (m : ℕ) (V : Fin m → Set X), OpenCover V ∧ Refines V U ∧ OrderLE V (n + 1) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    refine iff_of_true (empty_test X n) ?_
    intro ι U hU
    exact ⟨0, Fin.elim0, ⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, isEmptyElim⟩
  | inr h =>
    rw [dimLE_iff, coveringDimensionLE_iff_openCovers.{u,v}]
    constructor
    · intro H ι U ho
      obtain ⟨m,V,hc,hr,hm⟩ := H ι (fun i => ⟨U i, ho.2 i⟩) ho.1
      exact ⟨m, fun j => V j, ⟨hc, fun j => (V j).isOpen⟩, hr,
        (orderLE_iff_multiplicity X V _).mpr hm⟩
    · intro H ι U hc
      obtain ⟨m,V,ho,hr,hm⟩ := H ι (fun i => U i) ⟨hc, fun i => (U i).isOpen⟩
      let W : Fin m → Opens X := fun j => ⟨V j, ho.2 j⟩
      exact ⟨m, W, ho.1, hr, (orderLE_iff_multiplicity X W _).mp hm⟩

theorem dimLE_iff_refinements (n : ℕ) :
    DimLE X n ↔ ∀ (ι : Type v) (U : ι → Set X), OpenCover U →
      ∃ (κ : Type w) (V : κ → Set X), OpenCover V ∧ Refines V U ∧ OrderLE V (n + 1) := by
  rw [dimLE_iff_finite_refinements.{u,v}]
  constructor
  · intro H ι U ho
    obtain ⟨m,V,hv,hr,hm⟩ := H ι U ho
    let e : ULift.{w} (Fin m) ≃ Fin m := Equiv.ulift
    refine ⟨_, V ∘ e, ⟨?_, fun j => hv.2 (e j)⟩, fun j => hr (e j),
      hm.comp_embedding e.toEmbedding⟩
    intro x
    obtain ⟨i,hi⟩ := hv.1 x
    exact ⟨⟨i⟩, hi⟩
  · intro H ι U ho
    obtain ⟨κ,V,hv,hr,hm⟩ := H ι U ho
    obtain ⟨s,hs⟩ := Covers.finite_subcover isCompact_univ V hv
    -- Restrict the index type injectively, retaining multiplicities even for repeated sets.
    let e : Fin s.card ↪ κ :=
      s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    refine ⟨_, V ∘ e, ⟨?_, fun j => hv.2 (e j)⟩, fun j => hr (e j), hm.comp_embedding e⟩
    intro x
    obtain ⟨i,hi,hx⟩ := hs x
    refine ⟨s.equivFin ⟨i,hi⟩, ?_⟩
    change x ∈ V (s.equivFin.symm (s.equivFin ⟨i,hi⟩)).val
    simpa using hx

end PC2D1.TOP01.DimTest
