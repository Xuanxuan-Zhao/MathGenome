import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.DimTest

namespace PC2D1.TOP01.G2_1
open TopologicalSpace
universe u v w z

abbrev IsCover {X : Type u} {ι : Type v} (U : ι → Set X) := Covers.IsCover U
abbrev OpenCover {X : Type u} {ι : Type v} [TopologicalSpace X] (U : ι → Set X) :=
  Covers.OpenCover U
abbrev Refines {X : Type u} {ι : Type v} {κ : Type w} (V : κ → Set X) (U : ι → Set X) :=
  Covers.Refines V U
abbrev OrderLE {X : Type u} {ι : Type v} (U : ι → Set X) (r : ℕ) := Covers.OrderLE U r
abbrev DimLE (X : Type u) [TopologicalSpace X] (n : ℕ) := DimValue.DimLE X n
noncomputable abbrev Dim (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [CompactSpace X] := DimValue.Dim X

theorem dim_empty :
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [IsEmpty X],
    Dim X = ((-1 : ℤ) : WithTop ℤ) :=
  @DimValue.dim_empty

theorem dim_nonempty :
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X],
    Dim X = WithTop.map Int.ofNat (JointGeometry.coveringDimension X) :=
  @DimValue.dim_nonempty

theorem dimLE_iff :
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ), DimLE X n ↔ JointGeometry.coveringDimensionLE X n :=
  @DimValue.dimLE_iff

theorem orderLE_iff_multiplicity :
  ∀ (X : Type u) [TopologicalSpace X] {ι : Type v} [Fintype ι] (U : ι → Opens X) (r : ℕ),
    Covers.OrderLE (fun i => (U i : Set X)) r ↔
      ∀ x, JointGeometry.openCoverMultiplicity X U x ≤ r :=
  @DimValue.orderLE_iff_multiplicity

theorem dim_le_iff :
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] (n : ℕ),
    Dim X ≤ ((n : ℤ) : WithTop ℤ) ↔ DimLE X n :=
  @DimTest.dim_le_iff

theorem dimLE_iff_finite_refinements :
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] (n : ℕ),
    DimLE X n ↔ ∀ (ι : Type v) (U : ι → Set X), OpenCover U →
      ∃ (m : ℕ) (V : Fin m → Set X), OpenCover V ∧ Refines V U ∧ OrderLE V (n + 1) :=
  @DimTest.dimLE_iff_finite_refinements

theorem dimLE_iff_refinements :
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] (n : ℕ),
    DimLE X n ↔ ∀ (ι : Type v) (U : ι → Set X), OpenCover U →
      ∃ (κ : Type w) (V : κ → Set X), OpenCover V ∧ Refines V U ∧ OrderLE V (n + 1) :=
  @DimTest.dimLE_iff_refinements

theorem dim_eq_iff_isLeast :
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ), Dim X = ((n : ℤ) : WithTop ℤ) ↔ IsLeast {k | DimLE X k} n :=
  @DimTest.dim_eq_iff_isLeast

theorem dim_eq_top_iff :
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X],
    Dim X = ⊤ ↔ ¬ ∃ n, DimLE X n :=
  @DimTest.dim_eq_top_iff

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem pullback_refinement (e : X ≃ₜ Y) {ι : Type w} {κ : Type z}
    (U : ι → Set Y) (V : κ → Set Y) (hv : OpenCover V) (hr : Refines V U) :
    OpenCover (fun j => e ⁻¹' V j) ∧
    Refines (fun j => e ⁻¹' V j) (fun i => e ⁻¹' U i) ∧
    ∀ r, OrderLE (fun j => e ⁻¹' V j) r ↔ OrderLE V r := by
  refine ⟨⟨fun x => hv.1 (e x), fun j => (hv.2 j).preimage e.continuous⟩, ?_, ?_⟩
  · intro j
    obtain ⟨i, hi⟩ := hr j
    exact ⟨i, Set.preimage_mono hi⟩
  · intro r
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := e.surjective y
      exact h x
    · exact fun h x => h (e x)

variable [MetrizableSpace X] [CompactSpace X] [MetrizableSpace Y] [CompactSpace Y]

private theorem transfer (e : X ≃ₜ Y) (n : ℕ) (h : DimLE X n) : DimLE Y n := by
  apply (dimLE_iff_finite_refinements.{v,0} Y n).mpr
  intro ι U hu
  let W := fun i => e ⁻¹' U i
  have hw : OpenCover W := ⟨fun x => hu.1 (e x), fun i => (hu.2 i).preimage e.continuous⟩
  obtain ⟨m,V,hv,hr,hm⟩ := (dimLE_iff_finite_refinements.{u,0} X n).mp h ι W hw
  obtain ⟨ho,hs,ht⟩ := pullback_refinement e.symm W V hv hr
  refine ⟨m, _, ho, ?_, (ht _).mpr hm⟩
  intro j
  obtain ⟨i,hi⟩ := hs j
  refine ⟨i, fun y hy => ?_⟩
  have : e (e.symm y) ∈ U i := hi hy
  simpa using this

theorem dimLE_homeomorph (e : X ≃ₜ Y) (n : ℕ) : DimLE X n ↔ DimLE Y n :=
  ⟨transfer e n, transfer e.symm n⟩

theorem dim_homeomorph (e : X ≃ₜ Y) : Dim X = Dim Y := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
    let : IsEmpty Y := ⟨fun y => isEmptyElim (e.symm y)⟩
    exact (dim_empty X).trans (dim_empty Y).symm
  | inr h =>
    let : Nonempty Y := h.map e
    by_cases H : ∃ n, DimLE X n
    · have hx : IsLeast {k | DimLE X k} (Nat.find H) :=
        ⟨Nat.find_spec H, fun _ hk => Nat.find_min' H hk⟩
      have he : {k | DimLE X k} = {k | DimLE Y k} := Set.ext (dimLE_homeomorph e)
      refine ((dim_eq_iff_isLeast X _).mpr hx).trans ((dim_eq_iff_isLeast Y _).mpr ?_).symm
      rwa [← he]
    · refine ((dim_eq_top_iff X).mpr H).trans ((dim_eq_top_iff Y).mpr ?_).symm
      rintro ⟨n, hn⟩
      exact H ⟨n, (dimLE_homeomorph e n).mpr hn⟩

theorem dim_lt_top_iff (X : Type u) [TopologicalSpace X] [MetrizableSpace X]
    [CompactSpace X] : Dim X < ⊤ ↔ ∃ n, DimLE X n := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    rw [dim_empty]
    refine iff_of_true (WithTop.coe_lt_top _) ⟨0, (dim_le_iff X 0).mp ?_⟩
    rw [dim_empty, WithTop.coe_le_coe]
    omega
  | inr h => rw [lt_top_iff_ne_top, ne_eq, dim_eq_top_iff, not_not]

end PC2D1.TOP01.G2_1
