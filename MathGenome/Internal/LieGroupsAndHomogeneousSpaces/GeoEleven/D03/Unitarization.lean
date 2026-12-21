import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.Unitarization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.InvariantHermitian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.SmoothRepresentation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open scoped ContDiff Manifold
open AN06.Groups

namespace GeoEleven.D03.Unitarization

open Specs.GeoEleven.D03.Unitarization

section Splitting

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : Representation ℂ G V)

private theorem invariant_orthogonal (S : Submodule ℂ V)
    (hS : Invariant ρ S)
    (hρ : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) :
    Invariant ρ Sᗮ := by
  intro g x hx y hy
  have h : ρ g (ρ g⁻¹ y) = y := by
    change (ρ g * ρ g⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  change inner ℂ y (ρ g x) = 0
  calc
    _ = inner ℂ (ρ g (ρ g⁻¹ y)) (ρ g x) := by rw [h]
    _ = inner ℂ (ρ g⁻¹ y) x := hρ g _ _
    _ = 0 := hx (ρ g⁻¹ y) (hS g⁻¹ hy)

variable [FiniteDimensional ℂ V]

private theorem orthogonal_summands
    (hρ : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) :
    ∀ P : Submodule ℂ V, Invariant ρ P →
      ∃ D : Finset (Submodule ℂ V),
        (∀ S ∈ D, IrreducibleSubspace ρ S) ∧
        (∀ S ∈ D, ∀ T ∈ D, S ≠ T → ∀ x ∈ S, ∀ y ∈ T, inner ℂ x y = 0) ∧
        (⨆ S : D, S.val) = P := by
  classical
  let wf := (measure fun S : Submodule ℂ V => Module.finrank ℂ S).wf
  intro P
  induction P using wf.induction with
  | h P ih =>
    intro hP
    by_cases hP₀ : P = ⊥
    · refine ⟨∅, by simp, by simp, ?_⟩
      simp [hP₀]
    let candidates : Set (Submodule ℂ V) := { S | S ≤ P ∧ Invariant ρ S ∧ S ≠ ⊥ }
    obtain ⟨S, ⟨hSP, hS, hS₀⟩, hmin⟩ :=
      wf.has_min candidates ⟨P, le_rfl, hP, hP₀⟩
    have hirr : IrreducibleSubspace ρ S := by
      refine ⟨hS, hS₀, fun T hTS hT => ?_⟩
      by_cases hT₀ : T = ⊥
      · exact Or.inl hT₀
      · exact Or.inr (hTS.eq_of_not_lt fun hlt =>
          hmin T ⟨hTS.trans hSP, hT, hT₀⟩ (Submodule.finrank_lt_finrank_of_lt hlt))
    let Q := Sᗮ ⊓ P
    have hQ : Invariant ρ Q := fun g _ hx => ⟨invariant_orthogonal ρ S hS hρ g hx.1, hP g hx.2⟩
    have hSQ : S ⊔ Q = P := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hSP
    have hnotle : ¬ S ≤ Q := by
      intro hle
      apply hS₀
      exact le_antisymm ((le_inf le_rfl (hle.trans inf_le_left)).trans
        (le_of_eq S.inf_orthogonal_eq_bot)) bot_le
    have hlt : Q < P := lt_of_le_not_ge inf_le_right (fun hle => hnotle (hSP.trans hle))
    obtain ⟨D, hD, horth, hspan⟩ := ih Q (Submodule.finrank_lt_finrank_of_lt hlt) hQ
    have hDQ (T : Submodule ℂ V) (hT : T ∈ D) : T ≤ Q :=
      (le_iSup (fun W : D => W.val) ⟨T, hT⟩).trans_eq hspan
    refine ⟨insert S D, ?_, ?_, ?_⟩
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact hirr
      · exact hD T hT
    · intro T hT U hU hne x hx y hy
      rcases Finset.mem_insert.mp hT with hTS | hTD
      · rcases Finset.mem_insert.mp hU with hUS | hUD
        · exact (hne (hTS.trans hUS.symm)).elim
        · exact Submodule.inner_right_of_mem_orthogonal (hTS ▸ hx) ((hDQ U hUD hy).1)
      · rcases Finset.mem_insert.mp hU with hUS | hUD
        · exact Submodule.inner_left_of_mem_orthogonal (hUS ▸ hy) ((hDQ T hTD hx).1)
        · exact horth T hTD U hUD hne x hx y hy
    · rw [iSup_subtype] at hspan ⊢
      change (⨆ T ∈ ((insert S D : Finset (Submodule ℂ V)) : Set (Submodule ℂ V)), T) = P
      change (⨆ T ∈ (D : Set (Submodule ℂ V)), T) = Q at hspan
      rw [Finset.coe_insert, iSup_insert, hspan]
      exact hSQ

end Splitting

theorem invariantFormSplitting : invariantFormSplittingType := by
  intro G V _ _ _ _ ρ c hρ
  let : InnerProductSpace.Core ℂ V := c
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  obtain ⟨D, hD, ho, hspan⟩ := orthogonal_summands ρ hρ ⊤ (fun _ _ _ => Submodule.mem_top)
  have hfamily : OrthogonalFamily ℂ (fun S : D => ↥S.val) (fun S => S.val.subtypeₗᵢ) := by
    intro S T hne x y
    exact ho S.val S.property T.val T.property (fun he => hne (Subtype.ext he))
      x.val x.property y.val y.property
  exact ⟨D, hD, ho, hfamily.independent, hspan⟩

theorem averagedUnitarySplitting : averagedUnitarySplittingType := by
  intro G _ _ _ _ _ V _ _ _ _ _ _ _ ρ b
  obtain ⟨c, hc, hinv, _⟩ := InvariantHermitian.averagedForm ρ b
  obtain ⟨e, σ, he, hσ⟩ := InvariantHermitian.unitarizedCoordinates ρ b
  have hinv' (g : G) (x y : V) : c.inner (ρ g x) (ρ g y) = c.inner x y :=
    hinv g y x
  exact ⟨c, e, σ, hc, fun x y => (he x y).trans (hc x y).symm, hσ, hinv',
    invariantFormSplitting ρ.toRepresentation c hinv'⟩

private theorem nonempty_hermitianForm (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : Nonempty (InnerProductSpace.Core ℂ V) := by
  let b := Module.finBasis ℂ V
  let e : V ≃ₗ[ℂ] RepresentationSpace (Module.finrank ℂ V) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm
  refine ⟨?_⟩
  exact
    { inner := fun x y => inner ℂ (e x) (e y)
      conj_inner_symm := fun x y => inner_conj_symm (e x) (e y)
      re_inner_nonneg := fun x => inner_self_nonneg
      add_left := fun x y z => by rw [map_add, inner_add_left]
      smul_left := fun x y a => by rw [map_smul, inner_smul_left]
      definite := fun x hx => e.map_eq_zero_iff.mp (inner_self_eq_zero.mp hx) }

theorem unitarization : unitarizationType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ V _ _ _ _ _ _ _ ρ
  refine ⟨fun b => ⟨matrixRepresentation_smooth b ρ, representationAction_smooth b ρ⟩, ?_⟩
  let := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
  obtain ⟨b⟩ := nonempty_hermitianForm V
  exact ⟨b, averagedUnitarySplitting ρ b⟩

theorem closedSubgroupUnitarization : closedSubgroupUnitarizationType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ H hH
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let : SecondCountableTopology H := by
    change SecondCountableTopology (↥(H : Set G))
    infer_instance
  obtain ⟨L, _, c, m, g, he, _, _, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) H hH
  let A : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace A H := c
  let : IsManifold 𝓘(ℝ, A) ∞ H := m
  let : LieGroup 𝓘(ℝ, A) ∞ H := g
  exact ⟨A, c, m, g, he, fun ρ => unitarization (E := A) ρ⟩

end GeoEleven.D03.Unitarization
