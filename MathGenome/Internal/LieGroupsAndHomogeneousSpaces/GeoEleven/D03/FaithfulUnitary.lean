import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.FaithfulUnitary
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.IrrepSeparates
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.NoSmallSubgroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.IsometryMatrices
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.AutomaticSmoothness
import Mathlib.Topology.Homeomorph.Lemmas

open Set Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace GeoEleven.D03

open AN06.Groups
open Specs.GeoEleven.MatrixModels Specs.GeoEleven.IsometryMatrices
open Specs.GeoEleven.D03.FaithfulUnitary

private noncomputable def blockSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) {n : ℕ} (e : (Σ i, Fin (d i)) ≃ Fin n) :
    (∀ i, Matrix.unitaryGroup (Fin (d i)) ℂ) →* Matrix.unitaryGroup (Fin n) ℂ := by
  let b : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →+* _ :=
    Matrix.blockDiagonal'RingHom (fun i => Fin (d i)) ℂ
  let r := Matrix.reindexAlgEquiv ℂ ℂ e
  let f : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →⋆* Matrix (Fin n) (Fin n) ℂ :=
    { (r.toRingHom.comp b).toMonoidHom with
      map_star' := by
        intro M
        change r (b (star M)) = star (r (b M))
        ext i j
        change Matrix.blockDiagonal' (fun k => (M k)ᴴ) (e.symm i) (e.symm j) =
          star (Matrix.blockDiagonal' M (e.symm j) (e.symm i))
        rw [← Matrix.blockDiagonal'_conjTranspose]
        rfl }
  exact (Unitary.map f).toMonoidHom.comp
    { toFun := fun M => ⟨fun i => (M i).val,
        ⟨funext fun i => (M i).property.1, funext fun i => (M i).property.2⟩⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }

private theorem blockSum_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {n : ℕ} (e : (Σ i, Fin (d i)) ≃ Fin n)
    (M : ∀ i, Matrix.unitaryGroup (Fin (d i)) ℂ) (i j : Fin n) :
    (blockSum d e M).val i j =
      Matrix.blockDiagonal' (fun k => (M k).val) (e.symm i) (e.symm j) := rfl

private theorem blockSum_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {n : ℕ} (e : (Σ i, Fin (d i)) ≃ Fin n) :
    Function.Injective (blockSum d e) := by
  intro M N h
  funext k
  apply Subtype.ext
  ext i j
  have he := congrArg (fun A : Matrix.unitaryGroup (Fin n) ℂ =>
    A.val (e ⟨k, i⟩) (e ⟨k, j⟩)) h
  simpa only [blockSum_apply, Equiv.symm_apply_apply, blockDiagonal'_apply_eq] using he

private theorem blockSum_continuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} {n : ℕ} (e : (Σ i, Fin (d i)) ≃ Fin n)
    {G : Type*} [TopologicalSpace G] (f : ∀ i, G → Matrix.unitaryGroup (Fin (d i)) ℂ)
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun g => blockSum d e (fun i => f i g)) := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun g => Matrix.blockDiagonal' (fun k => (f k g).val)
    (e.symm i) (e.symm j))
  exact (continuous_pi fun k => (hf k).subtype_val).matrix_blockDiagonal'.matrix_elem _ _

private theorem exists_faithful_matrix {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [CompactSpace G]
    [LieGroup 𝓘(ℝ, E) ∞ G] :
    ∃ n : ℕ, 0 < n ∧ ∃ π : MatrixRepresentation G n, Function.Injective π := by
  classical
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  obtain ⟨U, hU, hOne, hSmall⟩ := exists_open_noSmallSubgroups (E := E) (G := G)
  have hsep (x : (Uᶜ : Set G)) :
      ∃ p : IrreducibleMatrixModel G, p.representation x ≠ 1 := by
    have hx : (x : G) ≠ 1 := fun h => x.property (h ▸ hOne)
    simpa only [map_one] using (irreducibleMatrixSeparatesPoints hx)
  choose p hp using hsep
  let V (x : (Uᶜ : Set G)) : Set G := {g | (p x).representation g ≠ 1}
  have hOpen (x) : IsOpen (V x) :=
    isClosed_singleton.isOpen_compl.preimage (p x).representation.continuous
  have hCover : Uᶜ ⊆ ⋃ x, V x :=
    fun g hg => mem_iUnion.mpr ⟨⟨g, hg⟩, hp ⟨g, hg⟩⟩
  obtain ⟨s, hs⟩ := hU.isClosed_compl.isCompact.elim_finite_subcover V hOpen hCover
  -- Include a trivial line, so the construction also works with an empty subcover.
  let d : Option ↥s → ℕ := fun i => i.elim 1 (fun k => (p k.val).dim)
  let q : (i : Option ↥s) → G →* Matrix.unitaryGroup (Fin (d i)) ℂ
    | none => 1
    | some i => (p i.val).representation.toMonoidHom
  have hq (i : Option ↥s) : Continuous (q i) := by
    cases i with
    | none => exact continuous_const
    | some i => exact (p i.val).representation.continuous
  let n := Fintype.card (Σ i, Fin (d i))
  let e : (Σ i, Fin (d i)) ≃ Fin n := Fintype.equivFin _
  let : Nonempty (Σ i, Fin (d i)) := ⟨⟨none, ⟨0, Nat.zero_lt_succ 0⟩⟩⟩
  let f := (blockSum d e).comp (MonoidHom.pi q)
  have hker : f.ker = ⊥ := by
    apply hSmall
    intro g hg
    by_contra hgU
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hs hgU)
    obtain ⟨hxs, hxV⟩ := mem_iUnion.mp hx
    have heq : f g = f 1 := (MonoidHom.mem_ker.mp hg).trans (map_one f).symm
    have hk := congrFun (blockSum_injective e heq) (some (⟨x, hxs⟩ : ↥s))
    exact hxV (hk.trans (map_one (p x).representation))
  exact ⟨n, Fintype.card_pos, ⟨f, blockSum_continuous e (fun i => q i) hq⟩,
    f.ker_eq_bot_iff.mp hker⟩

set_option backward.isDefEq.respectTransparency false in
theorem faithfulUnitary : faithfulUnitaryType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨n, hn, π, hπ⟩ := exists_faithful_matrix (E := E) (G := G)
  let R := Matrix (Fin n) (Fin n) ℂ
  let A := IsometryModel R
  let U := UValue n
  let j : Matrix.unitaryGroup (Fin n) ℂ ≃* U := unitarySubgroupUnitsEquiv.symm
  let ρ : G →* U := j.toMonoidHom.comp π.toMonoidHom
  have hρ : Function.Injective ρ := j.injective.comp hπ
  let : CompleteSpace R := FiniteDimensional.complete ℂ R
  let valEmb := (Units.isOpenEmbedding_val (R := R)).isEmbedding
  let : T2Space Rˣ := valEmb.t2Space
  let : SecondCountableTopology Rˣ := valEmb.secondCountableTopology
  let : SecondCountableTopology U :=
    (valEmb.comp Topology.IsEmbedding.subtypeVal).secondCountableTopology
  have hcont : Continuous ρ := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    apply valEmb.continuous_iff.mpr
    exact π.continuous.subtype_val
  obtain ⟨c, hslice, hman, _, hlie, _, _⟩ := GeoEleven.IsometryMatrices.isometryMatricesGeometry n ℂ
  let : ChartedSpace A U := c
  let : IsManifold 𝓘(ℝ, A) ∞ U := hman
  let : LieGroup 𝓘(ℝ, A) ∞ U := hlie
  have hsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ ρ :=
    continuousHomomorphism_smooth ρ hcont
  have hclosed : IsClosed (ρ.range : Set U) := (isCompact_range hcont).isClosed
  obtain ⟨L, _, b, hman', hlie', hemb', _, _, _⟩ :=
    closedSubgroup.{0, 0, 0, 0, 0} (E := A) ρ.range hclosed
  let := b
  let := hman'
  let := hlie'
  let : SecondCountableTopology ρ.range := hemb'.2.secondCountableTopology
  let a := MonoidHom.ofInjective hρ
  have ha : Continuous a := hcont.subtype_mk _
  refine ⟨n, hn, c, hslice, hman, hlie, ρ, hρ, hsmooth, hclosed,
    L.toSubmodule, b, hman', hlie', hemb', a, fun _ => rfl, ?_, ?_⟩
  · exact continuousHomomorphism_smooth a.toMonoidHom ha
  · exact continuousHomomorphism_smooth a.symm.toMonoidHom
      (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := a.toEquiv) ha)

end GeoEleven.D03
