import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeGrids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPolarizeTags

open scoped BigOperators

namespace LocalUniformity.InvPolarizeGrids

open InvPolySpec InvMultidegreeDataSpec InvPolarizeSpec InvPolarizeTagsSpec GradedSpec
open InvPolarizeGridsSpec InvSizeSpec Classical

noncomputable section

universe u v w z

section CoordinateBounds

open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
open private q_le_q q_mul_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

private theorem height_norm {x H : ℝ} (h : RationalEntryHeightAtMost x H) : ‖x‖ ≤ H := by
  obtain ⟨a, rfl, ha⟩ := h
  exact (rational_norm_le_height a).trans ha

private theorem power_le_Q (A : ℝ) (c : ℕ) : A ^ c ≤ Q A c :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem coordinateBound_of_columns : coordinateBoundOfColumnsStatement.{u,v,w,z} := by
  intro E F _ _ _ _ ι κ _ _ b a f H hH h x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  change ‖a.repr (f x) j‖ ≤ _
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, ‖b.equivFun x‖ * H := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm (b.equivFun x) i) (h i j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc, mul_comm, mul_left_comm]

end CoordinateBounds

section GridRealizations

open InvGridSpec GridsSpec
open private TaggedRealization TaggedRealization.group TaggedRealization.ordinary
  TaggedRealization.coordinates TaggedRealization.bracket_mem TaggedRealization.nilpotent
  taggedRealization referenceBasis reference_height
  reference_group_grid packedDim rational_reference_filtration cutoffMonotone
  count_weaken card_control one_le_Q packed_repr from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private q_le_q q_mul_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

variable {N : NilpotentLieGroup.{u,v}}

private theorem reference_data {r : ℕ} {D : DegreeSet r} {J : Filtration N D}
    {S : Set (Fin r → ℕ)} (R : TaggedRealization J S) (b : ComponentBases J)
    (B : AdaptedIntegralBasis M d) {A : ℝ} {c C : ℕ}
    (hA : 2 ≤ A) (hc : c ≤ C) (hb : IsControlledBasis b B A c) :
    ControlledCount A C (packedDim b S) ∧
    (∀ i j l, RationalEntryHeightAtMost
      ((referenceBasis R b).repr ⁅referenceBasis R b i, referenceBasis R b j⁆ l) (Q A C)) ∧
    RationalFiltration (referenceBasis R b) (TaggedRealization.ordinary R) (Q A C) := by
  refine ⟨count_weaken hA hc (card_control hb.1 (Graded.packed_card b S)), ?_, ?_⟩
  · intro i j l
    obtain ⟨x, hx, hh⟩ := reference_height R b B hA hb i j l
    exact ⟨x, hx, hh.trans (q_le_q hA hc)⟩
  · exact rational_reference_filtration R b (one_le_Q hA C)

open private reference_apply reference_support_span controlled_reference_span
  TaggedRealization.ordinary_mem ComponentIndex height_weaken from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

set_option maxHeartbeats 1200000 in
/-- Keep the two rational coordinate comparisons when adapting the basis of an
exact exponential grid. -/
private theorem grid_with_coordinates {r : ℕ} {D : DegreeSet r} {J : Filtration N D}
    {S : Set (Fin r → ℕ)} (R : TaggedRealization J S) (b : ComponentBases J)
    (q s C E : ℕ) (A : ℝ)
    (hadapt : ∀ (P : NilpotentLieGroup.{0,0}) (m : ℕ)
        (b₀ : Module.Basis (Fin m) ℝ P.Algebra) (F : FilteredLieGroup P D.bound)
        (q : ℕ) (Γ : Subgroup P.G),
      P.lowerCentral (s+1) = ⊥ → ControlledCount A C m → 0 < q → (q : ℝ) ≤ Q A C →
      (∀ i j l, RationalEntryHeightAtMost (b₀.repr ⁅b₀ i,b₀ j⁆ l) (Q A C)) →
      RationalFiltration b₀ F (Q A C) →
      (Γ : Set P.G) = expCoords b₀ '' Grid m q →
      ∃ (Y : FilteredNilmanifold P D.bound) (B : AdaptedIntegralBasis Y m),
        Y.lattice = Γ ∧ (∀ i, Y.layer i = F.layer i) ∧
        B.structureConstantsHeightAtMost (Q A E) ∧
        (∀ i j, RationalEntryHeightAtMost (b₀.repr (B.basis i) j) (Q A E)) ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (b₀ i) j) (Q A E)))
    (hs : D.bound ≤ s) (hd : ControlledCount A C (packedDim b S))
    (hq : 0 < q) (hqC : (q : ℝ) ≤ Q A C) (hA : 2 ≤ A)
    (hb : ∀ i j l, RationalEntryHeightAtMost
      ((referenceBasis R b).repr ⁅referenceBasis R b i, referenceBasis R b j⁆ l) (Q A C))
    (Γ : Subgroup (TaggedRealization.group R).G)
    (hΓ : (Γ : Set (TaggedRealization.group R).G) =
      expCoords (referenceBasis R b) '' Grid (packedDim b S) q) :
    ∃ (Y : FilteredNilmanifold (TaggedRealization.group R) D.bound)
      (B : AdaptedIntegralBasis Y (packedDim b S)) (F : Filtration (TaggedRealization.group R) D),
      ControlledFiltration B A (max C E) F ∧
      (∀ x : supported J S, (TaggedRealization.group R).exp (TaggedRealization.coordinates R x) ∈ Y.lattice ↔ x.val ∈ grid b q) ∧
      (∀ i (x : supported J S), TaggedRealization.coordinates R x ∈ Y.lieLayer i ↔ x.val ∈ ordinaryTail J i) ∧
      (∀ α (x : supported J S), TaggedRealization.coordinates R x ∈ F.layer α ↔
        if α ∈ D.indices then x.val ∈ tail J α else x = 0) ∧
      (∀ i j, RationalEntryHeightAtMost ((referenceBasis R b).repr (B.basis i) j) (Q A E)) ∧
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (referenceBasis R b i) j) (Q A E)) := by
  have hrat := rational_reference_filtration R b (one_le_Q hA C)
  obtain ⟨Y, B, hY, hOrd, hConst, hforward, hreverse⟩ :=
    hadapt _ _ (referenceBasis R b) (TaggedRealization.ordinary R) q Γ
      (cutoffMonotone (TaggedRealization.nilpotent R) hs) hd hq hqC hb hrat hΓ
  obtain ⟨F, hF⟩ := Graded.realizedMultifiltration S (TaggedRealization.coordinates R)
    (TaggedRealization.bracket_mem R)
  have hc := q_le_q hA (le_max_right C E)
  have hdim := count_weaken hA (le_max_left C E) hd
  refine ⟨Y, B, F, ⟨hdim, fun i j k => height_weaken (hConst i j k) hc, ?_⟩,
    ?_, ?_, hF, hforward, hreverse⟩
  · intro α hα
    let I : Set (Fin (packedDim b S)) :=
      {j | α ≤ index ((Fintype.equivFin (ComponentIndex b S)).symm j).1.val}
    have he : F.layer α = Submodule.span ℝ (referenceBasis R b '' I) := by
      have hspan := reference_support_span R b (Set.Ici α)
      change ((tail J α).comap (supported J S).subtype).map
        (TaggedRealization.coordinates R).toLinearMap = _ at hspan
      change _ = Submodule.span ℝ (referenceBasis R b '' I) at hspan
      rw [← hspan]
      ext z
      obtain ⟨x, rfl⟩ := (TaggedRealization.coordinates R).surjective z
      rw [hF α x, ite_eq_left hα, Submodule.mem_map_equiv,
        (TaggedRealization.coordinates R).symm_apply_apply]
      rfl
    rw [he]
    exact controlled_reference_span (referenceBasis R b) B.basis I hdim
      (fun i j => height_weaken (hreverse i j) hc)
  · intro x
    rw [hY]
    change _ ∈ (Γ : Set (TaggedRealization.group R).G) ↔ _
    rw [hΓ, reference_group_grid]
  · intro i x
    change (TaggedRealization.group R).exp (TaggedRealization.coordinates R x) ∈ Y.layer i ↔ _
    rw [hOrd]
    exact TaggedRealization.ordinary_mem R i x

private theorem gridBasis_eq_packed {N : NilpotentLieGroup.{u,v}} {r : ℕ}
    {D : DegreeSet r} {L : Filtration N D} {b : ComponentBases L}
    {q : ℕ} {S : Set (Fin r → ℕ)} (P : GridModel b q S) :
    gridBasis P = (Graded.packedBasis b S).map P.coordinates := by
  ext j
  apply (gridBasis P).equivFun.injective
  funext i
  rw [Module.Basis.equivFun_self]
  rw [gridBasis_equivFun_apply]
  symm
  change (b.basis i.1.val).repr ((P.coordinates.symm
    (P.coordinates (Graded.packedBasis b S j))).val i.1.val) i.2 = _
  rw [P.coordinates.symm_apply_apply, ← packed_repr b S, Module.Basis.repr_self_apply]

theorem packed_basis_control : packedBasisControlStatement.{u,v} := by
  intro N r D J S b q P a ha A C E hA hd hdR hf hr
  have hh : a = (gridBasis P).reindex (Fintype.equivFin _) := by
    ext i
    obtain ⟨j, rfl⟩ := (Fintype.equivFin (ComponentIndex b S)).surjective i
    rw [ha]
    simp
  have hf' : ∀ i j, ‖(gridBasis P).repr (P.basis.basis i) j‖ ≤ Q A E := by
    intro i j
    have hfij := height_norm (hf i (Fintype.equivFin _ j))
    simpa [hh] using hfij
  have hr' : ∀ i j, ‖P.basis.basis.repr (gridBasis P i) j‖ ≤ Q A E := by
    intro i j
    simpa [ha] using height_norm (hr (Fintype.equivFin _ i) j)
  have hQR : (packedDim b S : ℝ) ≤ Q A C := hdR.trans (power_le_Q A C)
  have hQP : (Fintype.card (Fin P.dim) : ℝ) ≤ Q A C := by
    rw [Fintype.card_fin]
    exact hd.trans (power_le_Q A C)
  have hQ : 0 ≤ Q A E := Real.exp_nonneg _
  constructor
  · have h := coordinateBound_of_columns P.basis.basis (gridBasis P) LinearMap.id
      hQ hf'
    intro x
    exact (h x).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hQP hQ).trans (q_mul_q hA C E)) (norm_nonneg _))
  · have h := coordinateBound_of_columns (gridBasis P) P.basis.basis LinearMap.id
      hQ hr'
    intro x
    exact (h x).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hQR hQ).trans (q_mul_q hA C E)) (norm_nonneg _))

theorem compatible_slot_period : compatibleSlotPeriodStatement.{u,v} := by
  intro t k c
  obtain ⟨E, hE⟩ := InvGrid.divisibility.{0,0,0,0} (t + 1) (t + 1) c
  let H := max c E + 1
  obtain ⟨J, hJ⟩ := InvGrid.adaptedGrid.{0,0} (t + 1) (t + 1) H
  refine ⟨max H J, ?_⟩
  intro N d M L B A b r hA hb hr hrQ
  let R := taggedRealization b (squareFree t)
  obtain ⟨hd, hbr, _⟩ := reference_data R b B hA le_rfl hb
  let targets : Fin 0 → LatticeTarget (N := (TaggedRealization.group R)) (t + 1) := Fin.elim0
  have hcount0 : ControlledCount A c 0 := by
    unfold ControlledCount power
    simp only [Nat.cast_zero]
    exact pow_nonneg (show 0 ≤ A by linarith) c
  obtain ⟨q₀, hq₀, hq₀Q, hgrids⟩ := hE A hA (TaggedRealization.group R) _ 0 (referenceBasis R b)
    targets (TaggedRealization.nilpotent R) hd hcount0 hbr (fun i => Fin.elim0 i)
  let q := r * q₀
  have hq : 0 < q := Nat.mul_pos hr hq₀
  have hqQ : (q : ℝ) ≤ Q A H := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hrQ hq₀Q (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans (q_mul_q hA _ _)
  obtain ⟨Γ, hΓ, _⟩ := hgrids q hq (dvd_mul_left q₀ r)
  obtain ⟨hd', hbr', _⟩ := reference_data R b B hA (show c ≤ H from by omega) hb
  obtain ⟨Y, B', F, hF, hlat, hord, hmulti, hforward, hreverse⟩ :=
    grid_with_coordinates R b q (t + 1) H J A (hJ A hA) le_rfl hd' hq hqQ
      hA hbr' Γ hΓ
  let P : GridModel b q (squareFree t : Set _) :=
    ⟨(TaggedRealization.group R), Y, _, B', F, (TaggedRealization.coordinates R), (TaggedRealization.bracket_mem R), hlat, hord, hmulti⟩
  exact ⟨q, P, hq, hqQ.trans (q_le_q hA (le_max_left _ _)), dvd_mul_right r q₀,
    (TaggedRealization.nilpotent R), hF,
    packed_basis_control b q P (referenceBasis R b)
      (by rw [gridBasis_eq_packed]; exact reference_apply R b) hA hd' hd' hforward hreverse⟩

end GridRealizations

section CoupledLift

open private mem_supported project_apply from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

open InvGridSpec GridsSpec
open private TaggedRealization TaggedRealization.group TaggedRealization.ordinary
  TaggedRealization.coordinates TaggedRealization.bracket_mem TaggedRealization.nilpotent
  taggedRealization referenceBasis reference_height reference_apply
  reference_group_grid packedDim cutoffMonotone one_le_Q ComponentIndex from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private q_le_q q_mul_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti

set_option maxHeartbeats 4000000 in
theorem coupled_input_grid : coupledInputGridStatement.{u,v} := by
  intro t k n c
  let s := max n (t + 1)
  obtain ⟨E, hE⟩ := InvGrid.divisibility.{0,0,u,v} s k c
  let H := max c E + 1
  obtain ⟨J, hJ⟩ := InvGrid.adaptedGrid.{0,0} s (t + 1) H
  refine ⟨max H J, ?_⟩
  intro N d M L B A b r hA hL hn hb hr hrQ
  let U := taggedRealization b (⊤ : LowerSet (Fin 2 → ℕ))
  let V := taggedRealization b (properInputTags t)
  let e := Graded.realizedEvaluation (TaggedRealization.coordinates U) (TaggedRealization.bracket_mem U)
  let p := Graded.realizedProjection (properInputTags t) (TaggedRealization.coordinates U) (TaggedRealization.bracket_mem U)
    (TaggedRealization.coordinates V) (TaggedRealization.bracket_mem V)
  have hsU := cutoffMonotone (TaggedRealization.nilpotent U) (le_max_right n (t + 1))
  have hsV := cutoffMonotone (TaggedRealization.nilpotent V) (le_max_right n (t + 1))
  have hsN := cutoffMonotone hn (le_max_left n (t + 1))
  let f := Graded.exponentialMap s s hsU hsN e
  let g := Graded.exponentialMap s s hsU hsV p
  have hf (x : supported L Set.univ) :
      f ((TaggedRealization.group U).exp ((TaggedRealization.coordinates U) x)) = N.exp (evaluate L x.val) := by
    rw [show f _ = _ from Graded.exponentialMap_exp s s hsU hsN e ((TaggedRealization.coordinates U) x)]
    change N.exp (evaluate L ((TaggedRealization.coordinates U).symm ((TaggedRealization.coordinates U) x)).val) = _
    rw [(TaggedRealization.coordinates U).symm_apply_apply]
  have hg (x : supported L Set.univ) :
      g ((TaggedRealization.group U).exp ((TaggedRealization.coordinates U) x)) =
        (TaggedRealization.group V).exp ((TaggedRealization.coordinates V) (Graded.restriction (L := L) (properInputTags t : Set _) x.val)) := by
    rw [show g _ = _ from Graded.exponentialMap_exp s s hsU hsV p ((TaggedRealization.coordinates U) x)]
    change (TaggedRealization.group V).exp ((TaggedRealization.coordinates V) (Graded.restriction (L := L) (properInputTags t : Set _)
      ((TaggedRealization.coordinates U).symm ((TaggedRealization.coordinates U) x)).val)) = _
    rw [(TaggedRealization.coordinates U).symm_apply_apply]
  let target : Fin 1 → LatticeTarget.{0,0,u,v} (N := (TaggedRealization.group U)) k :=
    fun _ => ⟨N, d, M, B, e⟩
  obtain ⟨hd, hbU, _⟩ := reference_data U b B hA le_rfl hb
  have hT (i : Fin 1) : TargetBound (referenceBasis U b) s A c (target i) := by
    refine ⟨hsN, hL.1, hL.2.1, ?_⟩
    intro j l
    obtain ⟨j, rfl⟩ := (Fintype.equivFin (ComponentIndex b Set.univ)).surjective j
    change RationalEntryHeightAtMost (B.basis.repr
      (e (referenceBasis U b (Fintype.equivFin _ j))) l) (Q A c)
    rw [reference_apply]
    change RationalEntryHeightAtMost (B.basis.repr
      (evaluate L ((TaggedRealization.coordinates U).symm ((TaggedRealization.coordinates U) (Graded.packedBasis b Set.univ j))).val) l) (Q A c)
    rw [(TaggedRealization.coordinates U).symm_apply_apply]
    exact Graded.packed_eval_height B b hb Set.univ j l
  have hcount₁ : ControlledCount A c 1 := by
    unfold ControlledCount power
    simp only [Nat.cast_one]
    exact one_le_pow₀ (by linarith)
  obtain ⟨q₀, hq₀, hq₀Q, hgrids⟩ :=
    hE A hA (TaggedRealization.group U) _ _ (referenceBasis U b) target hsU hd hcount₁ hbU hT
  let q := r * q₀
  have hq : 0 < q := Nat.mul_pos hr hq₀
  have hqQ : (q : ℝ) ≤ Q A H := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hrQ hq₀Q (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans (q_mul_q hA _ _)
  obtain ⟨Γ, hΓ, hmaps⟩ := hgrids q hq (dvd_mul_left q₀ r)
  have hgrid (x : supported L Set.univ) :
      (TaggedRealization.group U).exp ((TaggedRealization.coordinates U) x) ∈ Γ ↔ x.val ∈ grid b q := by
    change (TaggedRealization.group U).exp ((TaggedRealization.coordinates U) x) ∈ (Γ : Set (TaggedRealization.group U).G) ↔ _
    rw [hΓ, reference_group_grid]
  -- The proper-tag lattice is the image of the full grid.
  let Λ := Γ.map g
  have hu (x : Model L) : x ∈ supported L Set.univ :=
    mem_supported.mpr (fun a ha => (ha (Set.mem_univ _)).elim)
  have hqg : Function.Surjective g := by
    intro v
    let y := (TaggedRealization.coordinates V).symm ((TaggedRealization.group V).log v)
    have hy : Graded.restriction (L := L) (properInputTags t : Set _) y.val = y :=
      Subtype.ext (Graded.project_of_supported y.property)
    refine ⟨(TaggedRealization.group U).exp ((TaggedRealization.coordinates U) ⟨y.val, hu _⟩), ?_⟩
    rw [hg, hy, (TaggedRealization.coordinates V).apply_symm_apply]
    exact (Bch.diffeomorphism (TaggedRealization.group V)).2.1 v
  have hl (y : supported L (properInputTags t : Set _)) :
      (TaggedRealization.group V).exp ((TaggedRealization.coordinates V) y) ∈ Λ ↔ y.val ∈ grid b q := by
    constructor
    · rintro ⟨x, hx, hxy⟩
      let z := (TaggedRealization.coordinates U).symm ((TaggedRealization.group U).log x)
      have hz : (TaggedRealization.group U).exp ((TaggedRealization.coordinates U) z) = x :=
        (congrArg (TaggedRealization.group U).exp ((TaggedRealization.coordinates U).apply_symm_apply _)).trans ((Bch.diffeomorphism (TaggedRealization.group U)).2.1 x)
      rw [← hz, hg] at hxy
      have hy := (TaggedRealization.coordinates V).injective ((Bch.diffeomorphism (TaggedRealization.group V)).1.injective hxy)
      have hzz := (hgrid z).mp (hz ▸ hx)
      rw [← hy]
      intro a i
      change (∃ m : ℤ, (b.basis a).repr (project L (properInputTags t : Set _) z.val a) i =
        (q : ℝ) * (m : ℝ))
      rw [project_apply]
      split
      · exact hzz a i
      · exact ⟨0, by simp⟩
    · intro hy
      let z : supported L Set.univ := ⟨y.val, hu _⟩
      refine ⟨(TaggedRealization.group U).exp ((TaggedRealization.coordinates U) z), (hgrid z).mpr hy, ?_⟩
      rw [hg]
      exact congrArg (fun z => (TaggedRealization.group V).exp ((TaggedRealization.coordinates V) z))
        (Subtype.ext (Graded.project_of_supported y.property))
  have hl' : (Λ : Set (TaggedRealization.group V).G) = expCoords (referenceBasis V b) '' Grid (packedDim b _) q := by
    ext v
    let y := (TaggedRealization.coordinates V).symm ((TaggedRealization.group V).log v)
    have heq : (TaggedRealization.group V).exp ((TaggedRealization.coordinates V) y) = v :=
      (congrArg (TaggedRealization.group V).exp ((TaggedRealization.coordinates V).apply_symm_apply _)).trans ((Bch.diffeomorphism (TaggedRealization.group V)).2.1 v)
    rw [← heq]
    exact (hl y).trans (reference_group_grid V b q y).symm
  obtain ⟨hdU, hbU', _⟩ := reference_data U b B hA (show c ≤ H from by omega) hb
  obtain ⟨hdV, hbV', _⟩ := reference_data V b B hA (show c ≤ H from by omega) hb
  obtain ⟨Y, BY, FY, hFY, hYlat, hYord, hYmulti, _, _⟩ :=
    grid_with_coordinates U b q s H J A (hJ A hA) (le_max_right _ _) hdU hq hqQ hA
      hbU' Γ hΓ
  obtain ⟨Z, BZ, FZ, hFZ, hZlat, hZord, hZmulti, hZF, hZR⟩ :=
    grid_with_coordinates V b q s H J A (hJ A hA) (le_max_right _ _) hdV hq hqQ hA
      hbV' Λ hl'
  let G : GridModel b q Set.univ := ⟨(TaggedRealization.group U), Y, _, BY, FY, (TaggedRealization.coordinates U), (TaggedRealization.bracket_mem U),
    hYlat, hYord, hYmulti⟩
  let R : GridModel b q (properInputTags t : Set _) :=
    ⟨(TaggedRealization.group V), Z, _, BZ, FZ, (TaggedRealization.coordinates V), (TaggedRealization.bracket_mem V), hZlat, hZord, hZmulti⟩
  have hRpos := packed_basis_control b q R (referenceBasis V b)
    (by rw [gridBasis_eq_packed]; exact reference_apply V b)
    hA hdV hdV hZF hZR
  have hY : Y.lattice = Γ := by
    ext u
    let x := (TaggedRealization.coordinates U).symm ((TaggedRealization.group U).log u)
    have heq : (TaggedRealization.group U).exp ((TaggedRealization.coordinates U) x) = u :=
      (congrArg (TaggedRealization.group U).exp ((TaggedRealization.coordinates U).apply_symm_apply _)).trans ((Bch.diffeomorphism (TaggedRealization.group U)).2.1 u)
    rw [← heq, hYlat, hgrid]
  have hZ : Z.lattice = Λ := by
    ext v
    let y := (TaggedRealization.coordinates V).symm ((TaggedRealization.group V).log v)
    have heq : (TaggedRealization.group V).exp ((TaggedRealization.coordinates V) y) = v :=
      (congrArg (TaggedRealization.group V).exp ((TaggedRealization.coordinates V).apply_symm_apply _)).trans ((Bch.diffeomorphism (TaggedRealization.group V)).2.1 v)
    rw [← heq, hZlat, hl]
  refine ⟨q, G, R, f, g, hq, hqQ.trans (q_le_q hA (le_max_left _ _)), dvd_mul_right r q₀,
    (TaggedRealization.nilpotent U), (TaggedRealization.nilpotent V), hFY, hFZ, hRpos, hf, ?_, ?_, hqg, ?_⟩
  · intro x
    exact ⟨Graded.restriction (L := L) (properInputTags t : Set _) x.val, rfl, hg x⟩
  · intro x hx
    change x ∈ Y.lattice at hx
    rw [hY] at hx
    change x ∈ (Γ : Set (TaggedRealization.group U).G) at hx
    rw [hΓ] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hlog : expCoords (referenceBasis U b) z = (TaggedRealization.group U).exp ((referenceBasis U b).equivFun.symm z) := rfl
    rw [hlog, Graded.exponentialMap_exp]
    exact hmaps 0 z hz
  · change Y.lattice.map g = Z.lattice
    rw [hY, hZ]

end CoupledLift

section Periods

open private ceil_q q_le_q q_mul_q fundamentalRepresentative from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
open private Q_prod_le cast_rat_mul_of_dvd from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open GridsSpec

theorem basis_period : basisPeriodStatement.{u,v} := by
  intro n k c
  obtain ⟨E, hE⟩ := Grids.ambientGrids.{u,v} n k
  obtain ⟨J, hJ⟩ := Grids.budget.2.2 E c (c + 1)
  refine ⟨max J (c + (c + c)) + 1, ?_⟩
  intro N d e M B A w hA hn hd he hB hw
  let H := ⌈Q A c⌉₊
  have hH := (ceil_q hA c).1
  have hB' : ChartSpec.RationalBasis B.basis H := by
    intro i j l
    obtain ⟨x, hx, hh⟩ := hB i j l
    exact ⟨x, hx, hh.trans (Nat.le_ceil _)⟩
  obtain ⟨r₀, outer, hr₀, _, hgrids, _⟩ := hE N d H M B hn hH hB'
  have hrQ : (r₀ : ℝ) ≤ Q A J :=
    (Nat.cast_le.mpr hr₀).trans (hJ A d H hA hH hd (ceil_q hA c).2)
  choose x hx hh using hw
  -- Clear the denominators of the entire family against the same inner grid.
  let D := ∏ p : Fin e × Fin d, (x p.1 p.2).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (x i.1 i.2).pos
  have hDQ : (D : ℝ) ≤ Q A (c + (c + c)) := by
    apply Q_prod_le hA
    · exact fun p => (Nat.cast_le.mpr (le_max_right _ _)).trans (hh p.1 p.2)
    · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_add]
      exact mul_le_mul he hd (by positivity) (by positivity)
  refine ⟨r₀ * D, Nat.mul_pos hgrids.2.1 hD, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hrQ hDQ (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans (q_mul_q hA _ _)
  · intro i
    have hg (j : Fin d) := cast_rat_mul_of_dvd (x i j)
      (Finset.dvd_prod_of_mem (fun p : Fin e × Fin d => (x p.1 p.2).den) (Finset.mem_univ (i, j)))
    choose z hz using hg
    have heq : ChartSpec.fromCoords B.basis (fun j => (r₀ : ℝ) * (z j : ℝ)) =
        ((r₀ * D : ℕ) : ℝ) • w i := by
      unfold ChartSpec.fromCoords
      conv_rhs => rw [← B.basis.sum_repr (w i)]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change ((r₀ : ℝ) * (z j : ℝ)) • B.basis j = _
      rw [← hz j, hx i j, smul_smul]
      change ((r₀ : ℝ) * ((D : ℝ) * _)) • _ = _
      push_cast
      congr 1
      ring
    exact heq ▸ hgrids.2.2.1 z

theorem normalize_controlled : normalizeControlledStatement.{u,v} := by
  intro n k c
  obtain ⟨E, hE⟩ := fundamentalRepresentative Grids.fundamentalBox.{u,v} n k
  obtain ⟨C, hC⟩ := Grids.budget.2.2 E c (c + 1)
  refine ⟨C, ?_⟩
  intro N d r M D L B A p hA hn hL
  let H := ⌈Q A c⌉₊
  have hH := (ceil_q hA c).1
  have hB' : ChartSpec.RationalBasis B.basis H := by
    intro i j l
    obtain ⟨x, hx, hh⟩ := hL.2.1 i j l
    exact ⟨x, hx, hh.trans (Nat.le_ceil _)⟩
  obtain ⟨a, γ, hγ, hap, ha, hchain⟩ := hE N d H M B hn hH hB' (p.eval 0)
  obtain ⟨p', hp', htraj⟩ := InvMulti.normalizeTrajectory p n hn a γ hap
  have hQ := hC A d H hA hH hL.1 (ceil_q hA c).2
  exact ⟨a, γ, p', hγ, hchain.trans hQ, ha.trans hQ, hp', htraj⟩

end Periods


section CommonGrids

open private q_le_q q_mul_q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvMulti
open private count_weaken height_weaken from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded

private theorem filtration_weaken {N : NilpotentLieGroup.{u,v}} {r k d : ℕ}
    {D : DegreeSet r} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : Filtration N D) {A : ℝ} {C E : ℕ}
    (hA : 2 ≤ A) (hCE : C ≤ E) (h : ControlledFiltration B A C F) :
    ControlledFiltration B A E F := by
  have hq := q_le_q hA hCE
  refine ⟨count_weaken hA hCE h.1, fun i j l => height_weaken (h.2.1 i j l) hq, ?_⟩
  intro α hα
  obtain ⟨m, a, hd, hm, hheight, hlin, hspan⟩ := h.2.2 α hα
  exact ⟨m, a, count_weaken hA hCE hd, count_weaken hA hCE hm,
    fun i j => (hheight i j).trans hq, hlin, hspan⟩

private theorem controlled_basis_mono {N : NilpotentLieGroup.{u,v}} {r k d : ℕ}
    {D : DegreeSet r} {L : Filtration N D} {M : FilteredNilmanifold N k}
    {B : AdaptedIntegralBasis M d} {b : ComponentBases L} {A : ℝ} {C E : ℕ}
    (hA : 2 ≤ A) (hCE : C ≤ E) (hb : IsControlledBasis b B A C) :
    IsControlledBasis b B A E := by
  have hq := q_le_q hA hCE
  refine ⟨hb.1.trans (pow_le_pow_right₀ (by linarith) hCE), ?_, ?_⟩
  · intro a i j
    obtain ⟨x, hx, hh⟩ := hb.2.1 a i j
    exact ⟨x, hx, hh.trans hq⟩
  · intro a a' c i j l h
    obtain ⟨x, hx, hh⟩ := hb.2.2 a a' c i j l h
    exact ⟨x, hx, hh.trans hq⟩


private theorem grid_bounds_weaken {N : NilpotentLieGroup.{u,v}} {r : ℕ}
    {D : DegreeSet r} {L : Filtration N D} {b : ComponentBases L}
    {q : ℕ} {S : Set (Fin r → ℕ)} {P : GridModel b q S} {H K : ℝ}
    (hHK : H ≤ K) (h : GridBasisBounds P H) : GridBasisBounds P K := by
  exact ⟨fun x => (h.1 x).trans (mul_le_mul_of_nonneg_right hHK (norm_nonneg _)),
    fun x => (h.2 x).trans (mul_le_mul_of_nonneg_right hHK (norm_nonneg _))⟩

set_option maxHeartbeats 4000000 in
theorem common_grids : commonGridsStatement.{u,v} := by
  intro t k n c
  obtain ⟨Cb, hbasis⟩ := Graded.basis.{u,v} 2 (t + 1) c
  let E := max c Cb
  obtain ⟨Cr, hperiod⟩ := basis_period.{u,v} n k E
  -- This multiple of the full-tag period serves both divided frequencies.
  let f := (t + 1) * t.factorial
  let S := max (E + Fintype.card (Tag (slotDegree t))) (max f Cr + 1)
  obtain ⟨Cs, hslotGrid⟩ := compatible_slot_period.{u,v} t k S
  let I := max S Cs
  obtain ⟨Ci, hinputGrid⟩ := coupled_input_grid.{u,v} t k n I
  let C := max I Ci
  have hcE : c ≤ E := le_max_left _ _
  have hES : E ≤ S := (Nat.le_add_right _ _).trans (le_max_left _ _)
  have hSI : S ≤ I := le_max_left _ _
  have hIC : I ≤ C := le_max_left _ _
  have hsC : Cs ≤ C := (le_max_right S Cs).trans hIC
  have hiC : Ci ≤ C := le_max_right _ _
  refine ⟨C, ?_⟩
  intro N d M L B A hA hn hL
  obtain ⟨b, hb₀⟩ := hbasis B L A hA le_rfl hL
  have hb : IsControlledBasis b B A E := controlled_basis_mono hA (le_max_right _ _) hb₀
  have hL' := filtration_weaken B L hA hcE hL
  let bs := slotBases b
  have hbs : IsControlledBasis bs B A S :=
    controlled_basis_mono hA (le_max_left _ _) (InvPolarizeTags.slotBases_controlled B b hA hb)
  have hd : ControlledCount A E (bs.dim (fullTag t)) := by
    apply le_trans _ hb.1
    exact_mod_cast (Finset.single_le_sum (f := b.dim) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (weightTag (fullTag t))))
  obtain ⟨r, hr, hrQ, hrB⟩ :=
    hperiod B A (fun i => (bs.basis (fullTag t) i : N.Algebra)) hA hn hL'.1 hd hL'.2.1
      (fun i j => hb.2.1 (weightTag (fullTag t)) i j)
  have hf : 0 < f := Nat.mul_pos (Nat.succ_pos t) (Nat.factorial_pos _)
  have hfQ : (f : ℝ) ≤ Q A f := by
    have h2 : (f : ℝ) ≤ (2 : ℝ) ^ f := by exact_mod_cast (Nat.lt_two_pow_self (n := f)).le
    exact h2.trans ((pow_le_pow_left₀ (by norm_num) hA f).trans (power_le_Q A f))
  have hfr : ((f * r : ℕ) : ℝ) ≤ Q A S := by
    rw [Nat.cast_mul]
    exact ((mul_le_mul hfQ hrQ (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans
      (q_mul_q hA f Cr)).trans (q_le_q hA (le_max_right _ _))
  obtain ⟨qs, P, hqs, hqsQ, hfrs, hPN, hPF, hPB⟩ :=
    hslotGrid B A bs (f * r) hA hbs (Nat.mul_pos hf hr) hfr
  have hEI := hES.trans hSI
  obtain ⟨qg, G, R, eG, qG, hqg, hqgQ, hsg, hGN, hRN, hGF, hRF, hRB,
    he, hq, heL, hsurj, hqL⟩ :=
    hinputGrid B A b qs hA (filtration_weaken B L hA hEI hL') hn
      (controlled_basis_mono hA hEI hb) hqs (hqsQ.trans (q_le_q hA (le_max_right _ _)))
  obtain ⟨iG, hi, hiL⟩ := InvPolarizeTags.polarized_group_map G P hsg
  have hrC : Cr ≤ C :=
    (le_trans (le_max_right f Cr) (Nat.le_succ _)).trans ((le_max_right _ _).trans (hSI.trans hIC))
  exact ⟨b, r, qs, qg, P, G, R, eG, iG, qG,
    controlled_basis_mono hA (hEI.trans hIC) hb,
    controlled_basis_mono hA (hSI.trans hIC) hbs,
    hr, hrQ.trans (q_le_q hA hrC), hrB,
    hqs, hqsQ.trans (q_le_q hA hsC), hfrs,
    hqg, hqgQ.trans (q_le_q hA hiC), hsg, hPN, hGN, hRN,
    filtration_weaken _ _ hA hsC hPF,
    grid_bounds_weaken (q_le_q hA (Nat.succ_le_succ hsC)) hPB,
    filtration_weaken _ _ hA hiC hGF,
    filtration_weaken _ _ hA hiC hRF,
    grid_bounds_weaken (q_le_q hA (Nat.succ_le_succ hiC)) hRB,
    he, hi, hq, heL, hiL, hsurj, hqL⟩

end CommonGrids

def CoordinateBound : coordinateBoundType.{u,v,w,z} :=
  @InvPolarizeGridsSpec.CoordinateBound.{u,v,w,z}

def gridBasis : gridBasisType.{u,v} :=
  @InvPolarizeGridsSpec.gridBasis.{u,v}

def GridBasisBounds : gridBasisBoundsType.{u,v} :=
  @InvPolarizeGridsSpec.GridBasisBounds.{u,v}

end

end LocalUniformity.InvPolarizeGrids
