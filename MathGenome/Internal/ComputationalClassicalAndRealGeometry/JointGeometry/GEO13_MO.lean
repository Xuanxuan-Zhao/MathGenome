import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import Batteries.Tactic.OpenPrivate

noncomputable section

open Matrix CategoryTheory Topology Set
open scoped unitInterval Topology.Homotopy
open JointGeometry.UniversalBundle JointGeometry.Spectra.Specs JointGeometry.MO.Specs

namespace JointGeometry.MO

theorem continuousBlockProduct_conditional : Expected.continuousBlockProduct :=
  fun _ _ _ _ => continuousThomBlockSum

private def embeddingCylinder {X : Type} [TopologicalSpace X] {L K : ℕ}
    (A : C(X, IsometricEmbedding L K)) (p : I × X) :
    Matrix (Fin (K + L)) (Fin L) ℝ :=
  fun i j => Sum.elim
    (fun k => Real.sqrt (1 - (p.1 : ℝ)) * (A p.2).val k j)
    (fun k => Real.sqrt (p.1 : ℝ) * (1 : Matrix (Fin L) (Fin L) ℝ) k j)
    (finSumFinEquiv.symm i)

theorem embeddingCoherence_conditional : EmbeddingCoherence := by
  intro X _ L K A
  have he (p : I × X) :
      (embeddingCylinder A p)ᵀ * embeddingCylinder A p = 1 := by
    ext i j
    have hA := congrArg (fun B : Matrix (Fin L) (Fin L) ℝ => B i j) (A p.2).property
    have hI := congrArg (fun B : Matrix (Fin L) (Fin L) ℝ => B i j)
      (show (1 : Matrix (Fin L) (Fin L) ℝ)ᵀ * 1 = 1 by simp)
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hA hI ⊢
    rw [← finSumFinEquiv.sum_comp]
    simp only [Fintype.sum_sum_type, embeddingCylinder, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr]
    simp_rw [show ∀ a b c : ℝ, (a * b) * (a * c) = a ^ 2 * (b * c) by
      intros; ring]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hA, hI,
      Real.sq_sqrt (sub_nonneg.mpr p.1.property.2), Real.sq_sqrt p.1.property.1]
    ring
  have hc : Continuous (embeddingCylinder A) := by
    apply continuous_matrix
    intro i j
    unfold embeddingCylinder
    cases finSumFinEquiv.symm i with
    | inl k =>
      exact (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
        (((continuous_subtype_val.comp A.continuous).matrix_elem k j).comp continuous_snd)
    | inr k =>
      exact (Real.continuous_sqrt.comp (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const
  refine ⟨⟨fun p => ⟨embeddingCylinder A p, he p⟩, hc.subtype_mk _⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    intro x i j
    change embeddingCylinder A (_, x) _ j = _
    simp [embeddingCylinder]

open private continuousCollapseMap continuousLimit_iff
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
open private compactDisk closedEmbeddingIncludeThom isClosedEmbedding_ofStage
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann

private theorem stabilizeDisk_includeDisk (n N : ℕ) (t : LineDisk) (p : Disk n (Fin N)) :
    stabilizeDisk n (N + 1) t (includeDisk n N p) =
      includeDisk (n + 1) (1 + N) (stabilizeDisk n N t p) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact stabilize_coordinateInclusion n N p.val.val.1
  · funext i
    have hlast : (finSumFinEquiv : Fin 1 ⊕ Fin (N + 1) ≃ _).symm
        (Fin.last (1 + N)) = Sum.inr (Fin.last N) :=
      finSumFinEquiv_symm_apply_natAdd (Fin.last N)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [stabilizeDisk, reindexDisk, includeDisk, includeTotal, changeTotalRank, reindexTotal,
        roundBlock, blockDisk, blockTotal, scaleTotal, Function.comp_def, hlast, zeroVector]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · have h := finSumFinEquiv_symm_apply_castAdd (m := 1) (n := N + 1) k
        simp only [← Fin.castSucc_castAdd] at h
        simp only [stabilizeDisk, reindexDisk, includeDisk, includeTotal, changeTotalRank,
          reindexTotal, roundBlock, blockDisk, blockTotal, scaleTotal, Function.comp_apply,
          h, Sum.elim_inl, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_castSucc]
        rw [squaredLength_reindex, squaredLength_block]
        simp [zeroVector, squaredLength]
      · have h := finSumFinEquiv_symm_apply_natAdd (m := 1) (Fin.castSucc k)
        simp only [← Fin.castSucc_natAdd] at h
        simp only [stabilizeDisk, reindexDisk, includeDisk, includeTotal, changeTotalRank,
          reindexTotal, roundBlock, blockDisk, blockTotal, scaleTotal, Function.comp_apply,
          h, Sum.elim_inl, Sum.elim_inr, finSumFinEquiv_symm_apply_natAdd,
          finSumFinEquiv_symm_apply_castSucc]
        simp only [Pi.smul_apply, Function.comp_apply, finSumFinEquiv_symm_apply_castSucc, Sum.elim_inl]

private theorem stabilizeOnSphere (n N : ℕ) (t : LineDisk) (p : Disk n (Fin N))
    (h : t.val ^ 2 = 1 ∨ onSphere p) : onSphere (stabilizeDisk n N t p) := by
  change squaredLength ((roundBlock (lineDisk t) p).val.2 ∘ finSumFinEquiv.symm) = 1
  rw [squaredLength_reindex, roundBlock_length]
  rcases h with h | h
  · simp [squaredLength, lineDisk, h]
  · change squaredLength p.val.val.2 = 1 at h
    simp [h]

private theorem continuous_lineParameter : Continuous lineParameter := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul continuous_subtype_val).sub continuous_const

private def stabilizeUniversalDisk (n : ℕ) (t : LineDisk) :
    UniversalDisk n → UniversalDisk (n + 1) :=
  colimitDesc
    (fun N p => ofStage (includeDisk (n + 1)) (1 + N) (stabilizeDisk n N t p))
    (by
      intro N p
      rw [stabilizeDisk_includeDisk]
      exact (Quot.sound (Next.step (f := includeDisk (n + 1)) (1 + N)
        (stabilizeDisk n N t p))).symm)

private def stabilizeThomCylinderOnSum (n : ℕ) (p : I × (Unit ⊕ UniversalDisk n)) :
    UniversalThom (n + 1) :=
  Sum.elim (fun _ => basepoint _) (diskClass _ ∘ stabilizeUniversalDisk n (lineParameter p.1)) p.2

private theorem continuous_stabilizeThomCylinderOnSum (n : ℕ) :
    Continuous (stabilizeThomCylinderOnSum n) := by
  let F (x : Unit ⊕ UniversalDisk n) : C(I, UniversalThom (n + 1)) :=
    match x with
    | .inl _ => ContinuousMap.const _ (basepoint _)
    | .inr d => ⟨fun t => diskClass _ (stabilizeUniversalDisk n (lineParameter t) d), by
        induction d using Quot.inductionOn with
        | _ z =>
          obtain ⟨N, p⟩ := z
          exact (continuousThomInclusion (n + 1) (1 + N)).2.comp
            ((continuousThomStabilization n N).comp
              ((continuous_quot_mk.comp continuous_inr).comp
                (continuous_lineParameter.prodMk continuous_const)))⟩
  have hF : Continuous F := by
    apply continuous_sum_dom.2
    refine ⟨continuous_of_discreteTopology, ?_⟩
    apply (continuousLimit_iff _).2
    intro N
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (continuousThomInclusion (n + 1) (1 + N)).2.comp
      ((continuousThomStabilization n N).comp
        ((continuous_quot_mk.comp continuous_inr).comp
          ((continuous_lineParameter.comp continuous_snd).prodMk continuous_fst)))
  convert (ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩).comp continuous_swap using 1
  funext p
  obtain ⟨t, x⟩ := p
  cases x <;> rfl

private theorem diskClass_eq_point_of_boundary {D : Type} {S : D → Prop} {d : D}
    (hd : S d) : diskClass S d = basepoint S :=
  Quot.sound ⟨hd, trivial⟩

private theorem stabilizeThomCylinderOnSum_boundary (n : ℕ) (t : I)
    (x : Unit ⊕ UniversalDisk n) (hx : t = 0 ∨ t = 1 ∨
      Sum.elim (fun _ => True) (universalOnSphere n) x) :
    stabilizeThomCylinderOnSum n (t, x) = basepoint _ := by
  cases x with
  | inl => rfl
  | inr d =>
    induction d using Quot.inductionOn with
    | _ z =>
      obtain ⟨N, p⟩ := z
      apply diskClass_eq_point_of_boundary
      change onSphere (stabilizeDisk n N (lineParameter t) p)
      apply stabilizeOnSphere
      rcases hx with rfl | rfl | hx
      · left
        norm_num [lineParameter]
      · left
        norm_num [lineParameter]
      · exact Or.inr hx

private def structureMap (n : ℕ) :
    BasedMap (suspension (thomStage n)) (thomStage (n + 1)) :=
  suspDesc
    (liftInterval
      ⟨stabilizeThomCylinderOnSum n, continuous_stabilizeThomCylinderOnSum n⟩
      (by
        intro t a b hab
        exact (stabilizeThomCylinderOnSum_boundary n t a (Or.inr (Or.inr hab.1))).trans
          (stabilizeThomCylinderOnSum_boundary n t b (Or.inr (Or.inr hab.2))).symm))
    (by
      rintro ⟨t, x⟩ (ht | ht | hx)
      · induction x using Quot.inductionOn with
        | _ z => exact stabilizeThomCylinderOnSum_boundary n t z (Or.inl ht)
      · induction x using Quot.inductionOn with
        | _ z => exact stabilizeThomCylinderOnSum_boundary n t z (Or.inr (Or.inl ht))
      · change x = basepoint _ at hx
        subst x
        rfl)

theorem structureMap_usesLineStabilization : UsesLineStabilization structureMap :=
  fun _ _ _ _ => rfl

open private collapsedSet collapsedSet_closed collapse_eq_iff diskClass_eq_basepoint_iff
  sphereClosed t1BasedCollapse
  toThomLimit continuousToThomLimit fromToThomLimit fromThomLimit
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann

private theorem basedCollapse_t2 {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    {S : D → Prop} (hS : IsClosed {d | S d}) : T2Space (BasedCollapse S) := by
  classical
  let := t1BasedCollapse hS
  let q := Quot.mk (basedCollapseRel S)
  have hq : IsClosedMap q := by
    intro U hU
    apply isQuotientMap_quot_mk.isClosed_preimage.mp
    have h : q ⁻¹' (q '' U) = U ∪ (if ∃ a ∈ U, a ∈ collapsedSet S then
        collapsedSet S else ∅) := by
      ext x
      simp only [mem_preimage, mem_image, collapse_eq_iff, mem_union, q]
      split <;> rename_i h
      · obtain ⟨a, ha, haS⟩ := h
        exact ⟨fun ⟨a, ha, h⟩ => h.elim (fun e => Or.inl (e ▸ ha)) (fun e => Or.inr e.2),
          fun h => h.elim (fun hx => ⟨x, hx, Or.inl rfl⟩) (fun hx => ⟨a, ha, Or.inr ⟨haS, hx⟩⟩)⟩
      · simpa using show (∃ a ∈ U, a = x ∨ a ∈ collapsedSet S ∧ x ∈ collapsedSet S) ↔ x ∈ U
            from ⟨fun ⟨a, ha, hx⟩ => hx.elim (fun e => e ▸ ha) (fun e => (h ⟨a, ha, e.1⟩).elim),
              fun hx => ⟨x, hx, Or.inl rfl⟩⟩
    rw [h]
    exact hU.union (by split <;> simp [collapsedSet_closed hS])
  refine ⟨fun x y hxy => ?_⟩
  have hx : IsClosed (q ⁻¹' {x}) := isClosed_singleton.preimage continuous_quot_mk
  have hy : IsClosed (q ⁻¹' {y}) := isClosed_singleton.preimage continuous_quot_mk
  obtain ⟨U, V, hU, hV, hU', hV', hUV⟩ :=
    normal_separation hx hy (by
      rw [Set.disjoint_left]
      intro a ha hb
      exact hxy ((show q a = x from ha).symm.trans hb))
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hq _ hU.isClosed_compl).isOpen_compl,
    (hq _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact ha (hU' rfl)
  · rintro ⟨a, ha, rfl⟩
    exact ha (hV' rfl)
  · apply Set.disjoint_left.2
    rintro z hzU hzV
    induction z using Quot.inductionOn with
    | _ a =>
      exact Set.disjoint_left.1 hUV
        (not_not.mp fun ha => hzU ⟨a, ha, rfl⟩)
        (not_not.mp fun ha => hzV ⟨a, ha, rfl⟩)

private theorem finiteThom_t2 (n N : ℕ) : T2Space (FiniteThom n (Fin N)) := by
  let := compactDisk (ι := Fin N) n
  exact basedCollapse_t2 (sphereClosed n N)

private theorem finiteThom_compact (n N : ℕ) : CompactSpace (FiniteThom n (Fin N)) := by
  let := compactDisk (ι := Fin N) n
  exact isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk

private theorem toThomLimit_finiteToUniversal (n N : ℕ) (p : FiniteThom n (Fin N)) :
    toThomLimit n (finiteToUniversalThom n N p) = ofStage (includeThom n) N p := by
  induction p using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨⟩ | d
    · change ofStage (includeThom n) 0 (basepoint onSphere) =
        ofStage (includeThom n) N (basepoint onSphere)
      induction N with
      | zero => rfl
      | succ N ih =>
        exact ih.trans (Quot.sound (Next.step (f := includeThom n) N (basepoint onSphere)))
    · rfl

private theorem finiteToUniversal_closedEmbedding (n N : ℕ) :
    IsClosedEmbedding (finiteToUniversalThom n N) := by
  have he := isClosedEmbedding_ofStage (includeThom n) (closedEmbeddingIncludeThom n) N
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuousThomInclusion n N).2 ?_ ?_
  · intro x y h
    apply he.injective
    simpa only [toThomLimit_finiteToUniversal] using congrArg (toThomLimit n) h
  · intro U hU
    have eq : finiteToUniversalThom n N '' U =
        toThomLimit n ⁻¹' (ofStage (includeThom n) N '' U) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, (toThomLimit_finiteToUniversal n N y).symm⟩
      · rintro ⟨y, hy, h⟩
        refine ⟨y, hy, ?_⟩
        rw [← fromToThomLimit n x, ← h]
        rfl
    rw [eq]
    exact (he.isClosedMap _ hU).preimage (continuousToThomLimit n)

theorem thomStage_isCGWH (n : ℕ) : IsCGWH (thomStage n) := by
  constructor
  · apply uCompactlyGeneratedSpace_of_continuous_maps
    intro Y _ f hf
    apply (continuousFromUniversalThom f).2
    intro N
    let := finiteThom_t2 n N
    let := finiteThom_compact n N
    exact hf (CompHaus.of (FiniteThom n (Fin N)))
      ⟨finiteToUniversalThom n N, (continuousThomInclusion n N).2⟩
  · apply weakHausdorff_of_isClosed_range
    intro K f
    obtain ⟨N, g, hg⟩ := JointGeometry.Grassmann.finiteStageThom n K f
    let := finiteThom_t2 n N
    have h : Set.range f = finiteToUniversalThom n N '' Set.range g := by
      rw [← Set.range_comp, show (f : K → thomStage n) = finiteToUniversalThom n N ∘ g from funext fun x => (hg x).symm]
      rfl
    rw [h]
    exact (finiteToUniversal_closedEmbedding n N).isClosedMap _ (isCompact_range g.continuous).isClosed

theorem sequentialThomSpectrum_conditional : Expected.sequentialThomSpectrum :=
  ⟨structureMap, structureMap_usesLineStabilization, thomStage_isCGWH⟩

theorem blockUnit_conditional : Expected.blockUnit := by
  intro n N p
  have hleft (i : Fin N) :
      (finSumFinEquiv : Fin 0 ⊕ Fin N ≃ _).symm ((finCongr (Nat.zero_add N)).symm i) =
        Sum.inr i := by
    rw [← finSumFinEquiv_symm_apply_natAdd (m := 0) i]
    congr 1
    apply Fin.ext
    simp
  have hright (i : Fin N) :
      (finSumFinEquiv : Fin N ⊕ Fin 0 ≃ _).symm ((finCongr (Nat.add_zero N)).symm i) =
        Sum.inl i := by
    rw [← finSumFinEquiv_symm_apply_castAdd (n := 0) i]
    congr 1
  have hl (i : Fin N) : (finSumFinEquiv : Fin 0 ⊕ Fin N ≃ _).symm
      (Fin.cast (Nat.zero_add N).symm i) = Sum.inr i := hleft i
  have hr (i : Fin N) : (finSumFinEquiv : Fin N ⊕ Fin 0 ≃ _).symm i = Sum.inl i :=
    hright i
  constructor <;> apply Subtype.ext <;> apply Subtype.ext <;> apply Prod.ext
  · apply Subtype.ext
    ext i j
    simp [orderedDisk, productDisk, changeTotalRank, changeRank, reindexDisk, reindexTotal,
      UniversalBundle.reindex, Matrix.reindex_apply, blockDisk, roundBlock, blockTotal, scaleTotal,
      blockSum, hl]
  · funext i
    simp [orderedDisk, productDisk, changeTotalRank, reindexDisk, reindexTotal,
      blockDisk, roundBlock, blockTotal, scaleTotal, Function.comp_apply, hl, squaredLength]
  · apply Subtype.ext
    ext i j
    simp [orderedDisk, productDisk, changeTotalRank, changeRank, reindexDisk, reindexTotal,
      UniversalBundle.reindex, Matrix.reindex_apply, blockDisk, roundBlock, blockTotal, scaleTotal,
      blockSum, hr]
  · funext i
    simp [orderedDisk, productDisk, changeTotalRank, reindexDisk, reindexTotal,
      blockDisk, roundBlock, blockTotal, scaleTotal, Function.comp_apply, hr, squaredLength]

/-- Finite-stage nullhomotopy implies nullhomotopy in the universal stages and
then in the stable groups, using the compact cube and the defining colimit. -/
theorem connective_of_stageConnectivity (h : Expected.stageConnectivity) :
    Expected.connective := by
  have hstage : ∀ n d, d < n → Subsingleton (π_ d (thomStage n) (thomStage n).point) := by
    intro n d hd
    have hz (a : π_ d (thomStage n) (thomStage n).point) :
        a = ⟦GenLoop.const⟧ := by
      induction a using Quotient.inductionOn with
      | _ loop =>
        let f : C((Fin d → I), UniversalThom n) := loop.val
        obtain ⟨N, g, hg⟩ := JointGeometry.Grassmann.finiteStageThom n _ f
        let X : BasedSpace.{0} := based (FiniteThom n (Fin N)) (basepoint onSphere)
        let inc : BasedMap X (thomStage n) :=
          ⟨⟨finiteToUniversalThom n N, (continuousThomInclusion n N).2⟩, rfl⟩
        let lift : CubicalLoop d X := ⟨g, fun v hv =>
          (finiteToUniversal_closedEmbedding n N).injective
            ((hg v).trans (GenLoop.boundary loop v hv))⟩
        have hl : mapLoop inc lift = loop := GenLoop.ext _ _ hg
        have he : (⟦lift⟧ : π_ d X X.point) = ⟦GenLoop.const⟧ := (h n N d hd).elim _ _
        have he' := congrArg
          (Quotient.map (mapLoop inc) (fun _ _ h => mapLoop_homotopic inc h)) he
        change (⟦mapLoop inc lift⟧ : π_ d (thomStage n) (thomStage n).point) =
          ⟦mapLoop inc GenLoop.const⟧ at he'
        have hc : mapLoop inc (GenLoop.const : CubicalLoop d X) = GenLoop.const :=
          GenLoop.ext _ _ fun _ => inc.point_eq
        rwa [hl, hc] at he'
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩
  refine ⟨hstage, fun maps _ j hj => ?_⟩
  let F := stablePiDiagram (thomSpectrum maps) j
  have hF (k : ℕ) : Subsingleton (F.obj k) := by
    change Subsingleton (Additive (π_ (excessDegree j + k + 2)
      (thomStage (tailStart j + k)) (thomStage (tailStart j + k)).point))
    have hd := tail_degree j k
    exact hstage _ _ (by omega)
  change Subsingleton (↥(Limits.colimit F))
  have he : 𝟙 (Limits.colimit F) = 0 := by
    apply Limits.colimit.hom_ext
    intro k
    ext x
    have hx : x = 0 := (hF k).elim _ _
    subst x
    simp
  refine ⟨fun a b => ?_⟩
  have hz (x : ↥(Limits.colimit F)) : x = 0 := congrArg
    (fun f : Limits.colimit F ⟶ Limits.colimit F => f x) he
  exact (hz a).trans (hz b).symm

/-- Inverse for the two squared radii in the product-disk rounding formula. -/
private theorem roundedRadii_surjective (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1) :
    ∃ a b : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
      a * (1 - b / 2) = x ∧ b * (1 - a / 2) = y := by
  let d := x - y
  let r := Real.sqrt (1 - x - y + (d / 2)^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 1 - x - y + (d / 2)^2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (d / 2)])
  have hd : -1 ≤ d ∧ d ≤ 1 := by dsimp [d]; constructor <;> linarith
  have h₁ : d / 2 ≤ r := by
    by_contra! hh
    nlinarith [sq_nonneg (d / 2), mul_pos (show 0 < d / 2 + r by linarith)
      (show 0 < d / 2 - r by linarith)]
  have h₂ : -(d / 2) ≤ r := by
    by_contra! hh
    nlinarith [mul_pos (show 0 < -(d / 2) + r by linarith)
      (show 0 < -(d / 2) - r by linarith)]
  have h₃ : r ≤ 1 + d / 2 := by
    by_contra! hh
    have hp := mul_pos (show 0 < r + (1 + d / 2) by linarith [hd.1])
      (show 0 < r - (1 + d / 2) by linarith)
    nlinarith [show d = x - y by rfl]
  have h₄ : r ≤ 1 - d / 2 := by
    by_contra! hh
    have hp := mul_pos (show 0 < r + (1 - d / 2) by linarith [hd.2])
      (show 0 < r - (1 - d / 2) by linarith)
    nlinarith [show d = x - y by rfl]
  refine ⟨1 + d / 2 - r, 1 - d / 2 - r, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ?_, ?_⟩
  all_goals nlinarith [show d = x - y by rfl]

private theorem roundedRadii_injective (a b c d : ℝ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) (h₁ : a * (1 - b / 2) = c * (1 - d / 2))
    (h₂ : b * (1 - a / 2) = d * (1 - c / 2)) : a = c ∧ b = d := by
  have hdiff : a - b = c - d := by linarith [h₁, h₂]
  have hsq : (1 - (a + b) / 2)^2 = (1 - (c + d) / 2)^2 := by
    nlinarith [congrArg (fun x : ℝ => x^2) hdiff]
  have hsum : 1 - (a + b) / 2 = 1 - (c + d) / 2 :=
    (sq_eq_sq₀ (by linarith) (by linarith)).mp hsq
  exact ⟨by linarith, by linarith⟩

/-- Decompose the fixed-line plane and then apply the inverse rounding
formula on its two orthogonal coordinates. -/
private theorem stabilizeDisk_surj (n N : ℕ) (q : Disk (n + 1) (Fin (1 + N)))
    (hq : q.val.val.1 ∈ Set.range (stabilize n N)) :
    ∃ t p, stabilizeDisk n N t p = q := by
  obtain ⟨P, hP⟩ := hq
  let u : Fin 1 → ℝ := q.val.val.2 ∘ Fin.castAdd N
  let v : Fin N → ℝ := q.val.val.2 ∘ Fin.natAdd 1
  have hv : P.val *ᵥ v = v := by
    have hf := q.val.property
    rw [← hP] at hf
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks line.val 0 0 P.val) *ᵥ q.val.val.2 = q.val.val.2 at hf
    have hb := congrArg (fun w => w ∘ finSumFinEquiv) hf
    simp only [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id] at hb
    rw [Matrix.fromBlocks_mulVec] at hb
    exact funext fun i => by
      have h := congrFun hb (Sum.inr i)
      simp only [Sum.elim_inr, Matrix.zero_mulVec, zero_add] at h
      exact h
  have hlen : squaredLength u + squaredLength v = squaredLength q.val.val.2 := by
    rw [← squaredLength_block]
    have h : Sum.elim u v = q.val.val.2 ∘ finSumFinEquiv := by
      funext i
      cases i <;> rfl
    rw [h]
    exact squaredLength_reindex finSumFinEquiv.symm q.val.val.2
  obtain ⟨a, b, ha, hb, hxa, hyb⟩ := roundedRadii_surjective _ _
    (squaredLength_nonneg u) (squaredLength_nonneg v) (hlen ▸ q.property)
  let s := Real.sqrt (1 - b / 2)
  let r := Real.sqrt (1 - a / 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith [hb.2])
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith [ha.2])
  have hs2 : s^2 = 1 - b / 2 := Real.sq_sqrt (by linarith [hb.2])
  have hr2 : r^2 = 1 - a / 2 := Real.sq_sqrt (by linarith [ha.2])
  have hu : squaredLength u = (u 0)^2 := by simp [squaredLength]
  let t : LineDisk := ⟨u 0 / s, by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hs), one_mul, ← hu, ← hxa, hs2]
    exact mul_le_of_le_one_left (by linarith [hb.2]) ha.2⟩
  have ht : t.val^2 = a := by
    change (u 0 / s)^2 = a
    rw [div_pow, div_eq_iff (pow_ne_zero _ hs.ne'), ← hu, ← hxa, hs2]
  have hp : squaredLength (r⁻¹ • v) = b := by
    rw [squaredLength_smul, inv_pow, ← hyb, ← hr2, mul_comm b,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  let p : Disk n (Fin N) := ⟨scaleTotal r⁻¹ ⟨(P, v), hv⟩, hp.trans_le hb.2⟩
  refine ⟨t, p, Subtype.ext (Subtype.ext (Prod.ext hP ?_))⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp only [stabilizeDisk, reindexDisk, changeTotalRank, reindexTotal, blockDisk, roundBlock,
      blockTotal, scaleTotal, finSumFinEquiv_symm_apply_castAdd, Function.comp_apply, Sum.elim_inl]
    rw [show squaredLength p.val.val.2 = b from hp]
    change s * (u 0 / s) = u 0
    field_simp
  · simp only [stabilizeDisk, reindexDisk, changeTotalRank, reindexTotal, blockDisk, roundBlock,
      blockTotal, scaleTotal, finSumFinEquiv_symm_apply_natAdd, Function.comp_apply, Sum.elim_inr]
    change (Real.sqrt (1 - squaredLength (lineDisk t).val.val.2 / 2) •
      p.val.val.2) j = v j
    have hlt : squaredLength (lineDisk t).val.val.2 = a := by
      simpa [squaredLength, lineDisk] using ht
    rw [hlt]
    change r * (r⁻¹ * v j) = v j
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

private theorem stabilizeDisk_boundary_iff (n N : ℕ) (t : LineDisk) (p : Disk n (Fin N)) :
    onSphere (stabilizeDisk n N t p) ↔ t.val^2 = 1 ∨ onSphere p := by
  refine ⟨fun h => ?_, stabilizeOnSphere n N t p⟩
  change squaredLength ((roundBlock (lineDisk t) p).val.2 ∘ finSumFinEquiv.symm) = 1 at h
  rw [squaredLength_reindex, roundBlock_length] at h
  have ht : squaredLength (lineDisk t).val.val.2 = t.val^2 := by simp [squaredLength, lineDisk]
  rw [ht] at h
  rcases mul_eq_zero.mp (sub_eq_self.mp h) with h | h
  · exact Or.inl (sub_eq_zero.mp h).symm
  · exact Or.inr (sub_eq_zero.mp h).symm

private theorem stabilizeDisk_inj (n N : ℕ) :
    Function.Injective (fun x : LineDisk × Disk n (Fin N) => stabilizeDisk n N x.1 x.2) := by
  rintro ⟨t, p⟩ ⟨u, q⟩ h
  have hP : p.val.val.1 = q.val.val.1 := by
    apply Subtype.ext
    ext i j
    have h' := congrArg (fun z : Disk (n + 1) (Fin (1 + N)) =>
      z.val.val.1.val (Fin.natAdd 1 i) (Fin.natAdd 1 j)) h
    simpa [stabilizeDisk, reindexDisk, reindexTotal, changeTotalRank, changeRank,
      UniversalBundle.reindex, Matrix.reindex_apply, blockDisk, roundBlock,
      blockTotal, scaleTotal, blockSum] using h'
  have ht := congrArg (fun z : Disk (n + 1) (Fin (1 + N)) =>
    z.val.val.2 (Fin.castAdd N (0 : Fin 1))) h
  simp only [stabilizeDisk, reindexDisk, reindexTotal, changeTotalRank, blockDisk, roundBlock,
    blockTotal, scaleTotal, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
    Sum.elim_inl, Pi.smul_apply, smul_eq_mul] at ht
  change Real.sqrt (1 - squaredLength p.val.val.2 / 2) * t.val =
    Real.sqrt (1 - squaredLength q.val.val.2 / 2) * u.val at ht
  have hp := congrArg (fun z : Disk (n + 1) (Fin (1 + N)) =>
    z.val.val.2 ∘ Fin.natAdd 1) h
  have fiber (t : LineDisk) (p : Disk n (Fin N)) :
      (stabilizeDisk n N t p).val.val.2 ∘ Fin.natAdd 1 =
        Real.sqrt (1 - t.val^2 / 2) • p.val.val.2 := by
    funext i
    have hlt : squaredLength (lineDisk t).val.val.2 = t.val^2 := by
      simp [squaredLength, lineDisk]
    simp only [stabilizeDisk, reindexDisk, reindexTotal, changeTotalRank, blockDisk, roundBlock,
      blockTotal, scaleTotal, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
      Sum.elim_inr, hlt]
  rw [fiber, fiber] at hp
  have hs₁ := congrArg (fun x : ℝ => x^2) ht
  have hs₂ := congrArg squaredLength hp
  simp only [mul_pow, Real.sq_sqrt (show 0 ≤ 1 - squaredLength p.val.val.2 / 2 by
    linarith [p.property]), Real.sq_sqrt (show 0 ≤ 1 - squaredLength q.val.val.2 / 2 by
    linarith [q.property])] at hs₁
  rw [squaredLength_smul, squaredLength_smul,
    Real.sq_sqrt (show 0 ≤ 1 - t.val^2 / 2 by linarith [t.property]),
    Real.sq_sqrt (show 0 ≤ 1 - u.val^2 / 2 by linarith [u.property])] at hs₂
  obtain ⟨hT, hR⟩ := roundedRadii_injective _ _ _ _ t.property p.property u.property q.property
    (by linear_combination hs₁) (by linear_combination hs₂)
  rw [hR] at ht
  rw [hT] at hp
  have ht' := mul_left_cancel₀ (Real.sqrt_pos.2
    (show 0 < 1 - squaredLength q.val.val.2 / 2 by linarith [q.property])).ne' ht
  have hp' : p.val.val.2 = q.val.val.2 := by
    funext i
    have hi := congrFun hp i
    exact mul_left_cancel₀ (Real.sqrt_pos.2
      (show 0 < 1 - u.val^2 / 2 by linarith [u.property])).ne' hi
  exact Prod.ext (Subtype.ext ht') (Subtype.ext (Subtype.ext (Prod.ext hP hp')))

theorem suspensionIdentification_conditional : Expected.suspensionIdentification := by
  intro n N
  let f (x : ThomSuspension n N) : stabilizedPlanesThom n N :=
    ⟨stabilizeThom n N x, by
      induction x using Quot.inductionOn with
      | _ x =>
        rcases x with ⟨⟩ | ⟨t, p⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨stabilizeDisk n N t p, ⟨p.val.val.1, rfl⟩, rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      have h' := congrArg Subtype.val h
      induction x using Quot.inductionOn with | _ x =>
      induction y using Quot.inductionOn with | _ y =>
      change Quot.mk (basedCollapseRel onSphere) (Sum.map id (fun p =>
        stabilizeDisk n N p.1 p.2) x) = Quot.mk _ (Sum.map id (fun p =>
        stabilizeDisk n N p.1 p.2) y) at h'
      have hf (x : Unit ⊕ (LineDisk × Disk n (Fin N))) :
          Sum.map id (fun p => stabilizeDisk n N p.1 p.2) x ∈ collapsedSet onSphere ↔
            x ∈ collapsedSet (fun p : LineDisk × Disk n (Fin N) =>
              p.1.val ^ 2 = 1 ∨ onSphere p.2) := by
        cases x with
        | inl => rfl
        | inr p => exact stabilizeDisk_boundary_iff n N p.1 p.2
      rcases (collapse_eq_iff _ _).1 h' with he | ⟨hx, hy⟩
      · exact congrArg (Quot.mk _) (Sum.map_injective.2 ⟨Function.injective_id,
          stabilizeDisk_inj n N⟩ he)
      · exact Quot.sound ⟨(hf x).1 hx, (hf y).1 hy⟩
    · rintro ⟨y, hy⟩
      rcases hy with hy | ⟨q, hq, rfl⟩
      · obtain rfl : y = basepoint _ := hy
        exact ⟨basepoint _, rfl⟩
      · obtain ⟨t, p, hp⟩ := stabilizeDisk_surj n N q hq
        exact ⟨diskClass _ (t, p), Subtype.ext (congrArg (diskClass onSphere) hp)⟩
  let : T2Space (FiniteThom (n + 1) (Fin (1 + N))) := finiteThom_t2 _ _
  let : CompactSpace (Disk n (Fin N)) := compactDisk n
  have hline : IsCompact {x : ℝ | x^2 ≤ 1} := by
    have he : {x : ℝ | x^2 ≤ 1} = Icc (-1) 1 := by
      ext x
      simp only [mem_ofPred_eq, mem_Icc]
      constructor
      · intro h
        constructor <;> by_contra! hh <;> nlinarith
      · rintro ⟨h₁, h₂⟩
        nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 1 + x by linarith)]
    rw [he]
    exact isCompact_Icc
  let : CompactSpace LineDisk := isCompact_iff_compactSpace.1 hline
  let : CompactSpace (ThomSuspension n N) :=
    isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk
  let e := Equiv.ofBijective f hbij
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) ((continuousThomStabilization n N).subtype_mk _),
    fun _ => rfl⟩

section AttachBasepoint

open Metric
variable {X : Type} [TopologicalSpace X] (a : X)
variable [RelCWComplex (univ : Set X) {a}]

private abbrev PointedCell (d : ℕ) :=
  PLift (d = 0) ⊕ RelCWComplex.cell (univ : Set X) d

private theorem zeroFunctionBall (x : Fin 0 → ℝ) : x ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim x 0]
  exact mem_ball_self zero_lt_one

private def pointedCellMap (d : ℕ) (c : PointedCell a d) :
    PartialEquiv (Fin d → ℝ) X :=
  match c with
  | .inr c => RelCWComplex.map d c
  | .inl ⟨h⟩ =>
    { toFun := fun _ => a
      invFun := fun _ => 0
      source := ball 0 1
      target := {a}
      map_source' := fun _ _ => rfl
      map_target' := fun _ _ => mem_ball_self zero_lt_one
      left_inv' := fun x _ => by subst d; exact Subsingleton.elim _ _
      right_inv' := fun _ hx => hx.symm }

private theorem pointedCellMap_left_image (d : ℕ) (h : d = 0)
    {S : Set (Fin d → ℝ)} (hS : S.Nonempty) :
    pointedCellMap a d (.inl ⟨h⟩) '' S = {a} := by
  obtain ⟨x, hx⟩ := hS
  ext y
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨x, hx, h.symm⟩⟩

private theorem zeroSphere (x : Fin 0 → ℝ) : x ∉ sphere (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim x 0, mem_sphere, dist_self]
  norm_num

@[instance_reducible] private def absoluteCW : CWComplex (univ : Set X) where
  cell := PointedCell a
  map := pointedCellMap a
  source_eq := by
    rintro d (c | c)
    · rfl
    · exact RelCWComplex.source_eq d c
  continuousOn := by
    rintro d (c | c)
    · exact continuousOn_const
    · exact RelCWComplex.continuousOn d c
  continuousOn_symm := by
    rintro d (c | c)
    · exact continuousOn_const
    · exact RelCWComplex.continuousOn_symm d c
  pairwiseDisjoint' := by
    rintro ⟨d, c | c⟩ _ ⟨e, b | b⟩ _ hne
    · exfalso
      obtain ⟨rfl⟩ := c
      obtain ⟨rfl⟩ := b
      exact hne rfl
    · change Disjoint (pointedCellMap a d (.inl c) '' ball 0 1)
        (RelCWComplex.openCell (C := (univ : Set X)) e b)
      rw [pointedCellMap_left_image a _ c.down ⟨0, mem_ball_self zero_lt_one⟩]
      exact (RelCWComplex.disjointBase e b).symm
    · change Disjoint (RelCWComplex.openCell (C := (univ : Set X)) d c)
        (pointedCellMap a e (.inl b) '' ball 0 1)
      rw [pointedCellMap_left_image a _ b.down ⟨0, mem_ball_self zero_lt_one⟩]
      exact RelCWComplex.disjointBase d c
    · exact RelCWComplex.disjoint_openCell_of_ne (C := (univ : Set X))
        (fun h => hne (congrArg (fun z : Σ m, RelCWComplex.cell (univ : Set X) m =>
          (⟨z.1, Sum.inr z.2⟩ : Σ m, PointedCell a m)) h))
  mapsTo' := by
    classical
    rintro d (h | c)
    · have he := h.down
      subst d
      exact ⟨fun _ => ∅, fun x hx => (zeroSphere x hx).elim⟩
    · by_cases hzero : d = 0
      · subst d
        exact ⟨fun _ => ∅, fun x hx => (zeroSphere x hx).elim⟩
      obtain ⟨J, hJ⟩ := RelCWComplex.mapsTo d c
      let chosen (m : ℕ) : Finset (PointedCell a m) :=
        (J m).map Function.Embedding.inr ∪ if hm : m = 0 then {Sum.inl ⟨hm⟩} else ∅
      refine ⟨chosen, ?_⟩
      intro x hx
      rcases hJ hx with ha | h
      · refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨Nat.pos_of_ne_zero hzero,
          mem_iUnion.mpr ⟨Sum.inl ⟨rfl⟩, mem_iUnion.mpr ⟨by simp [chosen],
            ⟨0, mem_closedBall_self zero_le_one, ha.symm⟩⟩⟩⟩⟩
      · simp only [mem_iUnion] at h ⊢
        obtain ⟨m, hm, j, hj, hz⟩ := h
        exact ⟨m, hm, Sum.inr j, Finset.mem_union_left _ (Finset.mem_map_of_mem Function.Embedding.inr hj), hz⟩
  closed' := by
    intro A hA h
    apply RelCWComplex.closed' A hA
    refine ⟨fun d c => h d (.inr c), ?_⟩
    · have h0 := h 0 (.inl ⟨rfl⟩)
      rwa [pointedCellMap_left_image a _ rfl ⟨0, mem_closedBall_self zero_le_one⟩] at h0
  union' := by
    rw [← RelCWComplex.union (C := (univ : Set X)) (D := {a})]
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ⟨d, c | c, h⟩
      · rw [pointedCellMap_left_image a _ c.down ⟨0, mem_closedBall_self zero_le_one⟩] at h
        exact Or.inl h
      · exact Or.inr ⟨d, c, h⟩
    · rintro (rfl | ⟨d, c, h⟩)
      · exact ⟨0, Sum.inl ⟨rfl⟩, ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩
      · exact ⟨d, Sum.inr c, h⟩

end AttachBasepoint

open private skeletonLT_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

theorem stageConnectivity_conditional : Expected.stageConnectivity := by
  intro n N d hd
  let X := FiniteThom n (Fin N)
  let a : X := basepoint onSphere
  let ht := finiteThom_t2 n N
  obtain ⟨_, T, _, hT, _⟩ := JointGeometry.Grassmann.compatibleSchubertThomCW
  let : RelCWComplex (univ : Set X) {a} := T n N
  let C := absoluteCW a
  let B : BasedCW.{0} :=
    { toBasedSpace := based X a
      hausdorff := ht
      cells := C
      pointCell := ⟨Sum.inl ⟨rfl⟩, ⟨0, zeroFunctionBall 0, rfl⟩⟩ }
  let := JointGeometry.SpaceCofibers.cwStructure B
  let : CWComplex (univ : Set B.toBasedSpace) := B.cells
  have hs (k : ℕ) (hk : k ≤ n) (hk' : 0 < k) :
      P202.Cellular.skeletonLT B.toBasedSpace k = {a} := by
    rw [skeletonLT_eq B]
    apply Set.ext
    intro x
    change x ∈ CWComplex.skeletonLT (univ : Set B.toBasedSpace) (k : ℕ∞) ↔ x = a
    refine CWComplex.mem_skeletonLT_iff.trans ?_
    constructor
    · rintro ⟨m, hm, c, hx⟩
      have hm' : m < n := by exact (ENat.natCast_lt_natCast.mp hm).trans_le hk
      change PointedCell a m at c
      rcases c with h | c
      · change x ∈ pointedCellMap a m (.inl h) '' Metric.ball 0 1 at hx
        rwa [pointedCellMap_left_image a _ h.down ⟨0, Metric.mem_ball_self zero_lt_one⟩] at hx
      · obtain ⟨e, _⟩ := hT n N m
        have := (e c).property
        omega
    · rintro rfl
      exact ⟨0, by exact_mod_cast hk', Sum.inl ⟨rfl⟩, ⟨0, zeroFunctionBall 0, rfl⟩⟩
  have hz (g : π_ d X a) : g = ⟦GenLoop.const⟧ := by
    induction g using Quotient.inductionOn with
    | _ loop =>
      let e := P202.Topology.DiskCylinder.cube d
      let f : C(P202.Cellular.Disk d, B.toBasedSpace) :=
        loop.val.comp ⟨e, e.continuous⟩
      have hboundary (z : P202.Cellular.Sphere d) :
          e (P202.Cellular.boundaryInclusion d z) ∈ Cube.boundary (Fin d) :=
        (P202.Topology.DiskCylinder.cube_boundary d _).2 (by
          change ‖z.val‖ = 1
          simpa only [Metric.mem_sphere, dist_zero_right] using z.property)
      have hb (z : P202.Cellular.Sphere d) :
          f (P202.Cellular.boundaryInclusion d z) ∈ P202.Cellular.skeletonLT B.toBasedSpace d := by
        by_cases h : d = 0
        · subst d
          have hz : ‖z.val‖ = 1 := by
            simpa only [Metric.mem_sphere, dist_zero_right] using z.property
          rw [Subsingleton.elim z.val 0, norm_zero] at hz
          exact (zero_ne_one hz).elim
        · rw [hs d hd.le (Nat.pos_of_ne_zero h)]
          exact GenLoop.boundary loop _ (hboundary z)
      obtain ⟨H, h₀, hfix, h₁⟩ :=
        P202.Topology.CellularApproximation.diskCompression d f hb
      apply Quotient.sound
      refine ⟨⟨⟨⟨fun p => H (e.symm p.2, p.1),
        H.continuous.comp ((e.symm.continuous.comp continuous_snd).prodMk continuous_fst)⟩,
        ?_, ?_⟩, ?_⟩⟩
      · intro x
        change H (e.symm x, 0) = loop x
        rw [h₀]
        change loop (e (e.symm x)) = loop x
        rw [e.apply_symm_apply]
      · intro x
        have h := h₁ (e.symm x)
        rw [hs (d + 1) (Nat.succ_le_of_lt hd) (Nat.succ_pos d)] at h
        exact h
      · intro t x hx
        have he : ‖(e.symm x).val‖ = 1 := (P202.Topology.DiskCylinder.cube_boundary d _).mp
          (by simpa [e] using hx)
        let z : P202.Cellular.Sphere d :=
          ⟨(e.symm x).val, by simpa [Metric.mem_sphere, dist_zero_right] using he⟩
        have hz : P202.Cellular.boundaryInclusion d z = e.symm x := rfl
        have h := hfix z t
        rw [hz] at h
        change H (e.symm x, t) = loop x
        exact h.trans (congrArg loop (e.apply_symm_apply x))
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem connective_conditional : Expected.connective :=
  connective_of_stageConnectivity stageConnectivity_conditional

private theorem isometric_squaredLength {L K : ℕ} (A : IsometricEmbedding L K)
    (v : Fin L → ℝ) : squaredLength (A.val *ᵥ v) = squaredLength v := by
  have h (x : Fin L → ℝ) : squaredLength x = x ⬝ᵥ x := by simp [squaredLength, dotProduct, pow_two]
  have h' (x : Fin K → ℝ) : squaredLength x = x ⬝ᵥ x := by simp [squaredLength, dotProduct, pow_two]
  rw [h, h', ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, A.property,
    Matrix.one_mulVec]

/-- Conjugation of the projector and transport of the disk vector along a
linear isometric embedding. -/
private def pushDisk {s L K : ℕ} (A : IsometricEmbedding L K) (p : Disk s (Fin L)) :
    Disk s (Fin K) := by
  have hA := A.property
  let P := p.val.val.1
  let v := p.val.val.2
  have hP : ProjectorCondition s (A.val * P.val * A.valᵀ) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, P.property.1,
        Matrix.mul_assoc]
    · calc
        (A.val * P.val * A.valᵀ) * (A.val * P.val * A.valᵀ) =
            A.val * (P.val * (A.valᵀ * A.val) * P.val) * A.valᵀ := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hA, Matrix.mul_one, P.property.2.1]
    · rw [Matrix.trace_mul_cycle, hA,
        Matrix.one_mul]
      exact P.property.2.2
  refine ⟨⟨(⟨A.val * P.val * A.valᵀ, hP⟩, A.val *ᵥ v), ?_⟩, ?_⟩
  · change (A.val * P.val * A.valᵀ) *ᵥ (A.val *ᵥ v) = A.val *ᵥ v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ A.valᵀ A.val,
      hA, Matrix.one_mulVec]
    exact congrArg (A.val *ᵥ ·) p.val.property
  · exact (isometric_squaredLength A v).trans_le p.property

private theorem continuous_pushDisk {s L K : ℕ} :
    Continuous (fun p : IsometricEmbedding L K × Disk s (Fin L) => pushDisk p.1 p.2) := by
  have hA : Continuous (fun p : IsometricEmbedding L K × Disk s (Fin L) => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hp : Continuous (fun p : IsometricEmbedding L K × Disk s (Fin L) => p.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hP : Continuous (fun p : IsometricEmbedding L K × Disk s (Fin L) => p.2.val.val.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp hp)
  exact ((((hA.matrix_mul hP).matrix_mul hA.matrix_transpose).subtype_mk _).prodMk
    (hA.matrix_mulVec (continuous_snd.comp hp))).subtype_mk _ |>.subtype_mk _

/-- A family of placements and a continuous disk formula induce a based
homotopy on the product-disk quotient. -/
private def pushThomHomotopy {D : Type} [TopologicalSpace D] {s L K : ℕ}
    (faces : D → Prop) (f : C(D, Disk s (Fin L))) (hf : ∀ x, faces x → onSphere (f x))
    (A : C(I, IsometricEmbedding L K)) :
    C(I × BasedCollapse faces, FiniteThom s (Fin K)) := by
  let g : C(I × D, FiniteThom s (Fin K)) :=
    ⟨fun p => diskClass onSphere (pushDisk (A p.1) (f p.2)),
      (continuous_quot_mk.comp continuous_inr).comp ((continuous_pushDisk).comp
        ((A.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd)))⟩
  let G : I × (Unit ⊕ D) → FiniteThom s (Fin K) :=
    fun p => Sum.elim (fun _ => basepoint _) (fun x => g (p.1, x)) p.2
  have hG : Continuous G := by
    let F (x : Unit ⊕ D) : C(I, FiniteThom s (Fin K)) :=
      match x with
      | .inl _ => ContinuousMap.const _ (basepoint _)
      | .inr x => ⟨fun t => g (t, x), g.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hF : Continuous F := by
      apply continuous_sum_dom.2
      refine ⟨continuous_of_discreteTopology, ContinuousMap.continuous_of_continuous_uncurry _ ?_⟩
      exact g.continuous.comp continuous_swap
    convert (ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩).comp continuous_swap using 1
    funext p
    obtain ⟨t, x⟩ := p
    cases x <;> rfl
  have hb (t : I) (x : Unit ⊕ D) (hx : x ∈ collapsedSet faces) :
      G (t, x) = basepoint onSphere := by
    cases x with
    | inl => rfl
    | inr x =>
      apply diskClass_eq_point_of_boundary
      change squaredLength ((A t).val *ᵥ (f x).val.val.2) = 1
      rw [isometric_squaredLength]
      exact hf x hx
  exact liftInterval ⟨G, hG⟩ fun t x y h => (hb t x h.1).trans (hb t y h.2).symm

private def coordinateMatrix {L K : ℕ} (e : Fin L ↪ Fin K) : IsometricEmbedding L K :=
  ⟨Matrix.of (fun i j => if i = e j then 1 else 0), by
    ext i j
    classical
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst j
      change (∑ k, (if k = e i then (1 : ℝ) else 0) * (if k = e i then 1 else 0)) = _
      simp [apply_ite]
    · have he := fun h' : e i = e j => h (e.injective h')
      change (∑ k, (if k = e i then (1 : ℝ) else 0) * (if k = e j then 1 else 0)) = _
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ite_eq_right he, ite_eq_right h]⟩

private theorem coordinate_mulVec_range {L K : ℕ} (e : Fin L ↪ Fin K)
    (v : Fin L → ℝ) (i : Fin L) : ((coordinateMatrix e).val *ᵥ v) (e i) = v i := by
  simp [Matrix.mulVec, dotProduct, coordinateMatrix, e.injective.eq_iff, ite_mul]

private theorem coordinate_mulVec_outside {L K : ℕ} (e : Fin L ↪ Fin K)
    (v : Fin L → ℝ) (i : Fin K) (hi : i ∉ Set.range e) :
    ((coordinateMatrix e).val *ᵥ v) i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  have h : i ≠ e j := fun h => hi ⟨j, h.symm⟩
  simp [coordinateMatrix, h]

private theorem coordinate_conjugate_range {L K : ℕ} (e : Fin L ↪ Fin K)
    (P : Matrix (Fin L) (Fin L) ℝ) (i j : Fin L) :
    ((coordinateMatrix e).val * P * (coordinateMatrix e).valᵀ) (e i) (e j) = P i j := by
  simp [Matrix.mul_apply, coordinateMatrix, e.injective.eq_iff, ite_mul, mul_ite]

private theorem coordinate_conjugate_outside {L K : ℕ} (e : Fin L ↪ Fin K)
    (P : Matrix (Fin L) (Fin L) ℝ) (i j : Fin K) (h : i ∉ Set.range e ∨ j ∉ Set.range e) :
    ((coordinateMatrix e).val * P * (coordinateMatrix e).valᵀ) i j = 0 := by
  classical
  rcases h with h | h
  · have he (k) : i ≠ e k := fun h' => h ⟨k, h'.symm⟩
    simp [Matrix.mul_apply, coordinateMatrix, he]
  · have he (k) : j ≠ e k := fun h' => h ⟨k, h'.symm⟩
    simp [Matrix.mul_apply, coordinateMatrix, he]

private theorem pushDisk_coordinates_comp {s L K M : ℕ} (f : Fin L ↪ Fin K)
    (g : Fin K ↪ Fin M) (p : Disk s (Fin L)) :
    pushDisk (coordinateMatrix g) (pushDisk (coordinateMatrix f) p) =
      pushDisk (coordinateMatrix (f.trans g)) p := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    change ((coordinateMatrix g).val *
      ((coordinateMatrix f).val * p.val.val.1.val * (coordinateMatrix f).valᵀ) *
       (coordinateMatrix g).valᵀ) i j =
      ((coordinateMatrix (f.trans g)).val * p.val.val.1.val *
        (coordinateMatrix (f.trans g)).valᵀ) i j
    by_cases hi : i ∈ range g
    · obtain ⟨i, rfl⟩ := hi
      by_cases hj : j ∈ range g
      · obtain ⟨j, rfl⟩ := hj
        rw [coordinate_conjugate_range]
        by_cases hi : i ∈ range f
        · obtain ⟨i, rfl⟩ := hi
          by_cases hj : j ∈ range f
          · obtain ⟨j, rfl⟩ := hj
            rw [coordinate_conjugate_range]
            exact (coordinate_conjugate_range (f.trans g) p.val.val.1.val i j).symm
          · rw [coordinate_conjugate_outside _ _ _ _ (Or.inr hj)]
            symm
            exact coordinate_conjugate_outside _ _ _ _ (Or.inr fun ⟨x, hx⟩ =>
              hj ⟨x, g.injective hx⟩)
        · rw [coordinate_conjugate_outside _ _ _ _ (Or.inl hi)]
          symm
          exact coordinate_conjugate_outside _ _ _ _ (Or.inl fun ⟨x, hx⟩ =>
            hi ⟨x, g.injective hx⟩)
      · rw [coordinate_conjugate_outside _ _ _ _ (Or.inr hj)]
        symm
        exact coordinate_conjugate_outside _ _ _ _ (Or.inr fun ⟨x, hx⟩ => hj ⟨f x, hx⟩)
    · rw [coordinate_conjugate_outside _ _ _ _ (Or.inl hi)]
      symm
      exact coordinate_conjugate_outside _ _ _ _ (Or.inl fun ⟨x, hx⟩ => hi ⟨f x, hx⟩)
  · funext i
    change ((coordinateMatrix g).val *ᵥ ((coordinateMatrix f).val *ᵥ p.val.val.2)) i =
      ((coordinateMatrix (f.trans g)).val *ᵥ p.val.val.2) i
    by_cases hi : i ∈ range g
    · obtain ⟨i, rfl⟩ := hi
      rw [coordinate_mulVec_range]
      by_cases hi : i ∈ range f
      · obtain ⟨i, rfl⟩ := hi
        rw [coordinate_mulVec_range]
        exact (coordinate_mulVec_range (f.trans g) p.val.val.2 i).symm
      · rw [coordinate_mulVec_outside _ _ _ hi]
        exact (coordinate_mulVec_outside _ _ _ fun ⟨x, hx⟩ => hi ⟨x, g.injective hx⟩).symm
    · rw [coordinate_mulVec_outside _ _ _ hi]
      exact (coordinate_mulVec_outside _ _ _ fun ⟨x, hx⟩ => hi ⟨f x, hx⟩).symm

private theorem includeDisk_eq_pushDisk (s L : ℕ) (p : Disk s (Fin L)) :
    includeDisk s L p = pushDisk (coordinateMatrix (Fin.castLEEmb (Nat.le_succ L))) p := by
  let e := Fin.castLEEmb (Nat.le_succ L)
  have hlast : Fin.last L ∉ range e := by
    rintro ⟨x, hx⟩
    have h := congrArg Fin.val hx
    change x.val = L at h
    omega
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · change (coordinateInclusion s L p.val.val.1).val _ _ =
        ((_ * _ * _) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) _ _
      rw [coordinate_conjugate_outside e _ _ _ (Or.inl hlast)]
      simp [coordinateInclusion, changeRank, UniversalBundle.reindex, Matrix.reindex_apply, blockSum,
        finSumFinEquiv_symm_last, zeroPlane]
    · change (coordinateInclusion s L p.val.val.1).val _ _ =
        ((_ * _ * _) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) _ _
      rw [coordinate_conjugate_outside e _ _ _ (Or.inl hlast)]
      simp [coordinateInclusion, changeRank, UniversalBundle.reindex, Matrix.reindex_apply, blockSum,
        finSumFinEquiv_symm_last]
    · change (coordinateInclusion s L p.val.val.1).val _ _ =
        ((_ * _ * _) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) _ _
      rw [coordinate_conjugate_outside e _ _ _ (Or.inr hlast)]
      simp [coordinateInclusion, changeRank, UniversalBundle.reindex, Matrix.reindex_apply, blockSum,
        finSumFinEquiv_symm_last]
    · change (coordinateInclusion s L p.val.val.1).val _ _ =
        ((_ * _ * _) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (e i) (e j)
      rw [coordinate_conjugate_range]
      simp [coordinateInclusion, changeRank, UniversalBundle.reindex, Matrix.reindex_apply, blockSum]
  · funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · change (includeDisk s L p).val.val.2 (Fin.last L) =
        ((coordinateMatrix e).val *ᵥ p.val.val.2) (Fin.last L)
      rw [coordinate_mulVec_outside _ _ _ hlast]
      simp [includeDisk, includeTotal, changeTotalRank, reindexTotal, blockTotal, Function.comp_apply,
        finSumFinEquiv_symm_last, zeroVector]
    · change (includeDisk s L p).val.val.2 i.castSucc =
        ((coordinateMatrix e).val *ᵥ p.val.val.2) (e i)
      rw [coordinate_mulVec_range]
      simp [includeDisk, includeTotal, changeTotalRank, reindexTotal, blockTotal, Function.comp_apply]

private theorem finiteToUniversal_pushDisk_castLE {s L K : ℕ} (h : L ≤ K) (p : Disk s (Fin L)) :
    finiteToUniversalThom s K (diskClass onSphere (pushDisk (coordinateMatrix (Fin.castLEEmb h)) p)) =
      finiteToUniversalThom s L (diskClass onSphere p) := by
  induction K, h using Nat.le_induction with
  | base =>
    have hm : (coordinateMatrix (Fin.castLEEmb (le_refl L))).val =
        (1 : Matrix (Fin L) (Fin L) ℝ) := by
      ext i j
      rw [Matrix.one_apply]
      rfl
    apply congrArg (fun q => finiteToUniversalThom s L (diskClass onSphere q))
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change _ * p.val.val.1.val * _ᵀ = _
      rw [hm, transpose_one, Matrix.one_mul, Matrix.mul_one]
    · change _ *ᵥ p.val.val.2 = _
      rw [hm, Matrix.one_mulVec]
  | succ K h ih =>
    have he : Fin.castLEEmb (Nat.le_succ_of_le h) =
        (Fin.castLEEmb h).trans (Fin.castLEEmb (Nat.le_succ K)) := by
      ext i
      rfl
    rw [he, ← pushDisk_coordinates_comp, ← includeDisk_eq_pushDisk]
    exact (congrArg (diskClass (universalOnSphere s))
      (Quot.sound (Next.step (f := includeDisk s) K
        (pushDisk (coordinateMatrix (Fin.castLEEmb h)) p)))).symm.trans ih

open private continuousSquaredLength continuousBlockDisk from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private theorem continuous_orderedDisk {r s : ℕ} {ι : Type} [Fintype ι] {N : ℕ}
    (h : r = s) (e : ι ≃ Fin N) : Continuous (orderedDisk h e) := by
  have hp : Continuous (fun p : Disk r ι => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact continuous_matrix fun i j =>
      ((continuous_subtype_val.comp (continuous_fst.comp hp)).matrix_elem (e.symm i) (e.symm j))
  · exact continuous_pi fun i => (continuous_apply (e.symm i)).comp (continuous_snd.comp hp)

private theorem continuous_productDisk {n m N M : ℕ} :
    Continuous (fun p : Disk n (Fin N) × Disk m (Fin M) => productDisk p.1 p.2) :=
  (continuous_orderedDisk rfl finSumFinEquiv).comp continuousBlockDisk

private def productDiskMap (n m N M : ℕ) :
    C(Disk n (Fin N) × Disk m (Fin M), Disk (n + m) (Fin (N + M))) :=
  ⟨fun p => productDisk p.1 p.2, continuous_productDisk⟩

private def orderedDiskMap {r s : ℕ} {ι : Type} [Fintype ι] {N : ℕ}
    (h : r = s) (e : ι ≃ Fin N) : C(Disk r ι, Disk s (Fin N)) :=
  ⟨orderedDisk h e, continuous_orderedDisk h e⟩

private theorem productDisk_length {n m N M : ℕ} (p : Disk n (Fin N)) (q : Disk m (Fin M)) :
    squaredLength (productDisk p q).val.val.2 = 1 -
      (1 - squaredLength p.val.val.2) * (1 - squaredLength q.val.val.2) := by
  change squaredLength ((roundBlock p q).val.2 ∘ finSumFinEquiv.symm) = _
  rw [squaredLength_reindex, roundBlock_length]

private theorem coordinate_sq_le_length {K : ℕ} (v : Fin K → ℝ) (i : Fin K) :
    (v i)^2 ≤ squaredLength v :=
  Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

private theorem normalizeHomotopy {D : Type} [TopologicalSpace D] {s K : ℕ}
    (faces : D → Prop) (f g : C(D, Disk s (Fin K)))
    (hP : ∀ x, (f x).val.val.1 = (g x).val.val.1)
    (hlen : ∀ x, squaredLength (f x).val.val.2 = squaredLength (g x).val.val.2)
    (hsign : ∀ x, 0 ≤ (f x).val.val.2 ⬝ᵥ (g x).val.val.2)
    (hf : ∀ x, faces x → onSphere (f x)) :
    FiniteThomHomotopy faces f g := by
  let v (x : D) := (f x).val.val.2
  let w (x : D) := (g x).val.val.2
  let r (x : D) := squaredLength (v x)
  let b (p : I × D) : Fin K → ℝ := (1 - (p.1 : ℝ)) • v p.2 + (p.1 : ℝ) • w p.2
  let u (p : I × D) : Fin K → ℝ := Real.sqrt (r p.2 / squaredLength (b p)) • b p
  have hlen_b (p : I × D) : squaredLength (b p) =
      ((1 - (p.1 : ℝ))^2 + (p.1 : ℝ)^2) * r p.2 +
        (2 * (1 - (p.1 : ℝ)) * (p.1 : ℝ)) * (v p.2 ⬝ᵥ w p.2) := by
    have hr := hlen p.2
    change (∑ i, (v p.2 i)^2) = ∑ i, (w p.2 i)^2 at hr
    simp only [b, squaredLength, Pi.add_apply, Pi.smul_apply, smul_eq_mul, r, dotProduct]
    simp_rw [show ∀ a b x y : ℝ, (a * x + b * y)^2 =
      a^2 * x^2 + b^2 * y^2 + (2 * a * b) * (x * y) by intros; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hr, add_mul]
  have hpos (p : I × D) (hp : 0 < r p.2) : 0 < squaredLength (b p) := by
    rw [hlen_b]
    have hn : 0 < (1 - (p.1 : ℝ))^2 + (p.1 : ℝ)^2 := by nlinarith [sq_nonneg (2 * (p.1 : ℝ) - 1)]
    exact add_pos_of_pos_of_nonneg (mul_pos hn hp)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr p.1.property.2))
        p.1.property.1) (hsign p.2))
  have hlen_u (p : I × D) : squaredLength (u p) = r p.2 := by
    by_cases hp : r p.2 = 0
    · simp [u, hp, squaredLength]
    · have hr := lt_of_le_of_ne (squaredLength_nonneg (v p.2)) (Ne.symm hp)
      rw [show u p = Real.sqrt (r p.2 / squaredLength (b p)) • b p from rfl,
        squaredLength_smul, Real.sq_sqrt (div_nonneg hr.le (hpos p hr).le),
        div_mul_cancel₀ _ (hpos p hr).ne']
  have hpv : Continuous v := continuous_snd.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp f.continuous))
  have hpw : Continuous w := continuous_snd.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp g.continuous))
  have hr : Continuous r := continuousSquaredLength.comp hpv
  have hb : Continuous b := ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (hpv.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
      (hpw.comp continuous_snd))
  have hu : Continuous u := by
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : r p.2 = 0
    · have hz : u p i = 0 := by simp [u, hp]
      change Filter.Tendsto (fun q => u q i) (nhds p) (nhds (u p i))
      rw [hz]
      have ht : Filter.Tendsto (fun q : I × D => Real.sqrt (r q.2)) (nhds p) (nhds 0) := by
        have ht : ContinuousAt (fun q : I × D => Real.sqrt (r q.2)) p :=
          (Real.continuous_sqrt.comp (hr.comp continuous_snd)).continuousAt
        change Filter.Tendsto _ _ (nhds (Real.sqrt (r p.2))) at ht
        rwa [hp, Real.sqrt_zero] at ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ht.neg) ht
        (fun q => show -Real.sqrt (r q.2) ≤ u q i from
          (abs_le.mp (Real.abs_le_sqrt ((coordinate_sq_le_length (u q) i).trans_eq (hlen_u q)))).1)
        (fun q => show u q i ≤ Real.sqrt (r q.2) from
          (abs_le.mp (Real.abs_le_sqrt ((coordinate_sq_le_length (u q) i).trans_eq (hlen_u q)))).2)
    · have hp' := hpos p (lt_of_le_of_ne (squaredLength_nonneg _) (Ne.symm hp))
      exact (Real.continuous_sqrt.continuousAt.comp
        (((hr.comp continuous_snd).continuousAt).div
          ((continuousSquaredLength.comp hb).continuousAt) hp'.ne')).mul
        ((continuous_apply i).comp hb).continuousAt
  let F (p : I × D) : Disk s (Fin K) :=
    ⟨⟨((f p.2).val.val.1, u p), by
      have hv : (f p.2).val.val.1.val *ᵥ v p.2 = v p.2 := (f p.2).val.property
      have hw : (f p.2).val.val.1.val *ᵥ w p.2 = w p.2 := by
        rw [hP]
        exact (g p.2).val.property
      change (f p.2).val.val.1.val *ᵥ u p = u p
      simp only [u, b, Matrix.mulVec_smul, Matrix.mulVec_add, hv, hw]⟩,
      (hlen_u p).trans_le (f p.2).property⟩
  have hF : Continuous F :=
    (((continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd)))).prodMk hu).subtype_mk _).subtype_mk _
  have hend₀ (x : D) : F (0, x) = f x := by
    apply Subtype.ext
    apply Subtype.ext
    change ((f x).val.val.1, u (0, x)) = ((f x).val.val.1, v x)
    congr 1
    have h : b (0, x) = v x := by simp [b]
    change Real.sqrt (r x / squaredLength (b (0, x))) • b (0, x) = v x
    rw [h]
    by_cases hz : r x = 0
    · funext i
      have hi := coordinate_sq_le_length (v x) i
      change (v x i)^2 ≤ r x at hi
      rw [hz] at hi
      have e : v x i = 0 := by nlinarith
      change (Real.sqrt (r x / r x) • v x) i = _
      simp [hz, e]
    · change Real.sqrt (r x / r x) • v x = v x
      rw [div_self hz, Real.sqrt_one, one_smul]
  have hend₁ (x : D) : F (1, x) = g x := by
    apply Subtype.ext
    apply Subtype.ext
    change ((f x).val.val.1, u (1, x)) = ((g x).val.val.1, w x)
    refine Prod.ext (hP x) ?_
    change u (1, x) = w x
    have h : b (1, x) = w x := by simp [b]
    change Real.sqrt (r x / squaredLength (b (1, x))) • b (1, x) = w x
    rw [h, ← hlen x]
    by_cases hz : r x = 0
    · funext i
      have hi := coordinate_sq_le_length (w x) i
      rw [← hlen x] at hi
      change (w x i)^2 ≤ r x at hi
      rw [hz] at hi
      have e : w x i = 0 := by nlinarith
      change (Real.sqrt (r x / r x) • w x) i = _
      simp [hz, e]
    · change Real.sqrt (r x / r x) • w x = w x
      rw [div_self hz, Real.sqrt_one, one_smul]
  let G : I × (Unit ⊕ D) → FiniteThom s (Fin K) :=
    fun p => Sum.elim (fun _ => basepoint _) (fun x => diskClass onSphere (F (p.1, x))) p.2
  have hG : Continuous G := by
    let H (x : Unit ⊕ D) : C(I, FiniteThom s (Fin K)) :=
      match x with
      | .inl _ => ContinuousMap.const _ (basepoint _)
      | .inr x => ⟨fun t => diskClass _ (F (t, x)),
          (continuous_quot_mk.comp continuous_inr).comp
            (hF.comp (continuous_id.prodMk continuous_const))⟩
    have hH : Continuous H := by
      apply continuous_sum_dom.2
      refine ⟨continuous_of_discreteTopology, ContinuousMap.continuous_of_continuous_uncurry _ ?_⟩
      exact (continuous_quot_mk.comp continuous_inr).comp (hF.comp continuous_swap)
    convert (ContinuousMap.continuous_uncurry_of_continuous ⟨H, hH⟩).comp continuous_swap using 1
    funext p
    obtain ⟨t, x⟩ := p
    cases x <;> rfl
  have hfaces (t : I) (x : Unit ⊕ D) (hx : x ∈ collapsedSet faces) :
      G (t, x) = basepoint onSphere := by
    cases x with
    | inl => rfl
    | inr x =>
      apply diskClass_eq_point_of_boundary
      exact (hlen_u (t, x)).trans (hf x hx)
  let H := liftInterval (r := basedCollapseRel faces) ⟨G, hG⟩ fun t x y h => (hfaces t x h.1).trans (hfaces t y h.2).symm
  refine ⟨K, H, fun _ => rfl, ?_, ?_⟩
  · intro x
    exact congrArg (fun p => finiteToUniversalThom s K (diskClass onSphere p)) (hend₀ x)
  · intro x
    exact congrArg (fun p => finiteToUniversalThom s K (diskClass onSphere p)) (hend₁ x)

private theorem orderedDisk_length {r s : ℕ} {ι : Type} [Fintype ι] {N : ℕ}
    (h : r = s) (e : ι ≃ Fin N) (p : Disk r ι) :
    squaredLength (orderedDisk h e p).val.val.2 = squaredLength p.val.val.2 :=
  squaredLength_reindex e p.val.val.2

private theorem finiteToUniversal_orderedDisk_cast {s L K : ℕ} (h : L = K)
    (p : Disk s (Fin L)) :
    finiteToUniversalThom s K (diskClass onSphere (orderedDisk rfl (finCongr h) p)) =
      finiteToUniversalThom s L (diskClass onSphere p) := by
  subst K
  rfl

private theorem finAssoc_first {N M K : ℕ} (i : Fin N) :
    Fin.cast (Nat.add_assoc N M K) (Fin.castAdd K (Fin.castAdd M i)) =
      Fin.castAdd (M + K) i := Fin.ext rfl

private theorem finAssoc_second {N M K : ℕ} (i : Fin M) :
    Fin.cast (Nat.add_assoc N M K) (Fin.castAdd K (Fin.natAdd N i)) =
      Fin.natAdd N (Fin.castAdd K i) := Fin.ext rfl

private theorem finAssoc_third {N M K : ℕ} (i : Fin K) :
    Fin.cast (Nat.add_assoc N M K) (Fin.natAdd (N + M) i) =
      Fin.natAdd N (Fin.natAdd M i) := Fin.ext (Nat.add_assoc N M i.val)

set_option maxHeartbeats 1000000 in
theorem blockAssociativity_conditional : Expected.blockAssociativity := by
  intro n m k N M K
  let D := Disk n (Fin N) × Disk m (Fin M) × Disk k (Fin K)
  let faces (p : D) := onSphere p.1 ∨ onSphere p.2.1 ∨ onSphere p.2.2
  let a : C(D, Disk n (Fin N)) := ⟨Prod.fst, continuous_fst⟩
  let b : C(D, Disk m (Fin M)) := ⟨fun p => p.2.1, continuous_fst.comp continuous_snd⟩
  let c : C(D, Disk k (Fin K)) := ⟨fun p => p.2.2, continuous_snd.comp continuous_snd⟩
  let f : C(D, Disk (n + m + k) (Fin (N + M + K))) :=
    (productDiskMap (n + m) k (N + M) K).comp (((productDiskMap n m N M).comp (a.prodMk b)).prodMk c)
  let g₀ : C(D, Disk (n + m + k) (Fin (N + (M + K)))) :=
    (orderedDiskMap (Nat.add_assoc n m k).symm (Equiv.refl (Fin (N + (M + K))))).comp
      ((productDiskMap n (m + k) N (M + K)).comp (a.prodMk ((productDiskMap m k M K).comp (b.prodMk c))))
  let g : C(D, Disk (n + m + k) (Fin (N + M + K))) :=
    (orderedDiskMap rfl (finCongr (Nat.add_assoc N M K).symm)).comp g₀
  have hP (p : D) : (f p).val.val.1 = (g p).val.val.1 := by
    apply Subtype.ext
    ext i j
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i)
      (fun i => ?_) i <;>
      refine Fin.addCases (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j)
        (fun j => ?_) j <;>
      simp only [f, g, g₀, a, b, c, productDiskMap, orderedDiskMap, ContinuousMap.comp_apply,
        ContinuousMap.prod_eval, ContinuousMap.coe_mk, productDisk, orderedDisk, reindexDisk,
        reindexTotal, changeTotalRank, changeRank, UniversalBundle.reindex, Matrix.reindex_apply,
        Matrix.submatrix_apply, blockDisk, roundBlock, blockTotal, scaleTotal, blockSum,
        finAssoc_first, finAssoc_second, finAssoc_third, finCongr_symm, finCongr_apply,
        Equiv.refl_symm, Equiv.refl_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply]
  have hlen (p : D) : squaredLength (f p).val.val.2 = squaredLength (g p).val.val.2 := by
    change squaredLength (productDisk (productDisk p.1 p.2.1) p.2.2).val.val.2 =
      squaredLength (orderedDisk rfl (finCongr (Nat.add_assoc N M K).symm)
        (orderedDisk (Nat.add_assoc n m k).symm (Equiv.refl _)
          (productDisk p.1 (productDisk p.2.1 p.2.2)))).val.val.2
    simp only [orderedDisk_length, productDisk_length]
    ring
  have hsign (p : D) : 0 ≤ (f p).val.val.2 ⬝ᵥ (g p).val.val.2 := by
    apply Finset.sum_nonneg
    intro i _
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i)
      (fun i => ?_) i <;>
      simp only [f, g, g₀, a, b, c, productDiskMap, orderedDiskMap, ContinuousMap.comp_apply,
        ContinuousMap.prod_eval, ContinuousMap.coe_mk, productDisk, orderedDisk, reindexDisk,
        reindexTotal, changeTotalRank, blockDisk, roundBlock, blockTotal, scaleTotal,
        Function.comp_apply, finCongr_symm, finCongr_apply, finAssoc_first, finAssoc_second,
        finAssoc_third, Equiv.refl_symm, Equiv.refl_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
        smul_eq_mul] <;>
      first
      | rw [show ∀ a b c d x : ℝ, (a * (b * x)) * (c * (d * x)) =
          (a * b * c * d) * x^2 by intros; ring]
        positivity
      | rw [show ∀ a b c x : ℝ, (a * x) * (b * (c * x)) =
          (a * b * c) * x^2 by intros; ring]
        positivity
      | rw [show ∀ a b c x : ℝ, (a * (b * x)) * (c * x) =
          (a * b * c) * x^2 by intros; ring]
        positivity
  have hf (p : D) (hp : faces p) : onSphere (f p) := by
    change squaredLength (productDisk (productDisk p.1 p.2.1) p.2.2).val.val.2 = 1
    rw [productDisk_length, productDisk_length]
    rcases hp with h | h | h <;> unfold onSphere at h <;> simp [h]
  obtain ⟨L, H, hbase, h₀, h₁⟩ := normalizeHomotopy faces f g hP hlen hsign hf
  refine ⟨L, H, hbase, h₀, fun p => (h₁ p).trans ?_⟩
  exact finiteToUniversal_orderedDisk_cast _ (g₀ p)

/-- Compare two coordinate placements of one disk formula in a common finite
stage by moving each into the same disjoint copy of its source. -/
private theorem coordinatePlacementHomotopy {D : Type} [TopologicalSpace D]
    {s L R K : ℕ} (faces : D → Prop) (f : C(D, Disk s (Fin L)))
    (hf : ∀ x, faces x → onSphere (f x)) (h : L ≤ K)
    (e : Fin L ↪ Fin R) (hRK : R ≤ K) :
    FiniteThomHomotopy faces f (fun x => pushDisk (coordinateMatrix e) (f x)) := by
  let a := Fin.castLEEmb h
  let b := e.trans (Fin.castLEEmb hRK)
  let top := Fin.castLEEmb (Nat.le_add_right K L)
  -- Use the proved family result so the endpoints of both paths are prescribed.
  obtain ⟨HA, ha₀, ha'₀, ha₁, ha'₁⟩ :=
    embeddingCoherence_conditional Unit L K (ContinuousMap.const _ (coordinateMatrix a))
  obtain ⟨HB, hb₀, hb'₀, hb₁, hb'₁⟩ :=
    embeddingCoherence_conditional Unit L K (ContinuousMap.const _ (coordinateMatrix b))
  let pathA : C(I, IsometricEmbedding L (K + L)) :=
    HA.comp ⟨fun t => (t, ()), continuous_id.prodMk continuous_const⟩
  let pathB : C(I, IsometricEmbedding L (K + L)) :=
    HB.comp ⟨fun t => (t, ()), continuous_id.prodMk continuous_const⟩
  have hp₀ (d : Fin L ↪ Fin K) (P : IsometricEmbedding L (K + L))
      (h₁ : ∀ i j, P.val (Fin.castAdd L i) j = (coordinateMatrix d).val i j)
      (h₂ : ∀ i j, P.val (Fin.natAdd K i) j = 0) :
      P = coordinateMatrix (d.trans top) := by
    apply Subtype.ext
    ext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [h₁]
      simp only [coordinateMatrix, Matrix.of_apply, Function.Embedding.trans_apply]
      change (if i = d j then (1 : ℝ) else 0) =
        if Fin.castAdd L i = Fin.castAdd L (d j) then 1 else 0
      simp only [(Fin.castAdd_injective K L).eq_iff]
    · rw [h₂]
      simp only [coordinateMatrix, Matrix.of_apply, Function.Embedding.trans_apply]
      have hz : Fin.natAdd K i ≠ top (d j) := by
        intro hh
        have hx := congrArg Fin.val hh
        change K + i.val = (d j).val at hx
        omega
      rw [ite_eq_right hz]
  have eA : pathA 0 = coordinateMatrix (a.trans top) :=
    hp₀ a _ (ha₀ ()) (ha'₀ ())
  have eB : pathB 0 = coordinateMatrix (b.trans top) :=
    hp₀ b _ (hb₀ ()) (hb'₀ ())
  have hmid : pathA 1 = pathB 1 := by
    apply Subtype.ext
    ext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact (ha₁ () i j).trans (hb₁ () i j).symm
    · exact (ha'₁ () i j).trans (hb'₁ () i j).symm
  let F (P : IsometricEmbedding L (K + L)) : C(BasedCollapse faces, FiniteThom s (Fin (K + L))) :=
    ⟨fun x => pushThomHomotopy faces f hf (ContinuousMap.const _ P) (0, x),
      (pushThomHomotopy faces f hf (ContinuousMap.const _ P)).continuous.comp
        (continuous_const.prodMk continuous_id)⟩
  have hrestrict (P : C(I, IsometricEmbedding L (K + L))) (t : I) (x : BasedCollapse faces) :
      pushThomHomotopy faces f hf P (t, x) = F (P t) x := by
    induction x using Quot.inductionOn with
    | _ x => cases x <;> rfl
  let HA' : (F (pathA 0)).HomotopyRel (F (pathA 1)) {basepoint faces} :=
    ⟨⟨pushThomHomotopy faces f hf pathA, hrestrict pathA 0, hrestrict pathA 1⟩,
      fun t x hx => by obtain rfl : x = basepoint faces := hx; rfl⟩
  let HB' : (F (pathB 0)).HomotopyRel (F (pathA 1)) {basepoint faces} :=
    ⟨⟨pushThomHomotopy faces f hf pathB, hrestrict pathB 0,
      fun x => (hrestrict pathB 1 x).trans (by rw [hmid])⟩,
      fun t x hx => by obtain rfl : x = basepoint faces := hx; rfl⟩
  let H := HA'.trans HB'.symm
  refine ⟨K + L, H.toContinuousMap, fun t => H.eq_fst t (mem_singleton _), ?_, ?_⟩
  · intro x
    rw [show H.toContinuousMap (0, diskClass faces x) = F (pathA 0) (diskClass faces x)
      from H.apply_zero _, eA]
    change finiteToUniversalThom s (K + L)
      (diskClass onSphere (pushDisk (coordinateMatrix (a.trans top)) (f x))) = _
    rw [← pushDisk_coordinates_comp, finiteToUniversal_pushDisk_castLE,
      finiteToUniversal_pushDisk_castLE]
  · intro x
    rw [show H.toContinuousMap (1, diskClass faces x) = F (pathB 0) (diskClass faces x)
      from H.apply_one _, eB]
    change finiteToUniversalThom s (K + L)
      (diskClass onSphere (pushDisk (coordinateMatrix (b.trans top)) (f x))) = _
    rw [← pushDisk_coordinates_comp, finiteToUniversal_pushDisk_castLE]
    change finiteToUniversalThom s K
      (diskClass onSphere (pushDisk (coordinateMatrix (e.trans (Fin.castLEEmb hRK))) (f x))) = _
    rw [← pushDisk_coordinates_comp, finiteToUniversal_pushDisk_castLE]

private def blockLeftInclusion (N M : ℕ) : Fin (N + M) ↪ Fin ((N + 1) + M) :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((Function.Embedding.sumMap (Fin.castLEEmb (Nat.le_succ N)) (Function.Embedding.refl (Fin M))).trans
      finSumFinEquiv.toEmbedding)

private theorem blockLeftInclusion_left {N M : ℕ} (i : Fin N) :
    blockLeftInclusion N M (Fin.castAdd M i) = Fin.castAdd M i.castSucc := by
  simp [blockLeftInclusion]
  exact Fin.ext rfl

private theorem blockLeftInclusion_right {N M : ℕ} (j : Fin M) :
    blockLeftInclusion N M (Fin.natAdd N j) = Fin.natAdd (N + 1) j := by
  simp [blockLeftInclusion]

private theorem productDisk_include_left {n m N M : ℕ} (p : Disk n (Fin N)) (q : Disk m (Fin M)) :
    productDisk (includeDisk n N p) q =
      pushDisk (coordinateMatrix (blockLeftInclusion N M)) (productDisk p q) := by
  let e := blockLeftInclusion N M
  let j₀ := Fin.castAdd M (Fin.last N)
  have hsplit (i : Fin ((N + 1) + M)) : i = j₀ ∨ ∃ j, i = e j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact Fin.lastCases (Or.inl rfl)
        (fun j => Or.inr ⟨Fin.castAdd M j, (blockLeftInclusion_left j).symm⟩) i
    · exact Or.inr ⟨Fin.natAdd N i, (blockLeftInclusion_right i).symm⟩
  have hj₀ : j₀ ∉ range e := by
    rintro ⟨i, hi⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i hi
    · intro h
      rw [show e (Fin.castAdd M i) = Fin.castAdd M i.castSucc from blockLeftInclusion_left i] at h
      have hh := congrArg Fin.val h
      change i.val = N at hh
      omega
    · intro h
      rw [show e (Fin.natAdd N i) = Fin.natAdd (N + 1) i from blockLeftInclusion_right i] at h
      have hh := congrArg Fin.val h
      change N + 1 + i.val = N at hh
      omega
  let f := productDisk p q
  let g := productDisk (includeDisk n N p) q
  have hbase (i j : Fin (N + M)) : g.val.val.1.val (e i) (e j) = f.val.val.1.val i j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [f, g, e, productDisk, orderedDisk, reindexDisk, reindexTotal, changeTotalRank,
        changeRank, UniversalBundle.reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        blockDisk, roundBlock, blockTotal, scaleTotal, blockSum, blockLeftInclusion_left,
        blockLeftInclusion_right, includeDisk, includeTotal]
  have hfirst (i : Fin ((N + 1) + M)) : g.val.val.1.val j₀ i = 0 := by
    refine Fin.addCases (fun i => Fin.lastCases ?_ (fun i => ?_) i) (fun i => ?_) i <;>
      simp [g, j₀, productDisk, orderedDisk, reindexDisk, reindexTotal, changeTotalRank,
        changeRank, UniversalBundle.reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        blockDisk, roundBlock, blockTotal, scaleTotal, blockSum, includeDisk, includeTotal,
        zeroPlane, zeroVector, finSumFinEquiv_symm_last]
  have hv (i : Fin (N + M)) : g.val.val.2 (e i) = f.val.val.2 i := by
    have hl : squaredLength (includeDisk n N p).val.val.2 = squaredLength p.val.val.2 :=
      squaredLength_includeTotal n N p.val
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [f, g, e, productDisk, orderedDisk, reindexDisk, reindexTotal, changeTotalRank,
        blockDisk, roundBlock, blockTotal, scaleTotal, blockLeftInclusion_left, includeDisk,
        includeTotal, Function.comp_apply]
    · simp only [f, g, e, blockLeftInclusion_right, productDisk, orderedDisk, reindexDisk,
        reindexTotal, changeTotalRank, blockDisk, roundBlock, blockTotal, scaleTotal,
        Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
      rw [hl]
  have hv₀ : g.val.val.2 j₀ = 0 := by
    simp [g, j₀, productDisk, orderedDisk, reindexDisk, reindexTotal, changeTotalRank,
      blockDisk, roundBlock, blockTotal, scaleTotal, includeDisk, includeTotal, zeroVector,
      Function.comp_apply, finSumFinEquiv_symm_last]
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    change g.val.val.1.val i j =
      ((coordinateMatrix e).val * f.val.val.1.val * (coordinateMatrix e).valᵀ) i j
    rcases hsplit i with rfl | ⟨i, rfl⟩
    · rw [hfirst, coordinate_conjugate_outside _ _ _ _ (Or.inl hj₀)]
    · rcases hsplit j with rfl | ⟨j, rfl⟩
      · rw [coordinate_conjugate_outside _ _ _ _ (Or.inr hj₀)]
        exact (congrFun (congrFun g.val.val.1.property.1 j₀) (e i)).trans (hfirst _)
      · rw [hbase, coordinate_conjugate_range]
  · funext i
    change g.val.val.2 i = ((coordinateMatrix e).val *ᵥ f.val.val.2) i
    rcases hsplit i with rfl | ⟨i, rfl⟩
    · rw [coordinate_mulVec_outside _ _ _ hj₀, hv₀]
    · rw [hv, coordinate_mulVec_range]

private theorem productDisk_include_right {n m N M : ℕ} (p : Disk n (Fin N)) (q : Disk m (Fin M)) :
    productDisk p (includeDisk m M q) = includeDisk (n + m) (N + M) (productDisk p q) := by
  have hleft (i : Fin N) : (finSumFinEquiv : Fin N ⊕ Fin (M + 1) ≃ _).symm
      (Fin.castAdd M i).castSucc = Sum.inl i := by
    rw [Fin.castSucc_castAdd, finSumFinEquiv_symm_apply_castAdd]
  have hright (i : Fin M) : (finSumFinEquiv : Fin N ⊕ Fin (M + 1) ≃ _).symm
      (Fin.natAdd N i).castSucc = Sum.inr i.castSucc := by
    rw [Fin.castSucc_natAdd, finSumFinEquiv_symm_apply_natAdd]
  have hright' (i : Fin M) : (finSumFinEquiv : Fin (N + M) ⊕ Fin 1 ≃ _).symm
      (Fin.natAdd N i.castSucc) = Sum.inl (Fin.natAdd N i) := by
    rw [← Fin.castSucc_natAdd, finSumFinEquiv_symm_apply_castSucc]
  have hlast : (finSumFinEquiv : Fin N ⊕ Fin (M + 1) ≃ _).symm (Fin.last (N + M)) =
      Sum.inr (Fin.last M) := finSumFinEquiv_symm_apply_natAdd (Fin.last M)
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    refine Fin.lastCases ?_ (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i <;>
      refine Fin.lastCases ?_ (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j) j <;>
      simp [productDisk, orderedDisk, reindexDisk, reindexTotal, changeTotalRank,
        changeRank, UniversalBundle.reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        blockDisk, roundBlock, blockTotal, scaleTotal, blockSum, includeDisk, includeTotal,
        zeroPlane, zeroVector, finSumFinEquiv_symm_last, hleft, hright', hlast]
  · funext i
    refine Fin.lastCases ?_ (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
    · simp [productDisk, orderedDisk, reindexDisk, reindexTotal, changeTotalRank,
        blockDisk, roundBlock, blockTotal, scaleTotal, includeDisk, includeTotal, zeroVector,
        Function.comp_apply, finSumFinEquiv_symm_last, hlast]
    · simp [productDisk, orderedDisk, reindexDisk, reindexTotal, changeTotalRank,
        blockDisk, roundBlock, blockTotal, scaleTotal, includeDisk, includeTotal, zeroVector,
        Function.comp_apply, hleft]
      rw [squaredLength_reindex, squaredLength_block]
      simp [squaredLength]
    · simp [productDisk, orderedDisk, reindexDisk, reindexTotal, changeTotalRank,
        blockDisk, roundBlock, blockTotal, scaleTotal, includeDisk, includeTotal, zeroVector,
        Function.comp_apply, hright']

set_option maxHeartbeats 1000000 in
theorem blockAmbientCompatibility_conditional : Expected.blockAmbientCompatibility := by
  intro n m N M
  let D := Disk n (Fin N) × Disk m (Fin M)
  let faces (p : D) := onSphere p.1 ∨ onSphere p.2
  let f : C(D, Disk (n + m) (Fin (N + M))) :=
    ⟨fun p => productDisk p.1 p.2, continuous_productDisk⟩
  have hf (p : D) (hp : faces p) : onSphere (f p) := by
    change squaredLength (productDisk p.1 p.2).val.val.2 = 1
    rw [productDisk_length]
    cases hp <;> rename_i h <;> unfold onSphere at h <;> simp [h]
  constructor
  · simpa only [productDisk_include_left, f, D, faces, ContinuousMap.coe_mk] using
      coordinatePlacementHomotopy faces f hf (show N + M ≤ N + 1 + M by omega)
        (blockLeftInclusion N M) (le_refl _)
  · obtain ⟨K, H, hb, h₀, h₁⟩ :=
      normalizeHomotopy faces f f (fun _ => rfl) (fun _ => rfl)
        (fun p => Finset.sum_nonneg (fun i _ => mul_self_nonneg ((f p).val.val.2 i))) hf
    refine ⟨K, H, hb, h₀, fun p => (h₁ p).trans ?_⟩
    change finiteToUniversalThom (n + m) (N + M) (diskClass onSphere (f p)) =
      finiteToUniversalThom (n + m) (N + (M + 1))
        (diskClass onSphere (productDisk p.1 (includeDisk m M p.2)))
    rw [productDisk_include_right]
    exact congrArg (diskClass (universalOnSphere (n + m)))
      (Quot.sound (Next.step (f := includeDisk (n + m)) (N + M) (f p)))

open private advance ofStage_advance isClosedEmbedding_advance
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann

private theorem advanceThom_universal {s L K : ℕ} (h : L ≤ K) (x : FiniteThom s (Fin L)) :
    finiteToUniversalThom s K (advance (includeThom s) h x) = finiteToUniversalThom s L x := by
  exact congrArg (fromThomLimit s) (ofStage_advance (includeThom s) h x)

private theorem advanceThom_basepoint {s L K : ℕ} (h : L ≤ K) :
    advance (includeThom s) h (basepoint onSphere) = basepoint onSphere := by
  apply (finiteToUniversal_closedEmbedding s K).injective
  exact advanceThom_universal h _

private theorem finiteThomHomotopy_trans {D : Type} [TopologicalSpace D]
    {s L M R : ℕ} {faces : D → Prop}
    {f : D → Disk s (Fin L)} {g : D → Disk s (Fin M)} {k : D → Disk s (Fin R)}
    (h : FiniteThomHomotopy faces f g) (h' : FiniteThomHomotopy faces g k) :
    FiniteThomHomotopy faces f k := by
  obtain ⟨A, H, hbase, h₀, h₁⟩ := h
  obtain ⟨B, J, jbase, j₀, j₁⟩ := h'
  let Q := max A B
  let A' : C(FiniteThom s (Fin A), FiniteThom s (Fin Q)) :=
    ⟨advance (includeThom s) (le_max_left A B),
      (isClosedEmbedding_advance (includeThom s) (closedEmbeddingIncludeThom s)
        (le_max_left A B)).continuous⟩
  let B' : C(FiniteThom s (Fin B), FiniteThom s (Fin Q)) :=
    ⟨advance (includeThom s) (le_max_right A B),
      (isClosedEmbedding_advance (includeThom s) (closedEmbeddingIncludeThom s)
        (le_max_right A B)).continuous⟩
  have hmid (x : BasedCollapse faces) : A' (H (1, x)) = B' (J (0, x)) := by
    apply (finiteToUniversal_closedEmbedding s Q).injective
    change finiteToUniversalThom s Q (advance (includeThom s) (le_max_left A B) (H (1, x))) =
      finiteToUniversalThom s Q (advance (includeThom s) (le_max_right A B) (J (0, x)))
    rw [advanceThom_universal, advanceThom_universal]
    induction x using Quot.inductionOn with
    | _ x =>
      cases x with
      | inl x =>
        cases x
        change finiteToUniversalThom s A (H (1, basepoint faces)) =
          finiteToUniversalThom s B (J (0, basepoint faces))
        rw [hbase, jbase]
        rfl
      | inr x => exact (h₁ x).trans (j₀ x).symm
  let F (t : I) : C(BasedCollapse faces, FiniteThom s (Fin Q)) :=
    A'.comp (H.comp ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩)
  let G (t : I) : C(BasedCollapse faces, FiniteThom s (Fin Q)) :=
    B'.comp (J.comp ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩)
  let H' : (F 0).HomotopyRel (F 1) {basepoint faces} :=
    ⟨⟨A'.comp H, fun _ => rfl, fun _ => rfl⟩, by
      intro t x hx
      obtain rfl : x = basepoint faces := hx
      exact congrArg A' ((hbase t).trans (hbase 0).symm)⟩
  let J' : (F 1).HomotopyRel (G 1) {basepoint faces} :=
    ⟨⟨B'.comp J, fun x => (hmid x).symm, fun _ => rfl⟩, by
      intro t x hx
      obtain rfl : x = basepoint faces := hx
      exact (congrArg B' ((jbase t).trans (jbase 0).symm)).trans (hmid _).symm⟩
  let K := H'.trans J'
  refine ⟨Q, K.toContinuousMap, ?_, ?_, ?_⟩
  · intro t
    refine (K.eq_fst t (mem_singleton _)).trans ?_
    change A' (H (0, basepoint faces)) = _
    rw [hbase]
    exact advanceThom_basepoint _
  · intro x
    rw [show K.toContinuousMap (0, diskClass faces x) = F 0 (diskClass faces x)
      from K.apply_zero _]
    exact (advanceThom_universal _ _).trans (h₀ x)
  · intro x
    rw [show K.toContinuousMap (1, diskClass faces x) = G 1 (diskClass faces x)
      from K.apply_one _]
    exact (advanceThom_universal _ _).trans (j₁ x)

private theorem finiteThomHomotopy_symm {D : Type} [TopologicalSpace D]
    {s L R : ℕ} {faces : D → Prop} {f : D → Disk s (Fin L)} {g : D → Disk s (Fin R)}
    (h : FiniteThomHomotopy faces f g) : FiniteThomHomotopy faces g f := by
  obtain ⟨K, H, hbase, h₀, h₁⟩ := h
  refine ⟨K, H.comp ⟨fun p => (unitInterval.symm p.1, p.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩,
    fun t => hbase (unitInterval.symm t), ?_, ?_⟩
  · intro x
    simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, unitInterval.symm_zero] using h₁ x
  · intro x
    simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, unitInterval.symm_one] using h₀ x

private theorem finiteThomHomotopy_precomp {D E : Type} [TopologicalSpace D] [TopologicalSpace E]
    {s L R : ℕ} {faces : E → Prop} {faces' : D → Prop} {f : E → Disk s (Fin L)}
    {g : E → Disk s (Fin R)} (u : C(D, E)) (hu : ∀ x, faces' x → faces (u x))
    (h : FiniteThomHomotopy faces f g) :
    FiniteThomHomotopy faces' (fun x => f (u x)) (fun x => g (u x)) := by
  obtain ⟨K, H, hb, h₀, h₁⟩ := h
  let G := collapseMap (S := faces') (T := faces) u hu
  refine ⟨K, H.comp ⟨fun p => (p.1, G p.2), continuous_fst.prodMk
    ((continuousCollapseMap u.continuous).comp continuous_snd)⟩,
    fun t => hb t, fun x => h₀ (u x), fun x => h₁ (u x)⟩

private theorem finiteThomHomotopy_changeRank {D : Type} [TopologicalSpace D] {s r L R : ℕ}
    {faces : D → Prop} {f : D → Disk s (Fin L)} {g : D → Disk s (Fin R)}
    (hs : s = r) (h : FiniteThomHomotopy faces f g) :
    FiniteThomHomotopy faces (fun x => orderedDisk hs (Equiv.refl _) (f x))
      (fun x => orderedDisk hs (Equiv.refl _) (g x)) := by
  subst r
  exact h

private theorem pushDisk_coordinateEquiv {s L K : ℕ} (e : Fin L ≃ Fin K)
    (p : Disk s (Fin L)) :
    pushDisk (coordinateMatrix e.toEmbedding) p = orderedDisk rfl e p := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    change ((coordinateMatrix e.toEmbedding).val * p.val.val.1.val *
      (coordinateMatrix e.toEmbedding).valᵀ) (e.toEmbedding i) (e.toEmbedding j) = p.val.val.1.val (e.symm (e i)) (e.symm (e j))
    simpa only [e.symm_apply_apply] using coordinate_conjugate_range e.toEmbedding p.val.val.1.val i j
  · funext i
    obtain ⟨i, rfl⟩ := e.surjective i
    change ((coordinateMatrix e.toEmbedding).val *ᵥ p.val.val.2) (e.toEmbedding i) = p.val.val.2 (e.symm (e i))
    simpa only [e.symm_apply_apply] using coordinate_mulVec_range e.toEmbedding p.val.val.2 i

private def swapInner (N M K : ℕ) : Fin (N + M + K) ≃ Fin (M + N + K) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finAddFlip (Equiv.refl (Fin K))).trans finSumFinEquiv)

private theorem swapInner_symm_left {N M K : ℕ} (i : Fin M) :
    (swapInner N M K).symm (Fin.castAdd K (Fin.castAdd N i)) =
      Fin.castAdd K (Fin.natAdd N i) := by
  simp [swapInner, finAddFlip]

private theorem swapInner_symm_middle {N M K : ℕ} (i : Fin N) :
    (swapInner N M K).symm (Fin.castAdd K (Fin.natAdd M i)) =
      Fin.castAdd K (Fin.castAdd M i) := by
  simp [swapInner, finAddFlip]

private theorem swapInner_symm_right {N M K : ℕ} (i : Fin K) :
    (swapInner N M K).symm (Fin.natAdd (M + N) i) = Fin.natAdd (N + M) i := by
  simp [swapInner]

private theorem productDisk_left_vector {n m N M : ℕ} (p : Disk n (Fin N))
    (q : Disk m (Fin M)) (i : Fin N) :
    (productDisk p q).val.val.2 (Fin.castAdd M i) =
      Real.sqrt (1 - squaredLength q.val.val.2 / 2) * p.val.val.2 i := by
  simp [productDisk, orderedDisk, reindexDisk, reindexTotal, changeTotalRank,
    blockDisk, roundBlock, blockTotal, scaleTotal, Function.comp_apply]

private theorem productDisk_right_vector {n m N M : ℕ} (p : Disk n (Fin N))
    (q : Disk m (Fin M)) (i : Fin M) :
    (productDisk p q).val.val.2 (Fin.natAdd N i) =
      Real.sqrt (1 - squaredLength p.val.val.2 / 2) * q.val.val.2 i := by
  simp [productDisk, orderedDisk, reindexDisk, reindexTotal, changeTotalRank,
    blockDisk, roundBlock, blockTotal, scaleTotal, Function.comp_apply]

set_option maxHeartbeats 1000000 in
private theorem swapInner_product {s n m k N M K : ℕ} (hn : n + m + k = s)
    (hm : m + n + k = s) (p : Disk n (Fin N)) (q : Disk m (Fin M)) (r : Disk k (Fin K)) :
    orderedDisk rfl (swapInner N M K)
      (orderedDisk hn (Equiv.refl _) (productDisk (productDisk p q) r)) =
      orderedDisk hm (Equiv.refl _) (productDisk (productDisk q p) r) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i)
      (fun i => ?_) i <;>
      refine Fin.addCases (fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j)
        (fun j => ?_) j <;>
      simp only [productDisk, orderedDisk, reindexDisk, reindexTotal, changeTotalRank, changeRank,
        UniversalBundle.reindex, Matrix.reindex_apply, Matrix.submatrix_apply, blockDisk,
        roundBlock, blockTotal, scaleTotal, blockSum, Equiv.refl_symm, Equiv.refl_apply,
        swapInner_symm_left, swapInner_symm_middle, swapInner_symm_right,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · funext i
    have hlen : squaredLength (productDisk p q).val.val.2 =
        squaredLength (productDisk q p).val.val.2 := by
      simp only [productDisk_length]
      ring
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [orderedDisk, reindexDisk, reindexTotal, changeTotalRank, Function.comp_apply,
          Equiv.refl_symm, Equiv.refl_apply, swapInner_symm_left]
        simp only [productDisk_left_vector, productDisk_right_vector]
      · simp only [orderedDisk, reindexDisk, reindexTotal, changeTotalRank, Function.comp_apply,
          Equiv.refl_symm, Equiv.refl_apply, swapInner_symm_middle]
        simp only [productDisk_left_vector, productDisk_right_vector]
    · simp only [orderedDisk, reindexDisk, reindexTotal, changeTotalRank, Function.comp_apply,
        Equiv.refl_symm, Equiv.refl_apply, swapInner_symm_right]
      simp only [productDisk_right_vector, hlen]

private theorem continuous_lineDisk : Continuous lineDisk := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_const.prodMk (continuous_pi fun _ => continuous_subtype_val)

set_option maxHeartbeats 1400000 in
theorem blockSuspensionCompatibility_conditional : Expected.blockSuspensionCompatibility := by
  intro n m N M
  let s := n + m + 1
  let D := LineDisk × Disk n (Fin N) × Disk m (Fin M)
  let faces (p : D) := p.1.val ^ 2 = 1 ∨ onSphere p.2.1 ∨ onSphere p.2.2
  let u : C(D, Disk 1 (Fin 1) × Disk n (Fin N) × Disk m (Fin M)) :=
    ⟨fun p => (lineDisk p.1, p.2), (continuous_lineDisk.comp continuous_fst).prodMk continuous_snd⟩
  have hu (p : D) (hp : faces p) : onSphere (u p).1 ∨ onSphere (u p).2.1 ∨ onSphere (u p).2.2 := by
    rcases hp with h | h
    · exact Or.inl (by simpa [onSphere, squaredLength, lineDisk, u] using h)
    · exact Or.inr h
  have h := finiteThomHomotopy_changeRank (r := s) (by dsimp [s]; omega)
    (finiteThomHomotopy_precomp (faces' := faces) u hu
      (blockAssociativity_conditional 1 n m 1 N M))
  let left (p : D) : Disk s (Fin (1 + N + M)) :=
    orderedDisk (by dsimp [s]; omega) (Equiv.refl _)
      (productDisk (productDisk (lineDisk p.1) p.2.1) p.2.2)
  let right (p : D) : Disk s (Fin (N + 1 + M)) :=
    orderedDisk (by dsimp [s]; omega) (Equiv.refl _)
      (productDisk (productDisk p.2.1 (lineDisk p.1)) p.2.2)
  let bottom (p : D) : Disk s (Fin (1 + (N + M))) :=
    stabilizeDisk (n + m) (N + M) p.1 (productDisk p.2.1 p.2.2)
  have hleft : FiniteThomHomotopy faces left bottom := h
  constructor
  · exact finiteThomHomotopy_symm hleft
  · let a : C(D, Disk 1 (Fin 1)) := ⟨fun p => lineDisk p.1,
      continuous_lineDisk.comp continuous_fst⟩
    let b : C(D, Disk n (Fin N)) := ⟨fun p => p.2.1, continuous_fst.comp continuous_snd⟩
    let c : C(D, Disk m (Fin M)) := ⟨fun p => p.2.2, continuous_snd.comp continuous_snd⟩
    let F : C(D, Disk s (Fin (1 + N + M))) :=
      (orderedDiskMap (by dsimp [s]; omega : 1 + n + m = s) (Equiv.refl _)).comp
        ((productDiskMap (1 + n) m (1 + N) M).comp
          (((productDiskMap 1 n 1 N).comp (a.prodMk b)).prodMk c))
    have hF (p : D) (hp : faces p) : onSphere (F p) := by
      change squaredLength (left p).val.val.2 = 1
      simp only [left, orderedDisk_length, productDisk_length]
      rcases hp with h | h | h
      · have he : squaredLength (lineDisk p.1).val.val.2 = 1 := by
          simpa [squaredLength, lineDisk] using h
        simp [he]
      · change squaredLength p.2.1.val.val.2 = 1 at h
        simp [h]
      · change squaredLength p.2.2.val.val.2 = 1 at h
        simp [h]
    have hm : FiniteThomHomotopy faces left right := by
      have ht := coordinatePlacementHomotopy faces F hF
        (show 1 + N + M ≤ N + 1 + M by omega) (swapInner 1 N M).toEmbedding (le_refl _)
      simp only [pushDisk_coordinateEquiv] at ht
      change FiniteThomHomotopy faces left (fun p => orderedDisk rfl (swapInner 1 N M) (left p)) at ht
      have he : (fun p => orderedDisk rfl (swapInner 1 N M) (left p)) = right :=
        funext fun p => swapInner_product _ _ (lineDisk p.1) p.2.1 p.2.2
      rwa [he] at ht
    let v : C(D, Disk n (Fin N) × Disk 1 (Fin 1) × Disk m (Fin M)) :=
      b.prodMk (a.prodMk c)
    have hv (p : D) (hp : faces p) :
        onSphere (v p).1 ∨ onSphere (v p).2.1 ∨ onSphere (v p).2.2 := by
      rcases hu p hp with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hend := finiteThomHomotopy_changeRank (r := s) (by dsimp [s]; omega)
      (finiteThomHomotopy_precomp (faces' := faces) v hv
        (blockAssociativity_conditional n 1 m N 1 M))
    exact finiteThomHomotopy_trans (finiteThomHomotopy_symm hleft)
      (finiteThomHomotopy_trans hm hend)

private theorem collapseRel_eq_iff {A : Type} {S : A → Prop} (x y : A) :
    Quot.mk (collapseRel S) x = Quot.mk (collapseRel S) y ↔ x = y ∨ (S x ∧ S y) := by
  constructor
  · intro h
    have hg := Quot.eqvGen_exact h
    clear h
    induction hg with
    | rel _ _ h => exact Or.inr h
    | refl => exact Or.inl rfl
    | symm _ _ _ h => exact h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)
    | trans x y z _ _ h₁ h₂ =>
      rcases h₁ with rfl | h₁
      · exact h₂
      rcases h₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr ⟨h₁.1, h₂.2⟩
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

private def collapseHomeomorph {A : Type} [TopologicalSpace A] {S : A → Prop} (x₀ : A)
    (hx₀ : S x₀) : BasedCollapse S ≃ₜ Quot (collapseRel S) where
  toFun := Quot.lift (Sum.elim (fun _ => Quot.mk _ x₀) (Quot.mk _)) (by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact Quot.sound ⟨hx₀, h.2⟩
    · exact Quot.sound ⟨h.1, hx₀⟩
    · exact Quot.sound ⟨h.1, h.2⟩)
  invFun := Quot.map Sum.inr (fun _ _ h => h)
  left_inv := by
    intro x
    induction x using Quot.inductionOn with
    | _ x =>
      cases x with
      | inl x =>
        cases x
        exact diskClass_eq_point_of_boundary hx₀
      | inr x => rfl
  right_inv := fun x => Quot.inductionOn x fun _ => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_const, continuous_quot_mk⟩)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_inr)

theorem finiteProductSmash_conditional : Expected.finiteProductSmash := by
  intro n m N M
  let X := finiteThomStage n N
  let Y := finiteThomStage m M
  let D := Disk n (Fin N) × Disk m (Fin M)
  let faces (p : D) := onSphere p.1 ∨ onSphere p.2
  let collapsed (p : X × Y) := p.1 = X.point ∨ p.2 = Y.point
  let : CompactSpace (Disk n (Fin N)) := compactDisk n
  let : CompactSpace (Disk m (Fin M)) := compactDisk m
  let : CompactSpace X := finiteThom_compact n N
  let : CompactSpace Y := finiteThom_compact m M
  let : T2Space X := finiteThom_t2 n N
  let : T2Space Y := finiteThom_t2 m M
  have htop : TopologicalSpace.compactlyGenerated.{0} (X × Y) = (inferInstance : TopologicalSpace (X × Y)) :=
    eq_compactlyGenerated.symm
  have hm : Continuous (fun p : X × Y => finiteSmashMk p.1 p.2) := by
    have h' : @Continuous (X × Y) (smash X Y) (TopologicalSpace.compactlyGenerated.{0} (X × Y))
        (inferInstance : TopologicalSpace ↥(smash X Y)) (Quot.mk (collapseRel collapsed)) :=
      @continuous_quot_mk (X × Y) (TopologicalSpace.compactlyGenerated.{0} (X × Y))
        (collapseRel collapsed)
    rw [htop] at h'
    exact h'.congr (fun p => by cases p; rfl)
  have hT : T2Space (smash X Y) := by
    change @T2Space (Quot (collapseRel collapsed)) (@instTopologicalSpaceQuot _ _
      (TopologicalSpace.compactlyGenerated.{0} (X × Y)))
    rw [htop]
    let : T2Space (BasedCollapse collapsed) := basedCollapse_t2
      ((isClosed_singleton.preimage continuous_fst).union
        (isClosed_singleton.preimage continuous_snd))
    exact (collapseHomeomorph (X.point, Y.point) (Or.inl rfl : collapsed _)).symm.isEmbedding.t2Space
  let F : Unit ⊕ D → smash X Y :=
    Sum.elim (fun _ => (smash X Y).point)
      (fun p => finiteSmashMk (diskClass onSphere p.1) (diskClass onSphere p.2))
  have hb (x : Unit ⊕ D) (h : x ∈ collapsedSet faces) : F x = (smash X Y).point := by
    rcases x with x | ⟨p, q⟩
    · rfl
    · change onSphere p ∨ onSphere q at h
      apply Quot.sound
      refine ⟨?_, Or.inl rfl⟩
      exact h.elim (fun hp => Or.inl (diskClass_eq_point_of_boundary hp))
        (fun hq => Or.inr (diskClass_eq_point_of_boundary hq))
  let f : ThomProduct n m (Fin N) (Fin M) → smash X Y :=
    Quot.lift F fun a b h => (hb a h.1).trans (hb b h.2).symm
  have hf : Continuous f := continuous_quot_lift _ (continuous_sum_dom.2
    ⟨continuous_const, hm.comp (((continuous_quot_mk.comp continuous_inr).comp continuous_fst).prodMk
      ((continuous_quot_mk.comp continuous_inr).comp continuous_snd))⟩)
  have hb' (p : D) :
      F (.inr p) = (smash X Y).point → faces p := by
    intro h
    have he := (collapseRel_eq_iff (S := collapsed)
      (diskClass onSphere p.1, diskClass onSphere p.2) (X.point, Y.point)).1 h
    rcases he with h | ⟨h, _⟩
    · exact Or.inl ((diskClass_eq_basepoint_iff p.1).1 (congrArg Prod.fst h))
    · exact h.elim (fun hp => Or.inl ((diskClass_eq_basepoint_iff p.1).1 hp))
        (fun hq => Or.inr ((diskClass_eq_basepoint_iff p.2).1 hq))
  have hinj : Function.Injective f := by
    intro p q h
    induction p using Quot.inductionOn with | _ p =>
    induction q using Quot.inductionOn with | _ q =>
    change F p = F q at h
    rcases p with ⟨⟩ | p <;> rcases q with ⟨⟩ | q
    · rfl
    · exact (diskClass_eq_point_of_boundary (hb' _ h.symm)).symm
    · exact diskClass_eq_point_of_boundary (hb' _ h)
    · rcases (collapseRel_eq_iff (S := collapsed)
        (diskClass onSphere p.1, diskClass onSphere p.2)
        (diskClass onSphere q.1, diskClass onSphere q.2)).1 h with h | ⟨hp, hq⟩
      · have h₁ := (collapse_eq_iff (S := @onSphere n (Fin N) _) (.inr p.1) (.inr q.1)).1
          (congrArg Prod.fst h)
        have h₂ := (collapse_eq_iff (S := @onSphere m (Fin M) _) (.inr p.2) (.inr q.2)).1
          (congrArg Prod.snd h)
        rcases h₁ with h₁ | ⟨hp, hq⟩
        · rcases h₂ with h₂ | ⟨hp, hq⟩
          · exact congrArg (diskClass faces) (Prod.ext (Sum.inr.inj h₁) (Sum.inr.inj h₂))
          · exact Quot.sound ⟨Or.inr hp, Or.inr hq⟩
        · exact Quot.sound ⟨Or.inl hp, Or.inl hq⟩
      · exact Quot.sound
          ⟨hp.elim (fun h => Or.inl ((diskClass_eq_basepoint_iff p.1).1 h))
              (fun h => Or.inr ((diskClass_eq_basepoint_iff p.2).1 h)),
            hq.elim (fun h => Or.inl ((diskClass_eq_basepoint_iff q.1).1 h))
              (fun h => Or.inr ((diskClass_eq_basepoint_iff q.2).1 h))⟩
  have hsurj : Function.Surjective f := by
    intro x
    induction x using Quot.inductionOn with
    | _ x =>
      obtain ⟨p, q⟩ := x
      induction p using Quot.inductionOn with | _ p =>
      induction q using Quot.inductionOn with | _ q =>
      rcases p with ⟨⟩ | p <;> rcases q with ⟨⟩ | q
      · exact ⟨basepoint _, rfl⟩
      · exact ⟨basepoint _, Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩⟩
      · exact ⟨basepoint _, Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩⟩
      · exact ⟨diskClass faces (p, q), rfl⟩
  let : CompactSpace (ThomProduct n m (Fin N) (Fin M)) :=
    isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), rfl, fun _ _ => rfl⟩

private theorem lineParameter_bijective : Function.Bijective lineParameter := by
  constructor
  · intro x y h
    apply Subtype.ext
    have e := congrArg Subtype.val h
    change 2 * (x : ℝ) - 1 = 2 * (y : ℝ) - 1 at e
    linarith
  · intro t
    have ht : |t.val| ≤ 1 := Real.abs_le_sqrt t.property |>.trans_eq Real.sqrt_one
    have hb := abs_le.mp ht
    refine ⟨⟨(t.val + 1) / 2, ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩, ?_⟩
    apply Subtype.ext
    change 2 * ((t.val + 1) / 2) - 1 = t.val
    ring

private theorem lineParameter_boundary (t : I) :
    (lineParameter t).val^2 = 1 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    change (2 * (t : ℝ) - 1)^2 = 1 at h
    have h' : (t : ℝ) * ((t : ℝ) - 1) = 0 := by nlinarith
    exact (mul_eq_zero.mp h').elim (fun h => Or.inl (Subtype.ext h))
      (fun h => Or.inr (Subtype.ext (sub_eq_zero.mp h)))
  · rintro (rfl | rfl) <;> norm_num [lineParameter]

theorem finiteSuspensionModel_conditional : Expected.finiteSuspensionModel := by
  intro n N
  let X := finiteThomStage n N
  let D := Disk n (Fin N)
  let faces (x : LineDisk × D) := x.1.val^2 = 1 ∨ onSphere x.2
  let Y := based (ThomSuspension n N) (basepoint faces)
  let F : I × (Unit ⊕ D) → Y :=
    fun p => Sum.elim (fun _ => basepoint faces) (fun d => diskClass faces (lineParameter p.1, d)) p.2
  have hF : Continuous F := by
    let G (x : Unit ⊕ D) : C(I, Y) :=
      match x with
      | .inl _ => ContinuousMap.const _ (basepoint faces)
      | .inr x => ⟨fun t => diskClass faces (lineParameter t, x),
          (continuous_quot_mk.comp continuous_inr).comp
            (continuous_lineParameter.prodMk continuous_const)⟩
    have hG : Continuous G := by
      apply continuous_sum_dom.2
      refine ⟨continuous_of_discreteTopology, ContinuousMap.continuous_of_continuous_uncurry _ ?_⟩
      exact (continuous_quot_mk.comp continuous_inr).comp
        ((continuous_lineParameter.comp continuous_snd).prodMk continuous_fst)
    convert (ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩).comp continuous_swap using 1
    funext p
    obtain ⟨t, x⟩ := p
    cases x <;> rfl
  have hb (t : I) (x : Unit ⊕ D) (h : x ∈ collapsedSet onSphere ∨ t = 0 ∨ t = 1) :
      F (t, x) = Y.point := by
    cases x with
    | inl => rfl
    | inr x =>
      apply diskClass_eq_point_of_boundary
      exact h.elim Or.inr (fun h => Or.inl ((lineParameter_boundary t).2 h))
  let H : C(I × X, Y) := liftInterval ⟨F, hF⟩ fun t x y (h : basedCollapseRel onSphere x y) =>
    (hb t x (Or.inl h.1)).trans (hb t y (Or.inl h.2)).symm
  let f : BasedMap (suspension X) Y :=
    suspDesc H (by
      rintro ⟨t, x⟩ (ht | ht | rfl)
      · induction x using Quot.inductionOn with | _ x =>
        exact hb t x (Or.inr (Or.inl ht))
      · induction x using Quot.inductionOn with | _ x =>
        exact hb t x (Or.inr (Or.inr ht))
      · rfl)
  have hp (t : I) (d : D) :
      f (suspMk X t (diskClass onSphere d)) = diskClass faces (lineParameter t, d) := rfl
  have hinj : Function.Injective f := by
    intro x y h
    induction x using Quot.inductionOn with | _ x =>
    induction y using Quot.inductionOn with | _ y =>
    obtain ⟨t, p⟩ := x
    obtain ⟨s, q⟩ := y
    induction p using Quot.inductionOn with | _ p =>
    induction q using Quot.inductionOn with | _ q =>
    have he {t : I} {d : D} (h : faces (lineParameter t, d)) :
        t = 0 ∨ t = 1 ∨ diskClass onSphere d = X.point := by
      rcases h with h | h
      · exact ((lineParameter_boundary t).1 h).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (diskClass_eq_point_of_boundary h))
    rcases p with ⟨⟩ | p <;> rcases q with ⟨⟩ | q
    · exact Quot.sound ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
    · exact Quot.sound ⟨Or.inr (Or.inr rfl), he ((diskClass_eq_basepoint_iff _).1 h.symm)⟩
    · exact Quot.sound ⟨he ((diskClass_eq_basepoint_iff _).1 h), Or.inr (Or.inr rfl)⟩
    · change diskClass faces (lineParameter t, p) = diskClass faces (lineParameter s, q) at h
      rcases (collapse_eq_iff (S := faces) (.inr _) (.inr _)).1 h with h | ⟨ht, hs⟩
      · have h' := Sum.inr.inj h
        obtain rfl : t = s := lineParameter_bijective.1 (congrArg Prod.fst h')
        obtain rfl : p = q := congrArg Prod.snd h'
        rfl
      · exact Quot.sound ⟨he ht, he hs⟩
  have hsurj : Function.Surjective f := by
    intro x
    induction x using Quot.inductionOn with
    | _ x =>
      rcases x with ⟨⟩ | ⟨t, p⟩
      · exact ⟨(suspension X).point, f.point_eq⟩
      obtain ⟨s, rfl⟩ := lineParameter_bijective.2 t
      exact ⟨suspMk X s (diskClass onSphere p), hp s p⟩
  let : CompactSpace LineDisk :=
    lineParameter_bijective.2.compactSpace continuous_lineParameter
  let : CompactSpace D := compactDisk n
  let : CompactSpace X := finiteThom_compact n N
  let : CompactSpace (suspension X) := isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk
  let : T2Space (ThomSuspension n N) := basedCollapse_t2
    ((isClosed_eq ((continuous_subtype_val.comp continuous_fst).pow 2) continuous_const).union
      ((sphereClosed n N).preimage continuous_snd))
  exact ⟨f.hom.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩),
    f.point_eq, hp⟩

end JointGeometry.MO

theorem _root_.«JointGeometry».«MO».«blockAmbientCompatibility» : _root_.«JointGeometry».«MO».«Specs».«Expected».«blockAmbientCompatibility» :=
  @_root_.«JointGeometry».«MO».«blockAmbientCompatibility_conditional»
theorem _root_.«JointGeometry».«MO».«blockAssociativity» : _root_.«JointGeometry».«MO».«Specs».«Expected».«blockAssociativity» :=
  @_root_.«JointGeometry».«MO».«blockAssociativity_conditional»
theorem _root_.«JointGeometry».«MO».«blockSuspensionCompatibility» : _root_.«JointGeometry».«MO».«Specs».«Expected».«blockSuspensionCompatibility» :=
  @_root_.«JointGeometry».«MO».«blockSuspensionCompatibility_conditional»
theorem _root_.«JointGeometry».«MO».«blockUnit» : _root_.«JointGeometry».«MO».«Specs».«Expected».«blockUnit» :=
  @_root_.«JointGeometry».«MO».«blockUnit_conditional»
theorem _root_.«JointGeometry».«MO».«connective» : _root_.«JointGeometry».«MO».«Specs».«Expected».«connective» :=
  @_root_.«JointGeometry».«MO».«connective_conditional»
theorem _root_.«JointGeometry».«MO».«continuousBlockProduct» : _root_.«JointGeometry».«MO».«Specs».«Expected».«continuousBlockProduct» :=
  @_root_.«JointGeometry».«MO».«continuousBlockProduct_conditional»
theorem _root_.«JointGeometry».«MO».«embeddingCoherence» : _root_.«JointGeometry».«MO».«Specs».«EmbeddingCoherence» :=
  @_root_.«JointGeometry».«MO».«embeddingCoherence_conditional»
theorem _root_.«JointGeometry».«MO».«finiteProductSmash» : _root_.«JointGeometry».«MO».«Specs».«Expected».«finiteProductSmash» :=
  @_root_.«JointGeometry».«MO».«finiteProductSmash_conditional»
theorem _root_.«JointGeometry».«MO».«finiteSuspensionModel» : _root_.«JointGeometry».«MO».«Specs».«Expected».«finiteSuspensionModel» :=
  @_root_.«JointGeometry».«MO».«finiteSuspensionModel_conditional»
theorem _root_.«JointGeometry».«MO».«sequentialThomSpectrum» : _root_.«JointGeometry».«MO».«Specs».«Expected».«sequentialThomSpectrum» :=
  @_root_.«JointGeometry».«MO».«sequentialThomSpectrum_conditional»
theorem _root_.«JointGeometry».«MO».«stageConnectivity» : _root_.«JointGeometry».«MO».«Specs».«Expected».«stageConnectivity» :=
  @_root_.«JointGeometry».«MO».«stageConnectivity_conditional»
theorem _root_.«JointGeometry».«MO».«suspensionIdentification» : _root_.«JointGeometry».«MO».«Specs».«Expected».«suspensionIdentification» :=
  @_root_.«JointGeometry».«MO».«suspensionIdentification_conditional»
