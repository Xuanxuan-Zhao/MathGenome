import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Grassmann
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.LocalAtTarget
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.CWComplex.Classical.Finite
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
import Batteries.Tactic.OpenPrivate

open Set Matrix Topology Function
open scoped Matrix.Norms.Elementwise ContDiff

namespace JointGeometry.Grassmann

open UniversalBundle Specs.JointGeometry.GEO13_Grassmann

noncomputable section

section SequentialLimit

variable {Y : ℕ → Type} [(N : ℕ) → TopologicalSpace (Y N)]
variable (f : (N : ℕ) → Y N → Y (N + 1))

private def advance {i j : ℕ} (h : i ≤ j) : Y i → Y j :=
  Nat.leRecOn h (fun {k} => f k)

private theorem isClosedEmbedding_advance (hf : ∀ i, IsClosedEmbedding (f i))
    {i j : ℕ} (h : i ≤ j) : IsClosedEmbedding (advance f h) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [show advance f (le_refl i) = id from funext Nat.leRecOn_self]
    exact IsClosedEmbedding.id
  | succ j h ih =>
    convert (hf j).comp ih using 1
    funext x
    exact Nat.leRecOn_succ h x

omit [(N : ℕ) → TopologicalSpace (Y N)] in
private theorem ofStage_advance {i j : ℕ} (h : i ≤ j) (x : Y i) :
    ofStage f j (advance f h x) = ofStage f i x := by
  induction j, h using Nat.le_induction with
  | base => simp [advance, Nat.leRecOn_self]
  | succ j h ih =>
    rw [show advance f (Nat.le_succ_of_le h) x = f j (advance f h x) from
      Nat.leRecOn_succ h x]
    exact (Quot.sound (Next.step j (advance f h x))).symm.trans ih

omit [(N : ℕ) → TopologicalSpace (Y N)] in
private theorem ofStage_injective (hf : ∀ i, Injective (f i)) (i : ℕ) :
    Injective (ofStage f i) := by
  have ha {a b : ℕ} (h : a ≤ b) : Injective (advance f h) := by
    induction b, h using Nat.le_induction with
    | base =>
      rw [show advance f (le_refl a) = id from funext Nat.leRecOn_self]
      exact injective_id
    | succ b h ih =>
      convert (hf b).comp ih using 1
      funext x
      exact Nat.leRecOn_succ h x
  have hcommon {a b : Σ i, Y i} (h : Relation.EqvGen (Next f) a b) :
      ∃ (k : ℕ) (ha : a.1 ≤ k) (hb : b.1 ≤ k), advance f ha a.2 = advance f hb b.2 := by
    induction h with
    | rel a b h =>
      cases h with
      | step k z =>
        exact ⟨k + 1, Nat.le_succ k, le_rfl, by
          simp [advance, Nat.leRecOn_succ', Nat.leRecOn_self]⟩
    | refl a => exact ⟨a.1, le_rfl, le_rfl, rfl⟩
    | symm a b _ ih =>
      obtain ⟨k, ha, hb, h⟩ := ih
      exact ⟨k, hb, ha, h.symm⟩
    | trans a b c _ _ ih₁ ih₂ =>
      obtain ⟨k, hak, hbk, hab⟩ := ih₁
      obtain ⟨l, hbl, hcl, hbc⟩ := ih₂
      let h₁ : k ≤ max k l := le_max_left _ _
      let h₂ : l ≤ max k l := le_max_right _ _
      refine ⟨max k l, hak.trans h₁, hcl.trans h₂, ?_⟩
      calc
        advance f (hak.trans h₁) a.2 = advance f (hbk.trans h₁) b.2 := by
          simp only [advance, Nat.leRecOn_trans hak h₁, Nat.leRecOn_trans hbk h₁]
          exact congrArg (advance f h₁) hab
        _ = advance f (hcl.trans h₂) c.2 := by
          change advance f (hbl.trans h₂) b.2 = _
          simp only [advance, Nat.leRecOn_trans hbl h₂, Nat.leRecOn_trans hcl h₂]
          exact congrArg (advance f h₂) hbc
  intro x y h
  obtain ⟨k, hx, _, hxy⟩ := hcommon (Quot.eqvGen_exact h)
  exact ha hx hxy

private theorem isClosed_limit_iff {s : Set (CWLimit f)} :
    IsClosed s ↔ ∀ i, IsClosed (ofStage f i ⁻¹' s) := by
  rw [← isQuotientMap_quot_mk.isClosed_preimage, isClosed_sigma_iff]
  rfl

private theorem isClosedEmbedding_ofStage (hf : ∀ i, IsClosedEmbedding (f i)) (i : ℕ) :
    IsClosedEmbedding (ofStage f i) := by
  have hinj := ofStage_injective f (fun i => (hf i).injective)
  have hc : ∀ j, Continuous (ofStage f j) := fun j =>
    continuous_quot_mk.comp continuous_sigmaMk
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (hc i) (hinj i)
  intro s hs
  rw [isClosed_limit_iff f]
  intro j
  rcases le_total i j with hij | hji
  · have he : ofStage f i = ofStage f j ∘ advance f hij :=
      funext fun x => (ofStage_advance f hij x).symm
    rw [he, image_comp, preimage_image_eq _ (hinj j)]
    exact (isClosedEmbedding_advance f hf hij).isClosedMap s hs
  · have he : ofStage f j = ofStage f i ∘ advance f hji :=
      funext fun x => (ofStage_advance f hji x).symm
    rw [he, preimage_comp, preimage_image_eq _ (hinj i)]
    exact hs.preimage (isClosedEmbedding_advance f hf hji).continuous

omit [(N : ℕ) → TopologicalSpace (Y N)] in
private theorem range_ofStage_mono {i j : ℕ} (h : i ≤ j) :
    range (ofStage f i) ⊆ range (ofStage f j) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨advance f h x, ofStage_advance f h x⟩

omit [(N : ℕ) → TopologicalSpace (Y N)] in
private theorem finite_subset_stage {s : Set (CWLimit f)} (hs : s.Finite) :
    ∃ i, s ⊆ range (ofStage f i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨i, hi⟩ := ih
    induction a using Quot.inductionOn with
    | _ p =>
      refine ⟨max p.1 i, insert_subset ?_ (hi.trans (range_ofStage_mono f (le_max_right _ _)))⟩
      exact range_ofStage_mono f (le_max_left _ _) ⟨p.2, rfl⟩

private theorem compact_subset_stage [∀ i, T1Space (Y i)]
    (hf : ∀ i, IsClosedEmbedding (f i)) {s : Set (CWLimit f)} (hs : IsCompact s) :
    ∃ i, s ⊆ range (ofStage f i) := by
  by_contra! h
  choose x hx hxout using fun i => not_subset.1 (h i)
  have hsub {A : Set (CWLimit f)} (hA : A ⊆ range x) : IsClosed A := by
    rw [isClosed_limit_iff f]
    intro i
    apply Set.Finite.isClosed
    refine (Set.Finite.preimage (ofStage_injective f (fun j => (hf j).injective) i).injOn
      ((Set.finite_lt_nat i).image x)).subset ?_
    intro z hz
    obtain ⟨j, hj⟩ := hA hz
    refine ⟨j, ?_, hj⟩
    change j < i
    by_contra! hij
    exact hxout j (range_ofStage_mono f hij ⟨z, hj.symm⟩)
  have hcomp : IsCompact (range x) :=
    hs.of_isClosed_subset (hsub subset_rfl) (range_subset_iff.2 hx)
  have hdisc : IsDiscrete (range x) := by
    rw [isDiscrete_iff_forall_mem_exists_isClosed]
    intro p hp
    exact ⟨p, hsub hp, inter_eq_left.mpr hp⟩
  obtain ⟨i, hi⟩ := finite_subset_stage f (hcomp.finite hdisc)
  exact hxout i (hi ⟨i, rfl⟩)

private theorem continuousMap_subset_stage [∀ i, T1Space (Y i)]
    (hf : ∀ i, IsClosedEmbedding (f i))
    {X : Type} [TopologicalSpace X] [CompactSpace X] (g : C(X, CWLimit f)) :
    ∃ (N : ℕ) (u : C(X, Y N)), ∀ x, ofStage f N (u x) = g x := by
  obtain ⟨N, hN⟩ := compact_subset_stage f hf (isCompact_range g.continuous)
  choose u hu using fun x => hN (mem_range_self x)
  refine ⟨N, ⟨u, (isClosedEmbedding_ofStage f hf N).isEmbedding.continuous_iff.2 ?_⟩, hu⟩
  simpa only [Function.comp_def, hu] using g.continuous

end SequentialLimit

open private graphGram_isUnit gram_isUnit
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set E} {x : E} {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]

private theorem smoothFrame [DecidableEq ι] :
    ContDiff ℝ ∞ (graphFrame : Matrix κ ι ℝ → _) := by
  apply contDiff_pi.2
  rintro (i | i)
  · exact contDiff_const
  · exact contDiff_apply ℝ _ i

private theorem smoothDetAt [DecidableEq ι] {A : E → Matrix ι ι ℝ}
    (hA : ContDiffAt ℝ ∞ A x) : ContDiffAt ℝ ∞ (fun y => (A y).det) x := by
  classical
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i _
  exact (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) (σ i) i).contDiffAt.comp x hA

private theorem smoothMulAt {A : E → Matrix ι κ ℝ} {B : E → Matrix κ η ℝ}
    (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (fun y => A y * B y) x := by
  apply contDiffAt_pi.2
  intro i
  apply contDiffAt_pi.2
  intro j
  simp only [Matrix.mul_apply]
  apply ContDiffAt.sum
  intro k _
  exact ((contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) i k).contDiffAt.comp x hA).mul
    ((contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) k j).contDiffAt.comp x hB)

private theorem smoothInvAt [DecidableEq ι] {A : E → Matrix ι ι ℝ}
    (hA : ContDiffAt ℝ ∞ A x) (h : (A x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (A y)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  apply (smoothDetAt hA).inv h |>.smul
  apply contDiffAt_pi.2
  intro i
  apply contDiffAt_pi.2
  intro j
  simp only [Matrix.adjugate_apply]
  apply smoothDetAt
  apply contDiffAt_pi.2
  intro a
  apply contDiffAt_pi.2
  intro b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · have heq : (fun y => (A y).updateRow j (Pi.single i 1) a b) =
        (fun f : Matrix ι ι ℝ => f a b) ∘ A := by
      funext y
      exact congrFun (Matrix.updateRow_ne ha) b
    rw [heq]
    exact (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) a b).contDiffAt.comp x hA

theorem smoothGraphProjector : smoothGraphProjectorType := by
  intro ι κ _ _ _
  rw [contDiff_iff_contDiffAt]
  intro T
  have hG : ContDiffAt ℝ ∞ (graphFrame : Matrix κ ι ℝ → _) T := smoothFrame.contDiffAt
  have hGt : ContDiffAt ℝ ∞ (fun U : Matrix κ ι ℝ => (graphFrame U)ᵀ) T := by
    apply contDiffAt_pi.2
    intro i
    apply contDiffAt_pi.2
    intro j
    exact (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) j i).contDiffAt.comp T hG
  exact smoothMulAt (smoothMulAt hG (smoothInvAt (smoothMulAt hGt hG)
    (graphGram_isUnit T).ne_zero)) hGt

theorem smoothBundleTransition : smoothBundleTransitionType := by
  intro ι κ ι' κ' _ _ _ _ _ _ e
  have hblock : ContDiff ℝ ∞ (fun T : Matrix κ ι ℝ =>
      (changeCoordinates e (graphProjector T)).toBlocks₁₁) := by
    apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    exact (contDiff_apply ℝ _ (e.symm (Sum.inl j))).comp
      ((contDiff_apply ℝ _ (e.symm (Sum.inl i))).comp (smoothGraphProjector ι κ))
  have hdet : Continuous (fun T : Matrix κ ι ℝ =>
      (changeCoordinates e (graphProjector T)).toBlocks₁₁.det) :=
    continuous_iff_continuousAt.2 fun T => (smoothDetAt hblock.contDiffAt).continuousAt
  refine ⟨isOpen_ne_fun hdet continuous_const, ?_⟩
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.prodMk
  · have hother : ContDiff ℝ ∞ (fun p : Matrix κ ι ℝ × (ι → ℝ) =>
        (changeCoordinates e (graphProjector p.1)).toBlocks₂₁) := by
      apply contDiff_pi.2
      intro i
      apply contDiff_pi.2
      intro j
      exact (contDiff_apply ℝ _ (e.symm (Sum.inl j))).comp
        ((contDiff_apply ℝ _ (e.symm (Sum.inr i))).comp
          ((smoothGraphProjector ι κ).comp contDiff_fst))
    exact smoothMulAt hother.contDiffAt (smoothInvAt
      ((hblock.comp contDiff_fst).contDiffAt) hp.1)
  · apply contDiffAt_pi.2
    intro i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
    apply ContDiffAt.sum
    intro j _
    exact (((contDiff_apply ℝ _ j).comp
      ((contDiff_apply ℝ _ (e.symm (Sum.inl i))).comp
        (smoothFrame.comp contDiff_fst))).contDiffAt).mul
      (((contDiff_apply ℝ _ j).comp contDiff_snd).contDiffAt)

theorem bundleTransitionCoordinates : bundleTransitionCoordinatesType := by
  intro ι κ ι' κ' _ _ _ _ _ _ e hcard T hT x
  let P : Projectors (Fintype.card ι') (ι' ⊕ κ') :=
    changeRank hcard (reindex e ⟨graphProjector T, graphProjector_condition T⟩)
  have hP : P.val = changeCoordinates e (graphProjector T) := rfl
  have hgraph := projector_graphCoordinate P (isUnit_iff_ne_zero.mpr hT)
  have hfixed : P.val *ᵥ ((graphFrame T *ᵥ x) ∘ e.symm) =
      (graphFrame T *ᵥ x) ∘ e.symm := by
    rw [hP]
    unfold changeCoordinates
    rw [Matrix.submatrix_mulVec_equiv]
    rw [show ((graphFrame T *ᵥ x) ∘ e.symm) ∘ e.symm.symm = graphFrame T *ᵥ x by
      funext j; simp]
    rw [Matrix.mulVec_mulVec, graphProjector_mulFrame]
  rw [← hgraph] at hfixed
  obtain ⟨y, hy⟩ := (graphProjector_fixed_iff _ _).1 hfixed
  have hleft : (graphFrame (graphCoordinate P.val) *ᵥ y) ∘ Sum.inl = y := by
    simp [graphFrame, Matrix.fromRows_mulVec, Function.comp_def]
  refine ⟨hgraph, ?_⟩
  change graphFrame (graphCoordinate P.val) *ᵥ
    (((graphFrame T *ᵥ x) ∘ e.symm) ∘ Sum.inl) = (graphFrame T *ᵥ x) ∘ e.symm
  rw [← hy, hleft]

end Smooth

theorem chartCover : chartCoverType := by
  classical
  constructor
  · intro n N P
    obtain ⟨I, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ P.val.col
    let : Fintype I := Fintype.ofInjective a ha
    have hrank : Fintype.card I = n := by
      rw [← Module.finrank_eq_card_basis (Module.Basis.span hli), hspan, ← Matrix.range_toLin']
      exact planeRank P
    let b : Fin n → Fin N := a ∘ (Fintype.equivFinOfCardEq hrank).symm
    have hb : Injective b := ha.comp (Fintype.equivFinOfCardEq hrank).symm.injective
    let S := range b
    let κ := (Sᶜ : Set (Fin N))
    let e : Fin N ≃ Fin n ⊕ κ :=
      (Equiv.Set.sumCompl S).symm.trans (Equiv.sumCongr (Equiv.ofInjective b hb).symm (Equiv.refl κ))
    refine ⟨κ, inferInstance, e, ?_⟩
    let G : Matrix (Fin N) (Fin n) ℝ := P.val.submatrix id b
    have hG : Injective G.mulVec := Matrix.mulVec_injective_iff.2
      (hli.comp _ (Fintype.equivFinOfCardEq hrank).symm.injective)
    have hblock : (changeCoordinates e P.val).toBlocks₁₁ = Gᵀ * G := by
      ext i j
      change P.val (e.symm (Sum.inl i)) (e.symm (Sum.inl j)) = _
      change P.val (b i) (b j) = _
      have heq : P.valᵀ * P.val = P.val := by rw [P.property.1, P.property.2.1]
      rw [← congrFun (congrFun heq (b i)) (b j)]
      rfl
    rw [hblock]
    exact (gram_isUnit G hG).ne_zero
  · intro n N κ _ e
    exact isOpen_ne_fun
      (Continuous.matrix_det (continuous_matrix fun i j =>
        continuous_subtype_val.matrix_elem (e.symm (Sum.inl i)) (e.symm (Sum.inl j))))
      continuous_const

open private continuousIncludeDisk continuousSquaredLength
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private theorem compactProjectors {ι : Type} [Fintype ι] (n : ℕ) :
    CompactSpace (Projectors n ι) := by
  classical
  apply isCompact_iff_compactSpace.1
  have hclosed : IsClosed {P : Matrix ι ι ℝ | ProjectorCondition n P} :=
    (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
      ((isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i)
        continuous_const))
  apply (isCompact_pi_infinite fun _ : ι =>
    isCompact_pi_infinite fun _ : ι => isCompact_Icc (α := ℝ) (a := -1) (b := 1)).of_isClosed_subset hclosed
  intro P hP i j
  change Matrix ι ι ℝ at P
  have hsym (i j : ι) : P j i = P i j := congrFun (congrFun hP.1 i) j
  have hrow : (∑ k, (P i k)^2) = P i i := by
    rw [← congrFun (congrFun hP.2.1 i) i, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [hsym i k, pow_two]
  have hbound (j : ι) : (P i j)^2 ≤ P i i := by
    rw [← hrow]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (P i k)) (Finset.mem_univ j)
  have hdiag : P i i ≤ 1 := by nlinarith [hbound i]
  exact ⟨by nlinarith [hbound j], by nlinarith [hbound j]⟩

private theorem compactDisk {ι : Type} [Fintype ι] (n : ℕ) : CompactSpace (Disk n ι) := by
  classical
  let A := Projectors n ι × (ι → ℝ)
  let K : Set A := {p | p.1.val *ᵥ p.2 = p.2 ∧ squaredLength p.2 ≤ 1}
  have hK : IsClosed K :=
    (isClosed_eq ((continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd)
      continuous_snd).inter
      (isClosed_le (continuousSquaredLength.comp continuous_snd) continuous_const)
  let := compactProjectors (ι := ι) n
  have hcomp : IsCompact K := by
    apply (isCompact_univ.prod (isCompact_pi_infinite fun _ : ι =>
      isCompact_Icc (α := ℝ) (a := -1) (b := 1))).of_isClosed_subset hK
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    intro i
    have hi : (p.2 i)^2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (p.2 j)) (Finset.mem_univ i)).trans hp.2
    exact ⟨by nlinarith, by nlinarith⟩
  let := isCompact_iff_compactSpace.1 hcomp
  let F : K → Disk n ι := fun p => ⟨⟨p.val, p.property.1⟩, p.property.2⟩
  exact Function.Surjective.compactSpace
    ((continuous_subtype_val.subtype_mk _).subtype_mk _ : Continuous F)
    (fun p => ⟨⟨p.val.val, p.val.property, p.property⟩, rfl⟩)

private theorem closedEmbeddingCoordinateInclusion (n N : ℕ) :
    IsClosedEmbedding (coordinateInclusion n N) := by
  let := compactProjectors (ι := Fin N) n
  exact (isEmbeddingCoordinateInclusion n N).continuous.isClosedEmbedding
    (isEmbeddingCoordinateInclusion n N).injective

theorem finiteStageBO : finiteStageBOType := by
  intro n X _ _ g
  exact continuousMap_subset_stage (coordinateInclusion n) (closedEmbeddingCoordinateInclusion n) g

private theorem includeDisk_injective (n N : ℕ) : Injective (includeDisk n N) := by
  intro p q h
  have h₁ : p.val.val.1 = q.val.val.1 :=
    (isEmbeddingCoordinateInclusion n N).injective (congrArg (fun d => d.val.val.1) h)
  have h₂ : p.val.val.2 = q.val.val.2 := by
    ext i
    simpa [includeDisk, includeTotal, changeTotalRank, reindexTotal, blockTotal, Function.comp_def]
      using congrArg (fun d : Disk n (Fin (N + 1)) => d.val.val.2 i.castSucc) h
  exact Subtype.ext (Subtype.ext (Prod.ext h₁ h₂))

private theorem closedEmbeddingIncludeDisk (n N : ℕ) : IsClosedEmbedding (includeDisk n N) := by
  let := compactDisk (ι := Fin N) n
  exact (continuousIncludeDisk n N).isClosedEmbedding (includeDisk_injective n N)

section BasedCollapse

private def collapsedSet {D : Type} (S : D → Prop) : Set (Unit ⊕ D) :=
  {x | Sum.elim (fun _ => True) S x}

private theorem collapsedSet_closed {D : Type} [TopologicalSpace D] {S : D → Prop}
    (hS : IsClosed {d | S d}) : IsClosed (collapsedSet S) :=
  isClosed_sum_iff.2 ⟨isClosed_univ, hS⟩

private theorem collapse_eq_iff {D : Type} {S : D → Prop} (x y : Unit ⊕ D) :
    Quot.mk (basedCollapseRel S) x = Quot.mk (basedCollapseRel S) y ↔
      x = y ∨ (x ∈ collapsedSet S ∧ y ∈ collapsedSet S) := by
  constructor
  · intro h
    have he := Quot.eqvGen_exact h
    clear h
    induction he with
    | rel _ _ h => exact Or.inr h
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => exact ih.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    | trans a b c _ _ ih ih' =>
      rcases ih with hab | hab
      · rwa [hab]
      rcases ih' with hbc | hbc
      · exact Or.inr ⟨hab.1, hbc ▸ hab.2⟩
      · exact Or.inr ⟨hab.1, hbc.2⟩
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

private theorem diskClass_eq_basepoint_iff {D : Type} {S : D → Prop} (d : D) :
    diskClass S d = basepoint S ↔ S d := by
  simpa [diskClass, basepoint, collapsedSet] using
    (collapse_eq_iff (S := S) (Sum.inr d) (Sum.inl ()))

private theorem t1BasedCollapse {D : Type} [TopologicalSpace D] [T1Space D]
    {S : D → Prop} (hS : IsClosed {d | S d}) : T1Space (BasedCollapse S) := by
  classical
  refine ⟨fun q => ?_⟩
  induction q using Quot.inductionOn with
  | _ a =>
    rw [← isQuotientMap_quot_mk.isClosed_preimage]
    have h : Quot.mk (basedCollapseRel S) ⁻¹' {Quot.mk (basedCollapseRel S) a} =
        {a} ∪ (if a ∈ collapsedSet S then collapsedSet S else ∅) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, collapse_eq_iff, mem_union]
      by_cases ha : a ∈ collapsedSet S <;> simp [ha]
    rw [h]
    have ha : IsClosed {a} := by
      cases a with
      | inl u =>
        cases u
        have hEq : Sum.inl '' (univ : Set Unit) = ({Sum.inl ()} : Set (Unit ⊕ D)) := by
          ext z
          cases z <;> simp
        rw [← hEq]
        exact isClosedMap_inl _ isClosed_univ
      | inr d => simpa using isClosedMap_inr {d} isClosed_singleton
    exact ha.union (by split <;> simp [collapsedSet_closed hS])

open private continuousCollapseMap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private theorem closedEmbeddingCollapseMap {D E : Type} [TopologicalSpace D] [TopologicalSpace E]
    {S : D → Prop} {T : E → Prop} {f : D → E}
    (he : IsClosedEmbedding f) (hT : IsClosed {d | T d})
    (hf : ∀ d, T (f d) ↔ S d) :
    IsClosedEmbedding (collapseMap f (fun d => (hf d).2)) := by
  classical
  let F := collapseMap f (fun d => (hf d).2)
  let φ := Sum.map (id : Unit → Unit) f
  have hφ : Injective φ := Sum.map_injective.2 ⟨injective_id, he.injective⟩
  have hR (x : Unit ⊕ D) : φ x ∈ collapsedSet T ↔ x ∈ collapsedSet S := by
    cases x with
    | inl => rfl
    | inr x => exact hf x
  have hF (x : Unit ⊕ D) : F (Quot.mk _ x) = Quot.mk (basedCollapseRel T) (φ x) := rfl
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuousCollapseMap he.continuous) ?_ ?_
  · intro u v h
    induction u using Quot.inductionOn with | _ u =>
    induction v using Quot.inductionOn with | _ v =>
    change F (Quot.mk _ u) = F (Quot.mk _ v) at h
    rw [hF, hF, collapse_eq_iff] at h
    exact (collapse_eq_iff _ _).2 <| h.elim (fun h => Or.inl (hφ h))
      (fun h => Or.inr ⟨(hR _).1 h.1, (hR _).1 h.2⟩)
  · intro A hA
    change IsClosed (F '' A)
    rw [← isQuotientMap_quot_mk.isClosed_preimage]
    have h : Quot.mk (basedCollapseRel T) ⁻¹' (F '' A) =
        φ '' (Quot.mk (basedCollapseRel S) ⁻¹' A) ∪
          (if basepoint S ∈ A then collapsedSet T else ∅) := by
      ext y
      constructor
      · rintro ⟨q, hq, hqy⟩
        induction q using Quot.inductionOn with | _ x =>
        change F (Quot.mk _ x) = Quot.mk _ y at hqy
        rw [hF, collapse_eq_iff] at hqy
        rcases hqy with rfl | ⟨hx, hy⟩
        · exact Or.inl ⟨_, hq, rfl⟩
        · apply Or.inr
          have hb : Quot.mk (basedCollapseRel S) x = basepoint S :=
            (collapse_eq_iff _ _).2 (Or.inr ⟨(hR x).1 hx, trivial⟩)
          rw [ite_eq_left (hb ▸ hq)]
          exact hy
      · rintro (⟨x, hx, rfl⟩ | hy)
        · exact ⟨_, hx, hF x⟩
        · split at hy
          next hb =>
            exact ⟨basepoint S, hb, (collapse_eq_iff _ _).2 (Or.inr ⟨trivial, hy⟩)⟩
          next => exact False.elim hy
    rw [h]
    exact ((IsClosedMap.sumMap (show IsClosedMap (id : Unit → Unit) from fun s hs => by rwa [image_id]) he.isClosedMap) _
      (hA.preimage continuous_quot_mk)).union
      (by split <;> simp [collapsedSet_closed hT])

end BasedCollapse

private theorem sphereClosed (n N : ℕ) : IsClosed {p : Disk n (Fin N) | onSphere p} :=
  isClosed_eq (continuousSquaredLength.comp
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) continuous_const

private theorem includeDisk_onSphere (n N : ℕ) (p : Disk n (Fin N)) :
    onSphere (includeDisk n N p) ↔ onSphere p := by
  unfold onSphere
  rw [show (includeDisk n N p).val.val.2 = (includeTotal n N p.val).val.2 from rfl,
    squaredLength_includeTotal]

private theorem closedEmbeddingIncludeThom (n N : ℕ) : IsClosedEmbedding (includeThom n N) :=
  closedEmbeddingCollapseMap (closedEmbeddingIncludeDisk n N) (sphereClosed n (N + 1))
    (includeDisk_onSphere n N)

private abbrev ThomLimit (n : ℕ) := CWLimit (includeThom n)

private theorem thomLimitStep (n N : ℕ) (p : FiniteThom n (Fin N)) :
    finiteToUniversalThom n (N + 1) (includeThom n N p) = finiteToUniversalThom n N p := by
  induction p using Quot.inductionOn with
  | _ p =>
    cases p with
    | inl u => rfl
    | inr d =>
      exact congrArg (diskClass (universalOnSphere n))
        (Quot.sound (Next.step (f := includeDisk n) N d)).symm

private def fromThomLimit (n : ℕ) : ThomLimit n → UniversalThom n :=
  colimitDesc (finiteToUniversalThom n) (thomLimitStep n)

private def diskToThomLimit (n : ℕ) : UniversalDisk n → ThomLimit n :=
  colimitDesc (fun N p => ofStage (includeThom n) N (diskClass onSphere p))
    (fun N p => (Quot.sound (Next.step (f := includeThom n) N (diskClass onSphere p))).symm)

private theorem diskToThomLimit_basepoint (n : ℕ) (d : UniversalDisk n) (hd : universalOnSphere n d) :
    diskToThomLimit n d = ofStage (includeThom n) 0 (basepoint onSphere) := by
  induction d using Quot.inductionOn with
  | _ p =>
    obtain ⟨N, p⟩ := p
    have h : onSphere p := hd
    change ofStage (includeThom n) N (diskClass onSphere p) = _
    rw [(diskClass_eq_basepoint_iff _).2 h]
    have h' (N : ℕ) : ofStage (includeThom n) N (basepoint onSphere) =
        ofStage (includeThom n) 0 (basepoint onSphere) := by
      induction N with
      | zero => rfl
      | succ N ih =>
        exact (Quot.sound (Next.step (f := includeThom n) N (basepoint onSphere))).symm.trans ih
    exact h' N

private def toThomLimit (n : ℕ) : UniversalThom n → ThomLimit n :=
  Quot.lift (Sum.elim (fun _ => ofStage (includeThom n) 0 (basepoint onSphere)) (diskToThomLimit n))
    (by
      intro a b h
      have he (z : Unit ⊕ UniversalDisk n) (hz : z ∈ collapsedSet (universalOnSphere n)) :
          Sum.elim (fun _ => ofStage (includeThom n) 0 (basepoint onSphere)) (diskToThomLimit n) z =
          ofStage (includeThom n) 0 (basepoint onSphere) := by
        cases z with
        | inl => rfl
        | inr d => exact diskToThomLimit_basepoint n d hz
      exact (he a h.1).trans (he b h.2).symm)

private theorem continuousToThomLimit (n : ℕ) : Continuous (toThomLimit n) := by
  rw [continuousFromUniversalThom]
  intro N
  have h : toThomLimit n ∘ finiteToUniversalThom n N = ofStage (includeThom n) N := by
    funext p
    induction p using Quot.inductionOn with
    | _ p =>
      cases p with
      | inr => rfl
      | inl x =>
        cases x
        change ofStage (includeThom n) 0 (basepoint onSphere) =
          ofStage (includeThom n) N (basepoint onSphere)
        induction N with
        | zero => rfl
        | succ N ih => exact ih.trans (Quot.sound (Next.step (f := includeThom n) N (basepoint onSphere)))
  rw [h]
  exact continuous_quot_mk.comp continuous_sigmaMk

private theorem fromToThomLimit (n : ℕ) (p : UniversalThom n) :
    fromThomLimit n (toThomLimit n p) = p := by
  induction p using Quot.inductionOn with
  | _ p =>
    cases p with
    | inl a => cases a; rfl
    | inr d => induction d using Quot.inductionOn with | _ x => obtain ⟨N, d⟩ := x; rfl

theorem finiteStageThom : finiteStageThomType := by
  intro n X _ _ g
  let (N : ℕ) : T1Space (FiniteThom n (Fin N)) := t1BasedCollapse (sphereClosed n N)
  let h : C(X, ThomLimit n) := ⟨toThomLimit n ∘ g, (continuousToThomLimit n).comp g.continuous⟩
  obtain ⟨N, u, hu⟩ := continuousMap_subset_stage (includeThom n) (closedEmbeddingIncludeThom n) h
  refine ⟨N, u, fun x => ?_⟩
  change fromThomLimit n (ofStage (includeThom n) N (u x)) = g x
  rw [hu x]
  exact fromToThomLimit n (g x)

section CoordinateFlag

private def appendZero (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun v := Sum.elim v 0 ∘ finSumFinEquiv.symm
  map_add' v w := by
    ext i
    simp only [Function.comp_apply, Pi.add_apply]
    cases finSumFinEquiv.symm i <;> simp
  map_smul' c v := by
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply]
    cases finSumFinEquiv.symm i <;> simp

@[simp] private theorem appendZero_castSucc {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    appendZero N v i.castSucc = v i := by
  simp [appendZero]

@[simp] private theorem appendZero_last {N : ℕ} (v : Fin N → ℝ) :
    appendZero N v (Fin.last N) = 0 := by
  simp [appendZero, finSumFinEquiv_symm_last]

private theorem appendZero_injective (N : ℕ) : Injective (appendZero N) := by
  intro v w h
  funext i
  simpa using congrFun h i.castSucc

private theorem appendZero_restrict {N : ℕ} (v : Fin (N + 1) → ℝ) (hv : v (Fin.last N) = 0) :
    appendZero N (v ∘ Fin.castSucc) = v := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [hv]
  | cast j => simp

private theorem range_appendZero (N : ℕ) :
    LinearMap.range (appendZero N) = coordinateFlag (N + 1) N := by
  ext v
  change (∃ w, appendZero N w = v) ↔ ∀ i : Fin (N + 1), N ≤ i.val → v i = 0
  constructor
  · rintro ⟨w, rfl⟩ i hi
    have : i = Fin.last N := Fin.ext (by change i.val = N; omega)
    simp [this]
  · intro h
    exact ⟨v ∘ Fin.castSucc, appendZero_restrict v (h (Fin.last N) le_rfl)⟩

private theorem comap_coordinateFlag (N k : ℕ) :
    (coordinateFlag (N + 1) k).comap (appendZero N) = coordinateFlag N k := by
  ext v
  change (∀ i : Fin (N + 1), k ≤ i.val → appendZero N v i = 0) ↔
    ∀ i : Fin N, k ≤ i.val → v i = 0
  constructor
  · intro h i hi
    simpa using h i.castSucc hi
  · intro h i hi
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simpa using h j hi

private theorem mulVec_coordinateInclusion {n N : ℕ} (P : Grassmannian n N) (v : Fin N → ℝ) :
    (coordinateInclusion n N P).val *ᵥ appendZero N v = appendZero N (P.val *ᵥ v) := by
  change Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.val 0 0 0) *ᵥ
    (Sum.elim v 0 ∘ finSumFinEquiv.symm) = _
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp only [Equiv.symm_symm]
  rw [show (Sum.elim v (0 : Fin 1 → ℝ) ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv =
      Sum.elim v 0 by funext i; simp]
  simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.zero_mulVec, add_zero]
  rfl

private theorem plane_coordinateInclusion {n N : ℕ} (P : Grassmannian n N) :
    plane (coordinateInclusion n N P) = (plane P).map (appendZero N) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro v ⟨w, hw, rfl⟩
    change w ∈ plane P at hw
    rw [memPlane] at hw ⊢
    rw [mulVec_coordinateInclusion, hw]
  · rw [← (Submodule.equivMapOfInjective _ (appendZero_injective N) (plane P)).finrank_eq,
      planeRank, planeRank]

private theorem exists_coordinateInclusion {n N : ℕ} (Q : Grassmannian n (N + 1))
    (hQ : plane Q ≤ coordinateFlag (N + 1) N) :
    ∃ P : Grassmannian n N, coordinateInclusion n N P = Q := by
  let V := (plane Q).comap (appendZero N)
  have hV : V.map (appendZero N) = plane Q :=
    Submodule.map_comap_eq_of_le (range_appendZero N ▸ hQ)
  have hr : Module.finrank ℝ V = n := by
    rw [(Submodule.equivMapOfInjective _ (appendZero_injective N) V).finrank_eq, hV, planeRank]
  obtain ⟨P, hP⟩ := plane_exists V hr
  refine ⟨P, projector_ext_of_plane ?_⟩
  rw [plane_coordinateInclusion, hP, hV]

private theorem intersection_finrank_coordinateInclusion {n N : ℕ} (P : Grassmannian n N) (k : ℕ) :
    Module.finrank ℝ (plane (coordinateInclusion n N P) ⊓ coordinateFlag (N + 1) k :
      Submodule ℝ _) = Module.finrank ℝ (plane P ⊓ coordinateFlag N k : Submodule ℝ _) := by
  rw [plane_coordinateInclusion, Submodule.map_inf_eq_map_inf_comap, comap_coordinateFlag]
  exact (Submodule.equivMapOfInjective _ (appendZero_injective N) _).finrank_eq.symm

theorem coordinateInclusion_schubertCell {n N : ℕ} (a : Pivots n N) :
    coordinateInclusion n N '' schubertCell a =
      schubertCell (a.trans (Fin.castLEOrderEmb (Nat.le_succ N))) := by
  ext Q
  change (∃ P ∈ schubertCell a, coordinateInclusion n N P = Q) ↔ _
  constructor
  · rintro ⟨P, hP, rfl⟩ k
    rw [intersection_finrank_coordinateInclusion]
    exact hP k
  · intro hQ
    have hd : Module.finrank ℝ (plane Q ⊓ coordinateFlag (N + 1) N : Submodule ℝ _) = n := by
      rw [hQ N]
      simp
    have hle : plane Q ≤ coordinateFlag (N + 1) N :=
      (inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left (hd.trans (planeRank Q).symm)))
    obtain ⟨P, rfl⟩ := exists_coordinateInclusion Q hle
    refine ⟨P, fun k => ?_, rfl⟩
    rw [← intersection_finrank_coordinateInclusion]
    exact hQ k

private theorem exists_includeDisk {n N : ℕ} (p : Disk n (Fin (N + 1)))
    (P : Grassmannian n N) (hP : coordinateInclusion n N P = p.val.val.1) :
    ∃ d : Disk n (Fin N), d.val.val.1 = P ∧ includeDisk n N d = p := by
  have hv : p.val.val.2 ∈ plane (coordinateInclusion n N P) := by
    rw [hP, memPlane]
    exact p.val.property
  rw [plane_coordinateInclusion] at hv
  obtain ⟨v, hv, he⟩ := hv
  change v ∈ plane P at hv
  have hfix := (memPlane P v).1 hv
  let w : Tautological n (Fin N) := ⟨(P, v), hfix⟩
  have hw : includeTotal n N w = p.val := by
    apply Subtype.ext
    exact Prod.ext hP he
  have hlen := squaredLength_includeTotal n N w
  rw [hw] at hlen
  have hbound : squaredLength v ≤ 1 := hlen ▸ p.property
  exact ⟨⟨w, hbound⟩, rfl, Subtype.ext hw⟩

theorem includeThom_thomCell {n N : ℕ} (a : Pivots n N) :
    includeThom n N '' thomCell a =
      thomCell (a.trans (Fin.castLEOrderEmb (Nat.le_succ N))) := by
  ext p
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨includeDisk n N d, ⟨?_, ?_⟩, rfl⟩
    · rw [← coordinateInclusion_schubertCell]
      exact ⟨_, hd.1, rfl⟩
    · exact (squaredLength_includeTotal n N d.val).trans_lt hd.2
  · rintro ⟨p', hp', rfl⟩
    have hP := hp'.1
    rw [← coordinateInclusion_schubertCell] at hP
    obtain ⟨P, hP, he⟩ := hP
    obtain ⟨d, hd, hdp⟩ := exists_includeDisk p' P he
    refine ⟨diskClass onSphere d, ⟨d, ⟨hd ▸ hP, ?_⟩, rfl⟩, ?_⟩
    · have h := squaredLength_includeTotal n N d.val
      change squaredLength (includeDisk n N d).val.val.2 = squaredLength d.val.val.2 at h
      rw [hdp] at h
      rw [← h]
      exact hp'.2
    · change diskClass onSphere (includeDisk n N d) = _
      rw [hdp]

private theorem coordinateFlag_mono (N : ℕ) : Monotone (coordinateFlag N) := by
  intro k l hkl v hv i hi
  exact hv i (hkl.trans hi)

private theorem coordinateFlag_zero (N : ℕ) : coordinateFlag N 0 = ⊥ := by
  ext v
  change (∀ i : Fin N, 0 ≤ i.val → v i = 0) ↔ v = 0
  constructor
  · intro hv
    ext i
    exact hv i (Nat.zero_le _)
  · rintro rfl i _
    rfl

private theorem coordinateFlag_top {N k : ℕ} (h : N ≤ k) : coordinateFlag N k = ⊤ := by
  apply top_unique
  intro v _ i hi
  exact False.elim (i.isLt.not_ge (h.trans hi))

private abbrev intersectionRank {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (k : ℕ) :=
  Module.finrank ℝ (V ⊓ coordinateFlag N k : Submodule ℝ (Fin N → ℝ))

private theorem intersectionRank_zero {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) :
    intersectionRank V 0 = 0 := by
  calc
    intersectionRank V 0 = Module.finrank ℝ (⊥ : Submodule ℝ (Fin N → ℝ)) :=
      congrArg (fun W : Submodule ℝ (Fin N → ℝ) => Module.finrank ℝ W)
        (by rw [coordinateFlag_zero, inf_bot_eq])
    _ = 0 := finrank_bot _ _

private theorem intersectionRank_top {N k : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hk : N ≤ k) :
    intersectionRank V k = Module.finrank ℝ V :=
  congrArg (fun W : Submodule ℝ (Fin N → ℝ) => Module.finrank ℝ W)
    (by rw [coordinateFlag_top hk, inf_top_eq])

private theorem intersectionRank_mono {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) :
    Monotone (intersectionRank V) :=
  fun _ _ h => Submodule.finrank_mono (inf_le_inf_left _ (coordinateFlag_mono N h))

private theorem intersectionRank_succ_le {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (i : Fin N) :
    intersectionRank V (i.val + 1) ≤ intersectionRank V i.val + 1 := by
  let W := V ⊓ coordinateFlag N (i.val + 1)
  let f : W →ₗ[ℝ] ℝ := (LinearMap.proj i).comp W.subtype
  let e : (V ⊓ coordinateFlag N i.val : Submodule ℝ (Fin N → ℝ)) ≃ₗ[ℝ] LinearMap.ker f :=
    LinearEquiv.ofBijective
      { toFun := fun v => ⟨⟨v.val, v.property.1, coordinateFlag_mono N (Nat.le_succ _) v.property.2⟩,
          v.property.2 i le_rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (by
        constructor
        · intro a b h
          exact Subtype.ext (congrArg (fun v => v.val.val) h)
        · intro a
          refine ⟨⟨a.val.val, a.val.property.1, ?_⟩, rfl⟩
          intro j hj
          by_cases hij : i = j
          · subst j
            exact a.property
          · have hlt : i.val < j.val := lt_of_le_of_ne hj (fun h => hij (Fin.ext h))
            exact a.val.property.2 j hlt)
  have hr := f.finrank_range_add_finrank_ker
  have hbound : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    simpa using (LinearMap.range f).finrank_le
  change Module.finrank ℝ W ≤ _ + 1
  change Module.finrank ℝ W ≤ Module.finrank ℝ (V ⊓ coordinateFlag N i.val : Submodule ℝ _) + 1
  rw [← hr, e.finrank_eq]
  omega

private theorem countBelow_succ {N : ℕ} (J : Finset (Fin N)) (i : Fin N) :
    (J.filter (fun j => j.val < i.val + 1)).card =
      (J.filter (fun j => j.val < i.val)).card + (if i ∈ J then 1 else 0) := by
  classical
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi, show J.filter (fun j => j.val < i.val + 1) =
        insert i (J.filter fun j => j.val < i.val) by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hji⟩
        exact (lt_or_eq_of_le (Nat.le_of_lt_succ hji)).elim
          (fun h => Or.inr ⟨hj, h⟩) (fun h => Or.inl (Fin.ext h))
      · rintro (rfl | ⟨hj, hji⟩)
        · exact ⟨hi, Nat.lt_succ_self _⟩
        · exact ⟨hj, Nat.lt_succ_of_lt hji⟩]
    rw [Finset.card_insert_of_notMem]
    simp
  · rw [ite_eq_right hi, Nat.add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hj, hji⟩ => ⟨hj, ?_⟩, fun ⟨hj, hji⟩ => ⟨hj, Nat.lt_succ_of_lt hji⟩⟩
    have hne : j.val ≠ i.val := fun h => hi (Fin.ext h ▸ hj)
    omega

private theorem countPivots {n N : ℕ} (a : Pivots n N) (k : ℕ) :
    ((Finset.univ.map a.toEmbedding).filter (fun j => j.val < k)).card =
      ((Finset.univ : Finset (Fin n)).filter (fun i => (a i).val < k)).card := by
  rw [Finset.filter_map, Finset.card_map]
  rfl

theorem existsUnique_schubertCell {n N : ℕ} (P : Grassmannian n N) :
    ∃! a : Pivots n N, P ∈ schubertCell a := by
  classical
  let V := plane P
  let r := intersectionRank V
  let J : Finset (Fin N) := Finset.univ.filter fun j => r j.val < r (j.val + 1)
  have hcount (k : ℕ) (hk : k ≤ N) : (J.filter (fun j => j.val < k)).card = r k := by
    induction k with
    | zero =>
      simp [r, intersectionRank_zero]
    | succ k ih =>
      let i : Fin N := ⟨k, by omega⟩
      have hm := intersectionRank_mono V (Nat.le_succ k)
      have hstep := intersectionRank_succ_le V i
      change r k ≤ r (k + 1) at hm
      change r (k + 1) ≤ r k + 1 at hstep
      change (J.filter (fun j => j.val < i.val + 1)).card = r (k + 1)
      rw [countBelow_succ, ih (Nat.le_of_succ_le hk)]
      by_cases hj : i ∈ J
      · rw [ite_eq_left hj]
        have hh : r k < r (k + 1) := (Finset.mem_filter.1 hj).2
        omega
      · rw [ite_eq_right hj]
        have hh : ¬ r k < r (k + 1) := fun hh => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩)
        omega
  have hrank : Module.finrank ℝ V = n := planeRank P
  have hJ : J.card = n := by
    have h := hcount N le_rfl
    simpa [r, intersectionRank_top _ (le_refl N), hrank] using h
  let a : Pivots n N := J.orderEmbOfFin hJ
  refine ⟨a, ?_, ?_⟩
  · intro k
    rw [← countPivots, Finset.map_orderEmbOfFin_univ]
    change r k = _
    by_cases hk : k ≤ N
    · exact (hcount k hk).symm
    · have hge : N ≤ k := by omega
      simp [r, intersectionRank_top _ hge, hrank, hJ,
        show ∀ j : Fin N, j.val < k from fun j => j.isLt.trans_le hge]
  · intro b hb
    apply Finset.orderEmbOfFin_unique'
    intro i
    have hc (k : ℕ) :
        ((Finset.univ.map b.toEmbedding).filter (fun j => j.val < k)).card = r k := by
      rw [countPivots]
      exact (hb k).symm
    have hbi : b i ∈ Finset.univ.map b.toEmbedding := Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
    have h := countBelow_succ (Finset.univ.map b.toEmbedding) (b i)
    rw [hc, hc, ite_eq_left hbi] at h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩

private theorem cellDimension_lt_of_pivots_le {n N : ℕ} {a b : Pivots n N}
    (hle : ∀ i, b i ≤ a i) (hne : b ≠ a) : cellDimension b < cellDimension a := by
  classical
  have hi (i : Fin n) : i.val ≤ (b i).val := by
    suffices ∀ m (hm : m < n), m ≤ (b ⟨m, hm⟩).val from this i.val i.isLt
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have hm' : m < n := by omega
      have h := b.strictMono (show (⟨m, hm'⟩ : Fin n) < ⟨m + 1, hm⟩ from Nat.lt_succ_self _)
      exact Nat.succ_le_of_lt ((ih hm').trans_lt h)
  obtain ⟨i, h⟩ : ∃ i, b i ≠ a i := by
    by_contra! hh
    exact hne (RelEmbedding.ext hh)
  have ha : (b i).val < (a i).val := lt_of_le_of_ne (hle i) (fun he => h (Fin.ext he))
  apply Finset.sum_lt_sum (fun j _ => Nat.sub_le_sub_right (hle j) _)
  exact ⟨i, Finset.mem_univ i, by have hb := hi i; omega⟩

private theorem pivots_le_of_count_ge {n N : ℕ} {a b : Pivots n N}
    (hcount : ∀ k : ℕ,
      ((Finset.univ : Finset (Fin n)).filter (fun i => (a i).val < k)).card ≤
        ((Finset.univ : Finset (Fin n)).filter (fun i => (b i).val < k)).card) :
    ∀ i, b i ≤ a i := by
  classical
  intro i
  by_contra! hi
  let k := (a i).val + 1
  let A := (Finset.univ : Finset (Fin n)).filter (fun j => (a j).val < k)
  let B := (Finset.univ : Finset (Fin n)).filter (fun j => (b j).val < k)
  have hsub : B ⊆ A := by
    intro j hj
    have hbj : (b j).val < k := (Finset.mem_filter.1 hj).2
    have hji : j ≤ i := by
      by_contra! h
      have hh := b.strictMono h
      change (b i).val < (b j).val at hh
      change (a i).val < (b i).val at hi
      dsimp [k] at hbj
      omega
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_of_le (a.monotone hji)⟩
  have hin : i ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩
  have hout : i ∉ B := fun h => (Nat.not_lt_of_ge (Nat.succ_le_of_lt hi)) (Finset.mem_filter.1 h).2
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨hsub, fun h => hout (h.symm ▸ hin)⟩)
  exact (not_lt_of_ge (hcount k)) hlt

private theorem frame_count_le_intersectionRank {n N : ℕ} {a : Pivots n N}
    {V : Submodule ℝ (Fin N → ℝ)} (v : Fin n → Fin N → ℝ)
    (hv : LinearIndependent ℝ v) (hV : ∀ i, v i ∈ V)
    (hflag : ∀ i, v i ∈ coordinateFlag N ((a i).val + 1))
    (k : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => (a i).val < k)).card ≤
      intersectionRank V k := by
  classical
  let J := (Finset.univ : Finset (Fin n)).filter fun i => (a i).val < k
  let e : J → (V ⊓ coordinateFlag N k : Submodule ℝ (Fin N → ℝ)) :=
    fun i => ⟨v i, hV i, coordinateFlag_mono N
      (Nat.succ_le_of_lt (Finset.mem_filter.1 i.property).2) (hflag i)⟩
  have hli : LinearIndependent ℝ e :=
    LinearIndependent.of_comp (V ⊓ coordinateFlag N k).subtype
      (hv.comp Subtype.val Subtype.val_injective)
  simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank

/-- A frame with tails bounded by its labels can only represent a plane with
earlier pivots. A vanishing coefficient at a labelled pivot forces a lower cell. -/
theorem frame_boundary_dimension {n N : ℕ} {a b : Pivots n N}
    {P : Grassmannian n N} (hP : P ∈ schubertCell b) (v : Fin n → Fin N → ℝ)
    (hv : LinearIndependent ℝ v) (hV : ∀ j, v j ∈ plane P)
    (hflag : ∀ j, v j ∈ coordinateFlag N ((a j).val + 1))
    (i : Fin n) (hi : v i (a i) = 0) : cellDimension b < cellDimension a := by
  classical
  have hle : ∀ j, b j ≤ a j := by
    apply pivots_le_of_count_ge
    intro k
    rw [← hP k]
    exact frame_count_le_intersectionRank v hv hV hflag k
  apply cellDimension_lt_of_pivots_le hle
  intro heq
  subst b
  let J := (Finset.univ : Finset (Fin n)).filter fun j => (a j).val < (a i).val
  have hiJ : i ∉ J := by simp [J]
  let e : ↥(insert i J : Finset (Fin n)) → (plane P ⊓ coordinateFlag N (a i).val :
      Submodule ℝ (Fin N → ℝ)) := fun j => ⟨v j, hV j, by
    rcases Finset.mem_insert.1 j.property with he | hJ
    · intro l hl
      rw [he]
      by_cases hl' : l = a i
      · rwa [hl']
      · have hlt : (a i).val < l.val := lt_of_le_of_ne hl (fun h => hl' (Fin.ext h.symm))
        exact hflag i l hlt
    · exact coordinateFlag_mono N (Nat.succ_le_of_lt (Finset.mem_filter.1 hJ).2) (hflag j)⟩
  have hli : LinearIndependent ℝ e :=
    LinearIndependent.of_comp (plane P ⊓ coordinateFlag N (a i).val).subtype
      (hv.comp Subtype.val Subtype.val_injective)
  have hc : (insert i J).card ≤ intersectionRank (plane P) (a i).val := by
    simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank
  change (insert i J).card ≤ Module.finrank ℝ (plane P ⊓ coordinateFlag N (a i).val : Submodule ℝ _) at hc
  rw [Finset.card_insert_of_notMem hiJ, hP (a i).val] at hc
  exact (Nat.not_succ_le_self J.card) hc

end CoordinateFlag

section CellAttachments

open Metric

variable {X : Type} [TopologicalSpace X]

/-- A characteristic disk with its homeomorphism on the interior. -/
structure CharacteristicDisk (d : ℕ) (U : Set X) where
  map : C(closedBall (0 : Fin d → ℝ) 1, X)
  interior : ball (0 : Fin d → ℝ) 1 ≃ₜ U
  interior_agrees : ∀ x, map ⟨x.val, ball_subset_closedBall x.property⟩ = (interior x).val

namespace CharacteristicDisk

variable {d : ℕ} {U : Set X} (D : CharacteristicDisk d U)

/-- Outside the disk, the total function in the partial equivalence is filled
with the image of the center. -/
def partialEquiv : PartialEquiv (Fin d → ℝ) X := by
  classical
  let f := fun x => if hx : x ∈ closedBall (0 : Fin d → ℝ) 1 then D.map ⟨x, hx⟩
    else D.map ⟨0, mem_closedBall_self zero_le_one⟩
  let g := fun y => if hy : y ∈ U then (D.interior.symm ⟨y, hy⟩).val else 0
  have hf (x : ball (0 : Fin d → ℝ) 1) : f x.val = (D.interior x).val := by
    unfold f
    rw [dite_eq_left (ball_subset_closedBall x.property)]
    exact D.interior_agrees x
  have hg (y : U) : g y.val = (D.interior.symm y).val := dite_eq_left y.property
  refine ⟨f, g, ball 0 1, U, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hf ⟨x, hx⟩]
    exact (D.interior ⟨x, hx⟩).property
  · intro y hy
    rw [hg ⟨y, hy⟩]
    exact (D.interior.symm ⟨y, hy⟩).property
  · intro x hx
    rw [hf ⟨x, hx⟩, hg (D.interior ⟨x, hx⟩), D.interior.symm_apply_apply]
  · intro y hy
    rw [hg ⟨y, hy⟩, hf (D.interior.symm ⟨y, hy⟩), D.interior.apply_symm_apply]

@[simp] theorem partialEquiv_source : D.partialEquiv.source = ball 0 1 := rfl

@[simp] theorem partialEquiv_target : D.partialEquiv.target = U := rfl

theorem partialEquiv_apply_of_mem {x : Fin d → ℝ} (hx : x ∈ closedBall 0 1) :
    D.partialEquiv x = D.map ⟨x, hx⟩ := by
  unfold partialEquiv
  exact dite_eq_left hx

theorem partialEquiv_continuousOn : ContinuousOn D.partialEquiv (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (closedBall (0 : Fin d → ℝ) 1).domRestrict D.partialEquiv = D.map :=
    funext fun x => D.partialEquiv_apply_of_mem x.property
  rw [h]
  exact D.map.continuous

theorem partialEquiv_symm_continuousOn : ContinuousOn D.partialEquiv.symm U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : U.domRestrict D.partialEquiv.symm = Subtype.val ∘ D.interior.symm := by
    funext y
    unfold partialEquiv
    exact dite_eq_left y.property
  rw [h]
  exact continuous_subtype_val.comp D.interior.symm.continuous

theorem image_ball : D.partialEquiv '' ball 0 1 = U := D.partialEquiv.image_source_eq_target

end CharacteristicDisk

/-- Assemble finitely many characteristic disks into a CW complex relative to
a closed base. The boundary checks can be stated in terms of the open cells. -/
@[instance_reducible]
def finiteRelativeCWOfDisks {A : Type} [Finite A] {B : Set X}
    (dim : A → ℕ) (U : A → Set X)
    (D : ∀ i, CharacteristicDisk (dim i) (U i))
    (hB : IsClosed B) (hdisj : Pairwise (Disjoint on U))
    (hbase : ∀ i, Disjoint (U i) B) (hcover : B ∪ ⋃ i, U i = univ)
    (hboundary : ∀ i (x : closedBall (0 : Fin (dim i) → ℝ) 1),
      x.val ∈ sphere 0 1 → (D i).map x ∈ B ∪ ⋃ (j : A) (_ : dim j < dim i), U j) :
    RelCWComplex (univ : Set X) B := by
  classical
  let I (d : ℕ) := {i : A // dim i = d}
  let C (d : ℕ) (i : I d) : CharacteristicDisk d (U i.val) :=
    cast (congrArg (fun k => CharacteristicDisk k (U i.val)) i.property) (D i.val)
  have hdim (d : ℕ) (i : I d) (x : closedBall (0 : Fin d → ℝ) 1) (hx : x.val ∈ sphere 0 1) :
      (C d i).map x ∈ B ∪ ⋃ (j : A) (_ : dim j < d), U j := by
    obtain ⟨i, rfl⟩ := i
    exact hboundary i x hx
  have heq (d : ℕ) (i : I d) : (C d i).partialEquiv '' ball 0 1 = U i.val :=
    (C d i).image_ball
  have hsub (d : ℕ) (i : I d) : U i.val ⊆ (C d i).partialEquiv '' closedBall 0 1 := by
    calc
      U i.val = (C d i).partialEquiv '' ball 0 1 := (heq d i).symm
      _ ⊆ _ := image_mono ball_subset_closedBall
  refine RelCWComplex.mkFinite univ B I (fun d i => (C d i).partialEquiv) ?_
    (fun _ => inferInstance) (fun _ _ => rfl)
    (fun d i => (C d i).partialEquiv_continuousOn)
    (fun d i => (C d i).partialEquiv_symm_continuousOn) ?_ ?_ ?_ hB ?_
  · obtain ⟨m, hm⟩ := Finite.bddAbove_range dim
    rw [Filter.eventually_atTop]
    exact ⟨m + 1, fun d hd => ⟨fun i => by have h := hm (mem_range_self i.val); omega⟩⟩
  · intro x _ y _ hxy
    change Disjoint ((C x.1 x.2).partialEquiv '' ball 0 1)
      ((C y.1 y.2).partialEquiv '' ball 0 1)
    rw [heq, heq]
    apply hdisj
    intro h
    obtain ⟨dx, x, rfl⟩ := x
    obtain ⟨dy, y, rfl⟩ := y
    exact hxy (by cases h; rfl)
  · intro d i
    rw [heq]
    exact hbase i.val
  · intro d i x hx
    rw [(C d i).partialEquiv_apply_of_mem (sphere_subset_closedBall hx)]
    obtain hb | hc := hdim d i ⟨x, sphere_subset_closedBall hx⟩ hx
    · exact Or.inl hb
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hc
      obtain ⟨hlt, hU⟩ := mem_iUnion.1 hj
      exact Or.inr (mem_iUnion.2 ⟨dim j, mem_iUnion.2 ⟨hlt, mem_iUnion.2
        ⟨⟨j, rfl⟩, hsub _ _ hU⟩⟩⟩)
  · apply subset_antisymm (subset_univ _)
    rw [← hcover]
    apply union_subset_union_right
    refine iUnion_subset fun i => ?_
    intro x hx
    exact mem_iUnion.2 ⟨dim i, mem_iUnion.2 ⟨(⟨i, rfl⟩ : I (dim i)), hsub _ _ hx⟩⟩

end CellAttachments

section FrameTransport

open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Product of two hyperplane reflections, used to place a pivot axis along
the first vector of an orthonormal echelon frame. -/
def frameTransport (e v : E) : E ≃ₗᵢ[ℝ] E :=
  (Submodule.reflection (ℝ ∙ e)ᗮ).trans (Submodule.reflection (ℝ ∙ (-e - v))ᗮ)

omit [FiniteDimensional ℝ E] in
theorem frameTransport_pivot {e v : E} (h : ‖e‖ = ‖v‖) : frameTransport e v e = v := by
  change Submodule.reflection (ℝ ∙ (-e - v))ᗮ (Submodule.reflection (ℝ ∙ e)ᗮ e) = v
  rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  exact Submodule.reflection_sub (by simpa using h)

omit [FiniteDimensional ℝ E] in
theorem continuousOn_frameTransport (e : E) :
    ContinuousOn (fun p : E × E => frameTransport e p.1 p.2)
      {p | p.1 ≠ -e} := by
  let w := fun p : E × E => -e - p.1
  let u := fun p : E × E => Submodule.reflection (ℝ ∙ e)ᗮ p.2
  have hw : Continuous w := continuous_const.sub continuous_fst
  have hu : Continuous u := (Submodule.reflection (ℝ ∙ e)ᗮ).continuous.comp continuous_snd
  change ContinuousOn (fun p => Submodule.reflection (ℝ ∙ w p)ᗮ (u p)) _
  simp only [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, two_smul]
  have hz : ContinuousOn (fun p => (⟪w p, u p⟫_ℝ / ‖w p‖ ^ 2) • w p) {p | p.1 ≠ -e} := by
    apply (((hw.inner hu).continuousOn.div (hw.norm.pow 2).continuousOn) ?_).smul hw.continuousOn
    intro p hp
    exact pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.mpr (Ne.symm hp)))
  exact ((hz.add hz).sub hu.continuousOn).neg

omit [FiniteDimensional ℝ E] in
/-- The transport fixes each coordinate functional that vanishes on the
original pivot and on the new vector. -/
theorem frameTransport_preserves_coordinate (e v x : E) (l : E →ₗ[ℝ] ℝ)
    (he : l e = 0) (hv : l v = 0) : l (frameTransport e v x) = l x := by
  change l (Submodule.reflection (ℝ ∙ (-e - v))ᗮ (Submodule.reflection (ℝ ∙ e)ᗮ x)) = _
  simp [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, he, hv]


omit [FiniteDimensional ℝ E] in
theorem continuousOn_frameTransport_symm (e : E) :
    ContinuousOn (fun p : E × E => (frameTransport e p.1).symm p.2)
      {p | p.1 ≠ -e} := by
  let w := fun p : E × E => -e - p.1
  have hw : Continuous w := continuous_const.sub continuous_fst
  change ContinuousOn (fun p => Submodule.reflection (ℝ ∙ e)ᗮ
    (Submodule.reflection (ℝ ∙ w p)ᗮ p.2)) _
  apply (Submodule.reflection (ℝ ∙ e)ᗮ).continuous.comp_continuousOn
  simp only [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, two_smul]
  have hz : ContinuousOn (fun p => (⟪w p, p.2⟫_ℝ / ‖w p‖ ^ 2) • w p) {p | p.1 ≠ -e} := by
    apply (((hw.inner continuous_snd).continuousOn.div (hw.norm.pow 2).continuousOn) ?_).smul
      hw.continuousOn
    intro p hp
    exact pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.mpr (Ne.symm hp)))
  exact ((hz.add hz).sub continuous_snd.continuousOn).neg

omit [FiniteDimensional ℝ E] in
theorem frameTransport_symm_preserves_coordinate (e v x : E) (l : E →ₗ[ℝ] ℝ)
    (he : l e = 0) (hv : l v = 0) : l ((frameTransport e v).symm x) = l x := by
  simpa using (frameTransport_preserves_coordinate e v ((frameTransport e v).symm x) l he hv).symm

end FrameTransport

theorem basepoint_not_mem_thomCell {n N : ℕ} (a : Pivots n N) :
    basepoint onSphere ∉ thomCell a := by
  rintro ⟨p, hp, h⟩
  exact hp.2.ne ((diskClass_eq_basepoint_iff p).1 h)

theorem existsUnique_thomCell {n N : ℕ} {q : FiniteThom n (Fin N)}
    (hq : q ≠ basepoint onSphere) : ∃! a : Pivots n N, q ∈ thomCell a := by
  induction q using Quot.inductionOn with
  | _ s =>
    cases s with
    | inl u => cases u; exact False.elim (hq rfl)
    | inr p =>
      have hp : squaredLength p.val.val.2 < 1 :=
        lt_of_le_of_ne p.property (fun h => hq ((diskClass_eq_basepoint_iff p).2 h))
      obtain ⟨a, ha, hua⟩ := existsUnique_schubertCell p.val.val.1
      refine ⟨a, ⟨p, ⟨ha, hp⟩, rfl⟩, ?_⟩
      rintro b ⟨p', hp', he⟩
      change diskClass onSphere p' = diskClass onSphere p at he
      have hpp : p' = p :=
        Sum.inr.inj ((collapse_eq_iff (Sum.inr p') (Sum.inr p)).1 he |>.resolve_right
          (fun h => hp.ne h.2))
      exact hua b (hpp ▸ hp'.1)

open Metric in
/-- Reduces the two finite CW structures to the corresponding characteristic
disks and their dimension-lowering boundary maps. -/
theorem compatibleSchubertThomCW_of_disks
    (G : ∀ n N (a : Pivots n N), CharacteristicDisk (cellDimension a) (schubertCell a))
    (GB : ∀ n N (a : Pivots n N) (x : closedBall (0 : Fin (cellDimension a) → ℝ) 1),
      x.val ∈ sphere 0 1 →
      (G n N a).map x ∈ ⋃ (b : Pivots n N) (_ : cellDimension b < cellDimension a), schubertCell b)
    (T : ∀ n N (a : Pivots n N), CharacteristicDisk (cellDimension a + n) (thomCell a))
    (TB : ∀ n N (a : Pivots n N) (x : closedBall (0 : Fin (cellDimension a + n) → ℝ) 1),
      x.val ∈ sphere 0 1 →
      (T n N a).map x ∈ {basepoint onSphere} ∪
        ⋃ (b : Pivots n N) (_ : cellDimension b < cellDimension a), thomCell b) :
    compatibleSchubertThomCWType := by
  classical
  have gdisj (n N : ℕ) : Pairwise (Disjoint on (schubertCell : Pivots n N → _)) := by
    intro a b hab
    refine Set.disjoint_left.2 fun P ha hb => hab ?_
    obtain ⟨c, _, hc⟩ := existsUnique_schubertCell P
    exact (hc a ha).trans (hc b hb).symm
  have gcov (n N : ℕ) : (⋃ a : Pivots n N, schubertCell a) = univ := by
    apply eq_univ_of_forall
    intro P
    obtain ⟨a, ha, _⟩ := existsUnique_schubertCell P
    exact mem_iUnion.2 ⟨a, ha⟩
  have tdisj (n N : ℕ) : Pairwise (Disjoint on (thomCell : Pivots n N → _)) := by
    intro a b hab
    refine Set.disjoint_left.2 fun q ha hb => hab ?_
    have hq : q ≠ basepoint onSphere := fun h => basepoint_not_mem_thomCell a (h ▸ ha)
    obtain ⟨c, _, hc⟩ := existsUnique_thomCell hq
    exact (hc a ha).trans (hc b hb).symm
  have tcov (n N : ℕ) : {basepoint onSphere} ∪ (⋃ a : Pivots n N, thomCell a) = univ := by
    apply eq_univ_of_forall
    intro q
    by_cases hq : q = basepoint onSphere
    · exact Or.inl hq
    · obtain ⟨a, ha, _⟩ := existsUnique_thomCell hq
      exact Or.inr (mem_iUnion.2 ⟨a, ha⟩)
  let g (n N : ℕ) : RelCWComplex (univ : Set (Grassmannian n N)) ∅ :=
    finiteRelativeCWOfDisks cellDimension schubertCell (G n N)
      isClosed_empty (gdisj n N) (fun _ => disjoint_empty _) (by simpa using gcov n N)
      (fun a x hx => Or.inr (GB n N a x hx))
  let t (n N : ℕ) : RelCWComplex (univ : Set (FiniteThom n (Fin N))) {basepoint onSphere} := by
    let : T1Space (FiniteThom n (Fin N)) := t1BasedCollapse (sphereClosed n N)
    exact finiteRelativeCWOfDisks (fun a => cellDimension a + n) thomCell (T n N)
      isClosed_singleton (tdisj n N)
      (fun a => Set.disjoint_left.2 fun q h hq => basepoint_not_mem_thomCell a (hq ▸ h))
      (tcov n N)
      (fun a x hx => by simpa only [Nat.add_lt_add_iff_right] using TB n N a x hx)
  refine ⟨fun n N => @RelCWComplex.toCWComplex _ _ _ (g n N), t, ?_, ?_, ?_⟩
  · intro n N d
    refine ⟨Equiv.refl _, fun j => ?_⟩
    change (g n N).map d j '' ball 0 1 = _
    apply CharacteristicDisk.image_ball
  · intro n N d
    refine ⟨Equiv.refl _, fun j => ?_⟩
    change (t n N).map d j '' ball 0 1 = _
    apply CharacteristicDisk.image_ball
  · intro n N a
    exact ⟨coordinateInclusion_schubertCell a, includeThom_thomCell a⟩

section EchelonFrames

/-- Hatcher's closed space of echelon frames for a fixed flag symbol. -/
abbrev EchelonFrames {n N : ℕ} (a : Pivots n N) :=
  {F : Matrix (Fin N) (Fin n) ℝ //
    Fᵀ * F = 1 ∧
    (∀ i, F.col i ∈ coordinateFlag N ((a i).val + 1)) ∧
    ∀ i, 0 ≤ F (a i) i}

private theorem orthonormalColumns_injective {n N : ℕ} {F : Matrix (Fin N) (Fin n) ℝ}
    (hF : Fᵀ * F = 1) : Injective F.mulVec := by
  have hleft : Function.LeftInverse Fᵀ.mulVec F.mulVec := by
    intro v
    simp [Matrix.mulVec_mulVec, hF]
  exact hleft.injective

/-- Send a frame to the orthogonal projector onto its span. -/
def echelonProjector {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a) : Grassmannian n N :=
  let M : Matrix (Fin N) (Fin n) ℝ := F.val
  have hM : Mᵀ * M = 1 := F.property.1
  ⟨M * Mᵀ, by
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.transpose_mul]
    · rw [← Matrix.mul_assoc (M * Mᵀ), Matrix.mul_assoc M Mᵀ M, hM, Matrix.mul_one]
    · rw [Matrix.trace_mul_comm, hM]
      simp⟩

theorem continuous_echelonProjector {n N : ℕ} {a : Pivots n N} :
    Continuous (@echelonProjector n N a) := by
  have h : Continuous (fun F : EchelonFrames a => (F.val : Matrix (Fin N) (Fin n) ℝ)) :=
    continuous_subtype_val
  exact (h.matrix_mul h.matrix_transpose).subtype_mk _

private theorem echelonProjector_mulFrame {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a) :
    (echelonProjector F).val * F.val = F.val := by
  let M : Matrix (Fin N) (Fin n) ℝ := F.val
  have hM : Mᵀ * M = 1 := F.property.1
  change M * Mᵀ * M = M
  rw [Matrix.mul_assoc, hM, Matrix.mul_one]

theorem echelonProjector_col_mem {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a) (i : Fin n) :
    F.val.col i ∈ plane (echelonProjector F) := by
  rw [memPlane]
  exact funext (fun j => congrFun (congrFun (echelonProjector_mulFrame F) j) i)

theorem echelonProjector_boundary {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a)
    (h : ∃ i, F.val (a i) i = 0) :
    echelonProjector F ∈ ⋃ (b : Pivots n N) (_ : cellDimension b < cellDimension a),
      schubertCell b := by
  obtain ⟨b, hb, _⟩ := existsUnique_schubertCell (echelonProjector F)
  obtain ⟨i, hi⟩ := h
  have hli := Matrix.mulVec_injective_iff.1 (orthonormalColumns_injective F.property.1)
  exact mem_iUnion.2 ⟨b, mem_iUnion.2
    ⟨frame_boundary_dimension hb F.val.col hli (echelonProjector_col_mem F) F.property.2.1 i hi, hb⟩⟩

private theorem tail_coefficients_zero {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a)
    (hF : ∀ i, 0 < F.val (a i) i) {c : Fin n → ℝ} {k : ℕ}
    (hc : F.val *ᵥ c ∈ coordinateFlag N k) :
    ∀ i : Fin n, k ≤ (a i).val → c i = 0 := by
  classical
  intro i hi
  by_contra hci
  let S := (Finset.univ : Finset (Fin n)).filter fun j => k ≤ (a j).val ∧ c j ≠ 0
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hci⟩⟩
  let m := S.max' hS
  have hm : k ≤ (a m).val ∧ c m ≠ 0 := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have hs := hc (a m) hm.1
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single m] at hs
  · exact hm.2 ((mul_eq_zero.mp hs).resolve_left (hF m).ne')
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hjm | hmj
    · have hlt := a.strictMono hjm
      have hz : F.val (a m) j = 0 := F.property.2.1 j (a m) (Nat.succ_le_of_lt hlt)
      rw [hz, zero_mul]
    · by_cases h : c j = 0
      · rw [h, mul_zero]
      · have hjS : j ∈ S := Finset.mem_filter.2
          ⟨Finset.mem_univ _, hm.1.trans (a.monotone hmj.le), h⟩
        exact False.elim (hmj.not_ge (S.le_max' j hjS))
  · simp

/-- Positive pivots identify the interior frame with the prescribed Schubert
stratum. The argument recovers the coefficients in each flag subspace. -/
theorem echelonProjector_mem_schubertCell {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a)
    (hF : ∀ i, 0 < F.val (a i) i) : echelonProjector F ∈ schubertCell a := by
  classical
  intro k
  let J := (Finset.univ : Finset (Fin n)).filter (fun i => (a i).val < k)
  let f : J → Fin N → ℝ := fun j => F.val.col j
  let W := Submodule.span ℝ (range f)
  have hli : LinearIndependent ℝ f :=
    (Matrix.mulVec_injective_iff.1 (orthonormalColumns_injective F.property.1)).comp
      Subtype.val Subtype.val_injective
  have hdim : Module.finrank ℝ W = J.card := by
    simpa only [Fintype.card_coe] using Module.finrank_eq_card_basis (Module.Basis.span hli)
  have hW : plane (echelonProjector F) ⊓ coordinateFlag N k = W := by
    apply le_antisymm
    · intro v hv
      have hfix := (memPlane (echelonProjector F) v).1 hv.1
      change (F.val * F.valᵀ) *ᵥ v = v at hfix
      let c := F.valᵀ *ᵥ v
      have hvc : F.val *ᵥ c = v := by rw [Matrix.mulVec_mulVec]; exact hfix
      have htail := tail_coefficients_zero F hF (hvc.symm ▸ hv.2)
      have hsum : (∑ j : Fin n, c j • F.val.col j) = v := by
        rw [← hvc]
        funext l
        simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
      rw [← hsum]
      apply Submodule.sum_mem
      intro j _
      by_cases hj : (a j).val < k
      · exact W.smul_mem _ (Submodule.subset_span (mem_range_self (⟨j, Finset.mem_filter.2
          ⟨Finset.mem_univ _, hj⟩⟩ : J)))
      · rw [htail j (Nat.le_of_not_gt hj), zero_smul]
        exact W.zero_mem
    · apply Submodule.span_le.2
      rintro _ ⟨j, rfl⟩
      refine ⟨echelonProjector_col_mem F j, ?_⟩
      exact coordinateFlag_mono N (Nat.succ_le_of_lt (Finset.mem_filter.1 j.property).2)
        (F.property.2.1 j)
  exact (congrArg (fun V : Submodule ℝ (Fin N → ℝ) => Module.finrank ℝ V) hW).trans hdim

open scoped InnerProductSpace

private abbrev pivotSubspace {n N : ℕ} (P : Grassmannian n N) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  (plane P ⊓ coordinateFlag N k).comap (WithLp.linearEquiv 2 ℝ _).toLinearMap

private theorem pivotSubspace_finrank {n N : ℕ} (P : Grassmannian n N) (k : ℕ) :
    Module.finrank ℝ (pivotSubspace P k) = intersectionRank (plane P) k :=
  ((WithLp.linearEquiv 2 ℝ _).ofSubmodules (pivotSubspace P k)
    (plane P ⊓ coordinateFlag N k) (Submodule.map_comap_eq_of_surjective
      (WithLp.linearEquiv 2 ℝ _).surjective _)).finrank_eq

private theorem pivotSubspace_mono {n N : ℕ} (P : Grassmannian n N) :
    Monotone (pivotSubspace P) := fun _ _ h => Submodule.comap_mono
      (inf_le_inf_left _ (coordinateFlag_mono N h))

private abbrev pivotLine {n N : ℕ} (P : Grassmannian n N) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  (pivotSubspace P k)ᗮ ⊓ pivotSubspace P (k + 1)

private theorem pivotLine_finrank {n N : ℕ} {a : Pivots n N} {P : Grassmannian n N}
    (hP : P ∈ schubertCell a) (i : Fin n) :
    Module.finrank ℝ (pivotLine P (a i).val) = 1 := by
  have heq (j : Fin n) : (a j).val < (a i).val ↔ j < i := a.lt_iff_lt
  have heq' (j : Fin n) : (a j).val < (a i).val + 1 ↔ j ≤ i :=
    Nat.lt_succ_iff.trans a.le_iff_le
  have h₁ : Module.finrank ℝ (pivotSubspace P (a i).val) = i.val := by
    rw [pivotSubspace_finrank]
    change Module.finrank ℝ (plane P ⊓ coordinateFlag N (a i).val : Submodule ℝ _) = _
    rw [hP]
    simp only [heq, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have h₂ : Module.finrank ℝ (pivotSubspace P ((a i).val + 1)) = i.val + 1 := by
    rw [pivotSubspace_finrank]
    change Module.finrank ℝ (plane P ⊓ coordinateFlag N ((a i).val + 1) : Submodule ℝ _) = _
    rw [hP]
    simp only [heq', Finset.filter_ge_eq_Iic, Fin.card_Iic]
  apply Submodule.finrank_add_inf_finrank_orthogonal' (pivotSubspace_mono P (Nat.le_succ _))
  rw [h₁, h₂]

private theorem pivotLine_coord_ne_zero {n N : ℕ} (P : Grassmannian n N) (i : Fin N)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ pivotLine P i.val) (hne : v ≠ 0) : v i ≠ 0 := by
  intro hz
  have hsmall : v ∈ pivotSubspace P i.val := by
    refine ⟨hv.2.1, ?_⟩
    intro j hj
    by_cases he : i = j
    · subst j
      exact hz
    · have hlt : i.val < j.val := lt_of_le_of_ne hj (fun hh => he (Fin.ext hh))
      exact hv.2.2 j hlt
  exact hne (Submodule.disjoint_def.1 (pivotSubspace P i.val).orthogonal_disjoint v hsmall hv.1)

private theorem normalized_pivotLine {n N : ℕ} {a : Pivots n N} {P : Grassmannian n N}
    (hP : P ∈ schubertCell a) (i : Fin n) :
    ∃ v : EuclideanSpace ℝ (Fin N), v ∈ pivotLine P (a i).val ∧ ‖v‖ = 1 ∧ 0 < v (a i) := by
  let L := pivotLine P (a i).val
  let : Nontrivial L := Module.nontrivial_of_finrank_pos (by rw [pivotLine_finrank hP i]; decide)
  obtain ⟨w, hw⟩ := exists_ne (0 : L)
  have hn : (w.val : EuclideanSpace ℝ (Fin N)) ≠ 0 :=
    fun h => hw (Subtype.ext h)
  have hc := pivotLine_coord_ne_zero P (a i) w.property hn
  let u := ‖w.val‖⁻¹ • w.val
  have hu : u ∈ L := L.smul_mem _ w.property
  have hnorm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hn)
  have hc' : u (a i) ≠ 0 := by
    change ‖w.val‖⁻¹ * w.val (a i) ≠ 0
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hn)) hc
  rcases lt_or_gt_of_ne hc' with hneg | hpos
  · exact ⟨-u, L.neg_mem hu, by simpa using hnorm, by exact neg_pos.mpr hneg⟩
  · exact ⟨u, hu, hnorm, hpos⟩

theorem exists_positive_echelonFrame {n N : ℕ} {a : Pivots n N} {P : Grassmannian n N}
    (hP : P ∈ schubertCell a) :
    ∃ F : EchelonFrames a, echelonProjector F = P ∧ ∀ i, 0 < F.val (a i) i := by
  classical
  choose w hw hnorm hpos using normalized_pivotLine hP
  have hO : Orthonormal ℝ w := by
    refine orthonormal_iff_ite.2 ?_
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_right hij.ne]
      exact (Submodule.mem_orthogonal _ _).1 (hw j).1 (w i)
        (pivotSubspace_mono P (Nat.succ_le_of_lt (a.strictMono hij)) (hw i).2)
    · simp [inner_self_eq_norm_sq_to_K, hnorm]
    · rw [ite_eq_right hji.ne.symm, ← real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 (hw i).1 (w j)
        (pivotSubspace_mono P (Nat.succ_le_of_lt (a.strictMono hji)) (hw j).2)
  let M : Matrix (Fin N) (Fin n) ℝ := of fun j i => w i j
  have hM : Mᵀ * M = 1 := by
    ext i j
    have he := orthonormal_iff_ite.1 hO j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at he
    simpa [M, Matrix.mul_apply, Matrix.one_apply, dotProduct, mul_comm, eq_comm] using he
  let F : EchelonFrames a := ⟨M, hM, fun i => (hw i).2.2, fun i => (hpos i).le⟩
  refine ⟨F, projector_ext_of_plane ?_, hpos⟩
  apply Submodule.eq_of_le_of_finrank_eq ?_ ((planeRank _).trans (planeRank _).symm)
  unfold plane
  rw [Matrix.range_toLin']
  apply Submodule.span_le.2
  rintro _ ⟨i, rfl⟩
  change (F.val * F.valᵀ).col i ∈ _
  have hspan : ∀ j, F.val.col j ∈ LinearMap.range P.val.toLin' := fun j => (hw j).2.1
  have he : ((F.val * F.valᵀ).col i) = ∑ j, (F.val i j) • F.val.col j := by
    funext l
    simp [Matrix.col, Matrix.mul_apply, mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hspan j)

private theorem echelonFrame_coord_mem_pivotLine {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a)
    (hF : ∀ i, 0 < F.val (a i) i) (i : Fin n) :
    WithLp.toLp 2 (F.val.col i) ∈ pivotLine (echelonProjector F) (a i).val := by
  refine ⟨?_, echelonProjector_col_mem F i, F.property.2.1 i⟩
  apply (Submodule.mem_orthogonal _ _).2
  intro u hu
  have hfix := (memPlane (echelonProjector F) u.ofLp).1 hu.1
  let c := F.valᵀ *ᵥ u.ofLp
  have hsum : F.val *ᵥ c = u.ofLp := by rw [Matrix.mulVec_mulVec]; exact hfix
  have huf : u.ofLp ∈ coordinateFlag N (a i).val := hu.2
  have hzero := tail_coefficients_zero F hF (hsum.symm ▸ huf) i le_rfl
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (F.val.col i) ⬝ᵥ u.ofLp = 0
  exact hzero

private theorem echelonFrame_norm {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a) (i : Fin n) :
    ‖(WithLp.toLp 2 (F.val.col i) : EuclideanSpace ℝ (Fin N))‖ = 1 := by
  have h := congrFun (congrFun F.property.1 i) i
  change (∑ j, F.val j i * F.val j i) = (1 : Matrix (Fin n) (Fin n) ℝ) i i at h
  have hsq : ‖(WithLp.toLp 2 (F.val.col i) : EuclideanSpace ℝ (Fin N))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [pow_two, Matrix.col] using h
  nlinarith [norm_nonneg (WithLp.toLp 2 (F.val.col i) : EuclideanSpace ℝ (Fin N))]

private theorem eq_of_normalized_pivotLine {n N : ℕ} {a : Pivots n N} {P : Grassmannian n N}
    (hP : P ∈ schubertCell a) (i : Fin n) {u v : EuclideanSpace ℝ (Fin N)}
    (hu : u ∈ pivotLine P (a i).val) (hv : v ∈ pivotLine P (a i).val)
    (hnu : ‖u‖ = 1) (hnv : ‖v‖ = 1)
    (hpu : 0 < u (a i)) (hpv : 0 < v (a i)) : u = v := by
  let L := pivotLine P (a i).val
  let U : L := ⟨u, hu⟩
  have hU : U ≠ 0 := by
    intro hz
    have h : u = 0 := congrArg Subtype.val hz
    simp [h] at hpu
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' U hU).1 (pivotLine_finrank hP i) ⟨v, hv⟩
  have he : c • u = v := congrArg Subtype.val hc
  have hcoord : c * u (a i) = v (a i) := congrArg (fun x : EuclideanSpace ℝ (Fin N) => x (a i)) he
  have hpos : 0 < c := (mul_pos_iff_of_pos_right hpu).1 (hcoord ▸ hpv)
  have hn := congrArg norm he
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hnu, hnv, mul_one] at hn
  simpa [hn] using he

theorem echelonProjector_inj_on_positive {n N : ℕ} (a : Pivots n N) :
    InjOn (@echelonProjector n N a) {F | ∀ i, 0 < F.val (a i) i} := by
  intro F hF G hG he
  apply Subtype.ext
  ext j i
  have hl := echelonFrame_coord_mem_pivotLine F hF i
  rw [he] at hl
  have hv := eq_of_normalized_pivotLine (echelonProjector_mem_schubertCell G hG) i hl
    (echelonFrame_coord_mem_pivotLine G hG i) (echelonFrame_norm F i) (echelonFrame_norm G i)
    (hF i) (hG i)
  exact congrArg (fun x : EuclideanSpace ℝ (Fin N) => x j) hv

theorem compactSpace_echelonFrames {n N : ℕ} (a : Pivots n N) :
    CompactSpace (EchelonFrames a) := by
  classical
  apply isCompact_iff_compactSpace.1
  have hgram : IsClosed {F : Matrix (Fin N) (Fin n) ℝ | Fᵀ * F = 1} :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  have hflag : IsClosed {F : Matrix (Fin N) (Fin n) ℝ |
      ∀ i, F.col i ∈ coordinateFlag N ((a i).val + 1)} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    change IsClosed {F : Matrix (Fin N) (Fin n) ℝ | ∀ j : Fin N, (a i).val + 1 ≤ j.val → F j i = 0}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun (_ : (a i).val + 1 ≤ j.val) =>
      isClosed_eq (continuous_id.matrix_elem j i) continuous_const
  have hpos : IsClosed {F : Matrix (Fin N) (Fin n) ℝ | ∀ i, 0 ≤ F (a i) i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_id.matrix_elem (a i) i)
  apply (isCompact_pi_infinite fun _ : Fin N =>
    isCompact_pi_infinite fun _ : Fin n => isCompact_Icc (α := ℝ) (a := -1) (b := 1)).of_isClosed_subset
    (hgram.inter (hflag.inter hpos))
  intro F hF j i
  change Matrix (Fin N) (Fin n) ℝ at F
  have hFi : ∑ k, (F k i)^2 = 1 := by
    have h := congrFun (congrFun hF.1 i) i
    simpa [Matrix.mul_apply, pow_two] using h
  have hij : (F j i)^2 ≤ 1 := hFi ▸
    Finset.single_le_sum (fun k _ => sq_nonneg (F k i)) (Finset.mem_univ j)
  exact ⟨by nlinarith, by nlinarith⟩

theorem echelonProjector_mem_schubertCell_iff {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a) :
    echelonProjector F ∈ schubertCell a ↔ ∀ i, 0 < F.val (a i) i := by
  refine ⟨fun h => ?_, echelonProjector_mem_schubertCell F⟩
  intro i
  by_contra! hn
  have hb := echelonProjector_boundary F ⟨i, le_antisymm hn (F.property.2.2 i)⟩
  obtain ⟨b, hb⟩ := mem_iUnion.1 hb
  obtain ⟨hlt, hb⟩ := mem_iUnion.1 hb
  obtain ⟨c, _, hc⟩ := existsUnique_schubertCell (echelonProjector F)
  have he : b = a := (hc b hb).trans (hc a h).symm
  exact (lt_irrefl _ (he ▸ hlt))

/-- The positive echelon frames map homeomorphically to the Schubert cell.
The inverse is continuous by restricting the closed map from the compact
space of all echelon frames. -/
def positiveEchelonFramesHomeomorph {n N : ℕ} (a : Pivots n N) :
    {F : EchelonFrames a // ∀ i, 0 < F.val (a i) i} ≃ₜ schubertCell a := by
  let : CompactSpace (EchelonFrames a) := compactSpace_echelonFrames a
  let f : C(EchelonFrames a, Grassmannian n N) := ⟨echelonProjector, continuous_echelonProjector⟩
  let g := f.restrictPreimage (schubertCell a)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨F, hF⟩ ⟨G, hG⟩ h
      exact Subtype.ext (echelonProjector_inj_on_positive a
        ((echelonProjector_mem_schubertCell_iff F).1 hF)
        ((echelonProjector_mem_schubertCell_iff G).1 hG)
        (congrArg Subtype.val h))
    · rintro ⟨P, hP⟩
      obtain ⟨F, hF, _⟩ := exists_positive_echelonFrame hP
      have hFp : echelonProjector F ∈ schubertCell a := hF.symm ▸ hP
      exact ⟨⟨F, hFp⟩, Subtype.ext hF⟩
  let e := (Equiv.ofBijective g hg).toHomeomorphOfContinuousClosed g.continuous
    (f.continuous.isClosedMap.restrictPreimage (schubertCell a))
  exact (Homeomorph.setCongr (show {F | ∀ i, 0 < F.val (a i) i} =
    f ⁻¹' schubertCell a from Set.ext fun F => (echelonProjector_mem_schubertCell_iff F).symm)).trans e

private theorem squaredLength_eq_dotProduct {ι : Type} [Fintype ι] (v : ι → ℝ) :
    squaredLength v = v ⬝ᵥ v := by simp [squaredLength, dotProduct, pow_two]

private theorem frame_leftInverse {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a) (v : Fin n → ℝ) :
    F.valᵀ *ᵥ (F.val *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, F.property.1, Matrix.one_mulVec]

theorem squaredLength_frame_mulVec {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a) (v : Fin n → ℝ) :
    squaredLength (F.val *ᵥ v) = squaredLength v := by
  rw [squaredLength_eq_dotProduct, squaredLength_eq_dotProduct,
    ← Matrix.dotProduct_transpose_mulVec, frame_leftInverse]

abbrev FiberDisk (n : ℕ) := {v : Fin n → ℝ // squaredLength v ≤ 1}

private theorem compactSpace_fiberDisk (n : ℕ) : CompactSpace (FiberDisk n) := by
  apply isCompact_iff_compactSpace.1
  apply (isCompact_pi_infinite fun _ : Fin n => isCompact_Icc (α := ℝ) (a := -1) (b := 1)).of_isClosed_subset
    (isClosed_le continuousSquaredLength continuous_const)
  intro p hp i
  have hi : (p i)^2 ≤ 1 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)).trans hp
  exact ⟨by nlinarith, by nlinarith⟩

/-- The orthonormal echelon frame identifies a standard fiber disk with the
tautological disk over its projected plane. -/
def echelonDisk {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a) (v : FiberDisk n) :
    Disk n (Fin N) :=
  ⟨⟨(echelonProjector F, F.val *ᵥ v.val), by
      rw [Matrix.mulVec_mulVec, echelonProjector_mulFrame]⟩,
    (squaredLength_frame_mulVec F v.val).trans_le v.property⟩

theorem continuous_echelonDisk {n N : ℕ} {a : Pivots n N} :
    Continuous (fun p : EchelonFrames a × FiberDisk n => echelonDisk p.1 p.2) := by
  have h : Continuous (fun p : EchelonFrames a × FiberDisk n => (p.1.val : Matrix (Fin N) (Fin n) ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_echelonProjector.comp continuous_fst).prodMk
    (h.matrix_mulVec (continuous_subtype_val.comp continuous_snd))).subtype_mk _ |>.subtype_mk _

theorem existsUnique_echelonDisk {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a)
    (d : Disk n (Fin N)) (hd : echelonProjector F = d.val.val.1) :
    ∃! v : FiberDisk n, echelonDisk F v = d := by
  let v := F.valᵀ *ᵥ d.val.val.2
  have hv : F.val *ᵥ v = d.val.val.2 := by
    rw [Matrix.mulVec_mulVec]
    change (echelonProjector F).val *ᵥ d.val.val.2 = d.val.val.2
    rw [hd]
    exact d.val.property
  have hl := squaredLength_frame_mulVec F v
  rw [hv] at hl
  have hlen : squaredLength v ≤ 1 := hl ▸ d.property
  refine ⟨⟨v, hlen⟩, ?_, ?_⟩
  · exact Subtype.ext (Subtype.ext (Prod.ext hd hv))
  · intro w hw
    apply Subtype.ext
    have he := congrArg (fun p : Disk n (Fin N) => p.val.val.2) hw
    exact (orthonormalColumns_injective F.property.1) (he.trans hv.symm)

private theorem isClosedMap_diskClass {D : Type} [TopologicalSpace D] {S : D → Prop}
    (hS : IsClosed {d | S d}) : IsClosedMap (diskClass S) := by
  classical
  intro A hA
  rw [← isQuotientMap_quot_mk.isClosed_preimage]
  have he : Quot.mk (basedCollapseRel S) ⁻¹' (diskClass S '' A) =
      Sum.inr '' A ∪ (if ∃ d ∈ A, S d then collapsedSet S else ∅) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases (collapse_eq_iff (Sum.inr y) x).1 hxy with h | ⟨hs, hx⟩
      · exact Or.inl ⟨y, hy, h⟩
      · exact Or.inr (by rw [ite_eq_left ⟨y, hy, hs⟩]; exact hx)
    · rintro (⟨y, hy, rfl⟩ | hx)
      · exact ⟨y, hy, rfl⟩
      · split at hx
        next h => obtain ⟨y, hy, hs⟩ := h
                  exact ⟨y, hy, (collapse_eq_iff _ _).2 (Or.inr ⟨hs, hx⟩)⟩
        next => exact False.elim hx
  rw [he]
  exact (isClosedMap_inr _ hA).union (by split <;> simp [collapsedSet_closed hS])

/-- The Thom map on a closed Schubert frame space times the fiber disk. -/
def frameThomMap {n N : ℕ} (a : Pivots n N) :
    C(EchelonFrames a × FiberDisk n, FiniteThom n (Fin N)) :=
  ⟨fun p => diskClass onSphere (echelonDisk p.1 p.2),
    (continuous_quot_mk.comp continuous_inr).comp continuous_echelonDisk⟩

theorem frameThomMap_closed {n N : ℕ} (a : Pivots n N) : IsClosedMap (frameThomMap a) := by
  let : CompactSpace (EchelonFrames a) := compactSpace_echelonFrames a
  let : CompactSpace (FiberDisk n) := compactSpace_fiberDisk n
  exact (isClosedMap_diskClass (sphereClosed n N)).comp continuous_echelonDisk.isClosedMap

theorem frameThomMap_boundary {n N : ℕ} {a : Pivots n N} (p : EchelonFrames a × FiberDisk n)
    (hp : (∃ i, p.1.val (a i) i = 0) ∨ squaredLength p.2.val = 1) :
    frameThomMap a p ∈ {basepoint onSphere} ∪
      ⋃ (b : Pivots n N) (_ : cellDimension b < cellDimension a), thomCell b := by
  by_cases h : squaredLength p.2.val = 1
  · apply Or.inl
    exact (diskClass_eq_basepoint_iff _).2 ((squaredLength_frame_mulVec p.1 p.2.val).trans h)
  · have hlt := lt_of_le_of_ne p.2.property h
    have hb := echelonProjector_boundary p.1 (hp.resolve_right h)
    obtain ⟨b, hb⟩ := mem_iUnion.1 hb
    obtain ⟨hb, hP⟩ := mem_iUnion.1 hb
    exact Or.inr (mem_iUnion.2 ⟨b, mem_iUnion.2
      ⟨hb, ⟨echelonDisk p.1 p.2, ⟨hP, (squaredLength_frame_mulVec p.1 p.2.val).trans_lt hlt⟩, rfl⟩⟩⟩)

private theorem diskClass_inj_of_offSphere {D : Type} {S : D → Prop} {x y : D}
    (hx : ¬ S x) (h : diskClass S x = diskClass S y) : x = y :=
  Sum.inr.inj ((collapse_eq_iff (Sum.inr x) (Sum.inr y)).1 h |>.resolve_right (fun h => hx h.1))

theorem frameThomMap_mem_thomCell_iff {n N : ℕ} {a : Pivots n N} (p : EchelonFrames a × FiberDisk n) :
    frameThomMap a p ∈ thomCell a ↔
      (∀ i, 0 < p.1.val (a i) i) ∧ squaredLength p.2.val < 1 := by
  constructor
  · rintro ⟨d, hd, he⟩
    have hnd : ¬ onSphere d := hd.2.ne
    have he' : d = echelonDisk p.1 p.2 := diskClass_inj_of_offSphere hnd he
    rw [he'] at hd
    exact ⟨(echelonProjector_mem_schubertCell_iff p.1).1 hd.1,
      (squaredLength_frame_mulVec p.1 p.2.val).symm.trans_lt hd.2⟩
  · intro h
    exact ⟨echelonDisk p.1 p.2, ⟨echelonProjector_mem_schubertCell p.1 h.1,
      (squaredLength_frame_mulVec p.1 p.2.val).trans_lt h.2⟩, rfl⟩

theorem frameThomMap_bijective_on_thomCell {n N : ℕ} (a : Pivots n N) :
    Bijective ((frameThomMap a).restrictPreimage (thomCell a)) := by
  constructor
  · rintro ⟨⟨F, v⟩, hF⟩ ⟨⟨G, w⟩, hG⟩ h
    have hp := (frameThomMap_mem_thomCell_iff (F, v)).1 hF
    have hq := (frameThomMap_mem_thomCell_iff (G, w)).1 hG
    have he : echelonDisk F v = echelonDisk G w :=
      diskClass_inj_of_offSphere ((squaredLength_frame_mulVec F v.val).trans_lt hp.2).ne
        (congrArg Subtype.val h)
    have hFG : F = G := echelonProjector_inj_on_positive a hp.1 hq.1
      (congrArg (fun d : Disk n (Fin N) => d.val.val.1) he)
    subst G
    have hvw : v = w := Subtype.ext (orthonormalColumns_injective F.property.1
      (congrArg (fun d : Disk n (Fin N) => d.val.val.2) he))
    subst w
    rfl
  · rintro ⟨q, ⟨d, hd, rfl⟩⟩
    obtain ⟨F, hF, hpos⟩ := exists_positive_echelonFrame hd.1
    obtain ⟨v, hv, _⟩ := existsUnique_echelonDisk F d hF
    have he : frameThomMap a (F, v) = diskClass onSphere d := congrArg (diskClass onSphere) hv
    have hx : frameThomMap a (F, v) ∈ thomCell a := he.symm ▸ ⟨d, hd, rfl⟩
    exact ⟨⟨(F, v), hx⟩, Subtype.ext he⟩

/-- The open part of the frame and fiber disk maps homeomorphically onto the
Thom stratum corresponding to the same pivot label. -/
def frameThomInteriorHomeomorph {n N : ℕ} (a : Pivots n N) :
    {p : EchelonFrames a × FiberDisk n //
      (∀ i, 0 < p.1.val (a i) i) ∧ squaredLength p.2.val < 1} ≃ₜ thomCell a :=
  (Homeomorph.setCongr (Set.ext fun p => (frameThomMap_mem_thomCell_iff p).symm)).trans
    ((Equiv.ofBijective ((frameThomMap a).restrictPreimage (thomCell a))
      (frameThomMap_bijective_on_thomCell a)).toHomeomorphOfContinuousClosed
      ((frameThomMap a).restrictPreimage _).continuous ((frameThomMap_closed a).restrictPreimage _))

end EchelonFrames

section DiskModels

open Metric

/-- A homeomorphism from a closed ball with the open-ball locus specified. -/
structure BallModel (d : ℕ) {X : Type} [TopologicalSpace X] (U : Set X) where
  equiv : closedBall (0 : Fin d → ℝ) 1 ≃ₜ X
  interior_iff : ∀ x, x.val ∈ ball 0 1 ↔ equiv x ∈ U

private def ballInClosedBall (d : ℕ) :
    ball (0 : Fin d → ℝ) 1 ≃ₜ {x : closedBall (0 : Fin d → ℝ) 1 // x.val ∈ ball 0 1} where
  toFun x := ⟨⟨x.val, ball_subset_closedBall x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem mem_cube_sum_iff {d n : ℕ} (v : Fin (d + n) → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    v ∈ closedBall 0 r ↔
    (v ∘ (Fin.castAdd n)) ∈ closedBall (0 : Fin d → ℝ) r ∧
      (v ∘ Fin.natAdd d) ∈ closedBall (0 : Fin n → ℝ) r := by
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr, Function.comp_apply]
  exact ⟨fun h => ⟨fun i => h _, fun j => h _⟩,
    fun h i => Fin.addCases h.1 h.2 i⟩

private theorem mem_openCube_sum_iff {d n : ℕ} (v : Fin (d + n) → ℝ) (r : ℝ) (hr : 0 < r) :
    v ∈ ball 0 r ↔
    (v ∘ (Fin.castAdd n)) ∈ ball (0 : Fin d → ℝ) r ∧
      (v ∘ Fin.natAdd d) ∈ ball (0 : Fin n → ℝ) r := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff hr, Function.comp_apply]
  exact ⟨fun h => ⟨fun i => h _, fun j => h _⟩,
    fun h i => Fin.addCases h.1 h.2 i⟩

private def sumBallModel (d n : ℕ) :
    BallModel (d + n) {p : closedBall (0 : Fin d → ℝ) 1 × closedBall (0 : Fin n → ℝ) 1 |
      p.1.val ∈ ball 0 1 ∧ p.2.val ∈ ball 0 1} := by
  let e : (Fin (d + n) → ℝ) ≃ₜ (Fin d → ℝ) × (Fin n → ℝ) :=
    (Fin.appendHomeomorph d n).symm
  have he (v : Fin (d + n) → ℝ) : e v = (v ∘ Fin.castAdd n, v ∘ Fin.natAdd d) := rfl
  let e' : closedBall (0 : Fin (d + n) → ℝ) 1 ≃ₜ
      ↥(closedBall (0 : Fin d → ℝ) 1 ×ˢ closedBall (0 : Fin n → ℝ) 1) := e.subtype (fun x => by
    rw [he]
    exact mem_cube_sum_iff x 1 zero_le_one)
  refine ⟨e'.trans (Homeomorph.Set.prod _ _), fun v => ?_⟩
  exact mem_openCube_sum_iff v.val 1 zero_lt_one

private theorem fiberDisk_eq_closedBall_preimage (n : ℕ) :
    {v : Fin n → ℝ | squaredLength v ≤ 1} =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ⁻¹'
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext v
  have he : squaredLength v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq _).symm
  change squaredLength v ≤ 1 ↔ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) ∈ closedBall 0 1
  rw [mem_closedBall_zero_iff]
  rw [he]
  constructor <;> intro h <;> nlinarith [norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))]

private theorem fiberDisk_interior (n : ℕ) :
    interior {v : Fin n → ℝ | squaredLength v ≤ 1} = {v | squaredLength v < 1} := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have heq : {v : Fin n → ℝ | squaredLength v ≤ 1} = e.toHomeomorph ⁻¹' closedBall 0 1 :=
    fiberDisk_eq_closedBall_preimage n
  rw [heq, ← e.toHomeomorph.preimage_interior, interior_closedBall _ one_ne_zero]
  ext v
  have he : squaredLength v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq _).symm
  change (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1 ↔ squaredLength v < 1
  rw [mem_ball_zero_iff]
  rw [he]
  constructor <;> intro h <;> nlinarith [norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))]

theorem exists_fiberDiskBallModel (n : ℕ) :
    Nonempty (BallModel n {v : FiberDisk n | squaredLength v.val < 1}) := by
  let S : Set (Fin n → ℝ) := {v | squaredLength v ≤ 1}
  have hc : Convex ℝ S := by
    rw [show S = _ from fiberDisk_eq_closedBall_preimage n]
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).linear_preimage
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  have hi : (interior S).Nonempty := ⟨0, by
    change (0 : Fin n → ℝ) ∈ interior {v | squaredLength v ≤ 1}
    rw [fiberDisk_interior]
    simp [squaredLength]⟩
  have hcompact : IsCompact S := isCompact_iff_compactSpace.2 (compactSpace_fiberDisk n)
  obtain ⟨e, he, hcl, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hc hi hcompact.isBounded
  have hs : closure S = S := hcompact.isClosed.closure_eq
  have eSet : closedBall (0 : Fin n → ℝ) 1 = e.symm ⁻¹' S := by
    rw [← hcl, hs, ← Homeomorph.image_eq_preimage_symm]
  refine ⟨⟨e.symm.sets eSet, fun x => ?_⟩⟩
  change x.val ∈ ball 0 1 ↔ squaredLength (e.symm x.val) < 1
  rw [← he, Homeomorph.image_eq_preimage_symm, fiberDisk_interior]
  rfl

namespace BallModel

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {d n : ℕ} {U : Set X} {V : Set Y}

private def prod (f : BallModel d U) (g : BallModel n V) : BallModel (d + n) (U ×ˢ V) where
  equiv := (sumBallModel d n).equiv.trans (f.equiv.prodCongr g.equiv)
  interior_iff x := by
    rw [(sumBallModel d n).interior_iff x]
    exact and_congr (f.interior_iff _) (g.interior_iff _)

/-- The restriction of a ball model to its specified open part. -/
def interior (f : BallModel d U) : ball (0 : Fin d → ℝ) 1 ≃ₜ U :=
  (ballInClosedBall d).trans (f.equiv.subtype f.interior_iff)

end BallModel

/-- The closed-ball model for Hatcher's echelon frames, with the open ball
corresponding to the frames whose pivots are all positive. -/
abbrev EchelonBallModel {n N : ℕ} (a : Pivots n N) :=
  BallModel (cellDimension a) {F : EchelonFrames a | ∀ i, 0 < F.val (a i) i}

private def schubertDiskOfFrameModel {n N : ℕ} {a : Pivots n N} (B : EchelonBallModel a) :
    CharacteristicDisk (cellDimension a) (schubertCell a) where
  map := ⟨echelonProjector ∘ B.equiv, continuous_echelonProjector.comp B.equiv.continuous⟩
  interior := B.interior.trans (positiveEchelonFramesHomeomorph a)
  interior_agrees _ := rfl

private def thomDiskOfFrameModel {n N : ℕ} {a : Pivots n N}
    (B : EchelonBallModel a) (F : BallModel n {v : FiberDisk n | squaredLength v.val < 1}) :
    CharacteristicDisk (cellDimension a + n) (thomCell a) where
  map := (frameThomMap a).comp ⟨(B.prod F).equiv, (B.prod F).equiv.continuous⟩
  interior := (B.prod F).interior.trans (frameThomInteriorHomeomorph a)
  interior_agrees _ := rfl

theorem compatibleSchubertThomCW_of_frameModels
    (H : ∀ n N (a : Pivots n N), Nonempty (EchelonBallModel a)) : compatibleSchubertThomCWType := by
  classical
  let B (n N : ℕ) (a : Pivots n N) := (H n N a).some
  let F (n : ℕ) := (exists_fiberDiskBallModel n).some
  apply compatibleSchubertThomCW_of_disks
    (fun n N a => schubertDiskOfFrameModel (B n N a)) ?_
    (fun n N a => thomDiskOfFrameModel (B n N a) (F n)) ?_
  · intro n N a x hx
    apply echelonProjector_boundary
    have hn : ¬ x.val ∈ ball 0 1 := (mem_sphere.1 hx).not_lt
    have hn' : ¬ ∀ i, 0 < ((B n N a).equiv x).val (a i) i :=
      mt ((B n N a).interior_iff x).2 hn
    push Not at hn'
    obtain ⟨i, hi⟩ := hn'
    exact ⟨i, le_antisymm hi (((B n N a).equiv x).property.2.2 i)⟩
  · intro n N a x hx
    apply frameThomMap_boundary
    let M := (B n N a).prod (F n)
    have hn : ¬ x.val ∈ ball 0 1 := (mem_sphere.1 hx).not_lt
    have hn' := mt (M.interior_iff x).2 hn
    change ¬ ((∀ i, 0 < (M.equiv x).1.val (a i) i) ∧
      squaredLength (M.equiv x).2.val < 1) at hn'
    by_cases hh : squaredLength (M.equiv x).2.val = 1
    · exact Or.inr hh
    · left
      have h : ¬ ∀ i, 0 < (M.equiv x).1.val (a i) i := fun hp => hn' ⟨hp, lt_of_le_of_ne (M.equiv x).2.property hh⟩
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact ⟨i, le_antisymm hi ((M.equiv x).1.property.2.2 i)⟩

/-- The closed unit hemisphere in the span of the first (m+1) axes. -/
abbrev PivotHemisphere (m : ℕ) :=
  {v : Fin (m + 1) → ℝ // squaredLength v = 1 ∧ 0 ≤ v (Fin.last m)}

private theorem squaredLength_last_split {m : ℕ} (v : Fin (m + 1) → ℝ) :
    squaredLength v = squaredLength (v ∘ Fin.castSucc) + (v (Fin.last m)) ^ 2 := by
  unfold squaredLength
  exact Fin.sum_univ_castSucc (fun i => (v i) ^ 2)

/-- The first vector of an echelon frame can be parametrized by a disk. The
equator corresponds exactly to the boundary of the disk. -/
def pivotHemisphereHomeomorph (m : ℕ) : FiberDisk m ≃ₜ PivotHemisphere m := by
  let f (v : FiberDisk m) : Fin (m + 1) → ℝ :=
    Fin.lastCases (Real.sqrt (1 - squaredLength v.val)) v.val
  have hrestrict (v : FiberDisk m) : f v ∘ Fin.castSucc = v.val := by
    funext j
    simp [f]
  have hlast (v : FiberDisk m) : f v (Fin.last m) = Real.sqrt (1 - squaredLength v.val) :=
    Fin.lastCases_last
  let g (v : PivotHemisphere m) : Fin m → ℝ := v.val ∘ Fin.castSucc
  have hf (v : FiberDisk m) : squaredLength (f v) = 1 := by
    rw [squaredLength_last_split, hrestrict, hlast, Real.sq_sqrt (sub_nonneg.2 v.property)]
    ring
  have hg (v : PivotHemisphere m) : squaredLength (g v) ≤ 1 := by
    have h := (squaredLength_last_split v.val).symm.trans v.property.1
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq h
  refine
    { toFun := fun v => ⟨f v, hf v, (hlast v).symm ▸ Real.sqrt_nonneg _⟩
      invFun := fun v => ⟨g v, hg v⟩
      left_inv := fun v => Subtype.ext (hrestrict v)
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro v
    apply Subtype.ext
    funext j
    cases j using Fin.lastCases with
    | last =>
      change f ⟨g v, hg v⟩ (Fin.last m) = v.val (Fin.last m)
      rw [hlast]
      change Real.sqrt (1 - squaredLength (g v)) = v.val (Fin.last m)
      have h : squaredLength (g v) + (v.val (Fin.last m)) ^ 2 = 1 :=
        (squaredLength_last_split v.val).symm.trans v.property.1
      rw [show 1 - squaredLength (g v) = (v.val (Fin.last m)) ^ 2 by linarith [h],
        Real.sqrt_sq_eq_abs, abs_of_nonneg v.property.2]
    | cast j => simp [f, g]
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    cases j using Fin.lastCases with
    | last =>
      rw [show (fun a => f a (Fin.last m)) = _ from funext hlast]
      exact ((continuous_const : Continuous (fun _ : FiberDisk m => (1 : ℝ))).sub
        (continuousSquaredLength.comp continuous_subtype_val)).sqrt
    | cast j =>
      rw [show (fun a => f a j.castSucc) = fun a : FiberDisk m => a.val j from
        funext (fun a => congrFun (hrestrict a) j)]
      exact (continuous_apply j).comp continuous_subtype_val
  · apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (Fin.castSucc i)).comp continuous_subtype_val

theorem pivotHemisphereHomeomorph_positive_iff (m : ℕ) (v : FiberDisk m) :
    0 < (pivotHemisphereHomeomorph m v).val (Fin.last m) ↔ squaredLength v.val < 1 := by
  change (0 : ℝ) < Fin.lastCases (Real.sqrt (1 - squaredLength v.val)) v.val (Fin.last m) ↔ _
  simp [Real.sqrt_pos]

theorem exists_pivotHemisphereBallModel (m : ℕ) :
    Nonempty (BallModel m {v : PivotHemisphere m | 0 < v.val (Fin.last m)}) := by
  obtain ⟨F⟩ := exists_fiberDiskBallModel m
  exact ⟨⟨F.equiv.trans (pivotHemisphereHomeomorph m), fun x =>
    (F.interior_iff x).trans (pivotHemisphereHomeomorph_positive_iff m _).symm⟩⟩

theorem exists_echelonBallModel_zero {N : ℕ} (a : Pivots 0 N) :
    Nonempty (EchelonBallModel a) := by
  have hz : cellDimension a = 0 := by simp [cellDimension]
  have hF : (0 : Matrix (Fin N) (Fin 0) ℝ)ᵀ * (0 : Matrix (Fin N) (Fin 0) ℝ) = 1 := Subsingleton.elim _ _
  let p : EchelonFrames a := ⟨0, hF, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  let : Subsingleton (EchelonFrames a) :=
    ⟨fun u v => Subtype.ext (Subsingleton.elim u.val v.val)⟩
  let : Subsingleton (Fin (cellDimension a) → ℝ) := by rw [hz]; infer_instance
  let e : closedBall (0 : Fin (cellDimension a) → ℝ) 1 ≃ₜ EchelonFrames a :=
    { toFun := fun _ => p
      invFun := fun _ => ⟨0, mem_closedBall_self zero_le_one⟩
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  refine ⟨⟨e, fun x => ⟨fun _ i => Fin.elim0 i, fun _ => ?_⟩⟩⟩
  rw [Subsingleton.elim x.val 0]
  exact mem_ball_self zero_lt_one

private def prefixExtend {N k : ℕ} (v : Fin k → ℝ) (j : Fin N) : ℝ :=
  if h : j.val < k then v ⟨j.val, h⟩ else 0

private theorem prefixExtend_castLE {N k : ℕ} (h : k ≤ N) (v : Fin k → ℝ) (j : Fin k) :
    prefixExtend v (Fin.castLE h j) = v j := by simp [prefixExtend, j.isLt]

private theorem prefixExtend_mem_flag {N k : ℕ} (v : Fin k → ℝ) :
    (prefixExtend v : Fin N → ℝ) ∈ coordinateFlag N k := by
  intro i hi
  simp [prefixExtend, Nat.not_lt_of_ge hi]

private theorem prefixExtend_restrict {N k : ℕ} (h : k ≤ N) {v : Fin N → ℝ}
    (hv : v ∈ coordinateFlag N k) : prefixExtend (v ∘ Fin.castLE h) = v := by
  funext j
  by_cases hj : j.val < k
  · simp only [prefixExtend, dite_eq_left hj, Function.comp_apply]
    exact congrArg v (Fin.ext rfl)
  · simpa [prefixExtend, hj] using (hv j (Nat.le_of_not_gt hj)).symm

private theorem squaredLength_prefixExtend {N k : ℕ} (h : k ≤ N) (v : Fin k → ℝ) :
    squaredLength (prefixExtend v : Fin N → ℝ) = squaredLength v := by
  let e : Fin k ↪ Fin N := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  unfold squaredLength
  calc
    (∑ j : Fin N, (prefixExtend v j) ^ 2) =
        ∑ j ∈ Finset.univ.map e, (prefixExtend v j) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      have hj' : ¬ j.val < k := fun h => hj (Finset.mem_map.2
        ⟨⟨j.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [prefixExtend, hj']
    _ = ∑ j : Fin k, (v j) ^ 2 := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl (fun j _ => congrArg (fun r : ℝ => r ^ 2) (prefixExtend_castLE h v j))

/-- The first-vector hemisphere for a pivot at an arbitrary ambient axis. -/
abbrev AmbientPivotHemisphere {N : ℕ} (p : Fin N) :=
  {v : Fin N → ℝ // squaredLength v = 1 ∧ v ∈ coordinateFlag N (p.val + 1) ∧ 0 ≤ v p}

def ambientPivotHemisphereHomeomorph {N : ℕ} (p : Fin N) :
    PivotHemisphere p.val ≃ₜ AmbientPivotHemisphere p := by
  let h : p.val + 1 ≤ N := p.isLt
  have hp : Fin.castLE h (Fin.last p.val) = p := Fin.ext rfl
  let f (v : PivotHemisphere p.val) : Fin N → ℝ := prefixExtend v.val
  let g (v : AmbientPivotHemisphere p) : Fin (p.val + 1) → ℝ := v.val ∘ Fin.castLE h
  have he (v : AmbientPivotHemisphere p) : prefixExtend (g v) = v.val :=
    prefixExtend_restrict h v.property.2.1
  have hf (v : PivotHemisphere p.val) : f v p = v.val (Fin.last p.val) := by
    exact (congrArg (f v) hp.symm).trans (prefixExtend_castLE h _ _)
  have hg (v : AmbientPivotHemisphere p) : squaredLength (g v) = 1 :=
    (squaredLength_prefixExtend h (g v)).symm.trans
      ((congrArg squaredLength (he v)).trans v.property.1)
  refine
    { toFun := fun v => ⟨f v, (squaredLength_prefixExtend h v.val).trans v.property.1,
        prefixExtend_mem_flag _, (hf v).symm ▸ v.property.2⟩
      invFun := fun v => ⟨g v, hg v, by simpa only [g, Function.comp_apply, hp] using v.property.2.2⟩
      left_inv := fun v => Subtype.ext (funext (prefixExtend_castLE h v.val))
      right_inv := fun v => Subtype.ext (he v)
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    by_cases hj : j.val < p.val + 1
    · simp only [f, prefixExtend, dite_eq_left hj]
      exact (continuous_apply (⟨j.val, hj⟩ : Fin (p.val + 1))).comp
        (continuous_subtype_val : Continuous (Subtype.val : PivotHemisphere p.val → _))
    · simp only [f, prefixExtend, dite_eq_right hj]
      exact continuous_const
  · apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (Fin.castLE h j)).comp continuous_subtype_val

theorem ambientPivotHemisphereHomeomorph_positive_iff {N : ℕ} (p : Fin N)
    (v : PivotHemisphere p.val) :
    0 < (ambientPivotHemisphereHomeomorph p v).val p ↔ 0 < v.val (Fin.last p.val) := by
  change 0 < prefixExtend v.val p ↔ _
  have hp : Fin.castLE p.isLt (Fin.last p.val) = p := Fin.ext rfl
  exact iff_of_eq (congrArg (fun z : ℝ => 0 < z)
    ((congrArg (prefixExtend v.val) hp.symm).trans (prefixExtend_castLE p.isLt _ _)))

theorem exists_ambientPivotHemisphereBallModel {N : ℕ} (p : Fin N) :
    Nonempty (BallModel p.val {v : AmbientPivotHemisphere p | 0 < v.val p}) := by
  obtain ⟨B⟩ := exists_pivotHemisphereBallModel p.val
  exact ⟨⟨B.equiv.trans (ambientPivotHemisphereHomeomorph p), fun x =>
    (B.interior_iff x).trans (ambientPivotHemisphereHomeomorph_positive_iff p _).symm⟩⟩

private def oneFrameHomeomorph {N : ℕ} (a : Pivots 1 N) :
    AmbientPivotHemisphere (a 0) ≃ₜ EchelonFrames a := by
  let f (v : AmbientPivotHemisphere (a 0)) : Matrix (Fin N) (Fin 1) ℝ :=
    Matrix.of fun j _ => v.val j
  have hgram (v : AmbientPivotHemisphere (a 0)) : (f v)ᵀ * f v = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simpa [f, Matrix.mul_apply, squaredLength, pow_two] using v.property.1
  have hlen (F : EchelonFrames a) : squaredLength (F.val.col 0) = 1 := by
    have h := congrFun (congrFun F.property.1 (0 : Fin 1)) (0 : Fin 1)
    simpa [Matrix.mul_apply, Matrix.col, squaredLength, pow_two] using h
  refine
    { toFun := fun v => ⟨f v, hgram v, ?_, ?_⟩
      invFun := fun F => ⟨F.val.col 0, hlen F, F.property.2.1 0, F.property.2.2 0⟩
      left_inv := fun _ => rfl
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro i
    rw [Subsingleton.elim i 0]
    exact v.property.2.1
  · intro i
    rw [Subsingleton.elim i 0]
    exact v.property.2.2
  · intro F
    apply Subtype.ext
    ext j i
    rw [Subsingleton.elim i 0]
    rfl
  · apply Continuous.subtype_mk
    apply continuous_matrix
    intro j i
    exact (continuous_apply j).comp continuous_subtype_val
  · apply Continuous.subtype_mk
    exact continuous_pi fun j => continuous_subtype_val.matrix_elem j 0

theorem exists_echelonBallModel_one {N : ℕ} (a : Pivots 1 N) :
    Nonempty (EchelonBallModel a) := by
  have hd : cellDimension a = (a 0).val := by simp [cellDimension]
  obtain ⟨B⟩ := exists_ambientPivotHemisphereBallModel (a 0)
  let M : BallModel (a 0).val {F : EchelonFrames a | ∀ i, 0 < F.val (a i) i} :=
    ⟨B.equiv.trans (oneFrameHomeomorph a), fun x => (B.interior_iff x).trans <| by
      change (0 < (B.equiv x).val (a 0)) ↔ ∀ i : Fin 1, 0 < (B.equiv x).val (a i)
      simp [show ∀ i : Fin 1, i = 0 from fun i => Subsingleton.elim i 0]⟩
  exact ⟨cast (congrArg (fun d => BallModel d {F : EchelonFrames a | ∀ i, 0 < F.val (a i) i})
    hd.symm) M⟩

end DiskModels

/-- The tail pivot label after removing the first pivot axis. -/
def tailPivots {n N : ℕ} (a : Pivots (n + 1) (N + 1)) : Pivots n N := by
  let f (i : Fin n) : Fin N := (a i.succ).pred (by
    have h : a 0 < a i.succ := a.strictMono (Fin.succ_pos i)
    exact (Fin.ne_of_gt ((Fin.zero_le _).trans_lt h)))
  apply OrderEmbedding.ofStrictMono f
  intro i j hij
  have h := a.strictMono (Fin.succ_lt_succ_iff.2 hij)
  have hi := a.strictMono (Fin.succ_pos i)
  change (f i).val < (f j).val
  simp only [f, Fin.val_pred]
  change (a i.succ).val < (a j.succ).val at h
  change (a 0).val < (a i.succ).val at hi
  omega

theorem tailPivots_succAbove {n N : ℕ} (a : Pivots (n + 1) (N + 1)) (i : Fin n) :
    (a 0).succAbove (tailPivots a i) = a i.succ :=
  Fin.succAbove_pred_of_lt _ _ (a.strictMono (Fin.succ_pos i))

theorem cellDimension_tailPivots {n N : ℕ} (a : Pivots (n + 1) (N + 1)) :
    cellDimension a = (a 0).val + cellDimension (tailPivots a) := by
  unfold cellDimension
  rw [Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (a i.succ).val - (i.val + 1) = ((a i.succ).val - 1) - i.val
  omega

section EchelonSplit

open scoped InnerProductSpace

private abbrev AxisSpace (N : ℕ) := EuclideanSpace ℝ (Fin N)

private def frameColumn {n N : ℕ} (F : Matrix (Fin N) (Fin n) ℝ) (i : Fin n) :
    AxisSpace N := WithLp.toLp 2 (F.col i)

private theorem frameColumn_inner {n N : ℕ} (F : Matrix (Fin N) (Fin n) ℝ)
    (i j : Fin n) : ⟪frameColumn F i, frameColumn F j⟫_ℝ = (Fᵀ * F) i j := by
  simp [frameColumn, EuclideanSpace.inner_eq_star_dotProduct, Matrix.col, Matrix.mul_apply,
    dotProduct, mul_comm]

private theorem frameColumn_orthonormal {n N : ℕ} {a : Pivots n N} (F : EchelonFrames a) :
    Orthonormal ℝ (frameColumn F.val) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [frameColumn_inner, F.property.1, Matrix.one_apply]

private def insertZeroAxis {N : ℕ} (p : Fin (N + 1)) (v : AxisSpace N) : AxisSpace (N + 1) :=
  WithLp.toLp 2 (p.insertNth 0 v.ofLp)

private def deleteAxis {N : ℕ} (p : Fin (N + 1)) (v : AxisSpace (N + 1)) : AxisSpace N :=
  WithLp.toLp 2 (v.ofLp ∘ p.succAbove)

@[simp] private theorem insertZeroAxis_same {N : ℕ} (p : Fin (N + 1)) (v : AxisSpace N) :
    insertZeroAxis p v p = 0 := by
  exact Fin.insertNth_apply_same (α := fun _ => ℝ) p 0 v.ofLp

@[simp] private theorem insertZeroAxis_above {N : ℕ} (p : Fin (N + 1)) (v : AxisSpace N)
    (i : Fin N) : insertZeroAxis p v (p.succAbove i) = v i :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) p 0 v.ofLp i

@[simp] private theorem deleteAxis_insertZeroAxis {N : ℕ} (p : Fin (N + 1)) (v : AxisSpace N) :
    deleteAxis p (insertZeroAxis p v) = v := by
  apply PiLp.ext
  intro i
  exact insertZeroAxis_above p v i

private theorem insertZeroAxis_deleteAxis {N : ℕ} (p : Fin (N + 1)) (v : AxisSpace (N + 1))
    (h : v p = 0) : insertZeroAxis p (deleteAxis p v) = v := by
  apply PiLp.ext
  intro i
  induction i using Fin.succAboveCases p with
  | x => simpa only [insertZeroAxis_same] using h.symm
  | p j => exact insertZeroAxis_above p (deleteAxis p v) j

private theorem insertZeroAxis_inner {N : ℕ} (p : Fin (N + 1)) (v w : AxisSpace N) :
    ⟪insertZeroAxis p v, insertZeroAxis p w⟫_ℝ = ⟪v, w⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Fin.sum_univ_succAbove _ p]
  simp only [insertZeroAxis_same, insertZeroAxis_above, zero_mul, zero_add]

private theorem deleteAxis_inner {N : ℕ} (p : Fin (N + 1)) (v w : AxisSpace (N + 1))
    (hv : v p = 0) (hw : w p = 0) :
    ⟪deleteAxis p v, deleteAxis p w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [← insertZeroAxis_inner p, insertZeroAxis_deleteAxis p v hv, insertZeroAxis_deleteAxis p w hw]

private theorem continuous_deleteAxis {N : ℕ} (p : Fin (N + 1)) : Continuous (deleteAxis p) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun _ => (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)

private def hemisphereRotation {N : ℕ} (p : Fin N) (v : AmbientPivotHemisphere p) :
    AxisSpace N ≃ₗᵢ[ℝ] AxisSpace N :=
  frameTransport (EuclideanSpace.single p 1) (WithLp.toLp 2 v.val)

private theorem hemisphereRotation_axis {N : ℕ} (p : Fin N) (v : AmbientPivotHemisphere p) :
    hemisphereRotation p v (EuclideanSpace.single p 1) = WithLp.toLp 2 v.val := by
  apply frameTransport_pivot
  rw [PiLp.norm_single, norm_one]
  have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v.val : AxisSpace N)
  change ‖(WithLp.toLp 2 v.val : AxisSpace N)‖ ^ 2 = squaredLength v.val at h
  rw [v.property.1] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 v.val : AxisSpace N)]

private theorem hemisphereRotation_coord {N : ℕ} (p j : Fin N) (v : AmbientPivotHemisphere p)
    (w : AxisSpace N) (h : p < j) : hemisphereRotation p v w j = w j := by
  exact frameTransport_preserves_coordinate _ _ _ (EuclideanSpace.proj j).toLinearMap
    (by simp [h.ne.symm]) (v.property.2.1 j (Nat.succ_le_of_lt h))

private theorem hemisphereRotation_symm_coord {N : ℕ} (p j : Fin N) (v : AmbientPivotHemisphere p)
    (w : AxisSpace N) (h : p < j) : (hemisphereRotation p v).symm w j = w j := by
  simpa using (hemisphereRotation_coord p j v ((hemisphereRotation p v).symm w) h).symm

private theorem continuous_hemisphereRotation_symm {N : ℕ} (p : Fin N) :
    Continuous (fun q : AmbientPivotHemisphere p × AxisSpace N =>
      (hemisphereRotation p q.1).symm q.2) := by
  apply (continuousOn_frameTransport_symm (EuclideanSpace.single p 1 : AxisSpace N)).comp_continuous
    (((PiLp.continuous_toLp 2 _).comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  intro q h
  have h' : q.1.val p = -1 := by
    simpa [PiLp.single_apply] using congrArg (fun w : AxisSpace N => w p) h
  linarith [q.1.property.2.2]

private def echelonHead {n N : ℕ} {a : Pivots (n + 1) (N + 1)} (F : EchelonFrames a) :
    AmbientPivotHemisphere (a 0) :=
  ⟨F.val.col 0, by
    simpa [squaredLength, Matrix.mul_apply, Matrix.col, pow_two] using
      congrFun (congrFun F.property.1 (0 : Fin (n + 1))) (0 : Fin (n + 1)),
    F.property.2.1 0, F.property.2.2 0⟩

private def straightenedColumn {n N : ℕ} {a : Pivots (n + 1) (N + 1)} (F : EchelonFrames a)
    (i : Fin n) : AxisSpace (N + 1) :=
  (hemisphereRotation (a 0) (echelonHead F)).symm (frameColumn F.val i.succ)

private theorem straightenedColumn_zero {n N : ℕ} {a : Pivots (n + 1) (N + 1)}
    (F : EchelonFrames a) (i : Fin n) : straightenedColumn F i (a 0) = 0 := by
  let e : AxisSpace (N + 1) := EuclideanSpace.single (a 0) 1
  let R := hemisphereRotation (a 0) (echelonHead F)
  have hR : R e = frameColumn F.val 0 := hemisphereRotation_axis _ _
  calc
    straightenedColumn F i (a 0) = ⟪e, straightenedColumn F i⟫_ℝ := by
      simp [e, EuclideanSpace.inner_single_left]
    _ = ⟪R e, R (straightenedColumn F i)⟫_ℝ := (R.inner_map_map _ _).symm
    _ = 0 := by
      rw [hR, show R (straightenedColumn F i) = frameColumn F.val i.succ from R.apply_symm_apply _]
      simpa only [ite_eq_right (Fin.succ_ne_zero i).symm] using
        (orthonormal_iff_ite.1 (frameColumn_orthonormal F) 0 i.succ)

private theorem straightenedColumn_inner {n N : ℕ} {a : Pivots (n + 1) (N + 1)}
    (F : EchelonFrames a) (i j : Fin n) :
    ⟪straightenedColumn F i, straightenedColumn F j⟫_ℝ = if i = j then 1 else 0 := by
  unfold straightenedColumn
  rw [LinearIsometryEquiv.inner_map_map]
  simpa using orthonormal_iff_ite.1 (frameColumn_orthonormal F) i.succ j.succ

private def echelonTail {n N : ℕ} {a : Pivots (n + 1) (N + 1)} (F : EchelonFrames a) :
    EchelonFrames (tailPivots a) := by
  let M : Matrix (Fin N) (Fin n) ℝ :=
    Matrix.of fun j i => deleteAxis (a 0) (straightenedColumn F i) j
  refine ⟨M, ?_, ?_, ?_⟩
  · ext i j
    have h : frameColumn M i = deleteAxis (a 0) (straightenedColumn F i) := rfl
    have h' : frameColumn M j = deleteAxis (a 0) (straightenedColumn F j) := rfl
    rw [← frameColumn_inner, h, h', deleteAxis_inner _ _ _
      (straightenedColumn_zero F i) (straightenedColumn_zero F j),
      straightenedColumn_inner, Matrix.one_apply]
  · intro i j hj
    have hj' : a i.succ < (a 0).succAbove j := by
      rw [← tailPivots_succAbove]
      exact (a 0).succAboveOrderEmb.strictMono hj
    change straightenedColumn F i ((a 0).succAbove j) = 0
    unfold straightenedColumn
    rw [hemisphereRotation_symm_coord _ _ _ _ ((a.strictMono (Fin.succ_pos i)).trans hj')]
    exact F.property.2.1 i.succ ((a 0).succAbove j) (Nat.succ_le_of_lt hj')
  · intro i
    change 0 ≤ straightenedColumn F i ((a 0).succAbove (tailPivots a i))
    rw [tailPivots_succAbove]
    unfold straightenedColumn
    rw [hemisphereRotation_symm_coord _ _ _ _ (a.strictMono (Fin.succ_pos i))]
    exact F.property.2.2 i.succ

private theorem continuous_echelonHead {n N : ℕ} (a : Pivots (n + 1) (N + 1)) :
    Continuous (echelonHead (a := a)) :=
  (continuous_pi fun j => continuous_subtype_val.matrix_elem j 0).subtype_mk _

private theorem continuous_frameColumn {n N : ℕ} {a : Pivots n N} (i : Fin n) :
    Continuous (fun F : EchelonFrames a => frameColumn F.val i) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_subtype_val.matrix_elem j i)

private theorem continuous_echelonTail {n N : ℕ} (a : Pivots (n + 1) (N + 1)) :
    Continuous (echelonTail (a := a)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro j i
  exact (EuclideanSpace.proj j : AxisSpace N →L[ℝ] ℝ).continuous.comp
    ((continuous_deleteAxis (a 0)).comp ((continuous_hemisphereRotation_symm (a 0)).comp
      ((continuous_echelonHead a).prodMk (continuous_frameColumn i.succ))))

private def joinedColumn {n N : ℕ} {a : Pivots (n + 1) (N + 1)}
    (v : AmbientPivotHemisphere (a 0)) (F : EchelonFrames (tailPivots a)) :
    Fin (n + 1) → AxisSpace (N + 1) :=
  Fin.cons (WithLp.toLp 2 v.val)
    (fun i => hemisphereRotation (a 0) v (insertZeroAxis (a 0) (frameColumn F.val i)))

private theorem joinedColumn_inner {n N : ℕ} {a : Pivots (n + 1) (N + 1)}
    (v : AmbientPivotHemisphere (a 0)) (F : EchelonFrames (tailPivots a))
    (i j : Fin (n + 1)) :
    ⟪joinedColumn v F i, joinedColumn v F j⟫_ℝ = if i = j then 1 else 0 := by
  let R := hemisphereRotation (a 0) v
  let e : AxisSpace (N + 1) := EuclideanSpace.single (a 0) 1
  have he : R e = WithLp.toLp 2 v.val := hemisphereRotation_axis _ _
  have hs (k : Fin n) : joinedColumn v F k.succ =
      R (insertZeroAxis (a 0) (frameColumn F.val k)) := rfl
  have h0 : joinedColumn v F 0 = R e := he.symm
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [h0, e]
    | succ j => simp [h0, hs, R.inner_map_map, e, EuclideanSpace.inner_single_left, (Fin.succ_ne_zero j).symm]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [h0, hs, R.inner_map_map, e, EuclideanSpace.inner_single_right]
    | succ j =>
      rw [hs, hs, R.inner_map_map, insertZeroAxis_inner]
      simpa using orthonormal_iff_ite.1 (frameColumn_orthonormal F) i j

private def joinEchelonFrame {n N : ℕ} {a : Pivots (n + 1) (N + 1)}
    (v : AmbientPivotHemisphere (a 0)) (F : EchelonFrames (tailPivots a)) :
    EchelonFrames a := by
  let M : Matrix (Fin (N + 1)) (Fin (n + 1)) ℝ := Matrix.of fun j i => joinedColumn v F i j
  have hcol (i : Fin (n + 1)) : frameColumn M i = joinedColumn v F i := rfl
  refine ⟨M, ?_, ?_, ?_⟩
  · ext i j
    rw [← frameColumn_inner, hcol, hcol, joinedColumn_inner, Matrix.one_apply]
  · intro i
    cases i using Fin.cases with
    | zero => exact v.property.2.1
    | succ i =>
      intro j hj
      have hij : a i.succ < j := hj
      have hpj : a 0 < j := (a.strictMono (Fin.succ_pos i)).trans hij
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hpj.ne.symm
      have htail : tailPivots a i < k := by
        apply ((a 0).succAboveOrderEmb.lt_iff_lt).mp
        change (a 0).succAbove (tailPivots a i) < (a 0).succAbove k
        rwa [tailPivots_succAbove]
      change hemisphereRotation (a 0) v (insertZeroAxis (a 0) (frameColumn F.val i))
        ((a 0).succAbove k) = 0
      rw [hemisphereRotation_coord _ _ _ _ hpj, insertZeroAxis_above]
      exact F.property.2.1 i k (Nat.succ_le_of_lt htail)
  · intro i
    cases i using Fin.cases with
    | zero => exact v.property.2.2
    | succ i =>
      change 0 ≤ hemisphereRotation (a 0) v (insertZeroAxis (a 0) (frameColumn F.val i)) (a i.succ)
      rw [hemisphereRotation_coord _ _ _ _ (a.strictMono (Fin.succ_pos i)),
        ← tailPivots_succAbove a i, insertZeroAxis_above]
      exact F.property.2.2 i

private theorem echelonHead_join {n N : ℕ} {a : Pivots (n + 1) (N + 1)}
    (v : AmbientPivotHemisphere (a 0)) (F : EchelonFrames (tailPivots a)) :
    echelonHead (joinEchelonFrame v F) = v := rfl

private theorem echelonTail_join {n N : ℕ} {a : Pivots (n + 1) (N + 1)}
    (v : AmbientPivotHemisphere (a 0)) (F : EchelonFrames (tailPivots a)) :
    echelonTail (joinEchelonFrame v F) = F := by
  apply Subtype.ext
  ext j i
  change (deleteAxis (a 0) ((hemisphereRotation (a 0) (echelonHead (joinEchelonFrame v F))).symm
    (hemisphereRotation (a 0) v (insertZeroAxis (a 0) (frameColumn F.val i))))) j = F.val j i
  rw [echelonHead_join, LinearIsometryEquiv.symm_apply_apply, deleteAxis_insertZeroAxis]
  rfl

private theorem joinEchelonFrame_split {n N : ℕ} {a : Pivots (n + 1) (N + 1)} (F : EchelonFrames a) :
    joinEchelonFrame (echelonHead F) (echelonTail F) = F := by
  apply Subtype.ext
  ext j i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change hemisphereRotation (a 0) (echelonHead F)
      (insertZeroAxis (a 0) (deleteAxis (a 0) (straightenedColumn F i))) j = F.val j i.succ
    rw [insertZeroAxis_deleteAxis _ _ (straightenedColumn_zero F i)]
    exact congrArg (fun w : AxisSpace (N + 1) => w j)
      ((hemisphereRotation (a 0) (echelonHead F)).apply_symm_apply (frameColumn F.val i.succ))

/-- An echelon frame splits into its first column in the pivot hemisphere and an
echelon frame in one fewer ambient coordinate. -/
def echelonFrameSplit {n N : ℕ} (a : Pivots (n + 1) (N + 1)) :
    EchelonFrames a ≃ₜ AmbientPivotHemisphere (a 0) × EchelonFrames (tailPivots a) := by
  let e : EchelonFrames a ≃ AmbientPivotHemisphere (a 0) × EchelonFrames (tailPivots a) :=
    { toFun := fun F => (echelonHead F, echelonTail F)
      invFun := fun v => joinEchelonFrame v.1 v.2
      left_inv := joinEchelonFrame_split
      right_inv := fun v => Prod.ext (echelonHead_join v.1 v.2) (echelonTail_join v.1 v.2) }
  let : CompactSpace (EchelonFrames a) := compactSpace_echelonFrames a
  have he : Continuous e := (continuous_echelonHead a).prodMk (continuous_echelonTail a)
  exact e.toHomeomorphOfContinuousClosed he he.isClosedMap

theorem echelonFrameSplit_positive_iff {n N : ℕ} (a : Pivots (n + 1) (N + 1))
    (F : EchelonFrames a) :
    (∀ i, 0 < F.val (a i) i) ↔
      (0 < (echelonFrameSplit a F).1.val (a 0)) ∧
        (∀ i, 0 < (echelonFrameSplit a F).2.val (tailPivots a i) i) := by
  have htail (i : Fin n) : (echelonFrameSplit a F).2.val (tailPivots a i) i = F.val (a i.succ) i.succ := by
    change straightenedColumn F i ((a 0).succAbove (tailPivots a i)) = _
    rw [tailPivots_succAbove]
    exact hemisphereRotation_symm_coord _ _ _ _ (a.strictMono (Fin.succ_pos i))
  exact ⟨fun h => ⟨h 0, fun i => htail i ▸ h i.succ⟩,
    fun h i => Fin.cases h.1 (fun i => (htail i).symm ▸ h.2 i) i⟩

end EchelonSplit

/-- The characteristic disk model of a Schubert stratum in every real rank. -/
theorem exists_echelonBallModel (n N : ℕ) (a : Pivots n N) :
    Nonempty (EchelonBallModel a) := by
  induction n generalizing N with
  | zero => exact exists_echelonBallModel_zero a
  | succ n ih =>
    cases N with
    | zero => exact (a 0).elim0
    | succ N =>
      obtain ⟨H⟩ := exists_ambientPivotHemisphereBallModel (a 0)
      obtain ⟨T⟩ := ih N (tailPivots a)
      let P := H.prod T
      let M : BallModel ((a 0).val + cellDimension (tailPivots a))
          {F : EchelonFrames a | ∀ i, 0 < F.val (a i) i} :=
        ⟨P.equiv.trans (echelonFrameSplit a).symm, fun x => (P.interior_iff x).trans <| by
          simpa using (echelonFrameSplit_positive_iff a ((echelonFrameSplit a).symm (P.equiv x))).symm⟩
      exact ⟨cast (congrArg (fun d => BallModel d {F : EchelonFrames a | ∀ i, 0 < F.val (a i) i})
        (cellDimension_tailPivots a).symm) M⟩

theorem compatibleSchubertThomCW : compatibleSchubertThomCWType :=
  compatibleSchubertThomCW_of_frameModels exists_echelonBallModel

end
end JointGeometry.Grassmann
