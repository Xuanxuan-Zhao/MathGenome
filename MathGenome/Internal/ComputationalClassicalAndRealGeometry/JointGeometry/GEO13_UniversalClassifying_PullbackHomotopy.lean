import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_UniversalClassifying_PullbackHomotopy
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.UniversalClassifying

open Matrix Set Topology Function UniversalBundle Grassmann
open scoped Matrix unitInterval

noncomputable section

open private advance ofStage_advance ofStage_injective
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private continuousInverseOn
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
open private closedEmbedding_includeFrame finiteFrames_compact isOpen_pi_limit
  partitionOfUnity_nonzeroLoci frameChart isOpen_frameChart frameSection
  span_frameSection isQuotientMap_evalFrame evalFrame evalFrame_action
  projection_evalFrame linear_evalFrame universalVector_eval_injective
  isQuotientMap_of_localSections finiteSpan_surjective mem_frameChart_finiteSpan
  ChartTotal chartVector continuous_chartVector continuousOn_frameSection evalFrame_chartVector
  evalFrame_injective_fiber evalFrame_eq_iff
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core

private abbrev frameAt {n : ℕ} (N : ℕ) := ofStage (includeFrame n) N

private theorem exists_framePair {n : ℕ} (A B : Frames n) :
    ∃ N, ∃ a b : FiniteFrames n N, frameAt N a = A ∧ frameAt N b = B := by
  induction A using Quot.inductionOn with
  | _ p =>
    induction B using Quot.inductionOn with
    | _ q =>
      exact ⟨max p.1 q.1, advance _ (le_max_left _ _) p.2,
        advance _ (le_max_right _ _) q.2, ofStage_advance _ _ _, ofStage_advance _ _ _⟩

private theorem crossGram_step {n N : ℕ} (A B : FiniteFrames n N) :
    (includeFrame n N A).valᵀ * (includeFrame n N B).val = A.valᵀ * B.val := by
  change ((Matrix.fromRows A.val 0).submatrix finSumFinEquiv.symm id)ᵀ *
    (Matrix.fromRows B.val 0).submatrix finSumFinEquiv.symm id = _
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm]
  simp [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]

private theorem crossGram_advance {n M N : ℕ} (h : M ≤ N) (A B : FiniteFrames n M) :
    (advance (includeFrame n) h A).valᵀ * (advance (includeFrame n) h B).val =
      A.valᵀ * B.val := by
  induction N, h using Nat.le_induction with
  | base => simp [advance, Nat.leRecOn_self]
  | succ N h ih =>
    have step (C : FiniteFrames n M) :
        advance (includeFrame n) (Nat.le_succ_of_le h) C =
          includeFrame n N (advance (includeFrame n) h C) :=
      Nat.leRecOn_succ (C := FiniteFrames n) h C
    rw [step, step, crossGram_step]
    exact ih

/-- The cross Gram matrix is independent of the stage in which the frames are compared. -/
private def crossGram {n : ℕ} (A B : Frames n) : Matrix (Fin n) (Fin n) ℝ :=
  let h := exists_framePair A B
  h.choose_spec.choose.valᵀ * h.choose_spec.choose_spec.choose.val

private theorem crossGram_stage {n N : ℕ} (A B : FiniteFrames n N) :
    crossGram (frameAt N A) (frameAt N B) = A.valᵀ * B.val := by
  let h := exists_framePair (frameAt N A) (frameAt N B)
  let M := h.choose
  let a := h.choose_spec.choose
  let b := h.choose_spec.choose_spec.choose
  have h₁ : M ≤ max M N := le_max_left _ _
  have h₂ : N ≤ max M N := le_max_right _ _
  have hinj : Injective (frameAt (n := n) (max M N)) :=
    ofStage_injective _ (fun i => (closedEmbedding_includeFrame _ i).injective) _
  have ha : advance _ h₁ a = advance _ h₂ A := hinj <|
    (ofStage_advance _ h₁ a).trans (h.choose_spec.choose_spec.choose_spec.1.trans
      (ofStage_advance _ h₂ A).symm)
  have hb : advance _ h₁ b = advance _ h₂ B := hinj <|
    (ofStage_advance _ h₁ b).trans (h.choose_spec.choose_spec.choose_spec.2.trans
      (ofStage_advance _ h₂ B).symm)
  change a.valᵀ * b.val = _
  rw [← crossGram_advance h₁ a b, ha, hb, crossGram_advance]

private theorem continuous_crossGram (n : ℕ) :
    Continuous (fun p : Frames n × Frames n => crossGram p.1 p.2) := by
  let e : (Fin 2 → Frames n) ≃ₜ Frames n × Frames n := Homeomorph.finTwoArrow
  suffices h : Continuous (fun p : Fin 2 → Frames n => crossGram (p 0) (p 1)) from
    h.comp e.symm.continuous
  rw [continuous_def]
  intro U hU
  let : ∀ N, CompactSpace (FiniteFrames n N) := finiteFrames_compact n
  apply isOpen_pi_limit (closedEmbedding_includeFrame n)
  intro N
  change IsOpen {p : Fin 2 → FiniteFrames n N | crossGram (frameAt N (p 0))
    (frameAt N (p 1)) ∈ U}
  simp only [crossGram_stage]
  exact hU.preimage (((continuous_subtype_val.comp (continuous_apply 0)).matrix_transpose).matrix_mul
    (continuous_subtype_val.comp (continuous_apply 1)))

private theorem crossGram_self {n : ℕ} (A : Frames n) : crossGram A A = 1 := by
  induction A using Quot.inductionOn with
  | _ p => exact (crossGram_stage p.2 p.2).trans p.2.property

private theorem crossGram_act {n : ℕ} (A B : Frames n) (g h : Orthogonal n) :
    crossGram (act B h) (act A g) = h.valᵀ * crossGram B A * g.val := by
  obtain ⟨N, a, b, rfl, rfl⟩ := exists_framePair A B
  change crossGram (frameAt N (finiteAction b h)) (frameAt N (finiteAction a g)) = _
  rw [crossGram_stage, crossGram_stage]
  change (b.val * h.val)ᵀ * (a.val * g.val) = _
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

private theorem orthogonal_transpose_mul {n : ℕ} (g : Orthogonal n) : g.valᵀ * g.val = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).1 g.property

private theorem orthogonal_det_sq {n : ℕ} (g : Orthogonal n) : g.val.det ^ 2 = 1 := by
  have h := congrArg Matrix.det (orthogonal_transpose_mul g)
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, pow_two] using h

private theorem span_surjective (n : ℕ) : Surjective (span n) :=
  (isQuotientMap_span n).surjective

private def frameOver {n : ℕ} (P : BO n) : Frames n :=
  (span_surjective n P).choose

private theorem span_frameOver {n : ℕ} (P : BO n) : span n (frameOver P) = P :=
  (span_surjective n P).choose_spec

private def projectionWeight {n : ℕ} (P Q : BO n) : ℝ :=
  (crossGram (frameOver Q) (frameOver P)).det ^ 2

private theorem projectionWeight_span {n : ℕ} (A B : Frames n) :
    projectionWeight (span n A) (span n B) = (crossGram B A).det ^ 2 := by
  obtain ⟨g, hg, _⟩ := existsUnique_frameAction A (frameOver (span n A))
    (span_frameOver _).symm
  obtain ⟨h, hh, _⟩ := existsUnique_frameAction B (frameOver (span n B))
    (span_frameOver _).symm
  rw [projectionWeight, ← hg, ← hh, crossGram_act, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, mul_pow, mul_pow, orthogonal_det_sq, orthogonal_det_sq, one_mul, mul_one]

private theorem continuous_projectionWeight (n : ℕ) :
    Continuous (fun p : BO n × BO n => projectionWeight p.1 p.2) := by
  let F := Prod.map (span n) (span n)
  have hF : IsQuotientMap F := by
    apply isQuotientMap_of_localSections
      ((isQuotientMap_span n).continuous.prodMap (isQuotientMap_span n).continuous)
    intro p
    obtain ⟨U, hU, hp, s, hs⟩ := exists_localFrameSection n p.1
    obtain ⟨V, hV, hq, t, ht⟩ := exists_localFrameSection n p.2
    let l : C(U ×ˢ V, U) :=
      ⟨fun q => ⟨q.val.1, q.property.1⟩,
        (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
    let r : C(U ×ˢ V, V) :=
      ⟨fun q => ⟨q.val.2, q.property.2⟩,
        (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨U ×ˢ V, hU.prod hV, ⟨hp, hq⟩,
      ⟨fun q => (s (l q), t (r q)),
        (s.continuous.comp l.continuous).prodMk (t.continuous.comp r.continuous)⟩, ?_⟩
    exact fun q => Prod.ext (hs (l q)) (ht (r q))
  apply hF.continuous_iff.2
  have h : Continuous (fun p : Frames n × Frames n => crossGram p.2 p.1) :=
    (continuous_crossGram n).comp (continuous_snd.prodMk continuous_fst)
  exact (h.matrix_det.pow 2).congr (fun q => (projectionWeight_span q.1 q.2).symm)

private theorem projectionWeight_diag {n : ℕ} (P : BO n) : projectionWeight P P = 1 := by
  simp [projectionWeight, crossGram_self]


private def frameRepresentative {n : ℕ} (u : UniversalTotal n) : Frames n × (Fin n → ℝ) :=
  ((isQuotientMap_evalFrame n).surjective u).choose

private theorem eval_frameRepresentative {n : ℕ} (u : UniversalTotal n) :
    evalFrame (frameRepresentative u) = u :=
  ((isQuotientMap_evalFrame n).surjective u).choose_spec

/-- Orthogonally project a tautological vector to the target plane. -/
private def projectTo {n : ℕ} (u : UniversalTotal n) (Q : BO n) : UniversalTotal n :=
  let a := frameRepresentative u
  let B := frameOver Q
  evalFrame (B, crossGram B a.1 *ᵥ a.2)

private theorem projectTo_projection {n : ℕ} (u : UniversalTotal n) (Q : BO n) :
    universalProjection n (projectTo u Q) = Q :=
  (projection_evalFrame _).trans (span_frameOver Q)

private theorem projectTo_eval {n : ℕ} (A B : Frames n) (v : Fin n → ℝ) :
    projectTo (evalFrame (A, v)) (span n B) = evalFrame (B, crossGram B A *ᵥ v) := by
  let p := frameRepresentative (evalFrame (A, v))
  obtain ⟨g, hg, hv⟩ := (evalFrame_eq_iff p (A, v)).1 (eval_frameRepresentative _)
  obtain ⟨h, hh, _⟩ := existsUnique_frameAction B (frameOver (span n B))
    (span_frameOver _).symm
  change p.1 = act A g at hg
  change v = g.val *ᵥ p.2 at hv
  change evalFrame (frameOver (span n B), crossGram (frameOver (span n B)) p.1 *ᵥ p.2) = _
  rw [hg, ← hh, crossGram_act, evalFrame_action]
  rw [hv]
  congr 1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff _ _).1 h.property, Matrix.one_mul]

private theorem exists_vectorInFrame {n : ℕ} (A : Frames n) (u : UniversalTotal n)
    (hu : universalProjection n u = span n A) : ∃ v, evalFrame (A, v) = u := by
  obtain ⟨⟨B, v⟩, h⟩ := (isQuotientMap_evalFrame n).surjective u
  have hB : span n B = span n A := (projection_evalFrame (B, v)).symm.trans
    ((congrArg (universalProjection n) h).trans hu)
  obtain ⟨g, hg, _⟩ := existsUnique_frameAction A B hB.symm
  exact ⟨g.val *ᵥ v, (evalFrame_action A g v).symm.trans (hg ▸ h)⟩

private theorem exists_mem_frameChart {n : ℕ} (P : BO n) :
    ∃ N, ∃ A : FiniteFrames n N, P ∈ frameChart A := by
  induction P using Quot.inductionOn with
  | _ p =>
    obtain ⟨A, h⟩ := finiteSpan_surjective n p.1 p.2
    refine ⟨p.1, A, ?_⟩
    change ofStage (coordinateInclusion n) p.1 p.2 ∈ frameChart A
    rw [← h]
    exact mem_frameChart_finiteSpan A

section GraphTransport

variable {X : Type} [TopologicalSpace X] {n : ℕ}
variable (f g : C(X, BO n))

private def projectGraph (p : UniversalPullback f) : UniversalPullback g :=
  ⟨(p.val.1, projectTo p.val.2 (g p.val.1)), projectTo_projection _ _⟩

private def framedPoint {f : C(X, BO n)} (x : X) (A : Frames n)
    (hA : span n A = f x) (v : Fin n → ℝ) : UniversalPullback f :=
  ⟨(x, evalFrame (A, v)), (projection_evalFrame _).trans hA⟩

private theorem projectGraph_framedPoint (x : X) (A B : Frames n)
    (hA : span n A = f x) (hB : span n B = g x) (v : Fin n → ℝ) :
    projectGraph f g (framedPoint x A hA v) =
      framedPoint x B hB (crossGram B A *ᵥ v) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change projectTo (evalFrame (A, v)) (g x) = _
  rw [← hB, projectTo_eval]
  rfl

private theorem exists_framedPoint {f : C(X, BO n)} (p : UniversalPullback f)
    (A : Frames n) (hA : span n A = f p.val.1) :
    ∃ v, framedPoint p.val.1 A hA v = p := by
  obtain ⟨v, hv⟩ := exists_vectorInFrame A p.val.2 (p.property.trans hA.symm)
  exact ⟨v, Subtype.ext (Prod.ext rfl hv)⟩

private theorem framedPoint_injective {f : C(X, BO n)} (x : X) (A : Frames n)
    (hA : span n A = f x) : Injective (framedPoint x A hA) :=
  fun _ _ h => evalFrame_injective_fiber A (congrArg (fun p => p.val.2) h)

private theorem crossGram_det_ne_zero (h : ∀ x, projectionWeight (f x) (g x) ≠ 0)
    (x : X) (A B : Frames n) (hA : span n A = f x) (hB : span n B = g x) :
    (crossGram B A).det ≠ 0 := by
  intro he
  have hw := projectionWeight_span A B
  rw [hA, hB, he, zero_pow (by decide : 2 ≠ 0)] at hw
  exact h x hw

private theorem projectGraph_bijective (h : ∀ x, projectionWeight (f x) (g x) ≠ 0) :
    Bijective (projectGraph f g) := by
  have hf x := span_frameOver (f x)
  have hg x := span_frameOver (g x)
  constructor
  · intro p q hpq
    have hx : p.val.1 = q.val.1 := congrArg (fun z => z.val.1) hpq
    obtain ⟨v, hv⟩ := exists_framedPoint p _ (hf p.val.1)
    obtain ⟨w, hw⟩ := exists_framedPoint q _ (hf q.val.1)
    let x := p.val.1
    have hw' : framedPoint x (frameOver (f x)) (hf x) w = q := by
      rw [show x = q.val.1 from hx]
      exact hw
    rw [← hv, ← hw', projectGraph_framedPoint _ _ _ _ _ _ (hg x),
      projectGraph_framedPoint _ _ _ _ _ _ (hg x)] at hpq
    have he := framedPoint_injective x _ (hg x) hpq
    let M := crossGram (frameOver (g x)) (frameOver (f x))
    have hm : IsUnit M.det := isUnit_iff_ne_zero.mpr (crossGram_det_ne_zero f g h x _ _ (hf x) (hg x))
    have hvw := congrArg (M⁻¹ *ᵥ ·) he
    change M⁻¹ *ᵥ (M *ᵥ v) = M⁻¹ *ᵥ (M *ᵥ w) at hvw
    simp only [Matrix.mulVec_mulVec, M.nonsing_inv_mul hm, Matrix.one_mulVec] at hvw
    exact hv.symm.trans ((congrArg (framedPoint x _ (hf x)) hvw).trans hw')
  · intro q
    let x := q.val.1
    obtain ⟨w, hw⟩ := exists_framedPoint q _ (hg x)
    let M := crossGram (frameOver (g x)) (frameOver (f x))
    have hm : IsUnit M.det := isUnit_iff_ne_zero.mpr (crossGram_det_ne_zero f g h x _ _ (hf x) (hg x))
    refine ⟨framedPoint x _ (hf x) (M⁻¹ *ᵥ w), ?_⟩
    rw [projectGraph_framedPoint _ _ _ _ _ _ (hg x)]
    change framedPoint x _ (hg x) (M *ᵥ (M⁻¹ *ᵥ w)) = q
    rw [Matrix.mulVec_mulVec, M.mul_nonsing_inv hm, Matrix.one_mulVec]
    exact hw

end GraphTransport


section Continuity

variable {X : Type} [TopologicalSpace X] {n : ℕ} {f g : C(X, BO n)}
variable {N M : ℕ} (A : FiniteFrames n N) (B : FiniteFrames n M)
variable {U : Set X} (hA : ∀ x : U, f x.val ∈ frameChart A)
  (hB : ∀ x : U, g x.val ∈ frameChart B)

private theorem continuous_frameSection_on_chart {f : C(X, BO n)} {U : Set X}
    {N : ℕ} (A : FiniteFrames n N) (hA : ∀ x : U, f x.val ∈ frameChart A) :
    Continuous (fun x : U => frameSection A (f x.val)) :=
  (continuousOn_iff_continuous_domRestrict.1 (continuousOn_frameSection A)).comp
    ((f.continuous.comp continuous_subtype_val).subtype_mk hA)

private theorem continuousOn_of_graphFormula (K : UniversalPullback f → UniversalPullback g)
    (L : C(U, Matrix (Fin n) (Fin n) ℝ))
    (hK : ∀ (x : U) v, K (framedPoint x.val (frameSection A (f x.val))
        (span_frameSection A _ (hA x)) v) =
      framedPoint x.val (frameSection B (g x.val)) (span_frameSection B _ (hB x)) (L x *ᵥ v)) :
    ContinuousOn K {p | p.val.1 ∈ U} := by
  let V := {p : UniversalPullback f | p.val.1 ∈ U}
  let x : V → U := fun p => ⟨p.val.val.1, p.property⟩
  have hx : Continuous x :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let u : V → ChartTotal A := fun p => ⟨p.val.val.2, p.val.property.symm ▸ hA (x p)⟩
  have hu : Continuous u :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let v : V → Fin n → ℝ := fun p => chartVector A (u p)
  have hv : Continuous v := (continuous_chartVector A).comp hu
  let T : V → Frames n := fun p => frameSection B (g (x p).val)
  have hT : Continuous T := (continuous_frameSection_on_chart B hB).comp hx
  let out : V → UniversalPullback g := fun p =>
    framedPoint (x p).val (T p) (span_frameSection B _ (hB (x p))) (L (x p) *ᵥ v p)
  have hout : Continuous out :=
    ((continuous_subtype_val.comp hx).prodMk ((isQuotientMap_evalFrame n).continuous.comp
      (hT.prodMk ((L.continuous.comp hx).matrix_mulVec hv)))).subtype_mk _
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hout.congr
  intro p
  have he := evalFrame_chartVector A (u p)
  change evalFrame (frameSection A (universalProjection n p.val.val.2), v p) = p.val.val.2 at he
  rw [p.val.property] at he
  have hp : framedPoint (x p).val (frameSection A (f (x p).val))
      (span_frameSection A _ (hA (x p))) (v p) = p.val :=
    Subtype.ext (Prod.ext rfl he)
  exact ((congrArg K hp.symm).trans (hK (x p) (v p))).symm

private theorem continuous_projectGraph : Continuous (projectGraph f g) := by
  apply continuous_iff_continuousAt.2
  intro p
  obtain ⟨N, A, hpa⟩ := exists_mem_frameChart (f p.val.1)
  obtain ⟨M, B, hpb⟩ := exists_mem_frameChart (g p.val.1)
  let U := f ⁻¹' frameChart A ∩ g ⁻¹' frameChart B
  have hU : IsOpen U := ((isOpen_frameChart A).preimage f.continuous).inter
    ((isOpen_frameChart B).preimage g.continuous)
  let hA (x : U) := x.property.1
  let hB (x : U) := x.property.2
  let L : C(U, Matrix (Fin n) (Fin n) ℝ) :=
    ⟨fun x => crossGram (frameSection B (g x.val)) (frameSection A (f x.val)),
      (continuous_crossGram n).comp ((continuous_frameSection_on_chart B hB).prodMk
        (continuous_frameSection_on_chart A hA))⟩
  have hc := continuousOn_of_graphFormula A B hA hB (projectGraph f g) L
    (fun x v => projectGraph_framedPoint f g x.val _ _
      (span_frameSection A _ (hA x)) (span_frameSection B _ (hB x)) v)
  exact hc.continuousAt
    ((hU.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds ⟨hpa, hpb⟩)

private theorem continuous_inverseProjectGraph
    (h : ∀ x, projectionWeight (f x) (g x) ≠ 0) :
    Continuous (Equiv.ofBijective _ (projectGraph_bijective f g h)).symm := by
  let e := Equiv.ofBijective _ (projectGraph_bijective f g h)
  apply continuous_iff_continuousAt.2
  intro p
  obtain ⟨N, A, hpa⟩ := exists_mem_frameChart (f p.val.1)
  obtain ⟨M, B, hpb⟩ := exists_mem_frameChart (g p.val.1)
  let U := f ⁻¹' frameChart A ∩ g ⁻¹' frameChart B
  have hU : IsOpen U := ((isOpen_frameChart A).preimage f.continuous).inter
    ((isOpen_frameChart B).preimage g.continuous)
  let hA (x : U) := x.property.1
  let hB (x : U) := x.property.2
  let C (x : U) := crossGram (frameSection B (g x.val)) (frameSection A (f x.val))
  have hC : Continuous C :=
    (continuous_crossGram n).comp ((continuous_frameSection_on_chart B hB).prodMk
      (continuous_frameSection_on_chart A hA))
  have hd x : (C x).det ≠ 0 := crossGram_det_ne_zero f g h x.val _ _
    (span_frameSection A _ (hA x)) (span_frameSection B _ (hB x))
  let L : C(U, Matrix (Fin n) (Fin n) ℝ) := ⟨fun x => (C x)⁻¹, continuousInverseOn hC hd⟩
  have hc := continuousOn_of_graphFormula B A hB hA e.symm L (by
    intro x v
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change framedPoint x.val _ _ v = projectGraph f g (framedPoint x.val _ _ (L x *ᵥ v))
    rw [projectGraph_framedPoint f g _ _ _ _ (span_frameSection B _ (hB x))]
    change framedPoint x.val _ _ v = framedPoint x.val _ _ (C x *ᵥ ((C x)⁻¹ *ᵥ v))
    rw [Matrix.mulVec_mulVec, (C x).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hd x)),
      Matrix.one_mulVec])
  exact hc.continuousAt
    ((hU.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds ⟨hpa, hpb⟩)

private def projectionHomeomorph (h : ∀ x, projectionWeight (f x) (g x) ≠ 0) :
    UniversalPullback f ≃ₜ UniversalPullback g where
  toEquiv := Equiv.ofBijective _ (projectGraph_bijective f g h)
  continuous_toFun := continuous_projectGraph
  continuous_invFun := continuous_inverseProjectGraph h

end Continuity


private theorem projectTo_self {n : ℕ} (u : UniversalTotal n) :
    projectTo u (universalProjection n u) = u := by
  obtain ⟨⟨A, v⟩, h⟩ := (isQuotientMap_evalFrame n).surjective u
  rw [← h, projection_evalFrame, projectTo_eval, crossGram_self, Matrix.one_mulVec]

private theorem projectGraph_linear {X : Type} [TopologicalSpace X] {n : ℕ}
    (f g : C(X, BO n)) (p q r : UniversalPullback f) (a : ℝ)
    (hpq : p.val.1 = q.val.1) (hpr : p.val.1 = r.val.1)
    (h : universalVector n r.val.2 = a • universalVector n p.val.2 + universalVector n q.val.2) :
    universalVector n (projectGraph f g r).val.2 =
      a • universalVector n (projectGraph f g p).val.2 +
        universalVector n (projectGraph f g q).val.2 := by
  let x := p.val.1
  let A := frameOver (f x)
  let B := frameOver (g x)
  have hA : span n A = f x := span_frameOver _
  have hB : span n B = g x := span_frameOver _
  have coords (z : UniversalPullback f) (hz : x = z.val.1) :
      ∃ v, framedPoint x A hA v = z := by
    obtain ⟨v, hv⟩ := exists_framedPoint z A (hz ▸ hA)
    refine ⟨v, ?_⟩
    apply Subtype.ext
    have hv' := congrArg (fun p : UniversalPullback f => p.val.2) hv
    exact Prod.ext hz hv'
  obtain ⟨v, hv⟩ := coords p rfl
  obtain ⟨w, hw⟩ := coords q hpq
  obtain ⟨z, hz⟩ := coords r hpr
  rw [← hv, ← hw, ← hz] at h ⊢
  simp only [projectGraph_framedPoint f g _ _ _ _ hB]
  change universalVector n (evalFrame (A, z)) =
    a • universalVector n (evalFrame (A, v)) + universalVector n (evalFrame (A, w)) at h
  have he : z = a • v + w := universalVector_eval_injective A (by
    change universalVector n (evalFrame (A, z)) = universalVector n (evalFrame (A, a • v + w))
    rw [(linear_evalFrame A).map_add, (linear_evalFrame A).map_smul]
    exact h)
  change universalVector n (evalFrame (B, crossGram B A *ᵥ z)) =
    a • universalVector n (evalFrame (B, crossGram B A *ᵥ v)) +
      universalVector n (evalFrame (B, crossGram B A *ᵥ w))
  rw [he, Matrix.mulVec_add, Matrix.mulVec_smul, (linear_evalFrame B).map_add,
    (linear_evalFrame B).map_smul]

section Mesh

variable {X : Type} [TopologicalSpace X] {n : ℕ}
variable (H : C(I × X, BO n))

private def timeDistance (p : I × I) : ℝ := |p.1.val - p.2.val|

private theorem continuous_timeDistance : Continuous timeDistance :=
  ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd)).abs

private def timeWeight (x : X) (p : I × I) : ℝ :=
  projectionWeight (H (p.1, x)) (H (p.2, x))

private theorem continuous_timeWeight : Continuous (Function.uncurry (timeWeight H)) := by
  let left (p : X × (I × I)) : I × X := (p.2.1, p.1)
  let right (p : X × (I × I)) : I × X := (p.2.2, p.1)
  have hl : Continuous left := (continuous_fst.comp continuous_snd).prodMk continuous_fst
  have hr : Continuous right := (continuous_snd.comp continuous_snd).prodMk continuous_fst
  have hc : Continuous (fun p : X × (I × I) => (H (left p), H (right p))) :=
    (H.continuous.comp hl).prodMk (H.continuous.comp hr)
  exact Continuous.comp (g := fun q : BO n × BO n => projectionWeight q.1 q.2)
    (f := fun p : X × (I × I) => (H (left p), H (right p)))
    (continuous_projectionWeight n) hc

private theorem continuous_timeWeight_at (x : X) : Continuous (timeWeight H x) := by
  have hc : Continuous (fun p : I × I => (x, p)) := continuous_const.prodMk continuous_id
  exact Continuous.comp (g := Function.uncurry (timeWeight H))
    (f := fun p : I × I => (x, p)) (continuous_timeWeight H) hc

private def nearbyTimes (m : ℕ) : Set (I × I) :=
  {p | timeDistance p ≤ 1 / ((m : ℝ) + 1)}

private theorem compact_nearbyTimes (m : ℕ) : IsCompact (nearbyTimes m) :=
  (isClosed_le continuous_timeDistance continuous_const).isCompact

private theorem nonempty_nearbyTimes (m : ℕ) : (nearbyTimes m).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  change |(0 : I).val - (0 : I).val| ≤ _
  rw [sub_self, abs_zero]
  positivity

private def meshWeight (m : ℕ) : C(X, ℝ) :=
  ⟨fun x => sInf (timeWeight H x '' nearbyTimes m),
    (compact_nearbyTimes m).continuous_sInf (continuous_timeWeight H)⟩

private theorem exists_meshWeight_ne_zero (x : X) : ∃ m, meshWeight H m x ≠ 0 := by
  have hw := continuous_timeWeight_at H x
  let bad := {p : I × I | timeWeight H x p = 0}
  have hc : IsCompact bad := (isClosed_eq hw continuous_const).isCompact
  have hd : ∀ p ∈ bad, 0 < timeDistance p := by
    intro p hp
    apply abs_pos.mpr
    intro he
    have ht : p.1 = p.2 := Subtype.ext (sub_eq_zero.mp he)
    change projectionWeight (H (p.1, x)) (H (p.2, x)) = 0 at hp
    rw [ht, projectionWeight_diag] at hp
    exact one_ne_zero hp
  have hm : ∃ m, ∀ p ∈ nearbyTimes m, p ∉ bad := by
    by_cases hb : bad.Nonempty
    · obtain ⟨p, hp, _, hmin⟩ := hc.exists_sInf_image_eq_and_le hb
        continuous_timeDistance.continuousOn
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hd p hp)
      exact ⟨m, fun q hq hbad => (not_le_of_gt (hmin q hbad |>.trans_lt' hm)) hq⟩
    · exact ⟨0, fun p _ hp => hb ⟨p, hp⟩⟩
  obtain ⟨m, hm⟩ := hm
  obtain ⟨p, hp, he, _⟩ := (compact_nearbyTimes m).exists_sInf_image_eq_and_le
    (nonempty_nearbyTimes m) hw.continuousOn
  refine ⟨m, ?_⟩
  change sInf (timeWeight H x '' nearbyTimes m) ≠ 0
  rw [he]
  exact hm p hp

private theorem close_of_meshWeight {m : ℕ} {x : X} (h : meshWeight H m x ≠ 0)
    {p : I × I} (hp : p ∈ nearbyTimes m) : timeWeight H x p ≠ 0 := by
  have hw := continuous_timeWeight_at H x
  have hK := (compact_nearbyTimes m).image hw
  have hnonneg : ∀ q, 0 ≤ timeWeight H x q := fun q => sq_nonneg _
  have h0 : 0 ≤ meshWeight H m x :=
    le_csInf ((nonempty_nearbyTimes m).image _) (by rintro _ ⟨q, _, rfl⟩; exact hnonneg q)
  have hle : meshWeight H m x ≤ timeWeight H x p := csInf_le hK.bddBelow ⟨p, hp, rfl⟩
  exact ne_of_gt ((lt_of_le_of_ne h0 (Ne.symm h)).trans_le hle)

private theorem exists_continuous_mesh :
    ∃ s : C(X, ℝ), (∀ x, 0 < s x) ∧
      ∀ x p, timeDistance p ≤ 1 / s x → timeWeight H x p ≠ 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := partitionOfUnity_nonzeroLoci (meshWeight H) (exists_meshWeight_ne_zero H)
  let c (i : ℕ) : ℝ := ((Nat.unpair i).1 : ℝ) + 1
  let s : C(X, ℝ) := ⟨fun x => ∑ᶠ i, ρ i x • c i,
    ρ.continuous_finsum_smul (fun _ _ _ => continuousAt_const)⟩
  have bound (x : X) : ∃ m : ℕ, meshWeight H m x ≠ 0 ∧ (m : ℝ) + 1 ≤ s x := by
    have hn : (ρ.finsupport x).Nonempty := by
      obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
      exact ⟨i, (ρ.mem_finsupport x).2 (ne_of_gt hi)⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (ρ.finsupport x)
      (fun i => (Nat.unpair i).1) hn
    refine ⟨(Nat.unpair i).1, hρ i (subset_closure ((ρ.mem_finsupport x).1 hi)), ?_⟩
    change c i ≤ ∑ᶠ j, ρ j x • c j
    rw [finsum_eq_sum_of_support_subset _ (s := ρ.finsupport x) ?_]
    · calc
        c i = (∑ j ∈ ρ.finsupport x, ρ j x) * c i := by rw [ρ.sum_finsupport (mem_univ x), one_mul]
        _ = ∑ j ∈ ρ.finsupport x, ρ j x * c i := Finset.sum_mul _ _ _
        _ ≤ ∑ j ∈ ρ.finsupport x, ρ j x • c j := by
          apply Finset.sum_le_sum
          intro j hj
          apply mul_le_mul_of_nonneg_left _ (ρ.nonneg j x)
          exact add_le_add_left (Nat.cast_le.mpr (hmin j hj)) 1
    · intro j hj
      apply (ρ.mem_finsupport x).2
      exact fun hz => hj (by simp [hz])
  refine ⟨s, ?_, ?_⟩
  · intro x
    obtain ⟨m, _, hm⟩ := bound x
    exact (by positivity : (0 : ℝ) < (m : ℝ) + 1).trans_le hm
  · intro x p hp
    obtain ⟨m, hm, hms⟩ := bound x
    exact close_of_meshWeight H hm (hp.trans (one_div_le_one_div_of_le (by positivity) hms))

end Mesh


section Stabilization

variable {X : Type} [TopologicalSpace X] {n : ℕ} (b : ℕ → C(X, BO n))
variable (hb : ∀ k x, projectionWeight (b k x) (b (k + 1) x) ≠ 0)

private def chainHomeomorph (k : ℕ) : UniversalPullback (b 0) ≃ₜ UniversalPullback (b k) :=
  match k with
  | 0 => Homeomorph.refl _
  | k + 1 => (chainHomeomorph k).trans (projectionHomeomorph (hb k))

private theorem chainHomeomorph_base (k : ℕ) (p : UniversalPullback (b 0)) :
    (chainHomeomorph b hb k p).val.1 = p.val.1 := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

private theorem chainHomeomorph_linear (k : ℕ) (p q r : UniversalPullback (b 0)) (a : ℝ)
    (hpq : p.val.1 = q.val.1) (hpr : p.val.1 = r.val.1)
    (h : universalVector n r.val.2 = a • universalVector n p.val.2 + universalVector n q.val.2) :
    universalVector n (chainHomeomorph b hb k r).val.2 =
      a • universalVector n (chainHomeomorph b hb k p).val.2 +
        universalVector n (chainHomeomorph b hb k q).val.2 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact projectGraph_linear (b k) (b (k + 1)) _ _ _ a
      ((chainHomeomorph_base b hb k p).trans (hpq.trans (chainHomeomorph_base b hb k q).symm))
      ((chainHomeomorph_base b hb k p).trans (hpr.trans (chainHomeomorph_base b hb k r).symm))
      ih

variable (g : C(X, BO n))

private def StationaryAt (x : X) (k : ℕ) : Prop :=
  ∀ j, k ≤ j → b j x = g x

private theorem chainHomeomorph_stationary (p : UniversalPullback (b 0)) {k l : ℕ} (hkl : k ≤ l)
    (h : StationaryAt b g p.val.1 k) :
    (chainHomeomorph b hb l p).val = (chainHomeomorph b hb k p).val := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hle ih =>
    let q := chainHomeomorph b hb l p
    have hx : q.val.1 = p.val.1 := chainHomeomorph_base b hb l p
    have he : b (l + 1) q.val.1 = universalProjection n q.val.2 := by
      rw [q.property, hx, h _ hle, h _ (Nat.le_succ_of_le hle)]
    change (q.val.1, projectTo q.val.2 (b (l + 1) q.val.1)) = _
    rw [he, projectTo_self]
    exact ih

private theorem chainHomeomorph_agrees (p : UniversalPullback (b 0)) {k l : ℕ}
    (hk : StationaryAt b g p.val.1 k) (hl : StationaryAt b g p.val.1 l) :
    (chainHomeomorph b hb k p).val = (chainHomeomorph b hb l p).val :=
  (chainHomeomorph_stationary b hb g p (le_max_left k l) hk).symm.trans
    (chainHomeomorph_stationary b hb g p (le_max_right k l) hl)

include hb in
open Filter in
private theorem isomorphicPullbacks_of_stationary
    (hloc : ∀ x, ∃ k, ∀ᶠ y in 𝓝 x, StationaryAt b g y k) :
    IsomorphicPullbacks (b 0) g := by
  have hcut (x : X) : ∃ k, StationaryAt b g x k :=
    let ⟨k, hk⟩ := hloc x
    ⟨k, mem_of_mem_nhds hk⟩
  let cut (x : X) := (hcut x).choose
  let Fk := chainHomeomorph b hb
  let F (p : UniversalPullback (b 0)) : UniversalPullback g :=
    ⟨(Fk (cut p.val.1) p).val, by
      rw [(Fk (cut p.val.1) p).property, chainHomeomorph_base]
      exact (hcut p.val.1).choose_spec _ le_rfl⟩
  have hbase (p : UniversalPullback (b 0)) : (F p).val.1 = p.val.1 :=
    chainHomeomorph_base b hb _ _
  have hF (p : UniversalPullback (b 0)) (k : ℕ) (hk : StationaryAt b g p.val.1 k) :
      (F p).val = (Fk k p).val :=
    chainHomeomorph_agrees b hb g p (hcut p.val.1).choose_spec hk
  have hbij : Bijective F := by
    constructor
    · intro p q hpq
      have hx := (hbase p).symm.trans ((congrArg (fun z => z.val.1) hpq).trans (hbase q))
      apply (Fk (cut p.val.1)).injective
      apply Subtype.ext
      exact (hF p _ (hcut p.val.1).choose_spec).symm.trans
        ((congrArg Subtype.val hpq).trans (hF q _ (hx ▸ (hcut p.val.1).choose_spec)))
    · intro q
      let k := cut q.val.1
      have hk := (hcut q.val.1).choose_spec
      let q' : UniversalPullback (b k) := ⟨q.val, q.property.trans (hk k le_rfl).symm⟩
      let p := (Fk k).symm q'
      have hp : Fk k p = q' := (Fk k).apply_symm_apply q'
      have hx : p.val.1 = q.val.1 :=
        (chainHomeomorph_base b hb k p).symm.trans (congrArg (fun z => z.val.1) hp)
      refine ⟨p, Subtype.ext ?_⟩
      rw [hF p k (hx.symm ▸ hk), hp]
  let e := Equiv.ofBijective F hbij
  have hproj (f : C(X, BO n)) : Continuous (fun p : UniversalPullback f => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hcont : Continuous F := by
    suffices hc : Continuous (fun p => (F p).val) from hc.subtype_mk _
    apply continuous_iff_continuousAt.2
    intro p
    obtain ⟨k, hk⟩ := hloc p.val.1
    apply (continuous_subtype_val.comp (Fk k).continuous).continuousAt.congr_of_eventuallyEq
    exact ((hproj (b 0)).continuousAt.eventually hk).mono fun q hq => hF q k hq
  have hinv : Continuous e.symm := by
    apply continuous_iff_continuousAt.2
    intro q
    obtain ⟨k, hk⟩ := hloc q.val.1
    let V := {z : UniversalPullback g | StationaryAt b g z.val.1 k}
    have hV : V ∈ 𝓝 q := (hproj g).continuousAt.eventually hk
    have hc : Continuous (fun z : V =>
        (Fk k).symm (⟨z.val.val, z.val.property.trans (z.property k le_rfl).symm⟩ :
          UniversalPullback (b k))) :=
      (Fk k).symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have he (z : V) : e.symm z.val =
        (Fk k).symm (⟨z.val.val, z.val.property.trans (z.property k le_rfl).symm⟩ :
          UniversalPullback (b k)) := by
      let p := e.symm z.val
      have hp : F p = z.val := e.apply_symm_apply z.val
      have hx : p.val.1 = z.val.val.1 :=
        (hbase p).symm.trans (congrArg (fun u => u.val.1) hp)
      apply (Fk k).injective
      rw [(Fk k).apply_symm_apply]
      apply Subtype.ext
      exact (hF p k (hx.symm ▸ z.property)).symm.trans (congrArg Subtype.val hp)
    exact ((continuousOn_iff_continuous_domRestrict.mpr (hc.congr (fun z => (he z).symm)))
      q (mem_of_mem_nhds hV)).continuousAt hV
  refine ⟨⟨e, hcont, hinv⟩, hbase, ?_⟩
  intro p q r a hpq hpr hr
  let k := cut p.val.1
  have hk : StationaryAt b g p.val.1 k := (hcut p.val.1).choose_spec
  change universalVector n (F r).val.2 =
      a • universalVector n (F p).val.2 + universalVector n (F q).val.2
  rw [hF p k hk, hF q k (hpq ▸ hk), hF r k (hpr ▸ hk)]
  exact chainHomeomorph_linear b hb k p q r a hpq hpr hr

end Stabilization

section Homotopy

variable {X : Type} [TopologicalSpace X] {n : ℕ} {f g : C(X, BO n)}

private def meshTime (s : C(X, ℝ)) (hs : ∀ x, 0 < s x) (k : ℕ) : C(X, I) :=
  ⟨fun x => ⟨min 1 ((k : ℝ) / s x),
    le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) (hs x).le), min_le_left _ _⟩,
    (continuous_const.min (continuous_const.div s.continuous (fun x => (hs x).ne'))).subtype_mk _⟩

private theorem meshTime_gap (s : C(X, ℝ)) (hs : ∀ x, 0 < s x) (k : ℕ) (x : X) :
    timeDistance (meshTime s hs k x, meshTime s hs (k + 1) x) ≤ 1 / s x := by
  change |min 1 ((k : ℝ) / s x) - min 1 (((k + 1 : ℕ) : ℝ) / s x)| ≤ _
  rw [Nat.cast_succ, add_div]
  have hn : 0 ≤ 1 / s x := div_nonneg zero_le_one (hs x).le
  rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_left 1 (le_add_of_nonneg_right hn)))]
  by_cases h : 1 ≤ (k : ℝ) / s x
  · rw [min_eq_left h, min_eq_left (h.trans (le_add_of_nonneg_right hn)), sub_self, neg_zero]
    exact hn
  · rw [min_eq_right (le_of_not_ge h)]
    linarith [min_le_right 1 ((k : ℝ) / s x + 1 / s x)]

set_option maxHeartbeats 600000 in
/-- Homotopic maps into the projector Grassmannian have fiber-linearly isomorphic
tautological pullbacks over any topological base. -/
theorem isomorphicPullbacks_of_homotopic (h : f.Homotopic g) : IsomorphicPullbacks f g := by
  obtain ⟨H⟩ := h
  obtain ⟨s, hs, hmesh⟩ := exists_continuous_mesh H.toContinuousMap
  let b (k : ℕ) : C(X, BO n) := H.toContinuousMap.comp ((meshTime s hs k).prodMk (ContinuousMap.id X))
  have h0 : b 0 = f := by
    ext x
    have ht : meshTime s hs 0 x = 0 := Subtype.ext (by simp [meshTime])
    change H (meshTime s hs 0 x, x) = _
    rw [ht, H.apply_zero]
  rw [← h0]
  have hb (k : ℕ) (x : X) : projectionWeight (b k x) (b (k + 1) x) ≠ 0 :=
    hmesh x (meshTime s hs k x, meshTime s hs (k + 1) x) (meshTime_gap s hs k x)
  apply isomorphicPullbacks_of_stationary b hb g
  intro x
  obtain ⟨k, hk⟩ := exists_nat_gt (s x)
  have hkopen : IsOpen {y : X | s y < (k : ℝ)} := isOpen_lt s.continuous continuous_const
  refine ⟨k, Filter.mem_of_superset (hkopen.mem_nhds hk) ?_⟩
  intro y hy j hj
  have hy' : s y < (k : ℝ) := hy
  have hle : s y ≤ (j : ℝ) := hy'.le.trans (Nat.cast_le.mpr hj)
  have ht : meshTime s hs j y = 1 :=
    Subtype.ext (min_eq_left ((le_div_iff₀ (hs y)).2 (by simpa using hle)))
  change H (meshTime s hs j y, y) = _
  rw [ht, H.apply_one]

end Homotopy

theorem homotopicPullbacksProof :
    Specs.JointGeometry.GEO13_UniversalClassifying_PullbackHomotopy.homotopicPullbacksType := by
  intro n X _ _ _ f g h
  exact isomorphicPullbacks_of_homotopic h

end
end JointGeometry.UniversalClassifying
