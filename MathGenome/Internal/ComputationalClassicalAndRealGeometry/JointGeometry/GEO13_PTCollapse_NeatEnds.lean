import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PTCollapse_NeatEnds
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeEmbedding
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.PTCollapse.NeatEnds

open JointGeometry.PTCollapse.Specs JointGeometry.Smooth
open JointGeometry.PTCollapse.NeatEnds.Specs
open SmoothManifolds.ModelData (Euclidean)
open Set Topology

noncomputable section

variable {d n : ℕ}

open SmoothManifolds (ModelKind manifoldContDiffAt_comp manifoldContDiffAt_congr
  manifoldContDiff_of_le)
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.MapClassData (IsImmersion IsImmersionAt)
open SmoothManifolds.FiniteRegularity (chartDerivative_comp)
open SmoothManifolds.FiniteRegularityData (chartDerivative)
open SmoothManifolds.CollarData (SmoothCollar CollarTime)
open _root_.Specs.JointGeometry.GEO13_Bordism (onePiece disjointUnion HasBordism)
open scoped ContDiff
open Filter

open private onePieceHomeomorph boundaryEndsHomeomorph leftEndParam leftEndParam_embedding
  leftEnd_parametrization_smooth leftEndParam_inverse_smooth swapEnds leftEndMap_swap
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

private theorem smoothAt_of_local_parametrization {q : ℕ} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : Manifold d .euclidean X} {B : Manifold d .euclidean Y}
    {T : Manifold q .euclidean (Euclidean q)}
    {p : X → Y} (hp : IsOpenEmbedding p) (x : X)
    (hinv : ∀ [Nonempty X], SmoothManifolds.MapData.ManifoldSmoothAt B.smoothStructure.val
      A.smoothStructure.val (hp.toOpenPartialHomeomorph p).symm (p x))
    {j : Y → Euclidean q} {k : X → Euclidean q} (hk : IsSmoothMap A T k)
    (h : ∀ u, j (p u) = k u) :
    SmoothManifolds.MapData.ManifoldSmoothAt B.smoothStructure.val T.smoothStructure.val j (p x) := by
  let : Nonempty X := ⟨x⟩
  let e := hp.toOpenPartialHomeomorph p
  have hx : p x ∈ e.target := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self x
  apply manifoldContDiffAt_congr
    (manifoldContDiffAt_comp A.smoothStructure.property.1.1 hinv (hk (e.symm (p x))))
  filter_upwards [e.open_target.mem_nhds hx] with y hy
  change k (e.symm y) = j y
  rw [← h]
  exact congrArg j (e.right_inv hy)

private theorem immersionAt_of_same_dim_comp {q : ℕ} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : Manifold d .euclidean X} {B : Manifold d .euclidean Y}
    {T : Manifold q .euclidean (Euclidean q)} {p : X → Y} {j : Y → Euclidean q}
    {k : X → Euclidean q} (hp : IsSmoothMap A B p) (hj : IsSmoothMap B T j)
    (hk : IsSmoothMap A T k) (hi : IsImmersion A T k) (h : j ∘ p = k) (x : X) :
    IsImmersionAt B T j (p x) := by
  obtain ⟨a, ha, hxa⟩ := A.smoothStructure.property.1.1 x
  obtain ⟨b, hb, hxb⟩ := B.smoothStructure.property.1.1 (p x)
  obtain ⟨c, hc, hxc⟩ := T.smoothStructure.property.1.1 (j (p x))
  have hxc' : k x ∈ c.source := h ▸ hxc
  have hj1 := manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ j le_top hj
  have hk1 := manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ k le_top hk
  apply (SmoothManifolds.MapClasses.chart_invariants B T j hj1 (p x) b c hb hc hxb hxc).2.1.mpr
  have hJ := (SmoothManifolds.MapClasses.chart_invariants A T k hk1 x a c ha hc hxa hxc').2.1.mp (hi x)
  rw [← h, chartDerivative_comp ⊤ le_top a b c p j x hxa (hp x).1
    ((hp x).2 a ha b hb hxa hxb) ((hj (p x)).2 b hb c hc hxb hxc)] at hJ
  have hiP : Function.Injective (chartDerivative a b p x) :=
    fun _ _ hEq => hJ (congrArg (chartDerivative b c j (p x)) hEq)
  have hsP : Function.Surjective (chartDerivative a b p x) :=
    (chartDerivative a b p x).toLinearMap.injective_iff_surjective.mp hiP
  intro y z hyz
  obtain ⟨y', rfl⟩ := hsP y
  obtain ⟨z', rfl⟩ := hsP z
  exact congrArg (chartDerivative a b p x) (hJ hyz)

/-- The same standard-coordinate smooth embedding can be read in any ambient
atlas containing the standard chart. -/
private theorem embedding_change_standard {q : ℕ} {X : Type} [TopologicalSpace X]
    {A : Manifold d .euclidean X} {T T' : Manifold q .euclidean (Euclidean q)}
    (hT : euclideanChart q ∈ T.smoothStructure.val) (hT' : euclideanChart q ∈ T'.smoothStructure.val)
    {j : X → Euclidean q} (hj : IsSmoothEmbedding A T j) : IsSmoothEmbedding A T' j := by
  have hs : IsSmoothMap A T' j := by
    intro p
    obtain ⟨e, he, hp⟩ := A.smoothStructure.property.1.1 p
    exact (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      A.smoothStructure.property.1 T'.smoothStructure.property.1 j p).mpr
      ⟨(hj.1 p).1, e, he, euclideanChart q, hT', hp, mem_univ _,
        (hj.1 p).2 e he (euclideanChart q) hT hp (mem_univ _)⟩
  refine ⟨hs, hj.2.1, ?_, hj.2.2.2⟩
  intro p
  obtain ⟨e, he, hp⟩ := A.smoothStructure.property.1.1 p
  have hs1 := manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ j le_top hs
  have hj1 := manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ j le_top hj.1
  have hi (R : Manifold q .euclidean (Euclidean q)) (hR : euclideanChart q ∈ R.smoothStructure.val)
      (h : SmoothManifolds.MapData.ManifoldContDiff 1 A.smoothStructure.val R.smoothStructure.val j) :=
    (SmoothManifolds.MapClasses.chart_invariants A R j h p e (euclideanChart q) he hR hp (mem_univ _)).2.1
  exact (hi T' hT' hs1).mpr ((hi T hT hj1).mp (hj.2.2.1 p))

private def endHorizontal {X Y : Type} {q : ℕ} (f : X → Euclidean q)
    (g : Y → Euclidean q) : X ⊕ Y → Euclidean q := Sum.elim f g

private def endLabel {X Y : Type} : X ⊕ Y → Bool := Sum.elim (fun _ => false) (fun _ => true)

private theorem regularEndPresentation {a : ModelKind} {W : Type} [TopologicalSpace W]
    {S : Manifold (d + 1) a W} (B : Manifold d .euclidean (boundary S))
    (E F : Embedded d n)
    (f : (onePiece B).Diffeomorph (disjointUnion (onePiece E.manifold) (onePiece F.manifold))) :
    ∃ H : E.carrier ⊕ F.carrier ≃ₜ boundary S,
      IsSmoothMap B E.ambient (endHorizontal Subtype.val Subtype.val ∘ H.symm) ∧
      IsImmersion B E.ambient (endHorizontal Subtype.val Subtype.val ∘ H.symm) ∧
      IsSmoothEnd E.manifold B (H ∘ Sum.inl) ∧
      IsSmoothEnd F.manifold B (H ∘ Sum.inr) ∧
      Continuous (endLabel ∘ H.symm) ∧
      ∀ x y, endLabel (H.symm x) = endLabel (H.symm y) →
        endHorizontal Subtype.val Subtype.val (H.symm x) =
          endHorizontal Subtype.val Subtype.val (H.symm y) → x = y := by
  let H' : (onePiece E.manifold).Carrier ⊕ (onePiece F.manifold).Carrier ≃ₜ boundary S :=
    boundaryEndsHomeomorph f
  let H := ((onePieceHomeomorph E.manifold).symm.sumCongr
    (onePieceHomeomorph F.manifold).symm).trans H'
  let j := endHorizontal (Subtype.val : E.carrier → _) (Subtype.val : F.carrier → _) ∘ H.symm
  have h₀ (x : E.carrier) : H (.inl x) = leftEndParam f x := rfl
  have h₁ (x : F.carrier) : H (.inr x) = leftEndParam (swapEnds f) x :=
    (leftEndMap_swap f ((onePieceHomeomorph F.manifold).symm x)).symm
  have he (x : E.carrier) : j (leftEndParam f x) = x.val := by
    rw [← h₀]
    change endHorizontal Subtype.val Subtype.val (H.symm (H (.inl x))) = _
    rw [H.symm_apply_apply]; rfl
  have hf (x : F.carrier) : j (leftEndParam (swapEnds f) x) = x.val := by
    rw [← h₁]
    change endHorizontal Subtype.val Subtype.val (H.symm (H (.inr x))) = _
    rw [H.symm_apply_apply]; rfl
  have hF := embedding_change_standard F.standard E.standard F.embedding
  have hj : IsSmoothMap B E.ambient j := by
    intro p
    obtain ⟨x | x, rfl⟩ := H.surjective p
    · rw [h₀]
      exact smoothAt_of_local_parametrization (leftEndParam_embedding f) x
        (leftEndParam_inverse_smooth f x) E.embedding.1 he
    · rw [h₁]
      exact smoothAt_of_local_parametrization (leftEndParam_embedding (swapEnds f)) x
        (leftEndParam_inverse_smooth (swapEnds f) x) hF.1 hf
  refine ⟨H, hj, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨x | x, rfl⟩ := H.surjective p
    · rw [h₀]
      exact immersionAt_of_same_dim_comp (leftEnd_parametrization_smooth f) hj
        E.embedding.1 E.embedding.2.2.1 (funext he) x
    · rw [h₁]
      exact immersionAt_of_same_dim_comp (leftEnd_parametrization_smooth (swapEnds f)) hj
        hF.1 hF.2.2.1 (funext hf) x
  · have heq : H ∘ Sum.inl = leftEndParam f := funext h₀
    have hclosed : IsClosed (range (H ∘ Sum.inl)) :=
      (H.isClosedEmbedding.comp IsClosedEmbedding.inl).isClosed_range
    rw [heq] at hclosed ⊢
    refine ⟨leftEndParam_embedding f, hclosed, leftEnd_parametrization_smooth f,
      ?_⟩
    intro x
    let : Nonempty E.carrier := ⟨x⟩
    exact leftEndParam_inverse_smooth f x
  · have heq : H ∘ Sum.inr = leftEndParam (swapEnds f) := funext h₁
    have hclosed : IsClosed (range (H ∘ Sum.inr)) :=
      (H.isClosedEmbedding.comp IsClosedEmbedding.inr).isClosed_range
    rw [heq] at hclosed ⊢
    refine ⟨leftEndParam_embedding (swapEnds f), hclosed,
      leftEnd_parametrization_smooth (swapEnds f),
      ?_⟩
    intro x
    let : Nonempty F.carrier := ⟨x⟩
    exact leftEndParam_inverse_smooth (swapEnds f) x
  · exact (continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩).comp H.symm.continuous
  · intro x y
    obtain ⟨u | u, rfl⟩ := H.surjective x <;> obtain ⟨v | v, rfl⟩ := H.surjective y
    all_goals simp only [H.symm_apply_apply, endLabel, Sum.elim_inl, Sum.elim_inr, endHorizontal]
    · exact fun _ h => congrArg (H ∘ Sum.inl) (Subtype.ext h)
    · intro h; cases h
    · intro h; cases h
    · exact fun _ h => congrArg (H ∘ Sum.inr) (Subtype.ext h)

/-- A compact smooth bordism with given equal-ambient-dimension embedded ends
admits a slab embedding with exactly those ends, padded in horizontal coordinates. -/
theorem neat_bordism_of_embedded_ends : neatBordismOfEmbeddedEndsType := by
  intro d n E F hb
  obtain ⟨W, t, a, S, hc, B, _, hB, ⟨f⟩⟩ := hb
  let : TopologicalSpace W := t
  let : CompactSpace W := hc
  obtain ⟨H, hsm, him, hleft, hright, hside, hinj⟩ := regularEndPresentation B E F f
  have hB' : HasInducedBoundaryCharts (d + 1) S
      (B : Manifold ((d + 1) - 1) .euclidean (boundary S)) := hB
  obtain ⟨k, T, c, ε, j, hT, hj, hε, hε', hjI, h₀, h₁, hcollar⟩ :=
    JointGeometry.RelativeEmbedding.bordismEmbedding S B hB' E.ambient E.standard _ _ hsm him hside hinj
  refine ⟨W, t, a, S, hc, B, H, k, T, c, ε, j, hB, hT, hj, hε, hε', hjI,
    ?_, ?_, ?_, ?_, hleft, hright⟩
  · intro p
    rw [h₀ p]
    constructor
    · rintro ⟨b, rfl, h⟩
      obtain ⟨x | x, rfl⟩ := H.surjective b
      · exact ⟨x, rfl⟩
      · simp [endLabel] at h
    · rintro ⟨x, rfl⟩
      exact ⟨H (.inl x), rfl, by simp [endLabel]⟩
  · intro p
    rw [h₁ p]
    constructor
    · rintro ⟨b, rfl, h⟩
      obtain ⟨x | x, rfl⟩ := H.surjective b
      · simp [endLabel] at h
      · exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨H (.inr x), rfl, by simp [endLabel]⟩
  · intro x u hu
    simpa [endLabel, endHorizontal] using hcollar (H (.inl x)) u hu
  · intro x u hu
    simpa [endLabel, endHorizontal] using hcollar (H (.inr x)) u hu

end

end JointGeometry.PTCollapse.NeatEnds
