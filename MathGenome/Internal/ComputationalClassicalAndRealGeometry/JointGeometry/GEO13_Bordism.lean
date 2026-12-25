import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Smooth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Bordism
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Closed representatives and geometric witnesses for unoriented bordism. -/

namespace JointGeometry.Bordism

open Smooth Set Topology
open scoped ContDiff
open SmoothManifolds
open Specs.JointGeometry.GEO13_Bordism
open private fromPieces getPiece ClosedPiece.toPiece from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Bordism

universe u

abbrev Representative : representativeType := representativeValue

abbrev Representative.manifold {d : ℕ} (A : Representative d) : FiniteManifold.{0} :=
  manifoldValue A

abbrev onePiece : onePieceType.{u} := onePieceValue

abbrev disjointUnion : disjointUnionType.{u} := disjointUnionValue

abbrev HasBordism : hasBordismType.{u} := hasBordismValue

abbrev Bordant : bordantType := bordantValue

def empty : emptyType := emptyValue

def sum : sumType := sumValue

theorem manifoldClosed : manifoldClosedType := by
  intro d A
  exact (finiteManifoldClosed _).2 fun i => (A.piece i).closed

theorem sumManifold : sumManifoldType := by
  intro d A B
  change fromPieces (A.count + B.count) (fun i =>
    ClosedPiece.toPiece (Fin.addCases A.piece B.piece i)) =
      fromPieces (A.count + B.count)
        (Fin.addCases (fun i => ClosedPiece.toPiece (A.piece i)) (fun j => ClosedPiece.toPiece (B.piece j)))
  congr 1
  funext i
  induction i using Fin.addCases with
  | left j => simp only [Fin.addCases_left]
  | right j => simp only [Fin.addCases_right]

theorem emptyManifold : emptyManifoldType := by
  intro d
  exact ⟨fun x => x.1.elim0⟩

/-- The basic open sets of a countable basis separate points of a Hausdorff space. -/
private theorem exists_pointCode (X : Type u) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] : ∃ code : X → Set ℕ, Function.Injective code := by
  let 𝓑 := TopologicalSpace.countableBasis X
  let code (x : X) : Set ℕ :=
    {n | ∃ U : 𝓑, Encodable.encode U = n ∧ x ∈ U.val}
  refine ⟨code, ?_⟩
  intro x y hxy
  by_contra hne
  obtain ⟨V, hV, hxV, hsub⟩ :=
    (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open
      (u := {y}ᶜ) (by simpa using hne) isClosed_singleton.isOpen_compl
  let U : 𝓑 := ⟨V, hV⟩
  have hx : Encodable.encode U ∈ code x := ⟨U, rfl, hxV⟩
  rw [hxy] at hx
  obtain ⟨U', heq, hy⟩ := hx
  have hU : U' = U := Encodable.encode_injective heq
  subst U'
  exact (hsub hy) rfl

theorem represents : representsType.{u} := by
  intro d k M _ S hS
  let : T2Space M := S.topologicalManifold.hausdorff
  let : SecondCountableTopology M := S.topologicalManifold.secondCountable
  let : CompactSpace M := hS.1
  obtain ⟨E, e, he⟩ := closedEuclidean S hS
  obtain ⟨code, hc⟩ := exists_pointCode M
  let f := Equiv.ofInjective code hc
  let : TopologicalSpace (range code) := TopologicalSpace.induced f.symm inferInstance
  let h : M ≃ₜ range code := {
    toEquiv := f
    continuous_toFun := continuous_induced_rng.mpr (by
      change Continuous (f.symm ∘ f)
      rw [f.symm_comp_self]
      exact continuous_id)
    continuous_invFun := continuous_induced_dom }
  let : T2Space (range code) := h.symm.isEmbedding.t2Space
  let : SecondCountableTopology (range code) := h.symm.secondCountableTopology
  let : CompactSpace (range code) := h.compactSpace
  let A := transportAtlas h E.smoothStructure.val
  have hA : IsContDiffAtlas ⊤ A :=
    transportAtlas_isContDiffAtlas ⊤ _ h E.smoothStructure.property.1
  let T : Manifold d .euclidean (range code) :=
    ⟨⟨inferInstance, inferInstance, A, hA.1⟩,
      ⟨maximalExtension ⊤ A, maximalExtension_isMaximal hA⟩⟩
  have hT : IsClosedManifold T := ⟨inferInstance, intrinsicBoundary_euclidean T⟩
  let P : Representative d := ⟨1, fun _ => ⟨range code, inferInstance, .euclidean, T, hT⟩⟩
  obtain ⟨hf, hg⟩ := transportAtlas_maps ⊤ _ h E.smoothStructure.property.1
  have heMax : maximalExtension ⊤ E.smoothStructure.val = E.smoothStructure.val :=
    E.smoothStructure.property.2 _ (maximalExtension_isContDiffAtlas E.smoothStructure.property.1)
      (subset_maximalExtension E.smoothStructure.property.1)
  have hExtend {g : M → range code} :=
    (manifoldContDiff_maximalExtension_iff ⊤ _ _ E.smoothStructure.property.1 hA g).mpr
  have hExtendInv {g : range code → M} :=
    (manifoldContDiff_maximalExtension_iff ⊤ _ _ hA E.smoothStructure.property.1 g).mpr
  have hx : Smooth.IsSmoothMap E T f := by
    have H := hExtend hf
    rw [heMax] at H
    exact H
  have hy : Smooth.IsSmoothMap T E f.symm := by
    have H := hExtendInv hg
    rw [heMax] at H
    exact H
  have hST : Smooth.IsSmoothMap S T f := by
    have hse := e.contDiff_toFun
    change Smooth.IsSmoothMap S E e.toEquiv at hse
    rw [he] at hse
    exact manifoldContDiff_comp ⊤ _ _ _ E.smoothStructure.property.1.1 _ _ hse hx
  have hTS : Smooth.IsSmoothMap T S f.symm := by
    have hes := e.contDiff_invFun
    change Smooth.IsSmoothMap E S e.toEquiv.symm at hes
    rw [he] at hes
    exact manifoldContDiff_comp ⊤ _ _ _ E.smoothStructure.property.1.1 _ _ hy hes
  refine ⟨P, ⟨⟨Equiv.sigmaCongrRight (fun _ : Fin 1 => f), ?_, ?_⟩⟩⟩
  · intro i x
    exact ⟨i, f, hST x, Filter.EventuallyEq.rfl⟩
  · intro i x
    exact ⟨i, f.symm, hTS x, Filter.EventuallyEq.rfl⟩


/-- The open summands of a representative give an ordinary closed manifold
of dimension `d` on its disjoint-union carrier. -/
theorem realize : realizeType := by
  intro d A
  classical
  let F := A.manifold
  change ∃ T : Manifold d .euclidean F.Carrier,
    IsClosedManifold T ∧ Nonempty (F.Diffeomorph (onePiece T))
  have hF (i : Fin F.count) : IsClosedManifold (F.atlas i) := (A.piece i).closed
  choose E e he using fun i : Fin F.count => closedEuclidean (F.atlas i) (hF i)
  have hForward (i : Fin F.count) : Smooth.IsSmoothMap (F.atlas i) (E i) id := by
    have h := (e i).contDiff_toFun
    change Smooth.IsSmoothMap (F.atlas i) (E i) (e i).toEquiv at h
    rwa [he i] at h
  have hBackward (i : Fin F.count) : Smooth.IsSmoothMap (E i) (F.atlas i) id := by
    have h := (e i).contDiff_invFun
    change Smooth.IsSmoothMap (E i) (F.atlas i) (e i).toEquiv.symm at h
    rwa [he i] at h
  let : Nonempty (ModelData.ModelSpace d .euclidean) := ⟨⟨0, mem_univ _⟩⟩
  let lift (i : Fin F.count) (c : ModelData.ModelChart d .euclidean (F.Piece i)) :=
    c.lift_openEmbedding (IsOpenEmbedding.sigmaMk (i := i))
  let charts : Set (ModelData.ModelChart d .euclidean F.Carrier) :=
    {c | ∃ i, ∃ a ∈ (E i).smoothStructure.val, c = lift i a}
  have mem_lift_iff (i j : Fin F.count)
      (c : ModelData.ModelChart d .euclidean (F.Piece j)) (x : F.Piece i)
      (h : (⟨i, x⟩ : F.Carrier) ∈ (lift j c).source) : i = j := by
    obtain ⟨y, _, hy⟩ := h
    exact (congrArg Sigma.fst hy).symm
  have lift_source (i : Fin F.count)
      (c : ModelData.ModelChart d .euclidean (F.Piece i)) (x : F.Piece i) :
      (⟨i, x⟩ : F.Carrier) ∈ (lift i c).source ↔ x ∈ c.source :=
    ⟨fun ⟨y, hy, hxy⟩ => sigma_mk_injective hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have lift_apply (i : Fin F.count)
      (c : ModelData.ModelChart d .euclidean (F.Piece i)) (x : F.Piece i) :
      lift i c ⟨i, x⟩ = c x :=
    c.lift_openEmbedding_apply IsOpenEmbedding.sigmaMk
  have hc : IsContDiffAtlas ⊤ charts := by
    constructor
    · rintro ⟨i, x⟩
      obtain ⟨c, hc, hx⟩ := (E i).smoothStructure.property.1.1 x
      exact ⟨lift i c, ⟨i, c, hc, rfl⟩, (lift_source i c x).mpr hx⟩
    · rintro _ ⟨i, a, ha, rfl⟩ _ ⟨j, b, hb, rfl⟩
      by_cases hij : i = j
      · subst j
        change SmoothManifolds.AtlasData.ContDiffCompatible ⊤ (lift i a) (lift i b)
        change ModelData.ModelChart d .euclidean (F.Piece i) at a b
        simp only [SmoothManifolds.AtlasData.ContDiffCompatible, lift,
          OpenPartialHomeomorph.lift_openEmbedding_trans]
        exact (E i).smoothStructure.property.1.2 a ha b hb
      · apply contDiffCompatible_of_germs
        · rintro ⟨k, x⟩ hxa hxb
          exact (hij ((mem_lift_iff k i a x hxa).symm.trans (mem_lift_iff k j b x hxb))).elim
        · rintro ⟨k, x⟩ hxb hxa
          exact (hij ((mem_lift_iff k i a x hxa).symm.trans (mem_lift_iff k j b x hxb))).elim
  let T : Manifold d .euclidean F.Carrier :=
    ⟨⟨inferInstance, inferInstance, charts, hc.1⟩,
      ⟨maximalExtension ⊤ charts, maximalExtension_isMaximal hc⟩⟩
  let f : F.Carrier ≃ (onePiece T).Carrier :=
    ⟨fun x => ⟨(0 : Fin 1), x⟩, fun x => x.2, fun _ => rfl, by
      rintro ⟨i, x⟩
      change (⟨(0 : Fin 1), x⟩ : Σ _ : Fin 1, F.Carrier) = ⟨i, x⟩
      rw [Subsingleton.elim (0 : Fin 1) i]⟩
  refine ⟨T, ⟨(manifoldClosed A).1, intrinsicBoundary_euclidean T⟩, ⟨⟨f, ?_, ?_⟩⟩⟩
  · intro i x
    refine ⟨(0 : Fin 1), fun y => ⟨i, y⟩, ?_, Filter.EventuallyEq.rfl⟩
    suffices h : ManifoldContDiff ⊤ (F.atlas i).smoothStructure.val charts
        (fun y => ⟨i, y⟩) by
      have hmax := (F.atlas i).smoothStructure.property
      have heq := hmax.2 _ (maximalExtension_isContDiffAtlas hmax.1)
        (subset_maximalExtension hmax.1)
      have h' := (manifoldContDiff_maximalExtension_iff ⊤ _ _ hmax.1 hc _).mpr h
      rw [heq] at h'
      exact h' x
    intro y
    refine ⟨continuous_sigmaMk.continuousAt, ?_⟩
    rintro a ha _ ⟨j, b, hb, rfl⟩ hya hyb
    have hij := mem_lift_iff i j b y hyb
    subst j
    have hh := (hForward i y).2 a ha b hb hya ((lift_source i b y).mp hyb)
    exact LocalCoordinateExtension.congr hh (Filter.Eventually.of_forall fun z => congrArg Subtype.val (lift_apply i b z).symm)
  · rintro _ ⟨i, x⟩
    let : Nonempty (F.Piece i) := ⟨x⟩
    let hEmb : IsOpenEmbedding (fun y : F.Piece i => (⟨i, y⟩ : F.Carrier)) :=
      IsOpenEmbedding.sigmaMk
    let I := hEmb.toOpenPartialHomeomorph (Sigma.mk i)
    have hIx : I.symm ⟨i, x⟩ = x := hEmb.toOpenPartialHomeomorph_left_inv
    have hRange : (⟨i, x⟩ : F.Carrier) ∈ range (Sigma.mk i) := ⟨x, rfl⟩
    have hTarget : I.target = range (Sigma.mk i) :=
      IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
    have hNear : (fun z => ⟨i, I.symm z⟩) =ᶠ[𝓝 (⟨i, x⟩ : F.Carrier)] id := by
      filter_upwards [hEmb.isOpen_range.mem_nhds hRange] with z hz
      exact I.right_inv (hTarget.symm ▸ hz)
    refine ⟨i, I.symm, ?_, hNear.symm⟩
    have hIcont : ContinuousAt I.symm (⟨i, x⟩ : F.Carrier) :=
      I.continuousAt_symm (hTarget.symm ▸ hRange)
    obtain ⟨a, ha, hxa⟩ := (E i).smoothStructure.property.1.1 x
    obtain ⟨b, hb, hxb⟩ := (F.atlas i).smoothStructure.property.1.1 x
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ T.smoothStructure.property.1
      (F.atlas i).smoothStructure.property.1 I.symm ⟨i, x⟩).mpr
    refine ⟨hIcont, lift i a, subset_maximalExtension hc ⟨i, a, ha, rfl⟩, b, hb,
      (lift_source i a x).mpr hxa, ?_, ?_⟩
    · simpa only [hIx] using hxb
    have hh := (hBackward i x).2 a ha b hb hxa hxb
    obtain ⟨U, hU, hUx, G, hG, hGerm⟩ := LocalCoordinateExtension.precomp hh hIcont hIx
    refine ⟨U, hU, ?_, G, hG, ?_⟩
    · change (lift i a ⟨i, x⟩).val ∈ U
      have h : (lift i a ⟨i, x⟩).val = (a x).val :=
        congrArg Subtype.val (lift_apply i a x)
      rw [h]
      exact (congrArg (fun y => (a y).val ∈ U) hIx).mp hUx
    · filter_upwards [hGerm, hNear] with z hzG hzRange
      change G (lift i a z).val = (b (I.symm z)).val
      have hl : lift i a z = a (I.symm z) := by
        change (⟨i, I.symm z⟩ : F.Carrier) = z at hzRange
        exact (congrArg (fun w : F.Carrier => lift i a w) hzRange.symm).trans
          (lift_apply i a (I.symm z))
      exact (congrArg (fun v => G v.val = (b (I.symm z)).val) hl).mpr hzG

end JointGeometry.Bordism
