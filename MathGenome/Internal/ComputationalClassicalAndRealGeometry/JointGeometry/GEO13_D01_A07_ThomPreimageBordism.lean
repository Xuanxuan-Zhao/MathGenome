import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A07_ThomPreimageBordism
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverse
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import Batteries.Tactic.OpenPrivate

open Set
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.MapClassData
open SmoothManifolds.BoundaryData SmoothManifolds.TransversePreimage
open JointGeometry.RelativeSmoothing
open JointGeometry.RelativeTransverse

open private disjointUnionEmptyRight finiteDiffeomorph_trans finiteDiffeomorph_symm
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BordismGroup

namespace JointGeometry.ThomNullbordism

open _root_.Specs.JointGeometry.GEO13_Bordism

private noncomputable def diffeomorphOfEqualEmbeddingRanges
    {d e m : ℕ} {a b c : ModelKind} {X Y M : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    (A : SmoothManifold d a X) (B : SmoothManifold e b Y) (S : SmoothManifold m c M)
    (i : X → M) (j : Y → M) (hi : IsSmoothEmbedding A S i) (hj : IsSmoothEmbedding B S j)
    (h : range i = range j) : JointGeometry.Smooth.Diffeomorph A B := by
  let ei := Classical.choose hi.2.2.2
  let ej := Classical.choose hj.2.2.2
  have hei := Classical.choose_spec hi.2.2.2
  have hej := Classical.choose_spec hj.2.2.2
  let T := (ei.trans (Homeomorph.setCongr h)).trans ej.symm
  have hT : j ∘ T = i := by
    funext x
    change j (ej.symm (Homeomorph.setCongr h (ei x))) = i x
    rw [← hej, ej.apply_symm_apply]
    exact hei x
  have hTinv : i ∘ T.symm = j := by
    funext y
    have hy := congrFun hT (T.symm y)
    simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using hy.symm
  refine ⟨T.toEquiv, ?_, ?_⟩
  · apply smooth_factor_of_immersion A B S j hj.1 hj.2.2.1 T T.continuous
    rw [hT]
    exact hi.1
  · apply smooth_factor_of_immersion B A S i hi.1 hi.2.2.1 T.symm T.symm.continuous
    rw [hTinv]
    exact hj.1

private def onePieceDiffeomorph {d e : ℕ} {a b : ModelKind} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : SmoothManifold d a X} {B : SmoothManifold e b Y}
    (h : JointGeometry.Smooth.Diffeomorph A B) :
    (onePiece A).Diffeomorph (onePiece B) where
  toEquiv := Equiv.sigmaCongrRight (fun _ => h.toEquiv)
  smooth_toFun := fun i x => ⟨i, h.toEquiv, h.contDiff_toFun x, Filter.EventuallyEq.rfl⟩
  smooth_invFun := fun i x => ⟨i, h.toEquiv.symm, h.contDiff_invFun x, Filter.EventuallyEq.rfl⟩

/-- Extract the compact transverse inverse image and identify its full
intrinsic boundary with the embedded incoming end. -/
theorem nullbordismOfPreparedNullbordism_conditional :
    Specs.nullbordismOfPreparedNullbordismType := by
  intro d n N E A
  obtain ⟨g, H, _, _, _, gV, hgV, hg, _, _, hpre⟩ :=
    relativeTransverse_withBoundary n N ((d + 1) + n) .halfSpace A.M A.S A.B
      A.f A.V A.F A.V_open A.F_closed A.SV A.SV_atlas A.zeros_in_V A.avoids_basepoint
      A.smooth_restriction A.face_atlas A.transverse_fixed A.transverse_face_fixed 1 zero_lt_one
  obtain ⟨hcompact, P₀, hP₀, hboundary₀, -, -⟩ := hpre
  let Z := gV ⁻¹' openZero n N
  let preimageStructure (k : ℕ) : Prop :=
    ∃ P : SmoothManifold k .halfSpace Z,
      IsSmoothEmbedding P A.SV Subtype.val ∧
      intrinsicBoundary P = Subtype.val ⁻¹' intrinsicBoundary A.SV
  have hdim : (d + 1 + n) - ((n * (N - n) + n) - n * (N - n)) = d + 1 := by
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
  have hPdata : preimageStructure _ := ⟨P₀, hP₀, hboundary₀⟩
  obtain ⟨P, hP, hboundary⟩ : preimageStructure (d + 1) :=
    Eq.mp (congrArg preimageStructure hdim) hPdata
  obtain ⟨T, hT⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists_proof P
  obtain ⟨hVemb, hVboundary⟩ :=
    open_subset_embedded_of_atlas_eq A.S A.V A.V_open A.SV A.SV_atlas
  let trace : intrinsicBoundary P → A.M := fun p => p.val.val.val
  let incoming : E.carrier → A.M := fun p => (A.incoming p).val
  have htrace : IsSmoothEmbedding T A.S trace :=
    smoothEmbedding_comp T A.SV A.S _ _ (smoothEmbedding_comp T P A.SV _ _
      (natural_boundary_embedding P T hT) hP) hVemb
  have hincoming : IsSmoothEmbedding E.manifold A.S incoming :=
    smoothEmbedding_comp E.manifold A.SB A.S _ _ A.incoming_embedding
      (natural_boundary_embedding A.S A.SB A.boundaryAtlas_natural)
  have hfix {x : A.M} (hx : x ∈ intrinsicBoundary A.S) : A.f x = g x :=
    H.fst_eq_snd (Or.inr (interior_subset (A.boundary_fixed hx)))
  have hzero (x : A.V) : x ∈ Z ↔ g x.val ∈ zeroSection n N := by
    change (gV x).val ∈ zeroSection n N ↔ _
    rw [hgV x]
  have hboundary' (p : Z) : p ∈ intrinsicBoundary P ↔ p.val.val ∈ intrinsicBoundary A.S := by
    rw [hboundary]
    exact Set.ext_iff.mp hVboundary p.val
  have hrange : range trace = range incoming := by
    apply Subset.antisymm
    · rintro _ ⟨p, rfl⟩
      have hb := (hboundary' p.val).mp p.property
      let q : intrinsicBoundary A.S := ⟨trace p, hb⟩
      have hq : A.f q.val ∈ zeroSection n N := by
        rw [hfix q.property]
        exact (hzero p.val.val).mp p.val.property
      have hqr : q ∈ range A.incoming := by rw [A.incoming_range]; exact hq
      obtain ⟨x, hx⟩ := hqr
      exact ⟨x, congrArg Subtype.val hx⟩
    · rintro _ ⟨x, rfl⟩
      let q := A.incoming x
      have hq : A.f q.val ∈ zeroSection n N := by
        have hqr : q ∈ range A.incoming := ⟨x, rfl⟩
        rw [A.incoming_range] at hqr
        exact hqr
      let v : A.V := ⟨q.val, A.zeros_in_V hq⟩
      let z : Z := ⟨v, (hzero v).mpr (hfix q.property ▸ hq)⟩
      exact ⟨⟨z, (hboundary' z).mpr q.property⟩, rfl⟩
  let diffeo := diffeomorphOfEqualEmbeddingRanges T E.manifold A.S trace incoming
    htrace hincoming hrange
  refine ⟨Z, inferInstance, .halfSpace, P, isCompact_iff_compactSpace.mp hcompact,
    T, hT.1, hT.2, ⟨?_⟩⟩
  exact finiteDiffeomorph_trans (onePieceDiffeomorph diffeo)
    (finiteDiffeomorph_symm (disjointUnionEmptyRight (onePiece E.manifold) d))

end JointGeometry.ThomNullbordism

theorem _root_.«JointGeometry».«ThomNullbordism».«nullbordismOfPreparedNullbordism» : _root_.«JointGeometry».«ThomNullbordism».«Specs».«nullbordismOfPreparedNullbordismType» :=
  @_root_.«JointGeometry».«ThomNullbordism».«nullbordismOfPreparedNullbordism_conditional»
