import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrdinaryBoundaryCollar
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InwardBoundaryFlowout
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar

namespace Geo06.OrdinaryBoundaryCollar

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BoundaryData
  SmoothManifolds.MapData SmoothManifolds.PartitionData
open SmoothManifolds.Collars
open Specs.Geo06.InwardBoundaryFlowout
open Set Filter
open scoped Topology

universe u

abbrev CollarTime := SmoothManifolds.CollarData.CollarTime
abbrev CollarSource := @SmoothManifolds.CollarData.CollarSource.{u}
def timeZero := SmoothManifolds.CollarData.timeZero
def collarCoordinates := @SmoothManifolds.CollarData.collarCoordinates.{u}
abbrev SmoothCollar := @SmoothManifolds.CollarData.SmoothCollar.{u}

/-- Relative openness in nonnegative time gives right neighborhoods in the
ambient product. -/
private theorem mem_nhdsWithin_of_relativelyOpen {Q : Type u} [TopologicalSpace Q]
    {W : Set (Q × ℝ)} (hW : IsRelativelyOpen W) {q : Q} (hq : (q, 0) ∈ W) :
    W ∈ 𝓝[univ ×ˢ Ici (0 : ℝ)] (q, 0) := by
  let k : Q × ↥(Ici (0 : ℝ)) → Q × ℝ := fun z => (z.1, z.2.val)
  have hk : Topology.IsInducing k :=
    Topology.IsInducing.id.prodMap Topology.IsEmbedding.subtypeVal.isInducing
  obtain ⟨O, hO, hOW⟩ := hk.isOpen_iff.mp hW.2
  let z : Q × ↥(Ici (0 : ℝ)) := (q, ⟨0, by simp⟩)
  have hqO : (q, 0) ∈ O := by
    change z ∈ k ⁻¹' O
    rwa [hOW]
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨O, hO.mem_nhds hqO, ?_⟩
  intro x hx
  let y : Q × ↥(Ici (0 : ℝ)) := (x.1, ⟨x.2, hx.2.2⟩)
  have hy : y ∈ k ⁻¹' O := hx.1
  rwa [hOW] at hy

private theorem collar_of_inward_flowout {m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold (m + 1) a M)
    (B : SmoothManifolds.TangentBundleData.TangentBundleStructure S)
    (X : SmoothManifolds.VectorFieldData.SmoothField B) (hX : IsStrictlyInward X) :
    Nonempty (SmoothCollar S) := by
  obtain ⟨W, F, hF, A, V, hA, hV, hAzero, _, H, hH, hHinv⟩ :=
    Geo06.InwardBoundaryFlowout.inward_flowout S B X hX
  obtain ⟨R, _, hface⟩ := SmoothManifolds.exists_boundary_smoothManifold S
  obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.mp hA
  let J := W ∩ O
  have hJ (q : intrinsicBoundary S) : J ∈ 𝓝[univ ×ˢ Ici (0 : ℝ)] (q, 0) := by
    have hz := hF.zero_mem q
    have hqO : (q, 0) ∈ O := by
      have hx := hAzero q hz
      rwa [← hOA] at hx
    exact inter_mem (mem_nhdsWithin_of_relativelyOpen hF.isRelativelyOpen hz)
      (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hqO))
  obtain ⟨ε, hε, hpos, hεJ⟩ := exists_smooth_width R J hJ
  let T := variableWidthSet ε
  have hεW : T ⊆ W := fun _ hx => (hεJ hx).1
  let i : T → W := inclusion hεW
  have hiA (x : T) : i x ∈ A := by
    rw [← hOA]
    exact (hεJ x.property).2
  have hεc : Continuous ε := continuous_iff_continuousAt.mpr fun q =>
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hε q)).1
  have hTopen : IsOpen (Subtype.val ⁻¹' T : Set W) := by
    have heq : (Subtype.val ⁻¹' T : Set W) = {x : W | x.val.2 < ε x.val.1} := by
      ext x
      exact and_iff_right (hF.isRelativelyOpen.1 x.property).2
    rw [heq]
    exact isOpen_lt (continuous_snd.comp continuous_subtype_val)
      (hεc.comp (continuous_fst.comp continuous_subtype_val))
  have hi : Topology.IsOpenEmbedding i := Topology.IsOpenEmbedding.inclusion hεW hTopen
  let j : T → A := fun x => ⟨i x, hiA x⟩
  have hj : Continuous j := hi.continuous.subtype_mk _
  have hjo : IsOpenMap j := hi.isOpenMap.subtype_mk hiA
  let G : T → M := fun x => (H (j x)).val
  have hG : Continuous G := continuous_subtype_val.comp (H.continuous.comp hj)
  have hGo : IsOpenMap G :=
    hV.isOpenEmbedding_subtypeVal.isOpenMap.comp (H.isOpenMap.comp hjo)
  have hGinj : Function.Injective G := fun x y hxy =>
    hi.injective (congrArg Subtype.val (H.injective (Subtype.ext hxy)))
  let N := range G
  let f : T ≃ₜ N := (Equiv.ofInjective G hGinj).toHomeomorphOfContinuousOpen
    (hG.subtype_mk _) (hGo.subtype_mk _)
  have hf (x : T) : (f x).val = (H (j x)).val := rfl
  have hNV : N ⊆ V := by
    rintro _ ⟨x, rfl⟩
    exact (H (j x)).property
  have hfinv (y : N) : j (f.symm y) = H.symm (inclusion hNV y) := by
    apply H.injective
    rw [H.apply_symm_apply]
    apply Subtype.ext
    rw [← hf, f.apply_symm_apply]
  refine ⟨smoothCollarOfVariableWidthHomeomorph S R hface ε hε hpos N
    hGo.isOpen_range f ?_ ?_ ?_⟩
  · intro q
    rw [hf, hH]
    exact hF.zero q _
  · intro e d he hd x hxe hxd
    have hxd' : F (i x) ∈ d.source := by rwa [hf, hH] at hxd
    have hs := SmoothManifolds.LocalCoordinateExtension.precomp
      (hF.smooth e d he hd (i x) hxe hxd') hi.continuous.continuousAt rfl
    exact SmoothManifolds.LocalCoordinateExtension.congr hs (Eventually.of_forall fun z =>
      congrArg (fun p => (d p).val) ((hf z).trans (hH (j z))).symm)
  · intro d e hd he y hyd hye
    have hs := hHinv d e hd he (inclusion hNV y) hyd (by rwa [← hfinv y])
    have hs' := SmoothManifolds.LocalCoordinateExtension.precomp hs
      (continuous_inclusion hNV).continuousAt rfl
    exact SmoothManifolds.LocalCoordinateExtension.congr hs' (Eventually.of_forall fun z =>
      congrArg (fun x : A => boundaryTimeCoordinates e x.val.val) (hfinv z).symm)

/-- Every ordinary smooth manifold admits a collar, with no compactness
or positive dimension assumption. -/
theorem collar_exists : Specs.Geo06.OrdinaryBoundaryCollar.collar_existsType.{u} := by
  intro n a M _ S
  cases a with
  | euclidean => exact ⟨euclideanModelCollar S⟩
  | halfSpace =>
    cases n with
    | zero => exact ⟨zeroDimensionalCollar S⟩
    | succ m =>
      obtain ⟨B⟩ := SmoothManifolds.TangentBundle.exists_bundle S
      obtain ⟨X, hX⟩ := exists_inward_field S B
      exact collar_of_inward_flowout S B X hX

end Geo06.OrdinaryBoundaryCollar
