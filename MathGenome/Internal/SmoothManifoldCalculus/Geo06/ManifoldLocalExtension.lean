import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldLocalExtension
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EuclideanRetraction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothPartitions
import Batteries.Tactic.OpenPrivate

/-! The local extension assertion of GEO-06 D04.01. -/

set_option autoImplicit false

namespace Geo06.ManifoldLocalExtension

open _root_.SmoothManifolds (ModelKind openSubsetAtlas_isContDiffAtlas
  scalarContDiffAt_iff scalarContDiff_finsum)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.EmbeddedData
  _root_.SmoothManifolds.PartitionData
open Geo06.ManifoldMaps (manifoldContDiff_comp manifoldContDiff_restrict_open
  manifoldContDiffAt_iff_oneChart)
open Specs.Geo06.ManifoldLocalExtension
open Set Filter
open scoped Topology

open private smooth_open_corestrict from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EuclideanRetraction
open private standard_atlas from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices

universe u v

private theorem smooth_of_coordinates
    {n d : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (S : SmoothManifold n a X) (E : SmoothManifold d .euclidean (Euclidean d))
    (hE : euclideanChart d ∈ E.smoothStructure.val) (F : X → Euclidean d)
    (hF : ∀ j : Fin d, ScalarSmooth S.smoothStructure.val (fun x => F x j)) :
    IsSmoothMap S E F := by
  classical
  intro x
  obtain ⟨c, hc, hxc⟩ := S.smoothStructure.property.1.1 x
  have hj (j : Fin d) := (scalarContDiffAt_iff ⊤ S.smoothStructure.val
    (fun y => F y j) x).mp (hF j x)
  apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
    E.smoothStructure.property.1 F x).mpr
  refine ⟨continuousAt_pi.mpr (fun j => (hj j).1), c, hc, euclideanChart d, hE,
    hxc, mem_univ _, ?_⟩
  choose W hW hxW P hP heq using fun j => (hj j).2 c hc hxc
  exact ⟨⋂ j, W j, isOpen_iInter_of_finite hW, mem_iInter.mpr hxW,
    fun z j => P j z, contDiffOn_pi.mpr (fun j => (hP j).mono (iInter_subset W j)),
    (Filter.eventually_all.mpr heq).mono (fun _ h => funext h)⟩

theorem exists_local_extension : exists_local_extensionType.{u,v} := by
  classical
  intro n m a b X N _ _ S T hbdy A hA f hf
  let d := 2 * m + 1
  obtain ⟨E, e, hE, he, _, _, Q, H, hval, _, _, hHi, _, U, hU, hQU, R, hR, hRetract, _⟩ :=
    Geo06.EuclideanRetraction.exists_euclidean_retraction.{v,u,0} T hbdy
  have hchart : euclideanChart d ∈ E.smoothStructure.val := by
    rw [hE]
    exact Geo06.SmoothAtlases.subset_maximalExtension (standard_atlas ⊤ d) (mem_singleton _)
  choose B hB hpB g hg hagree using hf
  let W : Option A → Set X
    | none => Aᶜ
    | some p => B p
  have hW (i : Option A) : IsOpen (W i) := by
    cases i with
    | none => exact hA.isOpen_compl
    | some p => exact hB p
  have hcover (x : X) : ∃ i, x ∈ W i := by
    by_cases hx : x ∈ A
    · exact ⟨some ⟨x, hx⟩, hpB ⟨x, hx⟩⟩
    · exact ⟨none, hx⟩
  obtain ⟨ρ, ⟨hρ, _, hlf, hsum⟩, hsub⟩ :=
    Geo06.SmoothPartitions.exists_smooth_partition S W hW hcover
  let L (p : A) (x : X) : Euclidean d :=
    if hx : x ∈ B p then e (g p ⟨x, hx⟩) else 0
  have hL (p : A) :
      ManifoldSmoothOn S.smoothStructure.val E.smoothStructure.val (L p) (B p) := by
    apply (manifoldContDiff_restrict_open ⊤ _ _ (L p) (B p) (hB p)).mpr
    have hcomp := manifoldContDiff_comp ⊤ _ _ _ T.smoothStructure.property.1.1
      (g p) e (hg p) he.2
    have heq : (fun x : B p => L p x.val) = e ∘ g p := by
      funext x
      simp [L, x.property]
    rwa [heq]
  let K : Option A → X → Euclidean d
    | none => fun _ => 0
    | some p => L p
  have hK (i : Option A) (j : Fin d) (x : X) (hx : x ∈ W i) :
      ScalarContDiffAt ⊤ S.smoothStructure.val (fun y => K i y j) x := by
    cases i with
    | none => exact _root_.SmoothManifolds.ScalarContDiffAt.const _ _ 0 x
    | some p =>
      have h := hL p x hx
      apply (scalarContDiffAt_iff ⊤ _ _ x).mpr
      refine ⟨(continuous_apply j).continuousAt.comp h.1, ?_⟩
      intro c hc hxc
      obtain ⟨O, hO, hxO, P, hP, heq⟩ := h.2 c hc (euclideanChart d) hchart hxc (mem_univ _)
      exact ⟨O, hO, hxO, fun z => P z j, (contDiffOn_pi.mp hP) j,
        heq.mono (fun _ hz => congrFun hz j)⟩
  let F (x : X) (j : Fin d) : ℝ := ∑ᶠ i, ρ i x * K i x j
  have hF : IsSmoothMap S E F := by
    apply smooth_of_coordinates S E hchart
    intro j
    apply scalarContDiff_finsum
    · intro i x
      by_cases hx : x ∈ sectionSupport (ρ i)
      · exact _root_.SmoothManifolds.ScalarContDiffAt.mul (hρ i x) (hK i j x (hsub i hx))
      · apply _root_.SmoothManifolds.ScalarContDiffAt.congr
          (_root_.SmoothManifolds.ScalarContDiffAt.const _ _ 0 x)
        filter_upwards [isClosed_closure.compl_mem_nhds hx] with y hy
        have hz : ρ i y = 0 := Function.notMem_support.mp (fun h => hy (subset_closure h))
        simp [hz]
    · apply hlf.subset
      intro i
      apply closure_mono
      exact fun _ hx => left_ne_zero_of_mul hx
  have hFagree (p : A) : F p.val = e (f p) := by
    funext j
    have hterm (i : Option A) : ρ i p.val * K i p.val j = ρ i p.val * e (f p) j := by
      by_cases hz : ρ i p.val = 0
      · simp [hz]
      · have hi := hsub i (subset_closure hz)
        cases i with
        | none => exact (hi p.property).elim
        | some q =>
          have hp : p.val ∈ B q := hi
          simp [K, L, hp, hagree q p hp]
    change (∑ᶠ i, ρ i p.val * K i p.val j) = e (f p) j
    simp_rw [hterm]
    rw [← finsum_mul, hsum, one_mul]
  let V := F ⁻¹' U
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).1
  have hV : IsOpen V := hU.preimage hFc
  have hAV : A ⊆ V := by
    intro x hx
    change F x ∈ U
    rw [hFagree ⟨x, hx⟩]
    exact hQU (mem_range_self (f ⟨x, hx⟩))
  let F' : V → U := fun x => ⟨F x.val, x.property⟩
  have hF' : ManifoldSmooth (openSubsetAtlas S.smoothStructure.val V hV)
      (openSubsetAtlas E.smoothStructure.val U hU) F' := by
    apply smooth_open_corestrict hU
    exact (manifoldContDiff_restrict_open ⊤ _ _ F V hV).mp (fun x _ => hF x)
  have hRU := (openSubsetAtlas_isContDiffAtlas ⊤ _ E.smoothStructure.property.1 U hU).1
  have hRF := manifoldContDiff_comp ⊤ _ _ _ hRU F' R hF' hR
  refine ⟨V, hV, hAV, H.symm ∘ (R ∘ F'), ?_, ?_⟩
  · exact manifoldContDiff_comp ⊤ _ _ _ Q.smoothStructure.property.1.1
      _ _ hRF hHi
  · intro p
    have hp : F' ⟨p.val, hAV p.property⟩ = ⟨(H (f p)).val, hQU (H (f p)).property⟩ :=
      Subtype.ext ((hFagree p).trans (hval (f p)).symm)
    change H.symm (R (F' ⟨p.val, hAV p.property⟩)) = f p
    rw [hp, hRetract, H.symm_apply_apply]

end Geo06.ManifoldLocalExtension
