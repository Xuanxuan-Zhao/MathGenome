import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.SmoothingHomotopies
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinStructure
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.MarkedLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section

namespace Geo0702.Spin

open Set Filter
open SmoothManifolds (contDiffCompatible_symm contDiffCompatible_of_germs
  transportAtlas_isContDiffAtlas transportAtlas_maps maximalExtension_isMaximal
  manifoldContDiff_maximalExtension_iff manifoldContDiffAt_iff_oneChart mem_transportedChart_source)
open SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.ModelData SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.Principal
open Geo0702.SpinCoverSpec
open Specs.Geo0702.Spin.SpinStructure
open scoped ContDiff Topology

universe u

abbrev SpinCover := Geo0702.SpinStructureData.SpinCover
abbrev SpinCover.hom := @Geo0702.SpinStructureData.SpinCover.hom
abbrev SmoothSpinCover := @Geo0702.SpinStructureData.SmoothSpinCover
abbrev OrientedFrames := @Geo0702.SpinStructureData.OrientedFrames
abbrev TopologicalSpinStructure := @Geo0702.SpinStructureData.TopologicalSpinStructure
abbrev SmoothSpinLift := @Geo0702.SpinStructureData.SmoothSpinLift
abbrev SpinStructure := @Geo0702.SpinStructureData.SpinStructure
abbrev SmoothSpinLift.toTopological := @Geo0702.SpinStructureData.SmoothSpinLift.toTopological

open private groupOfCharts cayleyAtlas_compatible specialOrthogonalFramePrincipal
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private frameCover_continuous from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover

private theorem atlasCompatible {X : Type u} [TopologicalSpace X] {d : ℕ}
    (S : SmoothManifold d .euclidean X) (c : X → ModelChart d .euclidean X)
    (center : ∀ p, p ∈ (c p).source)
    (atlas : S.smoothStructure.val = maximalExtension ⊤ (range c)) :
    IsContDiffAtlas ⊤ (range c) := by
  have hS := S.smoothStructure.property
  have sub : range c ⊆ S.smoothStructure.val := by
    intro e he
    have hcompat (k : ModelChart d .euclidean X) (hk : k ∈ S.smoothStructure.val) :
        ContDiffCompatible ⊤ e k :=
      contDiffCompatible_symm ((atlas ▸ hk) e he)
    have hadd : IsContDiffAtlas ⊤ (insert e S.smoothStructure.val) := by
      refine ⟨fun p => ?_, ?_⟩
      · obtain ⟨k, hk, hp⟩ := hS.1.1 p
        exact ⟨k, mem_insert_of_mem _ hk, hp⟩
      · intro k hk l hl
        rcases mem_insert_iff.mp hk with hke | hk
        · subst k
          rcases mem_insert_iff.mp hl with hle | hl
          · subst l
            apply contDiffCompatible_of_germs <;>
              exact fun _ _ _ => ⟨univ, isOpen_univ, mem_univ _, id, contDiffOn_id,
                Eventually.of_forall (fun _ => rfl)⟩
          · exact hcompat l hl
        · rcases mem_insert_iff.mp hl with hle | hl
          · subst l
            exact contDiffCompatible_symm (hcompat k hk)
          · exact hS.1.2 k hk l hl
    exact (hS.2 _ hadd (subset_insert _ _)) ▸ mem_insert _ _
  exact ⟨fun p => ⟨c p, mem_range_self p, center p⟩,
    fun e he k hk => hS.1.2 e (sub he) k (sub hk)⟩

private def liftSpinAtlas {n : ℕ} (C : SpinCover n)
    (A : MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    (B : SpinGroupAtlas n (frameCover C.rank C.identification) A) :
    SmoothSpinCover.{u} C := by
  let e : CliffordSpec.SpinGroup n ≃ₜ ULift.{u} (CliffordSpec.SpinGroup n) :=
    Homeomorph.ulift.symm
  let χ (p : ULift.{u} (CliffordSpec.SpinGroup n)) :=
    e.symm.toOpenPartialHomeomorph.trans (B.chart p.down)
  have hB := atlasCompatible B.manifold B.chart B.center B.maximal_eq
  have hRange : range χ = SmoothManifolds.transportAtlas e (range B.chart) := by
    ext c
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨B.chart p.down, mem_range_self _, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨ULift.up p, rfl⟩
  have hχ : IsContDiffAtlas (⊤ : ℕ∞) (range χ) :=
    hRange.symm ▸ transportAtlas_isContDiffAtlas _ _ e hB
  letI : T2Space (CliffordSpec.SpinGroup n) := B.manifold.topologicalManifold.hausdorff
  letI : SecondCountableTopology (CliffordSpec.SpinGroup n) :=
    B.manifold.topologicalManifold.secondCountable
  let L : SmoothManifold (MatrixGroup.dim n) .euclidean
      (ULift.{u} (CliffordSpec.SpinGroup n)) :=
    ⟨⟨e.t2Space, e.symm.secondCountableTopology, _, hχ.1⟩, ⟨_, maximalExtension_isMaximal hχ⟩⟩
  have hm := transportAtlas_maps (⊤ : ℕ∞) _ e hB
  rw [← hRange] at hm
  have hup := (manifoldContDiff_maximalExtension_iff _ _ _ hB hχ _).2 hm.1
  have hdown := (manifoldContDiff_maximalExtension_iff _ _ _ hχ hB _).2 hm.2
  change SmoothManifolds.ManifoldContDiff ⊤
    (maximalExtension ⊤ (range B.chart)) L.smoothStructure.val e at hup
  change SmoothManifolds.ManifoldContDiff ⊤ L.smoothStructure.val
    (maximalExtension ⊤ (range B.chart)) e.symm at hdown
  rw [← B.maximal_eq] at hup hdown
  have ht (p : ULift.{u} (CliffordSpec.SpinGroup n)) :
      (χ p).target = (B.chart p.down).target := by simp [χ]
  let G : LieGroupStructure L := groupOfCharts L χ
    (fun p => (mem_transportedChart_source e _ p).mpr (B.center p.down)) rfl hχ
    (e.continuous.comp (B.mul_continuous.comp
      ((e.symm.continuous.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd))))
    (e.continuous.comp (B.inv_continuous.comp e.symm.continuous))
    (fun p q s x y hx hy hk =>
      B.mul_smooth p.down q.down s.down x y (ht p ▸ hx) (ht q ▸ hy) hk.2)
    (fun p q x hx hk => B.inv_smooth p.down q.down x (ht p ▸ hx) hk.2)
  refine ⟨A, B, L, G, hdown, hup, ?_⟩
  change ManifoldContDiff ⊤ B.manifold.smoothStructure.val A.manifold.smoothStructure.val _
  rw [B.maximal_eq, A.maximal_eq]
  have hA := cayleyAtlas_compatible A
  apply (manifoldContDiff_maximalExtension_iff _ _ _ hB hA _).2
  intro s
  let f := frameCover C.rank C.identification
  apply (manifoldContDiffAt_iff_oneChart _ _ _ hB hA f s).2
  refine ⟨(frameCover_continuous C.rank C.standardFrame).continuousAt,
    B.chart s, mem_range_self s, A.chart (f s), mem_range_self _, B.center s,
    B.cover_source s s (B.center s), ?_⟩
  apply (SmoothManifolds.LocalCoordinateExtension.self ⊤ (fun v => (B.chart s v).val) s).congr
  filter_upwards [(B.chart s).open_source.mem_nhds (B.center s)] with v hv
  exact congrArg Subtype.val (B.cover_coord s v hv)

theorem smoothCoverExists : smoothCoverExistsType.{u} := by
  intro n hn
  obtain ⟨e, he⟩ := frameIdentification n
  obtain ⟨A, ⟨B⟩, cover, _⟩ := smoothDoubleCover n hn e he
  let C : SpinCover n := ⟨hn, e, he⟩
  refine ⟨C, ⟨liftSpinAtlas C A B⟩, ?_⟩
  intro h
  have hs := (cover h.down).comp_homeomorph
    (Homeomorph.ulift : ULift.{u} (CliffordSpec.SpinGroup n) ≃ₜ _)
  exact hs.homeomorph_comp
    (Homeomorph.ulift.symm : MatrixGroup.SO n ≃ₜ ULift.{u} (MatrixGroup.SO n))

theorem orientedFramesExist : orientedFramesExistType.{u} := by
  intro n a M _ S C D g o
  let F := specialOrthogonalFramePrincipal g D.specialOrthogonal o
  exact ⟨⟨F.1.1, F.1.2.val, F.2, F.1.2.property.1, F.1.2.property.2⟩⟩

open private smooth_pullback_bundle from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

private def pullbackInclusionHomeomorph {M P G : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
    (B : PrincipalBundle G M P) (U : Set M) :
    PullbackTotal B (Subtype.val : U → M) ≃ₜ (B.proj ⁻¹' U) where
  toFun z := ⟨z.val.2, by
    change B.proj z.val.2 ∈ U
    rw [← z.property]
    exact z.val.1.property⟩
  invFun z := ⟨(⟨B.proj z.val, z.property⟩, z.val), rfl⟩
  left_inv z := Subtype.ext (Prod.ext (Subtype.ext z.property.symm) rfl)
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (((B.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk
    continuous_subtype_val).subtype_mk _

theorem smoothRestriction : smoothRestrictionType.{u} := by
  intro n m a b M P Q _ _ _ S C D H K F L U T hT
  let f : U → M := Subtype.val
  let p := smooth_pullback_bundle F f continuous_subtype_val hT
  let q := smooth_pullback_bundle L.val.bundle f continuous_subtype_val hT
  let lift := smoothPullbackLift L.val f continuous_subtype_val p q
  refine ⟨p, q, ⟨lift, ?_⟩, rfl, rfl⟩
  intro x
  let V := F.proj ⁻¹' U
  let eP := pullbackInclusionHomeomorph F.toPrincipalBundle U
  let eQ₀ := pullbackInclusionHomeomorph L.val.bundle.toPrincipalBundle U
  have hEq : L.val.bundle.proj ⁻¹' U = L.val.mark ⁻¹' V := by
    ext y
    change (L.val.bundle.proj y ∈ U) ↔ (F.proj (L.val.mark y) ∈ U)
    rw [L.val.over_base]
  let eQ := eQ₀.trans (Homeomorph.setCongr hEq)
  have hx : x.val.2 ∈ V := by
    change F.proj x.val.2 ∈ U
    rw [← x.property]
    exact x.val.1.property
  have h := (L.property x.val.2).restrictPreimage (s := V) hx
  have h' := (h.comp_homeomorph eQ).homeomorph_comp eP.symm
  have hx' : eP.symm ⟨x.val.2, hx⟩ = x :=
    Subtype.ext (Prod.ext (Subtype.ext x.property.symm) rfl)
  rw [hx'] at h'
  suffices lift.mark = eP.symm ∘ V.restrictPreimage L.val.mark ∘ eQ by rwa [this]
  funext z
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact z.property.trans (L.val.over_base _).symm
  · rfl

theorem smoothInterior : smoothInteriorType.{u} := by
  intro n m a M P Q _ _ _ S C D H K F L
  obtain ⟨T, _, hT⟩ := SmoothManifolds.SmoothingHomotopies.interior_euclidean_structure S
    (SmoothManifolds.isOpen_manifoldInterior S)
  obtain ⟨p, q, L', hpq, hmark⟩ :=
    smoothRestriction L (SmoothManifolds.manifoldInterior S) (T := T) hT
  exact ⟨T, p, q, L', hpq, hmark⟩

end Geo0702.Spin
