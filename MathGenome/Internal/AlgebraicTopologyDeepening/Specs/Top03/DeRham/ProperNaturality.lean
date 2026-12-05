import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.CompactComparison
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology

/-! The pullbacks and naturality square of Theorem 3.8. -/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace
open SmoothManifolds
open P202Specs.SmoothSingularComparison
open P202Specs.CohomologyPairs (ordinaryCochainFunctor relativeCochainFunctor)
open P202Specs.CompactSupport (supportedCochains supportedCohomology supportPairMap
  cochainTransition cochainInclusion intoUnion ofSupport descend)
open Top03Specs.DeRham.CompactCochains
open Top03Specs.DeRham.RelativeCochains (RealCochainComplex smoothRelativePullback)
open _root_.Top03.DeRham (Manifold formsDegree)

universe u

namespace Specs.Top03.DeRham.ProperNaturality

variable {n m l : ℕ} {M N P : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- Properness in the compact inverse image formulation. -/
def CompactPreimages (f : M → N) : Prop :=
  ∀ K : Set N, IsCompact K → IsCompact (f ⁻¹' K)

theorem compactPreimages_id : CompactPreimages (id : M → M) := fun _ hK => hK

theorem compactPreimages_comp {f : M → N} {g : N → P}
    (hf : CompactPreimages f) (hg : CompactPreimages g) :
    CompactPreimages (g ∘ f) := fun K hK => hf _ (hg K hK)

def preimageSupport (f : M → N) (hp : CompactPreimages f) (K : Compacts N) : Compacts M :=
  ⟨f ⁻¹' (K : Set N), hp _ K.isCompact⟩

theorem preimageSupport_mono (f : M → N) (hp : CompactPreimages f) :
    Monotone (preimageSupport f hp) :=
  fun _ _ h _ hx => h hx

section Pullbacks

variable (S : Manifold n M) (T : Manifold m N)
  (f : M → N) (hf : MapData.IsSmoothMap S T f) (hp : CompactPreimages f)

include S T hf hp in
theorem isProper : IsProperMap f := by
  letI := T.topologicalManifold.hausdorff
  letI := SmoothManifolds.TopologicalManifold.locallyCompactSpace T.topologicalManifold
  exact isProperMap_iff_isCompact_preimage.mpr ⟨(underlyingMap S T f hf).hom.continuous, hp⟩

/-- The pullback by the actual differential of a proper smooth map. -/
def formPullbackChain :=
  CompactSupportResults.properPullChain (compactCalculus S) (compactCalculus T) f hf
    (isProper S T f hf hp) (SmoothManifolds.differential S T f hf)
    (SmoothManifolds.differential_spec S T f hf)

def formPullbackValue : compactFormsValue T ⟶ compactFormsValue S :=
  _root_.Top03.DeRham.extendCochain.map
    (_root_.Top03.DeRham.moduleCochainMap (formPullbackChain S T f hf hp))

/-- The pair map for the inverse image of a compact support. -/
def supportPullbackPairMap (K : Compacts N) :
    P202Specs.LocalOrientation.supportedPair M (preimageSupport f hp K) ⟶
    P202Specs.LocalOrientation.supportedPair N K where
  map := underlyingMap S T f hf
  mapsTo := fun _ hx => hx

def ordinaryStagePullback (K : Compacts N) :
    supportedCochains ℝ N K ⟶ supportedCochains ℝ M (preimageSupport f hp K) :=
  (relativeCochainFunctor ℝ ℝ).map (supportPullbackPairMap S T f hf hp K).op

abbrev ordinaryAbsolutePullback : ordinaryAbsolute N ⟶ ordinaryAbsolute M :=
  (ordinaryCochainFunctor ℝ ℝ).map (underlyingMap S T f hf).op

theorem ordinaryStage_inclusion (K : Compacts N) :
    ordinaryStagePullback S T f hf hp K ≫ cochainInclusion ℝ M (preimageSupport f hp K) =
      cochainInclusion ℝ N K ≫ ordinaryAbsolutePullback S T f hf :=
  (P202Specs.CohomologyPairs.cochainSequenceMap ℝ ℝ
    (supportPullbackPairMap S T f hf hp K)).comm₁₂

theorem ordinaryStage_transition {K L : Compacts N} (h : K ≤ L) :
    cochainTransition ℝ N h ≫ ordinaryStagePullback S T f hf hp L =
      ordinaryStagePullback S T f hf hp K ≫
        cochainTransition ℝ M (preimageSupport_mono f hp h) := by
  have he : supportPullbackPairMap S T f hf hp L ≫ supportPairMap N h =
      supportPairMap M (preimageSupport_mono f hp h) ≫ supportPullbackPairMap S T f hf hp K := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    rfl
  simp only [cochainTransition, ordinaryStagePullback, ← Functor.map_comp, ← op_comp, he]

abbrev smoothStage (K : Compacts M) :=
  (Top03Specs.DeRham.RelativeCochains.smoothRow S (compactComplementValue S K)).X₁

abbrev smoothStageInclusion (K : Compacts M) :
    smoothStage S K ⟶ smoothCochains S :=
  (Top03Specs.DeRham.RelativeCochains.smoothRow S (compactComplementValue S K)).f

abbrev smoothStageIntoUnion (K : Compacts M) :
    smoothStage S K ⟶ smoothCompactUnion S :=
  letI := S.topologicalManifold.hausdorff
  smoothIntoUnion S K

abbrev smoothStageTransition {K L : Compacts M} (h : K ≤ L) :
    smoothStage S K ⟶ smoothStage S L :=
  letI := S.topologicalManifold.hausdorff
  smoothTransition S h

def smoothStagePullback (K : Compacts N) :
    smoothStage T K ⟶ smoothStage S (preimageSupport f hp K) :=
  smoothRelativePullback S T (compactComplementValue S (preimageSupport f hp K))
    (compactComplementValue T K) f hf (fun _ hx => hx)

theorem smoothStage_inclusion (K : Compacts N) :
    smoothStagePullback S T f hf hp K ≫ smoothStageInclusion S (preimageSupport f hp K) =
      smoothStageInclusion T K ≫ smoothCochainMap S T f hf := by
  unfold smoothStagePullback smoothRelativePullback kernel.map
  exact kernel.lift_ι _ _ _

theorem smoothStage_transition {K L : Compacts N} (h : K ≤ L) :
    smoothStageTransition T h ≫ smoothStagePullback S T f hf hp L =
      smoothStagePullback S T f hf hp K ≫ smoothStageTransition S (preimageSupport_mono f hp h) := by
  letI := S.topologicalManifold.hausdorff
  letI := T.topologicalManifold.hausdorff
  haveI : Mono (smoothStageInclusion S (preimageSupport f hp L)) :=
    inferInstanceAs (Mono (smoothInclusion S (preimageSupport f hp L)))
  apply (cancel_mono (smoothStageInclusion S (preimageSupport f hp L))).mp
  rw [Category.assoc, Category.assoc, smoothStage_inclusion]
  have hN : smoothStageTransition T h ≫ smoothStageInclusion T L = smoothStageInclusion T K :=
    smoothTransition_inclusion T h
  have hM : smoothStageTransition S (preimageSupport_mono f hp h) ≫
      smoothStageInclusion S (preimageSupport f hp L) =
    smoothStageInclusion S (preimageSupport f hp K) :=
    smoothTransition_inclusion S (preimageSupport_mono f hp h)
  rw [← Category.assoc, hN, hM, smoothStage_inclusion]

include hp in
private theorem ordinaryPullback_mem (q : ℤ) (x : (ordinaryUnion N).X q) :
    (ordinaryAbsolutePullback S T f hf).f q x.val ∈ ordinaryUnionModule M q := by
  obtain ⟨K, y, hy⟩ := x.property
  refine ⟨preimageSupport f hp K, (ordinaryStagePullback S T f hf hp K).f q y, ?_⟩
  rw [← hy]
  exact congrArg (fun (k : supportedCochains ℝ N K ⟶ ordinaryAbsolute M) => k.f q y)
    (ordinaryStage_inclusion S T f hf hp K)

include hp in
private theorem smoothPullback_mem (q : ℤ) (x : (smoothCompactUnion T).X q) :
    (smoothCochainMap S T f hf).f q x.val ∈ smoothCompactSubmodule S q := by
  letI := S.topologicalManifold.hausdorff
  letI := T.topologicalManifold.hausdorff
  obtain ⟨K, y, hy⟩ := (smoothMemUnion T q x.val).mp x.property
  refine (smoothMemUnion S q _).mpr
    ⟨preimageSupport f hp K, (smoothStagePullback S T f hf hp K).f q y, ?_⟩
  rw [← hy]
  exact congrArg (fun (k : smoothStage T K ⟶ smoothCochains S) => k.f q y)
    (smoothStage_inclusion S T f hf hp K)

/-- The actual ordinary singular pullback restricted to the compact-support union. -/
def ordinaryPullbackValue : ordinaryUnion N ⟶ ordinaryUnion M where
  f q := ModuleCat.ofHom
    (((ordinaryAbsolutePullback S T f hf).f q).hom.restrict (fun x hx => ordinaryPullback_mem S T f hf hp q ⟨x, hx⟩))
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun k => k x.val) ((ordinaryAbsolutePullback S T f hf).comm p q)

/-- The actual smooth singular pullback restricted to the compact-support union. -/
def smoothPullbackValue : smoothCompactUnion T ⟶ smoothCompactUnion S where
  f q := ModuleCat.ofHom
    (((smoothCochainMap S T f hf).f q).hom.restrict (fun x hx => smoothPullback_mem S T f hf hp q ⟨x, hx⟩))
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun k => k x.val) ((smoothCochainMap S T f hf).comm p q)

abbrev smoothCompactDiagram :=
  letI := S.topologicalManifold.hausdorff
  smoothDiagram S

abbrev smoothCompactColimit :=
  colimit (smoothCompactDiagram S)

abbrev smoothCompactUnionComparison : smoothCompactColimit S ⟶ smoothCompactUnion S :=
  letI := S.topologicalManifold.hausdorff
  smoothUnionComparison S

def ordinaryStagePullbacks :
    ordinaryDiagram N ⟶ (preimageSupport_mono f hp).functor ⋙ ordinaryDiagram M where
  app := ordinaryStagePullback S T f hf hp
  naturality _ _ a := ordinaryStage_transition S T f hf hp a.le

def smoothStagePullbacks :
    smoothCompactDiagram T ⟶ (preimageSupport_mono f hp).functor ⋙ smoothCompactDiagram S where
  app := smoothStagePullback S T f hf hp
  naturality _ _ a := smoothStage_transition S T f hf hp a.le

/-- The map on the ordinary colimit induced by the reindexed ordinary pair pullbacks. -/
def ordinaryColimitPullbackValue : ordinaryCompactCochains N ⟶ ordinaryCompactCochains M :=
  colimMap (ordinaryStagePullbacks S T f hf hp) ≫
    colimit.pre (ordinaryDiagram M) (preimageSupport_mono f hp).functor

/-- The map on the smooth colimit induced by the reindexed smooth pair pullbacks. -/
def smoothColimitPullbackValue : smoothCompactColimit T ⟶ smoothCompactColimit S :=
  colimMap (smoothStagePullbacks S T f hf hp) ≫
    colimit.pre (smoothCompactDiagram S) (preimageSupport_mono f hp).functor

private theorem cohomologyStage_transition (q : ℤ) {K L : Compacts N} (h : K ≤ L)
    (a : supportedCohomology ℝ N q K) :
    ofSupport ℝ M q (preimageSupport f hp L)
        (homologyMap (ordinaryStagePullback S T f hf hp L) q
          (P202Specs.CompactSupport.transition ℝ N q K L h a)) =
      ofSupport ℝ M q (preimageSupport f hp K)
        (homologyMap (ordinaryStagePullback S T f hf hp K) q a) := by
  have he := congrArg (fun (k : supportedCochains ℝ N K ⟶ supportedCochains ℝ M (preimageSupport f hp L)) =>
    homologyMap k q a) (ordinaryStage_transition S T f hf hp h)
  rw [homologyMap_comp, homologyMap_comp] at he
  change homologyMap (ordinaryStagePullback S T f hf hp L) q
      (P202Specs.CompactSupport.transition ℝ N q K L h a) =
    P202Specs.CompactSupport.transition ℝ M q (preimageSupport f hp K) (preimageSupport f hp L)
      (preimageSupport_mono f hp h) (homologyMap (ordinaryStagePullback S T f hf hp K) q a) at he
  rw [he, P202.CompactSupport.ofSupport_transition]

/-- The singular pullback on the direct limit of relative cohomology. -/
def cohomologyPullbackValue (q : ℤ) : P202Specs.CompactSupport.CompactCohomology ℝ N q →ₗ[ℝ]
    P202Specs.CompactSupport.CompactCohomology ℝ M q :=
  descend ℝ N q
    (fun K => (ofSupport ℝ M q (preimageSupport f hp K)).comp
      (homologyMap (ordinaryStagePullback S T f hf hp K) q).hom)
    (fun _ _ h a => cohomologyStage_transition S T f hf hp q h a)

end Pullbacks

open _root_.Top03.DeRham (smoothId smoothComp)

abbrev FormPullbackType :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N),
    MapData.IsSmoothMap S T f → CompactPreimages f → (compactFormsValue T ⟶ compactFormsValue S)

abbrev OrdinaryPullbackType :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N),
    MapData.IsSmoothMap S T f → CompactPreimages f → (ordinaryUnion N ⟶ ordinaryUnion M)

abbrev SmoothPullbackType :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N),
    MapData.IsSmoothMap S T f → CompactPreimages f → (smoothCompactUnion T ⟶ smoothCompactUnion S)

abbrev OrdinaryColimitPullbackType :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N),
    MapData.IsSmoothMap S T f → CompactPreimages f →
      (ordinaryCompactCochains N ⟶ ordinaryCompactCochains M)

abbrev SmoothColimitPullbackType :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N),
    MapData.IsSmoothMap S T f → CompactPreimages f →
      (smoothCompactColimit T ⟶ smoothCompactColimit S)

def ColimitPullbackNaturality : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N)
    (hf : MapData.IsSmoothMap S T f) (hp : CompactPreimages f),
    (ordinaryColimitPullbackValue S T f hf hp ≫ ordinaryUnionComparison M =
      ordinaryUnionComparison N ≫ ordinaryPullbackValue S T f hf hp) ∧
    (smoothColimitPullbackValue S T f hf hp ≫ smoothCompactUnionComparison S =
      smoothCompactUnionComparison T ≫ smoothPullbackValue S T f hf hp)

def ColimitPullbackIdentity : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    (ordinaryColimitPullbackValue S S id (smoothId S) compactPreimages_id = 𝟙 _) ∧
    (smoothColimitPullbackValue S S id (smoothId S) compactPreimages_id = 𝟙 _)

def ColimitPullbackComposition : Prop :=
  ∀ {n m l : ℕ} {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : Manifold n M) (T : Manifold m N) (U : Manifold l P) (f : M → N) (g : N → P)
    (hf : MapData.IsSmoothMap S T f) (hg : MapData.IsSmoothMap T U g)
    (hpf : CompactPreimages f) (hpg : CompactPreimages g),
    (ordinaryColimitPullbackValue S U (g ∘ f) (smoothComp hf hg) (compactPreimages_comp hpf hpg) =
      ordinaryColimitPullbackValue T U g hg hpg ≫ ordinaryColimitPullbackValue S T f hf hpf) ∧
    (smoothColimitPullbackValue S U (g ∘ f) (smoothComp hf hg) (compactPreimages_comp hpf hpg) =
      smoothColimitPullbackValue T U g hg hpg ≫ smoothColimitPullbackValue S T f hf hpf)

abbrev CohomologyPullbackType :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N),
    MapData.IsSmoothMap S T f → CompactPreimages f → ∀ q : ℤ,
    P202Specs.CompactSupport.CompactCohomology ℝ N q →ₗ[ℝ]
      P202Specs.CompactSupport.CompactCohomology ℝ M q

def FormPullbackPointwise : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N)
    (hf : MapData.IsSmoothMap S T f) (hp : CompactPreimages f)
    (q : ℕ) (x : (compactFormsValue T).X (q : ℤ)),
    let ω := (formsDegree T q).hom ((compactFormsInclusionValue T).f (q : ℤ) x)
    let η := (formsDegree S q).hom
      ((compactFormsInclusionValue S).f (q : ℤ) ((formPullbackValue S T f hf hp).f (q : ℤ) x))
    η.val = FormPullbackData.pullbackField S T f (SmoothManifolds.differential S T f hf) ω.val ∧
      ModelData.sectionSupport η.val ⊆ f ⁻¹' ModelData.sectionSupport ω.val

def CochainPullbackOnStage : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N)
    (hf : MapData.IsSmoothMap S T f) (hp : CompactPreimages f) (K : Compacts N),
    (intoUnion ℝ N K ≫ ordinaryPullbackValue S T f hf hp =
      ordinaryStagePullback S T f hf hp K ≫ intoUnion ℝ M (preimageSupport f hp K)) ∧
    (smoothStageIntoUnion T K ≫ smoothPullbackValue S T f hf hp =
      smoothStagePullback S T f hf hp K ≫ smoothStageIntoUnion S (preimageSupport f hp K))

def StagePullbackCompatibility : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N)
    (hf : MapData.IsSmoothMap S T f) (hp : CompactPreimages f) {K L : Compacts N} (h : K ≤ L),
    (cochainTransition ℝ N h ≫ ordinaryStagePullback S T f hf hp L =
      ordinaryStagePullback S T f hf hp K ≫ cochainTransition ℝ M (preimageSupport_mono f hp h)) ∧
    (smoothStageTransition T h ≫ smoothStagePullback S T f hf hp L =
      smoothStagePullback S T f hf hp K ≫ smoothStageTransition S (preimageSupport_mono f hp h))

def CohomologyPullbackOnStage : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N)
    (hf : MapData.IsSmoothMap S T f) (hp : CompactPreimages f)
    (q : ℤ) (K : Compacts N) (x : supportedCohomology ℝ N q K),
    cohomologyPullbackValue S T f hf hp q (ofSupport ℝ N q K x) =
      ofSupport ℝ M q (preimageSupport f hp K) (homologyMap (ordinaryStagePullback S T f hf hp K) q x)

def CohomologyUnionNaturality : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N)
    (hf : MapData.IsSmoothMap S T f) (hp : CompactPreimages f) (q : ℤ),
    (P202.CompactSupport.unionEquiv ℝ M q).toLinearMap.comp (cohomologyPullbackValue S T f hf hp q) =
      (homologyMap (ordinaryPullbackValue S T f hf hp) q).hom.comp
        (P202.CompactSupport.unionEquiv ℝ N q).toLinearMap

def PullbackIdentity : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    (formPullbackValue S S id (smoothId S) compactPreimages_id = 𝟙 _) ∧
    (ordinaryPullbackValue S S id (smoothId S) compactPreimages_id = 𝟙 _) ∧
    (smoothPullbackValue S S id (smoothId S) compactPreimages_id = 𝟙 _) ∧
    (∀ q, cohomologyPullbackValue S S id (smoothId S) compactPreimages_id q = LinearMap.id)

def PullbackComposition : Prop :=
  ∀ {n m l : ℕ} {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : Manifold n M) (T : Manifold m N) (U : Manifold l P) (f : M → N) (g : N → P)
    (hf : MapData.IsSmoothMap S T f) (hg : MapData.IsSmoothMap T U g)
    (hpf : CompactPreimages f) (hpg : CompactPreimages g),
    (formPullbackValue S U (g ∘ f) (smoothComp hf hg) (compactPreimages_comp hpf hpg) =
      formPullbackValue T U g hg hpg ≫ formPullbackValue S T f hf hpf) ∧
    (ordinaryPullbackValue S U (g ∘ f) (smoothComp hf hg) (compactPreimages_comp hpf hpg) =
      ordinaryPullbackValue T U g hg hpg ≫ ordinaryPullbackValue S T f hf hpf) ∧
    (smoothPullbackValue S U (g ∘ f) (smoothComp hf hg) (compactPreimages_comp hpf hpg) =
      smoothPullbackValue T U g hg hpg ≫ smoothPullbackValue S T f hf hpf) ∧
    (∀ q, cohomologyPullbackValue S U (g ∘ f) (smoothComp hf hg) (compactPreimages_comp hpf hpg) q =
      (cohomologyPullbackValue S T f hf hpf q).comp (cohomologyPullbackValue T U g hg hpg q))

def CompactIntegrationNaturality : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N)
    (hf : MapData.IsSmoothMap S T f) (hp : CompactPreimages f)
    (hS : IntegrationHasCompactSupport S) (hT : IntegrationHasCompactSupport T),
    formPullbackValue S T f hf hp ≫ compactIntegrationValue S hS =
      compactIntegrationValue T hT ≫ smoothPullbackValue S T f hf hp

def CompactRestrictionNaturality : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N)
    (hf : MapData.IsSmoothMap S T f) (hp : CompactPreimages f)
    (hS : RestrictionPreservesCompactSupport S) (hT : RestrictionPreservesCompactSupport T),
    ordinaryPullbackValue S T f hf hp ≫ compactRestrictionValue S hS =
      compactRestrictionValue T hT ≫ smoothPullbackValue S T f hf hp

/-- Theorem 3.8 for the specific integration equivalences of Theorem 3.7.
The existential proof arguments are the support and quasi-isomorphism proofs
used by the fixed definitions of those equivalences. -/
def ProperNaturalityStatement : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N)
    (hf : MapData.IsSmoothMap S T f) (hp : CompactPreimages f),
    ∃ (hIS : IntegrationHasCompactSupport S) (hIT : IntegrationHasCompactSupport T)
      (hρS : RestrictionPreservesCompactSupport S) (hρT : RestrictionPreservesCompactSupport T)
      (hIqS : QuasiIso (compactIntegrationValue S hIS))
      (hIqT : QuasiIso (compactIntegrationValue T hIT))
      (hρqS : QuasiIso (compactRestrictionValue S hρS))
      (hρqT : QuasiIso (compactRestrictionValue T hρT)),
      ∀ q : ℤ,
        (compactDeRhamEquivValue S hIS hρS q hIqS hρqS).toLinearMap.comp
            (homologyMap (formPullbackValue S T f hf hp) q).hom =
          (cohomologyPullbackValue S T f hf hp q).comp
            (compactDeRhamEquivValue T hIT hρT q hIqT hρqT).toLinearMap

end Specs.Top03.DeRham.ProperNaturality
