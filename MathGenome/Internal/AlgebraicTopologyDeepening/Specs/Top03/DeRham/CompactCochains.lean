import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.RelativeCochains
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.CompactSupportDualityMap
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-! The relative diagrams and their unions for compactly supported real singular cochains. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open SmoothManifolds
open Top03Specs.DeRham.RelativeCochains
open P202Specs.SmoothSingularComparison P202Specs.DeRhamComparison
open P202.DeRhamComparison

namespace Top03Specs.DeRham.CompactCochains

universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

abbrev Supports (M : Type u) [TopologicalSpace M] := TopologicalSpace.Compacts M

def complement [T2Space M] (K : Supports M) : TopologicalSpace.Opens M :=
  ⟨(K : Set M)ᶜ, K.isCompact.isClosed.isOpen_compl⟩

theorem complement_antitone [T2Space M] : Antitone (complement : Supports M → _) :=
  fun _ _ h => Set.compl_subset_compl.mpr h

abbrev ordinaryAbsolute (M : Type u) [TopologicalSpace M] :=
  P202Specs.CohomologyPairs.ordinaryCochains ℝ ℝ (TopCat.of M)

def ordinaryDiagram (M : Type u) [TopologicalSpace M] : Supports M ⥤ RealCochainComplex.{u} where
  obj := P202Specs.CompactSupport.supportedCochains ℝ M
  map f := P202Specs.CompactSupport.cochainTransition ℝ M f.le
  map_id K := by
    have h : P202Specs.CompactSupport.supportPairMap M (le_refl K) = 𝟙 _ := by
      apply P202Specs.RelativeSingularChains.PairMap.ext
      rfl
    change (P202Specs.CohomologyPairs.relativeCochainFunctor ℝ ℝ).map
      (P202Specs.CompactSupport.supportPairMap M (le_refl K)).op = _
    rw [h]
    exact (P202Specs.CohomologyPairs.relativeCochainFunctor ℝ ℝ).map_id _
  map_comp := by
    intro K L H f g
    have h : P202Specs.CompactSupport.supportPairMap M (f.le.trans g.le) =
        P202Specs.CompactSupport.supportPairMap M g.le ≫
          P202Specs.CompactSupport.supportPairMap M f.le := by
      apply P202Specs.RelativeSingularChains.PairMap.ext
      rfl
    change (P202Specs.CohomologyPairs.relativeCochainFunctor ℝ ℝ).map
      (P202Specs.CompactSupport.supportPairMap M (f.le.trans g.le)).op = _
    rw [h, op_comp, Functor.map_comp]
    rfl

abbrev ordinaryUnionModule (M : Type u) [TopologicalSpace M] :=
  P202Specs.CompactSupport.unionCochains ℝ M

def ordinaryUnion (M : Type u) [TopologicalSpace M] : RealCochainComplex.{u} :=
  P202Specs.CompactSupport.unionComplex ℝ M

def ordinaryUnionCocone (M : Type u) [TopologicalSpace M] : Cocone (ordinaryDiagram M) where
  pt := ordinaryUnion M
  ι :=
    { app := P202Specs.CompactSupport.intoUnion ℝ M
      naturality := fun K L f => by
        change P202Specs.CompactSupport.cochainTransition ℝ M f.le ≫
          P202Specs.CompactSupport.intoUnion ℝ M L =
          P202Specs.CompactSupport.intoUnion ℝ M K ≫ 𝟙 (P202Specs.CompactSupport.unionComplex ℝ M)
        rw [Category.comp_id]
        exact P202Specs.CompactSupport.intoUnion_transition ℝ M f.le }

def ordinaryCompactCochains (M : Type u) [TopologicalSpace M] : RealCochainComplex.{u} :=
  colimit (ordinaryDiagram M)

def ordinaryUnionComparison (M : Type u) [TopologicalSpace M] :
    ordinaryCompactCochains M ⟶ ordinaryUnion M :=
  colimit.desc (ordinaryDiagram M) (ordinaryUnionCocone M)

def compactCohomology (M : Type u) [TopologicalSpace M] (q : ℤ) : Type u :=
  P202Specs.CompactSupport.CompactCohomology ℝ M q

section Smooth

variable [T2Space M] (S : AtlasData.SmoothManifold n a M)

abbrev smoothRelative (K : Supports M) : RealCochainComplex.{u} :=
  (smoothRow S (complement K)).X₁

abbrev smoothInclusion (K : Supports M) : smoothRelative S K ⟶ smoothCochains S :=
  (smoothRow S (complement K)).f

def smoothTransition {K L : Supports M} (h : K ≤ L) : smoothRelative S K ⟶ smoothRelative S L :=
  smoothRelativePullback S S (complement L) (complement K) id (smoothId S)
    (fun _ hx => complement_antitone h hx)

instance (K : Supports M) : Mono (smoothInclusion S K) := by
  change Mono (kernel.ι (smoothOpenRestriction S (complement K)))
  infer_instance

theorem smoothTransition_inclusion {K L : Supports M} (h : K ≤ L) :
    smoothTransition S h ≫ smoothInclusion S L = smoothInclusion S K := by
  unfold smoothTransition smoothRelativePullback
  change _ ≫ kernel.ι (smoothOpenRestriction S (complement L)) = smoothInclusion S K
  rw [kernel.lift_ι]
  have hid : smoothCochainMap S S id (smoothId S) = 𝟙 _ := by
    unfold smoothCochainMap
    rw [P202.SmoothSingularComparison.smoothOrdinaryMap_id]
    exact (P202Specs.CohomologyPairs.dualComplexFunctor ℝ ℝ (ComplexShape.down ℤ)).map_id _
  rw [hid, Category.comp_id]
  rfl

def smoothDiagram : Supports M ⥤ RealCochainComplex.{u} where
  obj := smoothRelative S
  map f := smoothTransition S f.le
  map_id K := by
    apply (cancel_mono (smoothInclusion S K)).mp
    rw [Category.id_comp, smoothTransition_inclusion]
  map_comp := by
    intro K L H f g
    apply (cancel_mono (smoothInclusion S H)).mp
    rw [Category.assoc, smoothTransition_inclusion, smoothTransition_inclusion,
      smoothTransition_inclusion]

def smoothUnionModule (q : ℤ) : Submodule ℝ ((smoothCochains S).X q) :=
  ⨆ K : Supports M, LinearMap.range ((smoothInclusion S K).f q).hom

theorem smoothMemUnion (q : ℤ) (c : (smoothCochains S).X q) :
    c ∈ smoothUnionModule S q ↔ ∃ (K : Supports M) (r : (smoothRelative S K).X q),
      (smoothInclusion S K).f q r = c := by
  refine Submodule.mem_iSup_of_directed _ ?_
  apply Monotone.directed_le
  intro K L h c
  rintro ⟨r, rfl⟩
  exact ⟨(smoothTransition S h).f q r,
    congrArg (fun f : smoothRelative S K ⟶ smoothCochains S => f.f q r)
      (smoothTransition_inclusion S h)⟩

theorem smoothUnion_d (p q : ℤ) (c : (smoothCochains S).X p)
    (hc : c ∈ smoothUnionModule S p) : (smoothCochains S).d p q c ∈ smoothUnionModule S q := by
  obtain ⟨K, r, hr⟩ := (smoothMemUnion S p c).mp hc
  refine (smoothMemUnion S q _).mpr ⟨K, (smoothRelative S K).d p q r, ?_⟩
  exact (congrArg (fun f => f r) ((smoothInclusion S K).comm p q)).symm.trans
    (congrArg ((smoothCochains S).d p q) hr)

def smoothUnion : RealCochainComplex.{u} where
  X q := ModuleCat.of ℝ (smoothUnionModule S q)
  d p q := ModuleCat.ofHom (((smoothCochains S).d p q).hom.restrict (smoothUnion_d S p q))
  shape p q h := by
    apply ModuleCat.hom_ext
    ext c
    change (smoothCochains S).d p q c.val = 0
    rw [(smoothCochains S).shape p q h]
    rfl
  d_comp_d' p q k _ _ := by
    apply ModuleCat.hom_ext
    ext c
    change (smoothCochains S).d q k ((smoothCochains S).d p q c.val) = 0
    rw [← ModuleCat.comp_apply, d_comp_d]
    rfl

def smoothIntoUnion (K : Supports M) : smoothRelative S K ⟶ smoothUnion S where
  f q := ModuleCat.ofHom (((smoothInclusion S K).f q).hom.codRestrict (smoothUnionModule S q)
    (fun r => (smoothMemUnion S q _).mpr ⟨K, r, rfl⟩))
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    exact congrArg (fun f => f r) ((smoothInclusion S K).comm p q)

def smoothUnionCocone : Cocone (smoothDiagram S) where
  pt := smoothUnion S
  ι :=
    { app := smoothIntoUnion S
      naturality := fun K L f => by
        change smoothTransition S f.le ≫ smoothIntoUnion S L =
          smoothIntoUnion S K ≫ 𝟙 (smoothUnion S)
        rw [Category.comp_id]
        ext q r
        apply Subtype.ext
        exact congrArg (fun g : smoothRelative S K ⟶ smoothCochains S => g.f q r)
          (smoothTransition_inclusion S f.le) }

def smoothCompactCochains : RealCochainComplex.{u} :=
  colimit (smoothDiagram S)

def smoothUnionComparison : smoothCompactCochains S ⟶ smoothUnion S :=
  colimit.desc (smoothDiagram S) (smoothUnionCocone S)

end Smooth

/-! Complete target types. -/

def ordinaryDiagram_type :=
  ∀ (M : Type u) [TopologicalSpace M], Supports M ⥤ RealCochainComplex.{u}

def smoothDiagram_type :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [T2Space M],
    AtlasData.SmoothManifold n a M → Supports M ⥤ RealCochainComplex.{u}

def ordinaryComplex_type :=
  ∀ (M : Type u) [TopologicalSpace M], RealCochainComplex.{u}

def smoothComplex_type :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [T2Space M],
    AtlasData.SmoothManifold n a M → RealCochainComplex.{u}

def compactCohomology_type :=
  ∀ (M : Type u) [TopologicalSpace M], ℤ → Type u

def ordinaryUnionComparison_type :=
  ∀ (M : Type u) [TopologicalSpace M], ordinaryCompactCochains M ⟶ ordinaryUnion M

def smoothUnionComparison_type :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [T2Space M]
    (S : AtlasData.SmoothManifold n a M), smoothCompactCochains S ⟶ smoothUnion S

def ordinaryUnionIdentification_type : Prop :=
  ∀ (M : Type u) [TopologicalSpace M],
    IsIso (ordinaryUnionComparison M) ∧
      ∀ (K : Supports M) (q : ℤ) (r : ((ordinaryDiagram M).obj K).X q),
        (((colimit.ι (ordinaryDiagram M) K ≫ ordinaryUnionComparison M).f q) r).val =
          (P202Specs.CompactSupport.cochainInclusion ℝ M K).f q r

def smoothUnionIdentification_type : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [T2Space M]
    (S : AtlasData.SmoothManifold n a M),
    IsIso (smoothUnionComparison S) ∧
      ∀ (K : Supports M) (q : ℤ) (r : (smoothRelative S K).X q),
        (((colimit.ι (smoothDiagram S) K ≫ smoothUnionComparison S).f q) r).val =
          (smoothInclusion S K).f q r

def ordinaryUnionKernel_type : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] (q : ℤ) (c : (ordinaryAbsolute M).X q),
    c ∈ ordinaryUnionModule M q ↔
      ∃ K : Supports M, (ordinaryRow (complement K)).g.f q c = 0

def smoothUnionKernel_type : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [T2Space M]
    (S : AtlasData.SmoothManifold n a M) (q : ℤ) (c : (smoothCochains S).X q),
    c ∈ smoothUnionModule S q ↔
      ∃ K : Supports M, (smoothOpenRestriction S (complement K)).f q c = 0

def ordinaryUnionVanishing_type : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] (q : ℕ) (c : (ordinaryAbsolute M).X (q : ℤ)),
    c ∈ ordinaryUnionModule M (q : ℤ) ↔ ∃ K : Supports M,
      ∀ σ, P202Specs.RelativeSingularChains.InSubspace (openPair (complement K)) q σ →
        evaluateOrdinary (TopCat.of M) c σ = 0

def smoothUnionVanishing_type : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [T2Space M]
    (S : AtlasData.SmoothManifold n a M) (q : ℕ) (c : (smoothCochains S).X (q : ℤ)),
    c ∈ smoothUnionModule S (q : ℤ) ↔ ∃ K : Supports M,
      ∀ σ : SupportedSmoothSimplex S (complement K) q, evaluateSmoothCochain S c σ.val = 0

def ordinaryUnionDifferential_type : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] (p q : ℤ) (c : (ordinaryUnion M).X p),
    ((ordinaryUnion M).d p q c).val = (ordinaryAbsolute M).d p q c.val

def smoothUnionDifferential_type : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [T2Space M]
    (S : AtlasData.SmoothManifold n a M) (p q : ℤ) (c : (smoothUnion S).X p),
    ((smoothUnion S).d p q c).val = (smoothCochains S).d p q c.val

end Top03Specs.DeRham.CompactCochains
