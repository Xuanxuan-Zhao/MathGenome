import MathGenome.Internal.TopologyRiemannianGeometry.P202.Comparison.DeRhamComparison
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.CompactSupport
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Topology.Sets.Compacts

/-! The intrinsic real de Rham complexes used in Chapter 3. -/
set_option autoImplicit false

noncomputable section

open CategoryTheory
open SmoothManifolds SmoothManifolds.AtlasData SmoothManifolds.ModelData
open SmoothManifolds.BundleOperationsData SmoothManifolds.CovectorData SmoothManifolds.ExteriorData
open SmoothManifolds.DeRhamData SmoothManifolds.MayerVietorisData
open SmoothManifolds.MapData
open TopologicalSpace

universe u

namespace Top03.DeRham

/-- The given topological space with a smooth atlas of Euclidean charts. -/
abbrev Manifold (n : ℕ) (M : Type u) [TopologicalSpace M] :=
  AtlasData.SmoothManifold n .euclidean M

variable {n m l : ℕ} {M N P : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

def cotangent (S : Manifold n M) : CotangentBundle S :=
  Classical.choice (BundleOperations.exists_cotangent S)

def formBundle (S : Manifold n M) (q : ℕ) : FormBundle (cotangent S) q :=
  Classical.choice (ExteriorAlgebraResults.exists_formBundle (cotangent S) q)

def calculus (S : Manifold n M) : Calculus (cotangent S) (formBundle S) :=
  Classical.choice (DeRhamResults.complex_exists (cotangent S) (formBundle S))

/-- Package a nonnegative P104 complex using its own section spaces and differentials. -/
def moduleCochain (A : Cochain.{u}) : CochainComplex (ModuleCat.{u} ℝ) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of ℝ (A.Obj q))
    (fun q => ModuleCat.ofHom (A.d q)) (by
      intro q
      ext x
      exact A.square q x)

def moduleCochainMap {A B : Cochain.{u}} (f : ChainMap A B) :
    moduleCochain A ⟶ moduleCochain B :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom (f.map q)) (by
    intro q
    simp only [moduleCochain, CochainComplex.of_d]
    ext x
    exact f.comm q x)

abbrev extendCochain := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} ℝ)

/-- The canonical identification of a nonnegative term of the extension. -/
def extendDegree (A : Cochain.{u}) (q : ℕ) :
    (extendCochain.obj (moduleCochain A)).X (q : ℤ) ≅ ModuleCat.of ℝ (A.Obj q) :=
  (moduleCochain A).extendXIso ComplexShape.embeddingUpNat rfl

theorem smoothId (S : Manifold n M) : MapData.IsSmoothMap S S id :=
  SmoothManifolds.manifoldContDiff_id _ _ S.smoothStructure.property.1

theorem smoothComp {S : Manifold n M} {T : Manifold m N} {U : Manifold l P}
    {f : M → N} {g : N → P} (hf : MapData.IsSmoothMap S T f) (hg : MapData.IsSmoothMap T U g) :
    MapData.IsSmoothMap S U (g ∘ f) :=
  SmoothManifolds.manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 f g hf hg

abbrev openManifold (S : Manifold n M) (U : Opens M) : Manifold n U :=
  P202.DeRhamComparison.openSubmanifold S U

abbrev restrictedCalculus (S : Manifold n M) (U : Opens M) :
    OpenCalculus (cotangent S) (formBundle S) U :=
  P202Specs.CochainCoverDescent.formOpenCalculus (cotangent S) (formBundle S) U

end Top03.DeRham

namespace Specs.Top03.DeRham

open _root_.Top03.DeRham

variable {n m l : ℕ} {M N P : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

def FormsType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
  Manifold n M → CochainComplex (ModuleCat.{u} ℝ) ℤ

def formsValue : FormsType.{u} :=
  fun S => extendCochain.obj (moduleCochain (globalComplex (calculus S)))

def PullbackChainType := ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M]
  [TopologicalSpace N] (S : Manifold n M) (T : Manifold m N)
  (f : M → N), MapData.IsSmoothMap S T f →
  ChainMap (globalComplex (calculus T)) (globalComplex (calculus S))

def pullbackChainValue : PullbackChainType.{u} := fun S T f hf =>
  OpenForms.globalPullChain (calculus S) (calculus T) f hf
    (SmoothManifolds.differential S T f hf)
    (SmoothManifolds.differential_spec S T f hf)

def PullbackFormsType := ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M]
  [TopologicalSpace N] (S : Manifold n M) (T : Manifold m N)
  (f : M → N), MapData.IsSmoothMap S T f → (formsValue T ⟶ formsValue S)

def pullbackFormsValue : PullbackFormsType.{u} := fun S T f hf =>
  extendCochain.map (moduleCochainMap (pullbackChainValue S T f hf))

def CompactComplementType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
  Manifold n M → Compacts M → Opens M

def compactComplementValue : CompactComplementType.{u} := fun S K =>
  letI := S.topologicalManifold.hausdorff
  ⟨(K : Set _)ᶜ, K.isCompact'.isClosed.isOpen_compl⟩

def compactCalculus (S : Manifold n M) :=
  CompactSupportResults.supportedCalculus (calculus S) ⊤

def compactFormsValue : FormsType.{u} := fun S =>
  extendCochain.obj (moduleCochain (compactCalculus S).complex)

def CompactFormsInclusionType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (S : Manifold n M), compactFormsValue S ⟶ formsValue S

def compactFormsInclusionValue : CompactFormsInclusionType.{u} := fun S =>
  extendCochain.map (moduleCochainMap (compactCalculus S).inclusion)

def RestrictFormsType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (S : Manifold n M) (U : Opens M), formsValue S ⟶ formsValue (openManifold S U)

def restrictFormsValue : RestrictFormsType.{u} := fun S U =>
  pullbackFormsValue (openManifold S U) S Subtype.val
    (P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U)

def RestrictBetweenType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (S : Manifold n M) (U V : Opens M), V ≤ U →
    (formsValue (openManifold S U) ⟶ formsValue (openManifold S V))

def restrictBetweenValue : RestrictBetweenType.{u} := fun S U V h =>
  pullbackFormsValue (openManifold S V) (openManifold S U)
    (P202.DeRhamComparison.openInclusionMap U V h)
    (P202.DeRhamComparison.openInclusionMap_smooth S U V h)

def RestrictedFormsType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
  Manifold n M → Opens M → CochainComplex (ModuleCat.{u} ℝ) ℤ

def restrictedFormsValue : RestrictedFormsType.{u} := fun S U =>
  extendCochain.obj (moduleCochain (restrictedCalculus S U).complex)

def AmbientRestrictionType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (S : Manifold n M) (U : Opens M), formsValue S ⟶ restrictedFormsValue S U

def ambientRestrictionValue : AmbientRestrictionType.{u} := fun S U =>
  extendCochain.map (moduleCochainMap
    (OpenForms.globalRestriction (calculus S) U (restrictedCalculus S U)))

def OpenFormsComparisonType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (S : Manifold n M) (U : Opens M), restrictedFormsValue S U ⟶ formsValue (openManifold S U)

def openFormsComparisonChain (S : Manifold n M) (U : Opens M) :
    ChainMap (restrictedCalculus S U).complex (globalComplex (calculus (openManifold S U))) :=
  P202.DeRhamComparison.openFormsPullbackChain S U (calculus S)
    (calculus (openManifold S U)) (restrictedCalculus S U)

def openFormsComparisonValue : OpenFormsComparisonType.{u} := fun S U =>
  extendCochain.map (moduleCochainMap (openFormsComparisonChain S U))

end Specs.Top03.DeRham

namespace Top03.DeRham

open _root_.Specs.Top03.DeRham

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

abbrev formsDegree (S : Manifold n M) (q : ℕ) :=
  extendDegree (globalComplex (calculus S)) q

abbrev compactFormsDegree (S : Manifold n M) (q : ℕ) :=
  extendDegree (compactCalculus S).complex q

abbrev restrictedFormsDegree (S : Manifold n M) (U : Opens M) (q : ℕ) :=
  extendDegree (restrictedCalculus S U).complex q

abbrev restrictedFormsSections (S : Manifold n M) (U : Opens M) (q : ℕ) :=
  P202Specs.CochainCoverDescent.openFormEquiv (restrictedCalculus S U) q

end Top03.DeRham

namespace Specs.Top03.DeRham

open _root_.Top03.DeRham

def ExtendCochainMapDegree : Prop :=
  ∀ {A B : Cochain.{u}} (f : ChainMap A B) (q : ℕ),
    (extendCochain.map (moduleCochainMap f)).f (q : ℤ) ≫ (extendDegree B q).hom =
      (extendDegree A q).hom ≫ ModuleCat.ofHom (f.map q)

def ExtendCochainDifferential : Prop :=
  ∀ (A : Cochain.{u}) (q : ℕ),
    (extendCochain.obj (moduleCochain A)).d (q : ℤ) ((q + 1 : ℕ) : ℤ) ≫
        (extendDegree A (q + 1)).hom =
      (extendDegree A q).hom ≫ ModuleCat.ofHom (A.d q)

def FormsNegative : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (j : ℤ),
    j < 0 → Limits.IsZero ((formsValue S).X j) ∧ Limits.IsZero ((compactFormsValue S).X j)

def FormsEmpty : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [IsEmpty M] (S : Manifold n M) (j : ℤ),
    Limits.IsZero ((formsValue S).X j) ∧ Limits.IsZero ((compactFormsValue S).X j)

def PullbackChainField : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N) (hf : MapData.IsSmoothMap S T f)
    (q : ℕ) (ω : (calculus T).forms q),
    ((pullbackChainValue S T f hf).map q ω).val =
      FormPullbackData.pullbackField S T f (SmoothManifolds.differential S T f hf) ω.val

def PullbackChainSupport : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N) (hf : MapData.IsSmoothMap S T f)
    (q : ℕ) (ω : (calculus T).forms q),
    ModelData.sectionSupport ((pullbackChainValue S T f hf).map q ω).val ⊆ f ⁻¹' ModelData.sectionSupport ω.val

def PullbackFormsId : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    pullbackFormsValue S S id (smoothId S) = 𝟙 (formsValue S)

def PullbackFormsComp : Prop :=
  ∀ {n m l : ℕ} {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : Manifold n M) (T : Manifold m N) (U : Manifold l P)
    (f : M → N) (g : N → P) (hf : MapData.IsSmoothMap S T f) (hg : MapData.IsSmoothMap T U g),
    pullbackFormsValue S U (g ∘ f) (smoothComp hf hg) =
      pullbackFormsValue T U g hg ≫ pullbackFormsValue S T f hf

def OpenFormsComparisonIsIso : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (U : Opens M),
    IsIso (openFormsComparisonValue S U)

def OpenFormsComparisonField : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (U : Opens M)
    (q : ℕ) (ω : (restrictedCalculus S U).complex.Obj q) (p : U),
    ((openFormsComparisonChain S U).map q ω).val p =
      FormPullbackData.fiberPullback
        (V := TangentData.TangentSpace (openManifold S U) p) (W := TangentData.TangentSpace S p.val) q
        (P202.DeRhamComparison.openInclusionTangentEquiv S U p).toLinearMap
        ((restrictedCalculus S U).field q ω p)

def RestrictFormsComparison : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (U : Opens M),
    ambientRestrictionValue S U ≫ openFormsComparisonValue S U = restrictFormsValue S U

def RestrictFormsNested : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : Manifold n M) (U V : Opens M) (h : V ≤ U),
    restrictFormsValue S U ≫ restrictBetweenValue S U V h = restrictFormsValue S V

def RestrictBetweenComp : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : Manifold n M) (U V W : Opens M) (h : V ≤ U) (k : W ≤ V),
    restrictBetweenValue S U V h ≫ restrictBetweenValue S V W k =
      restrictBetweenValue S U W (k.trans h)

def RestrictBetweenId : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (U : Opens M),
    restrictBetweenValue S U U le_rfl = 𝟙 (formsValue (openManifold S U))

def CompactComplementCoe : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (K : Compacts M),
    (compactComplementValue S K : Set M) = (K : Set M)ᶜ

def CompactComplementAntitone : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    Antitone (compactComplementValue S)

def CompactFormsInclusionRange : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (q : ℕ)
    (ω : (calculus S).forms q),
    IsCompact (ModelData.sectionSupport ω.val) ↔
      ∃ x : (compactFormsValue S).X (q : ℤ),
        (formsDegree S q).hom ((compactFormsInclusionValue S).f (q : ℤ) x) = ω

def CompactFormsInclusionMono : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    Mono (compactFormsInclusionValue S)

end Specs.Top03.DeRham
