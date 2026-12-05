import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerDepth
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary

/-! The resolved boundary is defined over a set of corner charts. Its topology
and coordinate charts are the face-copy constructions in GEO-06 D01.02. -/
namespace Specs.Geo06.ResolvedCornerBoundary

open Set Filter
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.CornerData
open _root_.SmoothManifolds.CornerProductData _root_.SmoothManifolds.AtlasData
open Specs.Geo06.CornerManifolds (IsCornerAtlas CornerManifoldAt maximalExtensionAt
  CornerMapContDiffIn mixedOrdinaryCornerAtlas)
open Specs.Geo06.CornerDepth (depth)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue faceRestrictionAtlasValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open scoped Topology

universe u

set_option linter.unusedVariables false

/-- Germs of actual subsets of the base, witnessed by a constrained chart face. -/
def LocalFaceGerm {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (p : M) :=
  {g : Filter.Germ (𝓝 p) Prop // ∃ c ∈ A, p ∈ c.2.source ∧
    ∃ i : Fin n, i.val < c.1.val ∧ (c.2 p).val i = 0 ∧ g = chartFaceGerm c p i}

def chartFaceAt {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (c : CornerChart n M) (hc : c ∈ A)
    (p : M) (hp : p ∈ c.2.source) (i : activeCoordinates (c.2 p)) :
    LocalFaceGerm A p :=
  ⟨chartFaceGerm c p i.val, c, hc, hp, i.val, (Finset.mem_filter.mp i.property).2.1,
    (Finset.mem_filter.mp i.property).2.2, rfl⟩

abbrev ResolvedFaceSpace {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) := Σ p : M, LocalFaceGerm A p

def faceProjection {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) : ResolvedFaceSpace A → M := Sigma.fst

def faceSheet {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (c : CornerChart n M) (i : Fin n) (U : Set M) :
    Set (ResolvedFaceSpace A) :=
  {q | q.1 ∈ U ∧ q.1 ∈ c.2.source ∧ (c.2 q.1).val i = 0 ∧
    q.2.val = chartFaceGerm c q.1 i}

@[instance_reducible] def faceSpaceTopology {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) : TopologicalSpace (ResolvedFaceSpace A) :=
  TopologicalSpace.generateFrom {s | ∃ c ∈ A, ∃ i : Fin n,
    i.val < c.1.val ∧ ∃ U : Set M, IsOpen U ∧ s = faceSheet A c i U}

instance {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Set (CornerChart n M)) :
    TopologicalSpace (ResolvedFaceSpace A) := faceSpaceTopology A

def chartFaceLift {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (c : CornerChart n M) (hc : c ∈ A)
    (i : Fin n) (hi : i.val < c.1.val) : ChartFacePatch c i → ResolvedFaceSpace A :=
  fun p => ⟨p.val, ⟨chartFaceGerm c p.val i, c, hc, p.property.1, i, hi, p.property.2, rfl⟩⟩

def IsResolvedFaceChart {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart (n + 1) M)) (e : CornerChart n (ResolvedFaceSpace A)) : Prop :=
  ∃ c ∈ A, ∃ i : Fin (n + 1), i.val < c.1.val ∧
    e.1 = faceConstraintCount c.1 ∧ e.2.source = faceSheet A c i univ ∧
    ∀ q ∈ e.2.source, (e.2 q).val = i.removeNth ((c.2 q.1).val)

def LocalFaceGermType := type_of% @LocalFaceGerm
def LocalFaceGermValue : LocalFaceGermType.{u} := @LocalFaceGerm
def chartFaceAtType := type_of% @chartFaceAt
def chartFaceAtValue : chartFaceAtType.{u} := @chartFaceAt
def ResolvedFaceSpaceType := type_of% @ResolvedFaceSpace
def ResolvedFaceSpaceValue : ResolvedFaceSpaceType.{u} := @ResolvedFaceSpace
def faceProjectionType := type_of% @faceProjection
def faceProjectionValue : faceProjectionType.{u} := @faceProjection
def faceSheetType := type_of% @faceSheet
def faceSheetValue : faceSheetType.{u} := @faceSheet
def faceSpaceTopologyType := type_of% @faceSpaceTopology
def faceSpaceTopologyValue : faceSpaceTopologyType.{u} := @faceSpaceTopology
def chartFaceLiftType := type_of% @chartFaceLift
def chartFaceLiftValue : chartFaceLiftType.{u} := @chartFaceLift
def IsResolvedFaceChartType := type_of% @IsResolvedFaceChart
def IsResolvedFaceChartValue : IsResolvedFaceChartType.{u} := @IsResolvedFaceChart

/-- The constrained face is the germ of the closure of its depth-one sheet. -/
def face_germ_closureType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (c : CornerChart n M)
    {p : M}, p ∈ c.2.source → ∀ i : activeCoordinates (c.2 p),
      chartFaceGerm c p i.val = Filter.Germ.ofFun (fun q =>
        q ∈ closure {q | q ∈ c.2.source ∧ (c.2 q).val i.val = 0 ∧
          ∀ j : Fin n, j.val < c.1.val → j ≠ i.val → 0 < (c.2 q).val j})

/-- On overlaps the coordinate labels are identified by their actual germs. -/
def chart_face_germ_transitionType : Prop :=
  ∀ {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M] (hr : 1 ≤ r)
    {A : Set (CornerChart n M)}, IsCornerAtlas r A →
    ∀ c ∈ A, ∀ d ∈ A, ∀ p, p ∈ c.2.source → p ∈ d.2.source →
      ∃ σ : activeCoordinates (d.2 p) ≃ activeCoordinates (c.2 p),
        ∀ j, chartFaceGerm d p j.val = chartFaceGerm c p (σ j).val

def chart_face_germsType : Prop :=
  ∀ {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M] (hr : 1 ≤ r)
    {A : Set (CornerChart n M)}, IsCornerAtlas r A →
    ∀ c (hc : c ∈ A) p (hp : p ∈ c.2.source),
      Function.Bijective (chartFaceAt A c hc p hp)

def local_face_cardinalityType : Prop :=
  ∀ {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M] (hr : 1 ≤ r)
    {A : Set (CornerChart n M)}, IsCornerAtlas r A → ∀ p : M,
      Finite (LocalFaceGerm A p) ∧ Nat.card (LocalFaceGerm A p) = depth A p

/-- A full base chart lifts to its finite, pairwise disjoint open face copies. -/
def face_sheets_overType : Prop :=
  ∀ {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M] (hr : 1 ≤ r)
    {A : Set (CornerChart n M)}, IsCornerAtlas r A → ∀ c (hc : c ∈ A),
      let I := {i : Fin n // i.val < c.1.val}
      (faceProjection A ⁻¹' c.2.source = ⋃ i : I, faceSheet A c i.val univ) ∧
      Pairwise (fun i j : I => Disjoint (faceSheet A c i.val univ) (faceSheet A c j.val univ)) ∧
      ∀ i : I, Topology.IsOpenEmbedding (chartFaceLift A c hc i.val i.property) ∧
        range (chartFaceLift A c hc i.val i.property) = faceSheet A c i.val univ

def face_projection_properType : Prop :=
  ∀ {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M] (hr : 1 ≤ r)
    {A : Set (CornerChart n M)}, IsCornerAtlas r A → IsProperMap (faceProjection A)

def resolved_boundary_zeroType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] (A : Set (CornerChart 0 M)),
    IsEmpty (ResolvedFaceSpace A) ∧ Nonempty (CornerManifoldAt ⊤ 0 (ResolvedFaceSpace A))

def exists_face_chartType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Set (CornerChart (n + 1) M)}
    (c : CornerChart (n + 1) M), c ∈ A →
    ∀ (i : Fin (n + 1)), i.val < c.1.val → Nonempty (ChartFacePatch c i) →
      ∃ e : CornerChart n (ResolvedFaceSpace A),
        e.1 = faceConstraintCount c.1 ∧ e.2.source = faceSheet A c i univ ∧
        (∀ q ∈ e.2.source, (e.2 q).val = i.removeNth ((c.2 q.1).val)) ∧
        ∀ x ∈ e.2.target,
          (c.2 (faceProjection A (e.2.symm x))).val = i.insertNth 0 x.val

/-- The actual face charts generate the class-r structure with its sheet topology. -/
def resolved_corner_structureType : Prop :=
  ∀ {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] (hr : 1 ≤ r)
    {A : Set (CornerChart (n + 1) M)}, IsCornerAtlas r A →
    let F := {e | IsResolvedFaceChart A e}
    IsCornerAtlas r F ∧
    ∃ T : CornerManifoldAt r n (ResolvedFaceSpace A),
      T.atlas = maximalExtensionAt r F ∧ F ⊆ T.atlas

def face_projection_contDiffType : Prop :=
  ∀ {r : ℕ∞} {n : ℕ} {M : Type u} [TopologicalSpace M] (hr : 1 ≤ r)
    {A : Set (CornerChart (n + 1) M)}, IsCornerAtlas r A →
    CornerMapContDiffIn r (maximalExtensionAt r {e | IsResolvedFaceChart A e}) A
      (faceProjection A)

/-- Standard ordinary realization, moving the final half-space constraint to
coordinate zero and keeping the Euclidean models unchanged. -/
noncomputable def ordinaryCoordinates : (n : ℕ) → (a : ModelKind) → ModelOrthantCoordinates n a
  | 0, a => ⟨ContinuousLinearEquiv.refl ℝ _, by
      intro x
      cases a <;> simp [orthantSet, modelSet, halfSpaceSet, modelConstraintCount]⟩
  | n+1, .euclidean => ⟨ContinuousLinearEquiv.refl ℝ _, by
      intro x
      simp [orthantSet, modelSet, modelConstraintCount]⟩
  | n+1, .halfSpace => ⟨
      (LinearEquiv.piCongrLeft' ℝ (fun _ : Fin (n+1) => ℝ)
        (Equiv.swap 0 (Fin.last n))).toContinuousLinearEquiv, by
      intro x
      have hzero : ((LinearEquiv.piCongrLeft' ℝ (fun _ : Fin (n+1) => ℝ)
          (Equiv.swap 0 (Fin.last n))).toContinuousLinearEquiv x) 0 = x (Fin.last n) := by
        simp [LinearEquiv.piCongrLeft', Equiv.piCongrLeft']
      constructor
      · intro h
        change 0 ≤ x (Fin.last n)
        rw [← hzero]
        exact h 0 (by change 0 < 1; decide)
      · intro h i hi
        have he : i = 0 := Fin.ext (by change i.val = 0; change i.val < 1 at hi; omega)
        subst i
        rwa [hzero]⟩

abbrev ordinaryRealization {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (MixedModelChartValue n M)) :=
  maximalExtensionAt ⊤ (mixedOrdinaryCornerAtlas (ordinaryCoordinates n) A)

def ordinary_fiberType : Prop := by
  classical
  exact ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {A : Set (MixedModelChartValue n M)}, IsMixedContDiffAtlas ⊤ A → ∀ p : M,
      Finite (LocalFaceGerm (ordinaryRealization A) p) ∧
      Nat.card (LocalFaceGerm (ordinaryRealization A) p) =
        if p ∈ mixedIntrinsicBoundaryValue A then 1 else 0

/-- The source of the identification is the ordinary boundary with its
subspace topology and the C01.03 induced face restriction structure. -/
def ordinary_boundaryType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {A : Set (MixedModelChartValue (n + 1) M)}, IsMixedContDiffAtlas ⊤ A →
    let P := mixedIntrinsicBoundaryValue A
    let C := ordinaryRealization A
    let F := faceRestrictionAtlasValue P
      {c | (⟨.halfSpace, c⟩ : MixedModelChartValue (n + 1) M) ∈ A}
    ∀ B : SmoothManifold n .euclidean P,
      B.smoothStructure.val = maximalExtension ⊤ F →
      ∃ h : P ≃ₜ ResolvedFaceSpace C,
        (∀ p, faceProjection C (h p) = p.val) ∧
        (let D := ordinaryCornerAtlas (ordinaryCoordinates n .euclidean) B.smoothStructure.val
         let R := maximalExtensionAt ⊤ {e | IsResolvedFaceChart C e}
         CornerMapContDiffIn ⊤ D R h ∧ CornerMapContDiffIn ⊤ R D h.symm) ∧
        ∀ (c : ModelChart (n + 1) .halfSpace M), (⟨.halfSpace, c⟩ : MixedModelChartValue (n+1) M) ∈ A →
          ∀ (b : ModelChart n .euclidean P), b ∈ F →
            b.source = Subtype.val ⁻¹' c.source →
            (∀ p ∈ b.source, ∀ i : Fin n, (b p).val i = (c p.val).val i.castSucc) →
            ∃ e : CornerChart n (ResolvedFaceSpace C), IsResolvedFaceChart C e ∧
              e.2.source = h '' b.source ∧
              ∀ p ∈ b.source, (e.2 (h p)).val =
                (0 : Fin (n + 1)).removeNth
                  ((ordinaryCoordinates (n + 1) .halfSpace).linearEquiv (Fin.snoc (b p).val 0))

end Specs.Geo06.ResolvedCornerBoundary
