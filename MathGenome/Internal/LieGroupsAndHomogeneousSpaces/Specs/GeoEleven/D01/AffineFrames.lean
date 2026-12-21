import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GenomeAffine
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0102

open Set
open scoped ContDiff Manifold
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.FrameData
  SmoothManifolds.SectionExtension
open P202.ConnectionData

namespace Specs.GeoEleven.AffineFrames

noncomputable section

universe u v w t
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- An arbitrary open cover equipped with a smooth row frame on each member. -/
structure FrameCoverData (B : SmoothVectorBundle S r ι E) (κ : Type t) where
  domain : κ → Set M
  isOpen_domain : ∀ k, IsOpen (domain k)
  covers : ∀ p : M, ∃ k, p ∈ domain k
  frame : ∀ k, LocalFrame B (domain k) (isOpen_domain k)

/-- A square matrix whose entries are smooth one-forms on a frame domain. -/
structure LocalFormsData (S : SmoothManifold n a M) (r : ℕ) (U : Set M) where
  form : ∀ p : U, Fin r → Fin r → TangentSpace S p.val →ₗ[ℝ] ℝ
  smooth : ∀ i j,
    ManifoldSmoothOn S.smoothStructure.val (cotangentBundle S).totalManifold.smoothStructure.val
      (fun q => (⟨q, totalSection (E := fun p => Module.Dual ℝ (TangentSpace S p)) (fun p : U => form p i j) q⟩ :
        Bundle.TotalSpace (Euclidean n) (fun p => Module.Dual ℝ (TangentSpace S p)))) U

def matrixValue {U : Set M} (Ω : LocalFormsData S r U) (p : U) (v : TangentSpace S p.val) :
    Matrix (Fin r) (Fin r) ℝ := fun i j => Ω.form p i j v

/-- The inhomogeneous gauge transformation on each intersection. The reverse
transition is the actual inverse of the forward transition. -/
def CompatibleValue {κ : Type t} (A : FrameCoverData B κ)
    (Ω : ∀ k, LocalFormsData S r (A.domain k)) : Prop :=
  ∀ k l (p : ↑(A.domain k ∩ A.domain l)) (v : TangentSpace S p.val),
    let h : IsOpen (A.domain k ∩ A.domain l) := (A.isOpen_domain k).inter (A.isOpen_domain l)
    let b := restrictFrame (hU := h) (A.frame k) inter_subset_left
    let c := restrictFrame (hU := h) (A.frame l) inter_subset_right
    matrixValue (Ω l) ⟨p.val, p.property.2⟩ v =
      localTransition c b p * matrixValue (Ω k) ⟨p.val, p.property.1⟩ v *
        localTransition b c p + localTransition c b p * localTransitionDerivative b c p v

/-- The derivative in the fiber is synthesized from the derivative of the
coefficient column plus the connection matrix acting on that column. -/
def localValue {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU)
    (Ω : LocalFormsData S r U) (s : ∀ p : U, E p.val) (p : U) (v : TangentSpace S p.val) :
    E p.val :=
  (b.basis p).equivFun.symm (fun i =>
    scalarDerivative S (totalize (fun q : U => coefficients b s q i)) p.val v +
      ∑ j, Ω.form p i j v * coefficients b s p j)

/-- Representation on all local section germs, with arbitrary tangent input. -/
def RepresentsValue {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU)
    (Ω : LocalFormsData S r U) (C : Connection B) : Prop :=
  ∀ (s : LocalSection B U hU) (p : U) (v : TangentSpace S p.val),
    pointDerivative C (totalSection s.val) p.val v = localValue b Ω s.val p v

set_option linter.checkUnivs false

abbrev frameCoverValue := @FrameCoverData
abbrev localFormsValue := @LocalFormsData

def frameCoverType := type_of% @FrameCoverData
def localFormsType := type_of% @LocalFormsData
def matrixType := type_of% @matrixValue
def compatibleType := type_of% @CompatibleValue
def localValueType := type_of% @localValue
def representsType := type_of% @RepresentsValue

def connectionFormsType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Connection B)
    {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU),
    ∃ Ω : LocalFormsData S r U, Ω.form = connectionForm C b ∧ RepresentsValue b Ω C

def connectionCoverType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {κ : Type t} (A : FrameCoverData B κ)
    (C : Connection B),
    ∃ Ω : ∀ k, LocalFormsData S r (A.domain k),
      CompatibleValue A Ω ∧
        ∀ k, (Ω k).form = connectionForm C (A.frame k) ∧ RepresentsValue (A.frame k) (Ω k) C

def frameGaugeType : Prop := Specs.Geo0701.C0102.local_frame_transformationType.{u,v,w}

def glueType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {κ : Type t} (A : FrameCoverData B κ)
    (Ω : ∀ k, LocalFormsData S r (A.domain k)), CompatibleValue A Ω →
    ∃! C : Connection B, ∀ k, RepresentsValue (A.frame k) (Ω k) C

/-- In a matching atlas the Mathlib affine operation has the same moving-frame
formula on the original tangent fibers, identified by evaluation of germs. -/
def mathlibFramesType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
    GeoEleven.GenomeAtlas.Matches a S →
    ∃ (L : ∀ p : M, _root_.TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p)
      (F : AffineDefs.SmoothVectorFieldValue (M := M) 𝓘(ℝ, E) ≃ₗ[ℝ] Field S)
      (D : AffineDefs.AffineConnectionValue (M := M) 𝓘(ℝ, E) ≃ Connection (tangentBundle S)),
      (∀ p, GeoEleven.GenomeTangent.Evaluates p (L p)) ∧
      (∀ X p, (F X).val p = L p (X p)) ∧
      (∀ C X Y, F (C.cov X Y) = (D C).cov (F X) (F Y)) ∧
      (∀ C {U : Set M} {hU : IsOpen U} (b : LocalFrame (tangentBundle S) U hU),
        ∃ Ω : LocalFormsData S n U, Ω.form = connectionForm (D C) b ∧
          RepresentsValue b Ω (D C) ∧
          ∀ X Y (p : U), L p.val (C.cov X Y p.val) =
            localValue b Ω (fun q : U => L q.val (Y q.val)) p (L p.val (X p.val))) ∧
      (∀ {κ : Type t} (A : FrameCoverData (tangentBundle S) κ)
        (Ω : ∀ k, LocalFormsData S n (A.domain k)), CompatibleValue A Ω →
        ∃! C : AffineDefs.AffineConnectionValue (M := M) 𝓘(ℝ, E),
          ∀ k, RepresentsValue (A.frame k) (Ω k) (D C))

end
end Specs.GeoEleven.AffineFrames
