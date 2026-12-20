import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0102

set_option autoImplicit false

namespace Specs.Geo0702.Core.BundleCalculus

universe u v w z t

def local_frame_formulaType : Prop :=
  Specs.Geo0701.C0102.local_frame_formulaType.{u,v,w}

def local_frame_synthesisType : Prop :=
  Specs.Geo0701.C0102.local_frame_synthesisType.{u,v,w}

def connectionForm_smoothType : Prop :=
  Specs.Geo0701.C0102.connectionForm_smoothType.{u,v,w}

def connectionForm_characterizationType : Prop :=
  Specs.Geo0701.C0102.connectionForm_characterizationType.{u,v,w}

def local_frame_transformationType : Prop :=
  Specs.Geo0701.C0102.local_frame_transformationType.{u,v,w}

def connectionForm_restrictionType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.connectionForm_restrictionType.{u,v,w}

def canonical_pullback_exists_uniqueType : Prop :=
  Specs.Geo0701.C0102.canonical_pullback_exists_uniqueType.{u,v,w}

def pullback_frame_existsType : Prop :=
  P202Specs.Geometry.ConnectionCalculus.pullback_frame_existsType.{u,v,w}

def pullbackSection_smoothType : Prop :=
  Specs.Geo0701.C0102.pullbackSection_smoothType.{u,v,w}

def dual_bundle_existsType : Prop :=
  Specs.Geo0701.C0102.dual_bundle_existsType.{u,v,w}

def dual_exists_uniqueType : Prop :=
  Specs.Geo0701.C0102.dual_exists_uniqueType.{u,v,w}

def tensor_bundle_existsType : Prop :=
  Specs.Geo0701.C0102.tensor_bundle_existsType.{u,v,w,z,t}

def tensor_exists_uniqueType : Prop :=
  Specs.Geo0701.C0102.tensor_exists_uniqueType.{u,v,t,w,z}

def tensorSection_smoothType : Prop :=
  Specs.Geo0701.C0102.tensorSection_smoothType.{u,v,w,z,t}

def evaluation_contraction_smoothType : Prop :=
  Specs.Geo0701.C0102.evaluation_contraction_smoothType.{u,v,w}

def evaluation_contraction_derivativeType : Prop :=
  Specs.Geo0701.C0102.evaluation_contraction_derivativeType.{u,v,w}

def dual_pullback_compatibilityType : Prop :=
  P202Specs.Geometry.InducedConnections.dual_pullback_compatibilityType.{u,v,w}

def tensor_pullback_compatibilityType : Prop :=
  P202Specs.Geometry.InducedConnections.tensor_pullback_compatibilityType.{u,v,t,w,z}

def mixed_calculus_existsType : Prop :=
  Specs.Geo0701.C0102.mixed_calculus_existsType.{u,v,w}

def curve_frame_formulaType : Prop :=
  Specs.Geo0701.C0102.curve_frame_formulaType.{u,v,w}

def segment_derivativeType : Prop :=
  Specs.Geo0701.C0102.segment_derivativeType.{u,v,w}

def curve_derivative_sectionType : Prop :=
  Specs.Geo0701.C0102.curve_derivative_sectionType.{u,v,w}

def covariantDerivativeWithin_reparamType : Prop :=
  Specs.Geo0701.C0102.covariantDerivativeWithin_reparamType.{u,v,w}

def balanced_product_derivativeType : Prop :=
  Specs.Geo0701.C0102.balanced_product_derivativeType.{u,v,w,z,t}

def curve_dual_contraction_c1Type : Prop :=
  P202Specs.Geometry.InducedConnections.curve_dual_contraction_c1Type.{u,v,w}

def curve_tensor_product_c1Type : Prop :=
  P202Specs.Geometry.InducedConnections.curve_tensor_product_c1Type.{u,v,t,w,z}

open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.FrameData
  SmoothManifolds.BundleOperationsData SmoothManifolds.SectionExtensionData
open P202.ConnectionData P202.InducedConnectionData
open Geo0702.BundleData



/-- Restricting globally defined inputs gives the original covariant derivative. -/
def restrict_globalType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M]
    {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (C : Connection B),
  ∀ (U : Set M) (hU : IsOpen U) (X : Field S) (s : Section B) (p : U),
    (restrictConnection C U hU (restrictGlobalSection X U hU)
      (restrictGlobalSection s U hU)).val p = (C.cov X s).val p.val

/-- Successive restrictions agree with direct restriction. -/
def restrict_restrictType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M]
    {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (C : Connection B),
  ∀ {U V : Set M} {hU : IsOpen U} {hV : IsOpen V} (hUV : U ⊆ V)
    (X : LocalSection (tangentBundle S) V hV) (s : LocalSection B V hV),
    restrictConnection C U hU (restrictLocalSection X hUV) (restrictLocalSection s hUV) =
      restrictLocalSection (restrictConnection C V hV X s) hUV

/-- In a pulled-back frame the derivative of an arbitrary smooth field along F
is the source-domain coefficient derivative plus the connection matrix on dF(v). -/
def pullback_local_formulaType : Prop :=
  ∀ {n m r : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (C : Connection B),
  ∀ (F : N → M) (hF : IsSmoothMap T S F) (P : PullbackBundle B T F),
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle), P202.PullbackData.IsPullback B C F hF P D →
    ∀ {U : Set M} (hU : IsOpen U) (hV : IsOpen (F ⁻¹' U))
      (e : LocalFrame B U hU) (c : LocalFrame P.space.bundle (F ⁻¹' U) hV),
      (∀ j q, c.section_ j q = e.section_ j ⟨F q.val, q.property⟩) →
      ∀ (s : LocalSection P.space.bundle (F ⁻¹' U) hV)
        (q : F ⁻¹' U) (v : TangentSpace T q.val),
        pointDerivative D (SmoothManifolds.SectionExtension.totalSection s.val) q.val v =
          P202.PullbackData.localFormula B C F hF P U hU hV e c s q v

def dual_pointDerivativeType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M]
    {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (C : Connection B),
  ∀ (D : DualBundle B),
    letI := D.space.topology
    ∀ (K : Connection D.space.bundle), DualRule C D K →
      ∀ (l : Section D.space.bundle) (s : Section B) (p : M) (v : TangentSpace S p),
        (pointDerivative K l.val p v) (s.val p) =
          scalarDerivative S (fun q => l.val q (s.val q)) p v -
            l.val p (pointDerivative C s.val p v)

def tensor_pointDerivativeType : Prop :=
  ∀ {n r k : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M]
    {S : SmoothManifold n a M}
    {ι : Type v} {κ : Type t} {E : M → Type w} {G : M → Type z}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (G p)] [∀ p, Module ℝ (G p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) G)]
    (B : SmoothVectorBundle S r ι E) (C : Connection B),
  ∀ (A : SmoothVectorBundle S k κ G) (K : Connection A) (H : TensorBundle B A),
    letI := H.space.topology
    ∀ (D : Connection H.space.bundle), TensorRule C K H D →
    ∀ (s : Section B) (l : Section A) (x : Section H.space.bundle),
      (∀ p, x.val p = TensorProduct.tmul ℝ (s.val p) (l.val p)) →
      ∀ (p : M) (v : TangentSpace S p),
        pointDerivative D x.val p v =
          TensorProduct.tmul ℝ (pointDerivative C s.val p v) (l.val p) +
            TensorProduct.tmul ℝ (s.val p) (pointDerivative K l.val p v)

def evaluation_pointDerivativeType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M]
    {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (C : Connection B),
  ∀ (D : DualBundle B),
    letI := D.space.topology
    ∀ (K : Connection D.space.bundle), DualRule C D K →
    ∀ (H : TensorBundle D.space.bundle B),
    letI := H.space.topology
    ∀ (L : Connection H.space.bundle), TensorRule K C H L →
    ∀ (s : Section H.space.bundle) (p : M) (v : TangentSpace S p),
      scalarDerivative S (fun q => evaluationContraction (s.val q)) p v =
        evaluationContraction (pointDerivative L s.val p v)

def evaluation_along_mapType : Prop :=
  ∀ {n m r : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (C : Connection B),
  ∀ (D : DualBundle B),
    letI := D.space.topology
    ∀ (K : Connection D.space.bundle), DualRule C D K →
    ∀ (H : TensorBundle D.space.bundle B),
    letI := H.space.topology
    ∀ (L : Connection H.space.bundle), TensorRule K C H L →
    ∀ (F : N → M) (hF : IsSmoothMap T S F) (P : PullbackBundle H.space.bundle T F),
    letI := P.space.topology
    ∀ (L' : Connection P.space.bundle), P202.PullbackData.IsPullback H.space.bundle L F hF P L' →
    ∀ (s : Section P.space.bundle) (q : N) (v : TangentSpace T q),
      scalarDerivative T (fun z => evaluationContraction (s.val z)) q v =
        evaluationContraction (pointDerivative L' s.val q v)



/-- Realification of complex linearity for the derivative at any tangent vector. -/
def complex_pointDerivativeType : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M]
    {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E} (J : ComplexStructure B) (C : Connection B),
  IsComplexConnection J C →
  ∀ (s : Section B) (p : M) (v : TangentSpace S p),
    pointDerivative C (J.mulISection s).val p v = J.mulI p (pointDerivative C s.val p v)

/-- Complex linearity also holds on arbitrary open germs of smooth sections. -/
def complex_local_derivativeType : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M]
    {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E} (J : ComplexStructure B) (C : Connection B),
  IsComplexConnection J C →
  ∀ {U : Set M} {hU : IsOpen U} (s t : LocalSection B U hU),
    (∀ p, t.val p = J.mulI p.val (s.val p)) →
    ∀ (p : U) (v : TangentSpace S p.val),
      pointDerivative C (SmoothManifolds.SectionExtension.totalSection t.val) p.val v =
        J.mulI p.val (pointDerivative C (SmoothManifolds.SectionExtension.totalSection s.val) p.val v)

/-- The connection matrix in an arbitrary complex-adapted frame is complex
linear. The frame is ordered as the real generators followed by their i-multiples. -/
def complex_frame_matrixType : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M]
    {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E} (J : ComplexStructure B) (C : Connection B),
  IsComplexConnection J C →
  ∀ {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU),
    (∀ (p : U) (j : Fin k), e.section_ (Fin.natAdd k j) p =
      J.mulI p.val (e.section_ (Fin.castAdd k j) p)) →
    ∀ (p : U) (v : TangentSpace S p.val) (x : Euclidean (k + k)),
      (connectionMatrix C e p v).mulVec (modelI k x) =
        modelI k ((connectionMatrix C e p v).mulVec x)

/-- In complex coordinates, the realified formula is d + A with complex
entries given by the two components of each complex generator's derivative. -/
def complex_local_frame_formulaType : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E} (J : ComplexStructure B) (C : Connection B),
    IsComplexConnection J C →
    ∀ {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU),
      (∀ (p : U) (j : Fin k), e.section_ (Fin.natAdd k j) p =
        J.mulI p.val (e.section_ (Fin.castAdd k j) p)) →
      ∀ (s : LocalSection B U hU) (p : U) (v : TangentSpace S p.val) (i : Fin k),
        let re := Fin.castAdd k
        let im := Fin.natAdd k
        let x := coefficients e s.val
        let A := connectionMatrix C e p v
        let dx := fun j => scalarDerivative S (totalize (fun q => x q j)) p.val v
        let y := (e.basis p).equivFun
          (pointDerivative C (SmoothManifolds.SectionExtension.totalSection s.val) p.val v)
        Complex.mk (y (re i)) (y (im i)) =
          Complex.mk (dx (re i)) (dx (im i)) + ∑ j : Fin k,
            Complex.mk (A (re i) (re j)) (A (im i) (re j)) * Complex.mk (x p (re j)) (x p (im j))

/-- Along any smooth map, differentiating the i-multiple of an arbitrary
smooth field is the i-multiple of its derivative. Its i-multiple is smooth. -/
def complex_along_mapType : Prop :=
  ∀ {n m k : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E} (J : ComplexStructure B) (C : Connection B),
  IsComplexConnection J C →
  ∀ (F : N → M) (hF : IsSmoothMap T S F) (P : PullbackBundle B T F),
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle), P202.PullbackData.IsPullback B C F hF P D →
    ∀ s : Section P.space.bundle,
      SmoothSection P.space.bundle (fun q => J.mulI (F q) (s.val q)) ∧
      ∀ (q : N) (v : TangentSpace T q),
        pointDerivative D (fun z => J.mulI (F z) (s.val z)) q v =
          J.mulI (F q) (pointDerivative D s.val q v)

end Specs.Geo0702.Core.BundleCalculus
