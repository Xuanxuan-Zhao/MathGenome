import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDoubleTangent
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C7_4

set_option maxHeartbeats 1000000
noncomputable section
namespace JointTopology.BoundaryNormal
open SmoothManifolds ModelData AtlasData DifferentialData BundleData BundleOperationsData
  TangentData TangentBundleData StableNormalDefs HandleData DoubleTangent BoundaryOrientationData
  Set Topology OrientationData

variable {m n r p : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
  {S : Manifold m a X} {A : Manifold r .euclidean (Euclidean r)}
  {ι : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean p) E)]

abbrev Standard (A : Manifold r .euclidean (Euclidean r)) :=
  A.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart r}

/-- The ambient tangent fibers are kept intrinsic. -/
def Splits {i : X → Euclidean r} (_hi : IsSmoothEmbedding S A i)
    (B : SmoothVectorBundle S p ι E)
    (e : ∀ x, (TangentSpace S x × E x) ≃ₗ[ℝ] TangentSpace A (i x)) : Prop :=
  (∀ x, IsDifferential S A i x ((e x).toLinearMap.comp (LinearMap.inl ℝ _ _))) ∧
  ∃ (V : TangentBundleStructure A) (T : TangentRealization V),
    letI := T.space.topology
    IsSmooth B.totalManifold T.space.bundle.totalManifold
      (fun z => ⟨i z.proj,e z.proj (0,z.snd)⟩)

def quotientType : Prop := ∀ {m r p : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
  {S : Manifold m a X} {A : Manifold r .euclidean (Euclidean r)}
  {ι : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean p) E)]
  {i : X → Euclidean r} (hi : IsSmoothEmbedding S A i)
  (B : SmoothVectorBundle S p ι E), ∀ e, Splits hi B e →
  ∀ (N : StableNormalDefs.NormalBundle hi),
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := N.quotient.topology
    ∃ h : BundleDefs.Isomorphism B N.quotient.bundle,
      ∀ x v, h.val x v = (N.differential x).range.mkQ (e x (0,v))

def Restricted (S : Manifold m a X) {p : ℕ} {ι : Type} {E : X → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean p) E)]
    (B : SmoothVectorBundle S p ι E) : Prop :=
  ∃ (r : ℕ) (A : Manifold r .euclidean (Euclidean r)), Standard A ∧
    ∃ (i : X → Euclidean r) (hi : IsSmoothEmbedding S A i), ∃ e, Splits hi B e

def independenceType : Prop := ∀ {m p q : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
  {S : Manifold m a X} {ι κ : Type} {E F : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean p) E)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean q) F)]
  (B : SmoothVectorBundle S p ι E) (C : SmoothVectorBundle S q κ F),
  Restricted S B → Restricted S C → StablyEquivalent B C

def restrictionType : Prop := ∀ {m : ℕ} (W Y : Body.{0} m), CompactSpace W.X →
  ∀ (l : W.X → Y.X), IsSmoothEmbedding W.smooth Y.smooth l →
  (∃ (r : ℕ) (A : Manifold r .euclidean (Euclidean r)) (std : Standard A)
    (i : Y.X → Euclidean r) (hi : IsSmoothEmbedding Y.smooth A i),
    Nonempty (EuclideanNormal std hi)) ∧
  ∀ {r : ℕ} {A : Manifold r .euclidean (Euclidean r)} (std : Standard A)
    {i : Y.X → Euclidean r} (hi : IsSmoothEmbedding Y.smooth A i)
    (N : EuclideanNormal std hi),
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := N.quotient.topology
    Nonempty (PullbackBundle N.quotient.bundle W.smooth l) ∧
    ∀ P : PullbackBundle N.quotient.bundle W.smooth l,
      letI := P.space.topology
      ∃ (h : IsSmoothEmbedding W.smooth A (i ∘ l)), ∃ e, Splits h P.space.bundle e ∧
        ∀ x v, (N.differential (l x)).range.mkQ (e x (0,v)) = v

def collarsType : Prop := ∀ {n : ℕ} (W : Body.{0} (n+1)),
  ∃ B : Manifold n .euclidean (boundary W.smooth), IsNaturalBoundary W.smooth B ∧
    Nonempty (Collar B W Subtype.val)

def emptySeamType : Prop := ∀ (W : Body.{0} 0), CompactSpace W.X →
  ∃ S : Manifold 0 .euclidean (W.X ⊕ W.X), IsClosedManifold S ∧
    IsSmoothEmbedding W.smooth S Sum.inl ∧ IsSmoothEmbedding W.smooth S Sum.inr ∧
    ∀ o : Orientation W.smooth, ∃ (p : Orientation W.smooth) (q : Orientation S),
      (∀ x, p.val x = -o.val x) ∧ signed o q Sum.inl false ∧ signed p q Sum.inr false

def orientedDoubleType : Prop := ∀ {n : ℕ} (W : Body.{0} (n+1)), CompactSpace W.X →
  ∀ (B : Manifold n .euclidean (boundary W.smooth)), IsNaturalBoundary W.smooth B →
  ∀ J : Collar B W Subtype.val,
  ∃ (Y : Body.{0} (n+1)) (l r : W.X → Y.X)
    (s : boundary W.smooth × Ioo (-J.width) J.width → Y.X),
    IsClosedManifold Y.smooth ∧ IsQuotientMap (Sum.elim l r) ∧
    (∀ x y, l x = r y ↔ x = y ∧ x ∈ boundary W.smooth) ∧
    IsSmoothEmbedding W.smooth Y.smooth l ∧ IsSmoothEmbedding W.smooth Y.smooth r ∧
    openProduct (pair (charts B) (ambient Subtype.val)) (charts Y.smooth) s ∧
    (∀ z : boundary W.smooth × Ioo (-J.width) J.width, ∀ (hz : z.2.val ≤ 0), s z =
      l (J.j (z.1, ⟨-z.2.val, neg_nonneg.mpr hz, by simpa using neg_lt_neg z.2.property.1⟩))) ∧
    (∀ z : boundary W.smooth × Ioo (-J.width) J.width, ∀ (hz : 0 ≤ z.2.val), s z = r (J.j (z.1, ⟨z.2.val,hz,z.2.property.2⟩))) ∧
    Restricts W.smooth Y.smooth l ∧ Restricts W.smooth Y.smooth r ∧
    ∀ o : Orientation W.smooth, ∃ (p : Orientation W.smooth) (q : Orientation Y.smooth),
      (∀ x, p.val x = -o.val x) ∧ signed o q l false ∧ signed p q r false

/-- The vertical vector uses a positive rescaling of the given collar. -/
def CollarFrame {n : ℕ} {X : Type} [TopologicalSpace X]
    (B : Manifold n .euclidean X) (W : Body.{0} (n+1)) (i : X → W.X)
    (J : Collar B W i) (D : ∀ x, (TangentSpace B x × ℝ) ≃ₗ[ℝ] TangentSpace W.smooth (i x)) : Prop :=
  ∃ (r : ℝ) (g : unitInterval → Ico (0 : ℝ) J.width)
    (S : Manifold (n+1) .halfSpace (X × unitInterval)),
    0 < r ∧ (∀ t, (g t).val = r * t.val) ∧
    let f := fun p : X × unitInterval => J.j (p.1,g p.2)
    let z := fun x : X => (x,(0 : unitInterval))
    IsSmooth B S z ∧ IsSmooth S W.smooth f ∧
    ∃ L, SmoothDifferential S W.smooth f L ∧
    ∃ P : ∀ x, (TangentSpace B x × ℝ) ≃ₗ[ℝ] TangentSpace S (z x),
      (∀ x, IsDifferential B S z x ((P x).toLinearMap.comp (LinearMap.inl ℝ _ _))) ∧
      (∃ (e : f ∘ z = i),
        D = e ▸ (show ∀ x, (TangentSpace B x × ℝ) ≃ₗ[ℝ] TangentSpace W.smooth ((f ∘ z) x)
          from fun x => (P x).trans (L (z x))) ∧
        ∀ x, IsDifferential B W.smooth i x ((D x).toLinearMap.comp (LinearMap.inl ℝ _ _))) ∧
      ∀ c ∈ B.smoothStructure.val, ∃ d ∈ S.smoothStructure.val,
        (∀ p : X × unitInterval, p.1 ∈ c.source → p.2.val < 1 → p ∈ d.source) ∧
        (∀ p ∈ d.source, (∀ j : Fin n, (d p).val j.castSucc = (c p.1).val j) ∧
          (d p).val (Fin.last n) = p.2.val) ∧
        ∀ x ∈ c.source, ∀ E F, IsChartCoordinates B x c E →
          IsChartCoordinates S (z x) d F → ∀ v t,
          (∀ j : Fin n, F (P x (v,t)) j.castSucc = E v j) ∧
          F (P x (v,t)) (Fin.last n) = t

def boundaryType : Prop := ∀ {n p r : ℕ} (W : Body.{0} (n+1)), CompactSpace W.X →
  ∀ (B : Manifold n .euclidean (boundary W.smooth)), IsNaturalBoundary W.smooth B →
  ∀ (J : Collar B W Subtype.val)
    {A : Manifold r .euclidean (Euclidean r)} (std : Standard A)
    {i : W.X → Euclidean r} (hi : IsSmoothEmbedding W.smooth A i)
    {ι : Type} {E : W.X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean p) E)]
    (C : SmoothVectorBundle W.smooth p ι E), ∀ e, Splits hi C e →
    Nonempty (PullbackBundle C B Subtype.val) ∧
    ∀ P : PullbackBundle C B Subtype.val,
      letI := P.space.topology
      ∃ (h : IsSmoothEmbedding B A (i ∘ Subtype.val)), ∃ D, CollarFrame B W Subtype.val J D ∧
      ∃ R : TrivialBundle B 1,
        letI := R.val.topology
        ∃ V : DirectSumBundle R.val.bundle P.space.bundle,
          letI := V.space.topology
          ∃ g, Splits h V.space.bundle g ∧
            (∀ x v t w, g x (v,t,w) = e x.val (D x (v,t 0),w)) ∧
            Nonempty (EuclideanNormal std h) ∧
            ∀ N : EuclideanNormal std h,
              letI := N.ambientRealization.space.topology
              letI := N.pullback.space.topology
              letI := N.quotient.topology
              StablyEquivalent P.space.bundle N.quotient.bundle ∧
              ∃ a : BundleDefs.Isomorphism V.space.bundle N.quotient.bundle,
                ∀ x t w, a.val x (t,w) =
                  (N.differential x).range.mkQ (e x.val (D x (0,t 0),w))

end JointTopology.BoundaryNormal
