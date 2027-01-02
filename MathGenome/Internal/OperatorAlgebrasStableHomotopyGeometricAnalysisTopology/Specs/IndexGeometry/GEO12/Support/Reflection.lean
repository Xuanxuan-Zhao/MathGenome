import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result5_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottKoszul

noncomputable section
open scoped OnePoint InnerProductSpace
open Topology
namespace IndexGeometry.GEO12.ReflectionSpec
open TOP05 ProductSpec DirectImageSpec ThomIsoSpec SymbolSpec TopIndexSpec IndexNormalSpec
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    (A : Data P E g) (B : Theory)
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]
    [LocallyCompactSpace Z] [T2Space Z]

/-- The order of operations is important. The two faces have already
been combined in relative A before any collapse into the target. -/
def Image (j : X → P.space) (k : Inside (relative A) → Y)
    (F : Kc X →+ Kc Y) : Prop :=
  ∃ u a, Reads P j u ∧ ExtendsByZero (relative A) k a ∧
    ∀ x, F x = a (thom A B.e B.r B.m 0 (u x))

def chart (j : X → P.space) (k : Inside (relative A) → Y)
    (s : X ≃ₜ X) (t : Y ≃ₜ Y) : Prop :=
  IsOpenEmbedding j → Set.range j = P.subᶜ → IsOpenEmbedding k →
  ∃ (a : Kc X ≃+ Kc X) (b : Kc Y ≃+ Kc Y) (F G : Kc X →+ Kc Y),
    Pulls s a ∧ Pulls t b ∧
    (∀ H, Image A B j k H ↔ H = F) ∧
    (∀ H, Image A B (j ∘ s.symm) (t.symm ∘ k) H ↔ H = G) ∧
    ∀ x, G x = b (F (a x))

/-- In split cotangent coordinates a change of horizontal lift
adds a horizontal covector depending linearly on the vertical one.
Its increment kills horizontal covectors. -/
abbrev Cov (M : Manifold) (x : M) := Tangent M x →L[ℝ] Bundle.Trivial M ℝ x
def shift {M : Manifold} (D : ∀ x, Module.End ℝ (Cov M x)) (t : ℝ)
    (p : CoT M) : CoT M := ⟨p.proj, p.snd + t • D _ p.snd⟩

def splitting (j : X → P.space) {M : Manifold}
    (k : Inside (relative A) → CoT M) (l : CoT M → Y) : Prop :=
  IsOpenEmbedding k → IsOpenEmbedding l →
  ∀ D : ∀ x, Module.End ℝ (Cov M x), (∀ x v, D x (D x v) = 0) →
    Continuous (fun p : CoT M × ℝ => shift D p.2 p.1) →
    (∀ t z, shift D t (SymbolSpec.flip z) = SymbolSpec.flip (shift D t z)) ∧
    ∀ F G, Image A B j (l ∘ k) F → Image A B j (l ∘ shift D 1 ∘ k) G → F = G

def Push (l : Z → Y) (f : Kc Z →+ Kc Y) : Prop :=
  ∃ (c : C(OnePoint Y,OnePoint Z)), ∃ p,
    (∀ z, c ↑(l z) = ↑z) ∧
    (∀ y, y ∉ Set.range (fun z => (↑(l z) : OnePoint Y)) → c y = ∞) ∧
    BundleGroup.Pulls c p ∧ ∀ x, (f x).val = p x.val

/-- Z is the common normal chart. Both the inclusion in the
sphere bundle's cotangent space and the tube in the target are allowed. -/
def compactModel (j : X → P.space) (k : Inside (relative A) → Z) : Prop :=
  IsOpenEmbedding j → Set.range j = P.subᶜ → IsOpenEmbedding k →
  ∃ F, Image A B j k F ∧
    ∀ {W : Type} [TopologicalSpace W] [LocallyCompactSpace W] [T2Space W]
      (l : Z → W), IsOpenEmbedding l →
      ∃ f, Push l f ∧ ∀ G, Image A B j (l ∘ k) G ↔ G = f.comp F

open KoszulSpec Vertical
/-- In every orthonormal frame the actual relative disk operator
is the vertical symbol. Its exterior is glued by the boundary inverse. -/
def vertical (p : Thom.Disk E g) {r : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (e : OrthonormalBasis (Fin r) ℝ V)
    (U : E.Fiber (KoszulSpec.base E g p) ≃ₗ[ℂ] BottKoszul.Space r) : Prop :=
  (∀ a b, E.inner g _ a b = ⟪U b,U a⟫_ℂ) →
  ∃ L : (A.model.L.plus.Fiber (KoszulSpec.base E g p) ×
      A.model.L.minus.Fiber (KoszulSpec.base E g p)) ≃ₗ[ℂ] Vertical.Fiber r,
    (∀ a b, L (a,-b) = Vertical.grading r (L (a,b))) ∧
    ∀ v η, U (E.vector p.val) = z e v η →
      (∀ i, U (E.vector p.val) i = (e.repr v i : ℂ) + Complex.I * (e.repr (-η) i : ℂ)) ∧
      ∀ a, L (RelativeKSpec.operator A.model.D p a) = bott e v η (L a)

def closedCharts (M N : Manifold) [T2Space (CoT M)] [LocallyCompactSpace (CoT M)]
    [T2Space (CoT N)] [LocallyCompactSpace (CoT N)]
    (j : CoT M → P.space) (k : Inside (relative A) → CoT N) : Prop :=
  IsOpenEmbedding j → Set.range j = P.subᶜ → IsOpenEmbedding k →
  ∃ (a : KC M ≃+ KC M) (b : KC N ≃+ KC N) (F G : KC M →+ KC N),
    Pulls SymbolSpec.flip a ∧ Pulls SymbolSpec.flip b ∧
    (∀ H, Image A B j k H ↔ H = F) ∧
    (∀ H, Image A B (j ∘ SymbolSpec.flip) (SymbolSpec.flip ∘ k) H ↔ H = G) ∧
    ∀ x, G x = b (F (a x))

def euclidean : Prop :=
  ∃ b : Coordinates, Positive b ∧ ∀ M : Manifold, Closed M →
    ∃ (_ : T2Space (CoT M)) (_ : LocallyCompactSpace (CoT M))
      (a : KC M ≃+ KC M) (J : KC M →+ ℤ), Pulls SymbolSpec.flip a ∧
      ∀ {n : ℕ} (i : M → V n), Embedded i →
      ∃ (r : Kc (Ambient n) ≃+ Kc (Ambient n)) (F G : KC M →+ Kc (Ambient n)),
        Pulls mirror r ∧ (∀ x, G x = r (F (a x)) ∧
          b n (F x) = J x ∧ (r.symm.trans (b n)) (G x) = J (a x)) ∧
        ∀ C, Splitting i C → ∀ (T : Tube i C) (h : RiemannianMetric M) (B : Theory),
          ∃ d : TM M ≃ₜ CoT M,
            (∀ z, d z = ⟨z.1,(h.g z.1 z.2).toContinuousLinearMap⟩) ∧
            (∀ z, di i (d.symm (SymbolSpec.flip (d z))) = mirror (di i z)) ∧
            (∀ z v, mirror (shear i C z (T.L z (Complex.I • v))) =
              -rot (mirror (shear i C z (T.L z v)))) ∧
            Image T.A B (T.j ∘ d.symm) T.k F ∧
            Image T.A B (T.j ∘ d.symm ∘ SymbolSpec.flip) (mirror ∘ T.k) G

def chartType : Prop :=
  ∀ {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    (A : Data P E g) (B : Theory)
    {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (j : X → P.space) (k : Inside (relative A) → Y)
    (s : X ≃ₜ X) (t : Y ≃ₜ Y),
    chart A B j k s t

def closedChartsType : Prop :=
  ∀ {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    (A : Data P E g) (B : Theory)
    (M N : Manifold) [T2Space (CoT M)] [LocallyCompactSpace (CoT M)]
    [T2Space (CoT N)] [LocallyCompactSpace (CoT N)]
    (j : CoT M → P.space) (k : Inside (relative A) → CoT N),
    closedCharts A B M N j k

def compactModelType : Prop :=
  ∀ {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    (A : Data P E g) (B : Theory)
    {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {Z : Type} [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]
    (j : X → P.space) (k : Inside (relative A) → Z),
    compactModel A B j k

def splittingType : Prop :=
  ∀ {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    (A : Data P E g) (B : Theory)
    {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (j : X → P.space) {M : Manifold}
    (k : Inside (relative A) → CoT M) (l : CoT M → Y),
    splitting A B j k l

def verticalType : Prop :=
  ∀ {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    (A : Data P E g)
    (p : Thom.Disk E g) {r : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (e : OrthonormalBasis (Fin r) ℝ V)
    (U : E.Fiber (KoszulSpec.base E g p) ≃ₗ[ℂ] BottKoszul.Space r),
    vertical A p e U

/-- A split compact model. Q includes the horizontal compactification.
Q.sub is the closed exterior of the vertical disk, including its rim.
The disk coordinates need only be bijective off that exterior. -/
structure SplitModel where
  Q : Pair.{0}
  horizontal : C(Q.space,P.space)
  disk : C((spherePair A).space,Q.space)
  rim : Set.MapsTo disk (spherePair A).sub Q.sub
  chart : Set.BijOn disk (spherePair A).subᶜ Q.subᶜ
  covers : ∀ p, horizontal (disk p) = KoszulSpec.base E g p

namespace SplitModel
variable {A} (S : SplitModel A)
def joint : Pair.{0} :=
  ⟨S.Q.space, S.Q.sub ∪ S.horizontal ⁻¹' P.sub,
    S.Q.closed.union (P.closed.preimage S.horizontal.continuous)⟩

/-- Only the actual boundary of the compactification need be retained. -/
def ambient (C : Set S.Q.space) (hc : IsClosed C) : Pair.{0} :=
  ⟨S.Q.space,C,hc⟩

def graph : C(S.Q.space,(prod P S.Q).space) :=
  ⟨fun y => (S.horizontal y,y),S.horizontal.continuous.prodMk continuous_id⟩

def productAt (C : Set S.Q.space) (hc : IsClosed C) (h : C ⊆ S.joint.sub)
    (v : K S.Q) (x : KU P 0) : KU (S.ambient C hc) 0 :=
  act B.e B.r B.m P S.Q (S.ambient C hc) S.graph
    (fun _ i => Or.symm (h i)) v 0 x

def insertDisk {C : Set S.Q.space} {hc : IsClosed C} (h : C ⊆ S.joint.sub)
    (u : Inside (relative A)) : Inside (S.ambient C hc) :=
  ⟨S.disk u.val,by
    intro i
    rcases h i with a|a
    · exact S.chart.mapsTo (show u.val ∈ (spherePair A).subᶜ from
        fun b => u.property (Or.inl b)) a
    · change S.horizontal (S.disk u.val) ∈ P.sub at a
      rw [S.covers] at a
      exact u.property (Or.inr a)⟩
end SplitModel

/-- Extend just the vertical triple by relative excision. Its unique
class on the exterior pair is independent of the horizontal input.
Then multiply on the compact model, including the compactifying section. -/
def compactProductType : Prop :=
  ∀ {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
    (A : Data P E g) (B : Theory) (S : SplitModel A),
    ∃ v : K S.Q,
      (∀ w, B.r (spherePair A) S.Q S.disk S.rim w = RelativeKSpec.mk A.model.rep ↔ w = v) ∧
      ∀ (C : Set S.Q.space) (hc : IsClosed C) (h : C ⊆ S.joint.sub)
        {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
        (l : Inside (S.ambient C hc) → Y), IsOpenEmbedding l →
        ∀ a b, ExtendsByZero (relative A) (l ∘ S.insertDisk (hc := hc) h) a →
          ExtendsByZero (S.ambient C hc) l b →
          ∀ x, a (thom A B.e B.r B.m 0 x) = b (S.productAt B C hc h v x)

/-- A single reading of exterior forms in dimension r works for
all frames. The evaluation rule fixes the transition functions. -/
def frameType : Prop :=
  ∀ r, ∃ F : Forms (BottKoszul.Space r) ≃ₗ[ℂ] Vertical.Fiber r,
    ∀ {P : Pair.{0}} {E : PlaneBundle ℂ P.space} {g : E.Metric}
      (A : Data P E g) (x : P.space) (U : E.Fiber x ≃ₗ[ℂ] BottKoszul.Space r),
      (∀ a b, E.inner g x a b = ⟪U b,U a⟫_ℂ) →
      ∃ L : (A.model.L.plus.Fiber x × A.model.L.minus.Fiber x) ≃ₗ[ℂ] Vertical.Fiber r,
        (∀ a n w, F.symm (L a) n (U ∘ w) = A.model.L.form x a n w) ∧
        (∀ a b, L (a,-b) = Vertical.grading r (L (a,b))) ∧
        ∀ (p : Thom.Disk E g) (hp : KoszulSpec.base E g p = x)
          {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
          (e : OrthonormalBasis (Fin r) ℝ V) (v η : V),
          U (hp ▸ E.vector p.val) = z e v η →
          ∀ a, L (hp ▸ RelativeKSpec.operator A.model.D p a) =
            bott e v η (L (hp ▸ a))

end IndexGeometry.GEO12.ReflectionSpec
