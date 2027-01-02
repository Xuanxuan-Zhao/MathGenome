import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result4_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Collapse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Transverse
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
open Set Topology Filter
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.FramedCollapseSpec
open BordismSpec Result41Spec

abbrev F (n : ℕ) := Cycle .framed n Unit
abbrev S (d : ℕ) := OnePoint (V d)

structure Rep (d k : ℕ) where
  map : C(S d, S k)
  based : map ∞ = ∞

variable {n d k l : ℕ}

/-- New coordinates come last in both spaces. -/
def Susp (f : Rep d k) (g : Rep (d+l) (k+l)) : Prop :=
  ∀ x : V d, ∀ y : V l, g.map ↑(Fin.append x y) =
    OnePoint.map (fun v => Fin.append v y) (f.map ↑x)

structure Stage (n : ℕ) where
  d : ℕ
  k : ℕ
  size : d = n + k
  rep : Rep d k

inductive Step (n : ℕ) : Stage n → Stage n → Prop
  | path {d k : ℕ} (h : d = n+k) {f g : Rep d k} :
      f.map.HomotopicRel g.map {∞} → Step n ⟨d,k,h,f⟩ ⟨d,k,h,g⟩
  | susp {d k l : ℕ} (h : d = n+k) {f : Rep d k} {g : Rep (d+l) (k+l)} :
      Susp f g → Step n ⟨d,k,h,f⟩ ⟨d+l,k+l,by omega,g⟩

abbrev Stem (n : ℕ) := Quot (Step n)
def stable (h : d = n+k) (f : Rep d k) : Stem n := Quot.mk (Step n) ⟨d,k,h,f⟩

/-- The projection of the inverse tube in framed coordinates. -/
def project {M : Type} (e : M × V k → V d) (p : S d) : S k :=
  OnePoint.map Prod.snd (CollapseSpec.collapse e p)

/-- Normalization in the inverse chart along orthogonal rays, jointly
at the zero section. This works even with a merely continuous framing. -/
structure Tube (A : F n) where
  e : A.M × V A.r → V A.d
  embedding : IsOpenEmbedding e
  core : ∀ x, e (x,0) = A.emb x
  firstOrder : ∃ D : A.M × V A.d × ℝ → V A.r,
    (∀ x (u : (A.data x).normal), ContinuousAt D (x,u.val,0) ∧
      D (x,u.val,0) = resize (A.framedStage rfl) ((A.data x).iso u).val ∧
      ∀ᶠ z in 𝓝 (x,u.val,(0 : ℝ)), z.2.1 ∈ (A.data z.1).normal →
        project e ↑((A.emb z.1 + z.2.2 • z.2.1) : V A.d) = ↑((z.2.2 • D z) : V A.r))

open scoped ContDiff in
def SmoothNear (g : V d → V k) (x : V d) :=
  ∃ U : Set (V d), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (WithTop.some ⊤) g U

def Regular (f : Rep d k) : Prop :=
  ∀ x : V d, f.map ↑x = ↑(0 : V k) →
    ∃ g : V d → V k, (∀ᶠ y : V d in 𝓝 x, f.map ↑y = ↑(g y)) ∧
      SmoothNear g x ∧ Function.Surjective (fderiv ℝ g x)

def Extracts (f : Rep d k) (A : F n) : Prop :=
  ∃ hd : A.d = d, ∃ hr : A.r = k,
    {x : V d | f.map ↑x = ↑(0 : V k)} = range (resize hd ∘ A.emb) ∧
    ∀ x, ∃ g : V d → V k,
      (∀ᶠ y : V d in 𝓝 (resize hd (A.emb x)), f.map ↑y = ↑(g y)) ∧
      SmoothNear g (resize hd (A.emb x)) ∧
      ∀ u : (A.data x).normal,
        fderiv ℝ g (resize hd (A.emb x)) (resize hd u.val) =
          resize ((A.framedStage rfl).trans hr) ((A.data x).iso u).val

def Hom (f g : Rep d k) (H : C(I × S d,S k)) : Prop :=
  (∀ t, H (t,∞) = ∞) ∧ (∀ x, H (0,x) = f.map x) ∧ (∀ x, H (1,x) = g.map x)

def Traces (H : C(I × S d,S k)) (T : Trace .framed n Unit) : Prop :=
  ∃ hd : T.d = d, ∃ hr : T.r = k,
    {p : I × V d | H (p.1,↑p.2) = ↑(0 : V k)} =
      range (fun w => (⟨T.height w,T.interval w⟩,resize hd (T.space w))) ∧
    ∀ w, let x := Fin.snoc (resize hd (T.space w)) (T.height w)
         ∃ g : V (d+1) → V k, SmoothNear g x ∧
           (∀ᶠ p in 𝓝 ((⟨T.height w,T.interval w⟩ : I),resize hd (T.space w)),
             H (p.1,↑p.2) = ↑(g (Fin.snoc p.2 p.1.val))) ∧
           ∀ u : (T.data w).normal,
             fderiv ℝ g x (resize (congrArg Nat.succ hd) u.val) =
               resize ((T.framedStage rfl).trans hr) ((T.data w).iso u).val

def collapseLaw : Prop :=
  ∀ n, ∃ c : Classes .framed n Unit → Stem n, ∀ A : F n,
    Nonempty (Tube A) ∧ ∀ a : Tube A, ∃ f : Rep A.d A.r,
      (∀ p, f.map p = project a.e p) ∧ stable A.size f = c (cls A) ∧
      ∀ b : Tube A, ∃ g : Rep A.d A.r, (∀ p, g.map p = project b.e p) ∧
        f.map.HomotopicRel g.map {∞}

/-- Before stabilizing, a trace in a single slab yields a based homotopy. -/
def slabLaw : Prop :=
  ∀ n (T : Trace .framed n Unit) (A B : F n), Collar T A 0 → Collar T B 1 →
    ∀ (a : Tube A) (b : Tube B) (hd : A.d = B.d) (hr : A.r = B.r),
      ∃ H : C(I × S A.d, S A.r), (∀ t, H (t,∞) = ∞) ∧
        (∀ x, H (0,x) = project a.e x) ∧
        ∀ x, H (1,x) = OnePoint.map (resize hr.symm)
          (project b.e (OnePoint.map (resize hd) x))

def zeroLaw : Prop :=
  ∀ n, ∃ z : Stem n → Classes .framed n Unit, ∀ d k (h : d = n+k) (f : Rep d k),
    (∃ g : Rep d k, f.map.HomotopicRel g.map {∞} ∧ Regular g) ∧
    (Regular f → (∃ A : F n, Extracts f A) ∧
      ∀ A : F n, Extracts f A → z (stable h f) = cls A)

def suspensionLaw : Prop :=
  ∀ d k l (f : Rep d k), ∃ g : Rep (d+l) (k+l), Susp f g ∧
    (Regular f → Regular g ∧ ∀ n (A : F n), Extracts f A →
      ∃ B : F n, Stabilizes A B ∧ Extracts g B) ∧
    (∀ n (A : F n) (hd : A.d = d) (hr : A.r = k) (a : Tube A),
      (∀ x, f.map ↑(resize hd x) = OnePoint.map (resize hr) (project a.e ↑x)) →
      ∃ B : F n, Stabilizes A B ∧ ∃ b : Tube B, ∃ he : B.d = d+l, ∃ hs : B.r = k+l,
        ∀ x, g.map ↑(resize he x) = OnePoint.map (resize hs) (project b.e ↑x))

def relativeLaw : Prop :=
  ∀ n d k (f g : Rep d k) (A B : F n), Regular f → Regular g →
    Extracts f A → Extracts g B → ∀ H, Hom f g H →
    ∃ K, Hom f g K ∧ H.HomotopicRel K
      {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = ∞} ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t : I, ∀ x,
        (t.val < ε → K (t,x) = f.map x) ∧ (1-ε < t.val → K (t,x) = g.map x)) ∧
      ∃ T, Traces K T ∧ Collar T A 0 ∧ Collar T B 1

end IndexGeometry.TOP05.FramedCollapseSpec
