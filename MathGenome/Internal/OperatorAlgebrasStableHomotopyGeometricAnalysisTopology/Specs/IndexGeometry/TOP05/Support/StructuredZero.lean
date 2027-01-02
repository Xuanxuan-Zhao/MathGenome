import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomLabels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FramedCollapse

noncomputable section
open Set Filter Topology JointGeometry.Spectra.Specs
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.StructuredZeroSpec
open BordismSpec ThomLevels SpaceBridge FramedCollapseSpec
open JointGeometry.UniversalBundle JointTopology.Bundles.Grass

variable {G : StructureGroup} {n d r q l : ℕ} {X : TopCat.{0}}

/-- Ranks and ambient dimensions count real coordinates throughout. -/
def Admissible (G : StructureGroup) (r q : ℕ) : Prop :=
  G ≠ .framed ∧ r ≤ q ∧ (G = .U → Even r ∧ Even q)

def stage : StructureGroup → ℕ → ℕ → BasedSpace.{0}
  | .O, r, q => JointGeometry.MO.Specs.finiteThomStage r q
  | .SO, r, q => compactify (SOtotal r q)
  | .U, r, q => compactify (Utotal (r/2) (q/2))
  | .framed, r, _ => compactify (V r)

abbrev Target (G : StructureGroup) (r q : ℕ) (X : TopCat.{0}) :=
  smash (stage G r q) (Spaces.plus X)

def realify (q : ℕ) (z : ℕ → ℂ) : V q :=
  fun i => if Even i.val then (z (i.val/2)).re else (z (i.val/2)).im

/-- Full vector coordinates. MO uses the disk quotient, MSO and MU the
compactified tautological total spaces. An oriented frame is positive. -/
def Chart : ∀ {G : StructureGroup}, Grass G r q → V q → stage G r q → Prop
  | .O, P, v, z => ∃ p : Disk r (Fin q), ¬ onSphere p ∧
      z = diskClass onSphere p ∧ P.space = plane p.val.val.1 ∧
      p.val.val.2 = (Real.sqrt (1 + squaredLength v))⁻¹ • v
  | .SO, P, v, z => ∃ (a : Frame ℝ r q) (w : Fin r → ℝ)
      (b : Module.Basis (Fin r) ℝ P.space),
      z = OnePoint.some (evaluateOriented (a,w)) ∧
      (∀ j i, (b j).val i = columns a j i.val) ∧ P.sign b = 1 ∧
      ∀ i, v i = a.eval w i.val
  | .U, P, v, z => ∃ p : Utotal (r/2) (q/2), z = OnePoint.some p ∧
      (P.space : Set (V q)) = realify q '' (p.base.space : Set (ℕ → ℂ)) ∧
      v = realify q p.vector.val
  | .framed, _, _, _ => False

def Reads (z : Target G r q X) (P : Grass G r q) (v : V q) (x : X) : Prop :=
  v ∈ P.space ∧ ∃ a, Chart P v a ∧
    z = smashPoint (stage G r q) (Spaces.plus X) a (Sum.inl x)

def Hit (z : Target G r q X) := ∃ P x, Reads z P 0 x

structure Map (G : StructureGroup) (r q d : ℕ) (X : TopCat.{0}) where
  f : C(S d, Target G r q X)
  based : f ∞ = (Target G r q X).point

def zeros (f : Map G r q d X) := {x : V d | Hit (f.f ↑x)}

/-- A smooth local frame with constant orientation sign, and transverse
fiber coordinates. Only continuity is required of the label. -/
def RegularAt (f : V d → Target G r q X) (x : V d) : Prop :=
  ∃ (u : V d → V r) (b : Fin r → V d → V q) (a : V d → X) (s : ℝ),
    SmoothNear u x ∧ Function.Surjective (fderiv ℝ u x) ∧
    (∀ i, SmoothNear (b i) x) ∧ ContinuousAt a x ∧
    ∀ᶠ y in 𝓝 x, (Hit (f y) ↔ u y = 0) ∧
      ∃ (P : Grass G r q) (e : Module.Basis (Fin r) ℝ P.space),
        (∀ i, (e i).val = b i y) ∧ P.sign e = s ∧
        Reads (f y) P (∑ i, u y i • b i y) (a y)

def Regular (f : Map G r q d X) : Prop :=
  ∀ x ∈ zeros f, RegularAt (fun y => f.f ↑y) x

def Extracts (f : Map G r q d X) (A : Cycle G n X) : Prop :=
  ∃ hd : A.d = d, A.r = r ∧ ∃ hq : A.q = q,
    zeros f = range (resize hd ∘ A.emb) ∧
    ∀ x, let p := resize hd (A.emb x)
         ∃ (P : Grass G r q) (v : V d → V q), HEq (A.data x).plane P ∧
           Reads (f.f ↑p) P 0 (A.label x) ∧ SmoothNear v p ∧
           (∀ᶠ y : V d in 𝓝 p, ∃ Q a, Reads (f.f ↑y) Q (v y) a) ∧
           ∀ w : (A.data x).normal, fderiv ℝ v p (resize hd w.val) =
             resize hq ((A.data x).iso w).val

def Hom (f g : Map G r q d X) (H : C(I × S d,Target G r q X)) : Prop :=
  (∀ t, H (t,∞) = (Target G r q X).point) ∧
    (∀ x, H (0,x) = f.f x) ∧ ∀ x, H (1,x) = g.f x

def Traces (H : C(I × S d,Target G r q X)) (T : Trace G n X) : Prop :=
  ∃ hd : T.d = d, T.r = r ∧ ∃ hq : T.q = q,
    {p : I × V d | Hit (H (p.1,↑p.2))} =
      range (fun w => (⟨T.height w,T.interval w⟩,resize hd (T.space w))) ∧
    ∀ w, let p := ((⟨T.height w,T.interval w⟩ : I),resize hd (T.space w))
         let x := Fin.snoc p.2 p.1.val
         ∃ (P : Grass G r q) (v : V (d+1) → V q)
           (F : V (d+1) → Target G r q X), HEq (T.data w).plane P ∧
           Reads (H (p.1,↑p.2)) P 0 (T.label w) ∧ RegularAt F x ∧
           (∀ᶠ y in 𝓝 p, H (y.1,↑y.2) = F (Fin.snoc y.2 y.1.val)) ∧
           SmoothNear v x ∧ (∀ᶠ y in 𝓝 x, ∃ Q a, Reads (F y) Q (v y) a) ∧
           ∀ u : (T.data w).normal, fderiv ℝ v x (resize (congrArg Nat.succ hd) u.val) =
             resize hq ((T.data w).iso u).val

def Keeps (z w : Target G r q X) : Prop :=
  (z = (Target G r q X).point ∧ w = z) ∨
  ∃ P Q u v a, Reads z P u a ∧ Reads w Q v a

def approximation : Prop :=
  ∀ G r q, Admissible G r q → ∀ (X : TopCat.{0}) [CompactSpace X] [T2Space X]
    d (f : Map G r q d X), ∃ g, Regular g ∧
      ∃ H, Hom f g H ∧ ∀ t x, Keeps (f.f x) (H (t,x))

def extraction : Prop :=
  ∀ G r q, Admissible G r q → ∀ (X : TopCat.{0}) [CompactSpace X] [T2Space X]
    n d, d = n+r → ∀ f : Map G r q d X, Regular f → ∃ A : Cycle G n X, Extracts f A

def relative : Prop :=
  ∀ G r q, Admissible G r q → ∀ (X : TopCat.{0}) [CompactSpace X] [T2Space X]
    n d (f g : Map G r q d X) (A B : Cycle G n X), Regular f → Regular g →
    Extracts f A → Extracts g B → ∀ H, Hom f g H →
    ∃ K, Hom f g K ∧ H.HomotopicRel K {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = ∞} ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t : I, ∀ x,
        (t.val < ε → K (t,x) = f.f x) ∧ (1-ε < t.val → K (t,x) = g.f x)) ∧
      (∃ ρ : C(I,I), ρ 0 = 0 ∧ ρ 1 = 1 ∧ ∀ t x, Keeps (H (ρ t,x)) (K (t,x))) ∧
      ∃ T, Traces K T ∧ Collar T A 0 ∧ Collar T B 1

/-- Ordered direct sum in full vector coordinates, placing the trivial
summand last in both source and target. -/
def Susp (f : Map G r q d X) (g : Map G (r+l) (q+l) (d+l) X) : Prop :=
  ∀ (x : V d) (y : V l), let z := g.f ↑(Fin.append x y)
    (f.f ↑x = (Target G r q X).point → z = (Target G (r+l) (q+l) X).point) ∧
    (Hit z ↔ Hit (f.f ↑x) ∧ y = 0) ∧
    ∀ (m : ℕ) (a : Datum G r m q) (b : Datum G l l l)
      (c : Datum G (r+l) (m+l) (q+l)), Standard b → OrderedSum a b c rfl rfl →
      ∀ v t, Reads (f.f ↑x) a.plane v t → Reads z c.plane (Fin.append v y) t

def stabilization : Prop :=
  ∀ G r q, Admissible G r q → ∀ (X : TopCat.{0}) [CompactSpace X] [T2Space X]
    d (f : Map G r q d X) l, (G = .U → Even l) →
    ∃ g : Map G (r+l) (q+l) (d+l) X, Susp f g ∧
      (Regular f → Regular g ∧ ∀ n (A : Cycle G n X), Extracts f A →
        ∃ B, Stabilizes A B ∧ Extracts g B)

abbrev Normal (A : Cycle G n X) :=
  {p : A.M × V A.d // p.2 ∈ (A.data p.1).normal}

def tube (A : Cycle G n X) (c : ℝ) (p : Normal A) :=
  A.emb p.val.1 + (Real.sqrt (1+c*squaredLength p.val.2))⁻¹ • p.val.2

def Collapse (A : Cycle G n X) (g : Map G r q d X) : Prop :=
  ∃ hd : A.d = d, A.r = r ∧ ∃ hq : A.q = q, ∃ c : ℝ, 0 < c ∧
    IsOpenEmbedding (tube A c) ∧
    (∀ p : Normal A, ∃ P : Grass G r q, HEq (A.data p.val.1).plane P ∧
      Reads (g.f ↑(resize hd (tube A c p))) P
        (resize hq ((A.data p.val.1).iso ⟨p.val.2,p.property⟩).val) (A.label p.val.1)) ∧
    ∀ x : V d, x ∉ range (resize hd ∘ tube A c) → g.f ↑x = (Target G r q X).point

def inverse : Prop :=
  ∀ G r q, Admissible G r q → ∀ (X : TopCat.{0}) [CompactSpace X] [T2Space X]
    n d (f : Map G r q d X) (A : Cycle G n X), Regular f → Extracts f A →
      ∃ g, Collapse A g ∧ f.f.HomotopicRel g.f {∞}

end IndexGeometry.TOP05.StructuredZeroSpec
