import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Tubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonomorphismObstruction
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.CoreMovieSpec
open NormalSpec NormalMapSpec CoreSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec KernelGeneratorsSpec
set_option maxHeartbeats 1500000

variable {k m : ℕ} {X : TopCat.{0}} {ξ : Oriented X}
  {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}
abbrev S (k : ℕ) := CoreSpec.Sphere (k+1)
abbrev N (k : ℕ) := CoreSpec.E (k+1)
abbrev T (k : ℕ) := N k × N k

structure ListData (P : Representative (2*k+1) ξ) (x : P.M)
    (d : HMarkedDisk.Spec.Chart k) (m : ℕ) where
  a : Fin m → relativeCube k _ (base P.f x)
  c : Fin m → ClassData P (k+1)
  represents : ∀ i, TubeSpec.Represents d (a i) (c i)
  t : Fin m → Tube P.M (k+1) (k+1)
  disjoint : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (t z.1) z.2)
  l : Fin m → ℕ
  D : ∀ i, Triv (target P) (c i).g (l i)
  ext : ∀ i, Extension (c i) (D i) (t i)

variable (A B : ListData P x d m)
def pt (y : S k) : T k := (y.val,0)
def foot (A : ListData P x d m) (i : Fin m) (y : S k) := (A.t i).ext (pt y)

/-- Compare the oriented thickenings on the same ordered source vectors.
The two bases live over different points of the oriented manifold. -/
def sameOrientation : Prop :=
  ∀ i (y : S k) (w : Fin P.M.dim → T k), (∀ j, inner ℝ y.val (w j).1 = 0) →
    ∀ (a : Frame P.M (foot A i y)) (b : Frame P.M (foot B i y)),
    (∀ j, a j = mfderiv 𝓘(ℝ,T k) P.M.model (A.t i).ext (pt y) (w j)) →
    (∀ j, b j = mfderiv 𝓘(ℝ,T k) P.M.model (B.t i).ext (pt y) (w j)) →
    P.o.sign _ a = P.o.sign _ b

abbrev Family (M : Manifold) (k m : ℕ) := Fin m → ℝ × T k → M
abbrev Branch (k m : ℕ) := Fin m × S k
variable (F : Family P.M k m)
def atCore (s : Time) (b : Branch k m) := F b.1 (s.val,pt b.2)
def double (s : Time) (a b : Branch k m) : Prop :=
  a ≠ b ∧ atCore F s a = atCore F s b

/-- In the fixed Euclidean embedding the difference must span the
tangent plane. Both branches have the same time velocity. -/
def generic : Prop :=
  Set.Finite {p : Time × Branch k m × Branch k m | double F p.1 p.2.1 p.2.2} ∧
  ∀ s a b, double F s a b →
    (∀ c, atCore F s a = atCore F s c → c = a ∨ c = b) ∧
    ∀ w : Tangent P.M (atCore F s a), ∃ (r : ℝ) (u v : N k),
      inner ℝ a.2.val u = 0 ∧ inner ℝ b.2.val v = 0 ∧
      fderiv ℝ (P.b.emb ∘ F a.1) (s.val,pt a.2) (r,u,0) -
        fderiv ℝ (P.b.emb ∘ F b.1) (s.val,pt b.2) (r,v,0) =
        derivative P.M P.b.emb (atCore F s a) w

/-- A smooth germ along the zero section records all actual frame columns. -/
def regular : Prop :=
  ∀ i (s : Time) (y : S k),
    ContMDiffAt 𝓘(ℝ,ℝ × T k) P.M.model ∞ (F i) (s.val,pt y) ∧
    F i (s.val,pt y) ∈ P.M.model.interior P.M ∧
    ∀ u v : N k, inner ℝ y.val u = 0 →
      mfderiv 𝓘(ℝ,ℝ × T k) P.M.model (F i) (s.val,pt y) (0,u,v) = 0 →
      u = 0 ∧ v = 0

def collar (A : ListData P x d m) (s : Time) : Prop :=
  ∀ i (y : S k), F i (s.val,pt y) = foot A i y ∧
    ∀ u v : N k, inner ℝ y.val u = 0 →
      fderiv ℝ (P.b.emb ∘ F i) (s.val,pt y) (0,u,v) =
        fderiv ℝ (P.b.emb ∘ (A.t i).ext) (pt y) (u,v)

/-- The disk with its mapped attaching collar. The inner disk homotopy
retains the mark, and the collar accounts for motion of the whisker. -/
def cores : Prop :=
  ∀ i, ∃ (G : C(Time × Disk (k+1),X)) (H : C(Time × Time × S k,P.M)),
    (∀ z, G (0,z) = (A.c i).g z ∧ G (1,z) = (B.c i).g z) ∧
    (∀ s, G (s,d 0) = P.f x) ∧
    (∀ r y, H (0,r,y) = (A.ext i).H (r,y,center (k+1)) ∧
      H (1,r,y) = (B.ext i).H (r,y,center (k+1))) ∧
    ∀ s y, G (s,rim y) = P.f (H (s,0,y)) ∧ H (s,1,y) = atCore F s (i,y) ∧
      (rim y = d 0 → H (s,0,y) = x)

def movie : Prop :=
  ∀ {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ}, 2 ≤ k →
  ∀ (P : Representative (2*k+1) ξ) (x : P.M) (d : HMarkedDisk.Spec.Chart k),
    HMarkedDisk.Spec.good d → ∀ A B : ListData P x d m,
    (∀ i, cls (A.a i) = cls (B.a i)) → sameOrientation A B →
    ∃ (F : Family P.M k m) (δ : ℝ), 0 < δ ∧ regular (P := P) F ∧
      (∀ s : Time, s.val ≤ δ → collar (P := P) F A s) ∧
      (∀ s : Time, 1-δ ≤ s.val → collar (P := P) F B s) ∧
      generic (P := P) F ∧ cores A B F

def obstruction : Prop := MonoSpec.movieComparison

open MeasureTheory
/-- Joint variables ordered as (x,s),t. Use the ordinary product norm
for estimates and an explicit round sphere for the last column. -/
abbrev Base (k : ℕ) := CoreSpec.E (k-1) × ℝ
abbrev Joint (k : ℕ) := Base k × ℝ
abbrev Col (k : ℕ) := ℝ × Joint k
def axis (k : ℕ) : Col k := (1,0)
def roundSq (z : Joint k) := ‖z.1.1‖^2 + z.1.2^2 + z.2^2
def jump (v : Joint k → Col k) (p : Base k) :=
  ∫ t : ℝ, v (p,t) - axis k
def corrected (v : Joint k → Col k) (χ : ℝ → ℝ) (z : Joint k) :=
  v z - χ z.2 • jump v z.1
def shift (v : Joint k → Col k) (χ : ℝ → ℝ) (z : Joint k) :=
  ∫ t in Set.Iic z.2, corrected v χ (z.1,t) - axis k
def height (v : Joint k → Col k) (χ : ℝ → ℝ) (z : Joint k) :=
  z.2 • axis k + shift v χ z

/-- The signed single regular preimage of the south pole computes
degree in the tangent chart given by projection onto the last block. -/
def bubble (v : Joint k → Col k) (ρ σ : ℝ) : Prop :=
  ContDiff ℝ ∞ v ∧ (∀ z, (v z).1^2 + roundSq (v z).2 = 1) ∧
  (∀ z, ρ^2 ≤ roundSq z → v z = axis k) ∧
  (∀ z, v z = -axis k ↔ z = 0) ∧
  0 < σ * (fderiv ℝ (fun z => (v z).2) 0).det

def loop : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
  ∃ (ρ : ℝ) (v : Joint k → Col k) (χ : ℝ → ℝ),
    0 < ρ ∧ ρ < ε/4 ∧ bubble v ρ σ ∧ ContDiff ℝ ∞ χ ∧
    (∀ t, χ t ≠ 0 → ε/2 < t ∧ t < 3*ε/4) ∧ (∫ t, χ t) = 1 ∧
    (∀ p : Base k, (∫ t : ℝ, corrected v χ (p,t) - axis k) = 0) ∧
    ContDiff ℝ ∞ (height v χ) ∧
    ∀ z : Joint k, ‖χ z.2 • jump v z.1‖ < 1/2 ∧
      (∀ r : Time, v z - r.val • (χ z.2 • jump v z.1) ≠ 0) ∧
      ‖shift v χ z‖ < ε ∧ (3*ε/4 ≤ ‖z‖ → shift v χ z = 0) ∧
      fderiv ℝ (height v χ) z (0,1) = corrected v χ z ∧
      ∀ r : Time, Function.Injective (fun p : CoreSpec.E (k-1) × ℝ =>
        (p.1, r.val • fderiv ℝ (height v χ) z ((p.1,0),0) + p.2 • corrected v χ z))

end IndexGeometry.TOP08.CoreMovieSpec
