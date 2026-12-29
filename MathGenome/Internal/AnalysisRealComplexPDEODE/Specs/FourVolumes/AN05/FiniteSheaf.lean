import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SpaceCharts
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
open Filter Topology TopologicalSpace Polynomial
namespace FourVolumes.AN05.FiniteSheaf
variable {d r : ℕ}

structure Box (d r : ℕ) where
  D : Opens (Cn d)
  radius : Polyradius r
  W : Fin r → Cn d → ℂ[X]
  deg : Fin r → ℕ
  monic : ∀ i x, x ∈ D → (W i x).Monic
  degree : ∀ i x, x ∈ D → (W i x).natDegree = deg i
  holo : ∀ i j, HolomorphicOn (fun x => (W i x).coeff j) D
  inside : ∀ i x, x ∈ D → ∀ a, (W i x).IsRoot a → ‖a‖ < radius.val i

def base (z : Cn (d+r)) : Cn d := fun i => z (Fin.castAdd r i)
def trans (z : Cn (d+r)) : Cn r := fun i => z (Fin.natAdd d i)

variable (B : Box d r)
def eqn (i : Fin r) (z : Cn (d+r)) := (B.W i (base z)).eval (trans z i)
def ambient : Set (Cn (d+r)) :=
  {z | base z ∈ B.D ∧ trans z ∈ polydisc 0 B.radius}
def locus (U : Set (Cn d)) : Set (Cn (d+r)) :=
  {z | z ∈ ambient B ∧ base z ∈ U ∧ ∀ i, eqn B i z = 0}

def idealAt (z : Cn (d+r)) : Ideal ↥(germRing z) :=
  Ideal.span {g | ∃ i, g.val = (eqn B i : Germ (𝓝 z) ℂ)}

abbrev Q (z : Cn (d+r)) := ↥(germRing z) ⧸ idealAt B z
abbrev Family (U : Opens (Cn d)) := (z : locus B U) → Q B z.val

/-- Étale description of the direct image on U. -/
def Section (U : Opens (Cn d)) (s : Family B U) : Prop :=
  ∀ z : locus B U, ∃ (V : Opens (Cn (d+r))) (f : Cn (d+r) → ℂ)
    (hf : HolomorphicOn f V), z.val ∈ V ∧ ∀ y : locus B U, ∀ h : y.val ∈ V,
      s y = Ideal.Quotient.mk _ (ambientGerm f V.isOpen hf y.val h)

def coeffRing (U : Opens (Cn d)) : Subring (U → ℂ) where
  carrier := {f | ∃ g : Cn d → ℂ, DifferentiableOn ℂ g U ∧ ∀ x : U, f x = g x}
  zero_mem' := ⟨fun _ => 0, differentiableOn_const _, fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1, differentiableOn_const _, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,h,p⟩ ⟨g,k,q⟩
    exact ⟨f+g,h.add k,fun x => congrArg₂ (· + ·) (p x) (q x)⟩
  mul_mem' := by
    rintro _ _ ⟨f,h,p⟩ ⟨g,k,q⟩
    exact ⟨f*g,h.mul k,fun x => congrArg₂ (· * ·) (p x) (q x)⟩
  neg_mem' := by
    rintro _ ⟨f,h,p⟩
    exact ⟨-f,h.neg,fun x => congrArg Neg.neg (p x)⟩

abbrev Powers := (i : Fin r) → Fin (B.deg i)
abbrev Poly (U : Opens (Cn d)) := MvPolynomial (Fin r) ↥(coeffRing U)
def normal (U : Opens (Cn d)) (c : Powers B → coeffRing U) : Poly (r := r) U :=
  ∑ a, MvPolynomial.C (c a) * ∏ i, MvPolynomial.X i ^ (a i).val

def presentation (U : Opens (Cn d)) : Prop :=
  ∃ (w : Fin r → ℕ → coeffRing U) (E : Poly (r := r) U →+* Family B U),
    (∀ i j (x : U), (w i j).val x = (B.W i x).coeff j) ∧
    (∀ (c : coeffRing U) (f : Cn d → ℂ), (∀ x : U, c.val x = f x) →
      ∀ z : locus B U, ∃ g : germRing z.val, g.val = (f ∘ (@base d r) : Germ (𝓝 z.val) ℂ) ∧
        E (MvPolynomial.C c) z = Ideal.Quotient.mk _ g) ∧
    (∀ i (z : locus B U), ∃ g : germRing z.val,
      g.val = ((fun y : Cn (d+r) => trans y i) : Germ (𝓝 z.val) ℂ) ∧
      E (MvPolynomial.X i) z = Ideal.Quotient.mk _ g) ∧
    RingHom.ker E = Ideal.span (Set.range fun i =>
      ∑ j ∈ Finset.range (B.deg i + 1), MvPolynomial.C (w i j) * MvPolynomial.X i ^ j) ∧
    (∀ s, Section B U s ↔ s ∈ Set.range E) ∧
    ∀ s, Section B U s → ∃! c, E (normal B U c) = s

def geometry : Prop :=
  IsOpen (ambient B) ∧ HolomorphicMapOn (@base d r) (ambient B) ∧
  (∀ i, HolomorphicOn (eqn B i) (ambient B)) ∧
  (∀ K : Set (Cn d), K ⊆ B.D → IsCompact K → IsCompact (locus B K)) ∧
  ∀ x ∈ B.D, (locus B {x}).Finite

end FourVolumes.AN05.FiniteSheaf
namespace FourVolumes.AN05.Expected
open FiniteSheaf
def finiteGeometry : Prop := ∀ {d r} (B : Box d r), geometry B
def finitePresentation : Prop := ∀ {d r} (B : Box d r) (U : Opens (Cn d)), U ≤ B.D →
  presentation B U
end FourVolumes.AN05.Expected
