import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiDual
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory AlgebraicGeometry Topology
open scoped TensorProduct
open P202Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.LocalOrientation P202Specs.RelativeCupProduct P202Specs.CohomologyPairs
open GeoVolumeTwo.Analytification
namespace GeoVolumeTwo.Betti.Thom
open Fundamental GeoVolumeTwo.Betti.Dual

abbrev origin (n : ℕ) := localPair (E n) 0
abbrev diag (T : Type) [TopologicalSpace T] : Pair :=
  ⟨TopCat.of (T × T), {z | z.2 ≠ z.1}⟩
def slice {T : Type} [TopologicalSpace T] (x : T) : localPair T x ⟶ diag T :=
  ⟨TopCat.ofHom ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩,fun _ h => h⟩

abbrev ev (P : Pair.{0}) (p : ℕ) := UniversalCoefficientsCohomology.evaluation ℚ ℚ (ordinary ℚ ℚ P) (p : ℤ)

def unitValue (n : ℕ) (a : HC (origin n) (2*n)) : Prop :=
  ∃ z, Represents (origin n) (2*n) (Finsupp.single (positiveSimplex n 0) 1) z ∧
    ev (origin n) (2*n) a z = 1

/-- Split off the last complex coordinate, retaining both punctured faces. -/
def splitLast (n : ℕ) : origin (n+1) ⟶ (box (origin n) (origin 1)).unionPair :=
  ⟨TopCat.ofHom ⟨(Fin.appendHomeomorph (X := ℂ) n 1).symm,
    (Fin.appendHomeomorph (X := ℂ) n 1).symm.continuous⟩, by
    intro x hx
    let e := Fin.appendHomeomorph (X := ℂ) n 1
    change (e.symm x).1 ≠ 0 ∨ (e.symm x).2 ≠ 0
    by_contra! h
    apply hx
    have he : e.symm x = (0,0) := Prod.ext h.1 h.2
    rw [← e.apply_symm_apply x,he]
    change Fin.append (0 : E n) (0 : E 1) = 0
    funext i
    cases i using Fin.addCases <;> simp⟩

/-- Start at the unit on the zero-dimensional point. Each step pulls
the exterior relative cup back by the ordered coordinate splitting. -/
def powers (a : ∀ n, HC (origin n) (2*n)) : Prop :=
  (∀ n, unitValue n (a n)) ∧
  ∀ (C : RelativeCup.{0}) (n : ℕ), ∃ h : Excisive (box (origin n) (origin 1)),
    HEq (a (n+1)) (pull (splitLast n) (2*n+2)
      (C.cup _ h (2*n) 2 (pull (first (origin n) (origin 1)) _ (a n))
        (pull (second (origin n) (origin 1)) 2 (a 1))))

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {n : ℕ}
def square (f : S → T) (hf : IsOpenEmbedding f) : diag S ⟶ diag T :=
  ⟨TopCat.ofHom ⟨Prod.map f f,hf.continuous.prodMap hf.continuous⟩,
    fun _ h e => h (hf.injective e)⟩
def difference (g : S → E n) (hg : IsOpenEmbedding g) : diag S ⟶ origin n :=
  ⟨TopCat.ofHom ⟨fun z => g z.2 - g z.1,
    (hg.continuous.comp continuous_snd).sub (hg.continuous.comp continuous_fst)⟩,
    fun _ h e => h (hg.injective (sub_eq_zero.mp e))⟩

variable {X : Variety} {M : Model X (full X)}
def fiberValues (D : PD M n) (u : HC (diag (Points X)) (2*n)) : Prop :=
  ∀ x, ev (localPair (Points X) (M.incl x)) (2*n)
    (pull (slice (M.incl x)) (2*n) u) (valueAt M n D.top x) = 1

def coordinates (M : Model X (full X)) (a : HC (origin n) (2*n))
    (u : HC (diag (Points X)) (2*n)) : Prop :=
  ∀ (U : Variety) (j : U ⟶ X) (p : U ⟶ A n), IsOpenImmersion j.left → Etale p.left →
  ∀ V : Set (Points U),
    let f := fun y : V => M.incl (Analytification.push j y.val)
    let g := fun y : V => coords n (Analytification.push p y.val)
    ∀ (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g),
      pull (square f hf) (2*n) u = pull (difference g hg) (2*n) a

def diagonal (X : Variety) : full X ⟶ (box (full X) (full X)).unionPair :=
  ⟨TopCat.ofHom ⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩, fun _ h => Or.inl h⟩

def capIdentity (D : PD M n) (u : HC (diag (Points X)) (2*n)) : Prop :=
  ∀ (A : CapProducts.PairProducts.{0,0} ℚ) (C : Cross.{0}),
    HEq (A.absolute (box (full X) (full X)).unionPair (2*n) (2*n+2*n : ℕ)
      (forget ℚ (diag (Points X)) (2*n) u ⊗ₜ[ℚ]
        cross C (full X) (full X) (2*n) (2*n) D.top D.top))
      (Betti.push (diagonal X) (2*n : ℕ) D.top)

def normalProduct : Prop := ∃ a, powers a

def construction : Prop :=
  ∃ a, powers a ∧ ∀ (X : Variety) (n : ℕ), projective X → SmoothOfRelativeDimension n X.hom →
    ∃ (M : Model X (full X)) (_ : ∀ x, M.incl x = x) (D : PD M n)
      (u : HC (diag (Points X)) (2*n)),
      fiberValues D u ∧ coordinates M (a n) u ∧ capIdentity D u
end GeoVolumeTwo.Betti.Thom
