import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_01_Formula

namespace JointGeometry.BoundedCertificate

open OrderedRing MvPolynomial
open Specs.JointGeometry.GEO02
open Specs.JointGeometry.GEO13_D03_Templates (HasBoundedCertificate SizeLE)
open Encodable (sortedUniv fintypeEquivFin)
open scoped BigOperators

universe u

/-- All four lists of input polynomials have total degree at most the input bound. -/
def InputDegreeLE {R : Type*} [CommSemiring R] {n ng nh nu nf : ℕ}
    (S : SignSystem R n ng nh nu nf) (d : ℕ) : Prop :=
  (∀ i, (S.weak i).totalDegree ≤ d) ∧
  (∀ j, (S.strict j).totalDegree ≤ d) ∧
  (∀ k, (S.nonzero k).totalDegree ≤ d) ∧
  (∀ l, (S.equalities l).totalDegree ≤ d)

abbrev InputIndex (ng nh nu nf : ℕ) := Fin ng ⊕ (Fin nh ⊕ (Fin nu ⊕ Fin nf))

abbrev parameterCount (n ng nh nu nf d : ℕ) :=
  Fintype.card (InputIndex ng nh nu nf × BoundedGram.Index n d)

/-- One coordinate for each allowed coefficient in each input polynomial. -/
def fullLayout (n ng nh nu nf d : ℕ) :
    Layout n ng nh nu nf (parameterCount n ng nh nu nf d) :=
  let slots := fun i : InputIndex ng nh nu nf =>
    (sortedUniv (BoundedGram.Index n d)).map fun j => (j.val, fintypeEquivFin (i, j))
  ⟨slots ∘ Sum.inl, slots ∘ Sum.inr ∘ Sum.inl, slots ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl,
    slots ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr⟩

private def termPower {p : ℕ} (t : Term ℚ p) : ℕ → Term ℚ p
  | 0 => .const 1
  | k + 1 => .mul (termPower t k) t

private def pointTerm {n p : ℕ} (l : List ((Fin n → ℕ) × Fin p)) : Term ℚ (p + n) :=
  l.foldr (fun (e, j) t => .add
    (.mul (.var (Fin.castAdd n j)) ((List.ofFn fun i : Fin n =>
      termPower (.var (Fin.natAdd p i)) (e i)).foldr Term.mul (.const 1))) t) (.const 0)

private def allSigns {k p : ℕ} (f : Fin k → Formula ℚ p) : Formula ℚ p :=
  (List.ofFn f).foldr Formula.conj .verum

/-- The rational formula asserting infeasibility in the original variables. -/
def infeasibleTest {n ng nh nu nf p : ℕ} (L : Layout n ng nh nu nf p) : Formula ℚ p :=
  .neg (bindWitnesses n
    (.conj (allSigns fun i => .neg (.atom .negative (pointTerm (L.weak i))))
      (.conj (allSigns fun j => .atom .positive (pointTerm (L.strict j)))
        (.conj (allSigns fun k => .neg (.atom .zero (pointTerm (L.nonzero k))))
          (allSigns fun l => .atom .zero (pointTerm (L.equalities l)))))))

def FullLayoutRepresents : Prop :=
  ∀ {R : Type u} [Field R] [CharZero R] {n ng nh nu nf d : ℕ}
    (S : SignSystem R n ng nh nu nf),
    InputDegreeLE S d → ∃ x, (fullLayout n ng nh nu nf d).system x = S

def InfeasibleTestCorrect : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n ng nh nu nf p : ℕ} (L : Layout n ng nh nu nf p) (x : Fin p → R),
    (infeasibleTest L).realize (Rat.castHom R) x ↔
      ¬ (L.system x).Feasible (RingHom.id R)

def BoundedCertificateExists : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n ng nh nu nf : ℕ} (S : SignSystem R n ng nh nu nf),
    ¬ S.Feasible (RingHom.id R) → ∃ B, HasBoundedCertificate S (RingHom.id R) B

def UniformLayoutBound : Prop :=
  ∀ {n ng nh nu nf p : ℕ} (L : Layout n ng nh nu nf p), ∃ B,
    ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (x : Fin p → R), ¬ (L.system x).Feasible (RingHom.id R) →
        (test L B).realize (Rat.castHom R) x

def UniformBound : Prop :=
  ∀ (n ng nh nu nf d : ℕ), ∃ B,
    ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (S : SignSystem R n ng nh nu nf),
      InputDegreeLE S d → ¬ S.Feasible (RingHom.id R) →
        HasBoundedCertificate S (RingHom.id R) B

def DisplayedDegreeBounds : Prop :=
  ∀ {R : Type u} [CommRing R] {n ng nh nu nf d B : ℕ}
    (S : SignSystem R n ng nh nu nf) (c : SignCertificateData R n ng nh nu nf),
    InputDegreeLE S d → SizeLE c B →
      (c.monoidProduct S).totalDegree ≤ 2 * B * d * (nh + nu) ∧
      (∀ s : Finset (Fin (ng + nh)),
        ((∑ t : Fin (c.squareCount s), c.square s t ^ 2) *
          S.squarefreeProduct s).totalDegree ≤ 2 * B + (ng + nh) * d) ∧
      (∀ (s : Finset (Fin (ng + nh))) (t : Fin (c.squareCount s)),
        (c.square s t ^ 2 * S.squarefreeProduct s).totalDegree ≤ 2 * B + (ng + nh) * d) ∧
      (∀ l, (c.equalitySummand S l).totalDegree ≤ B + d)

end JointGeometry.BoundedCertificate
