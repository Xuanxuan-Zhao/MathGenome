import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs

open scoped BigOperators

namespace OrdinaryV89

/-- The positive gcd of the slope and the signed intercept. -/
def AffineForm.content (L : AffineForm) : ℕ := Int.gcd (L.a : ℤ) L.c

def AffineForm.IsPrimitive (L : AffineForm) : Prop := L.content = 1

/-- Divide both coefficients by their positive gcd. -/
def AffineForm.primitivePart (L : AffineForm) : AffineForm where
  a := L.a / L.content
  c := L.c / (L.content : ℤ)
  a_pos := Nat.div_pos
    (Nat.le_of_dvd L.a_pos (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)))
    (Int.gcd_pos_of_ne_zero_left _ (Int.ofNat_ne_zero.mpr L.a_pos.ne'))

/-- Multiply both coefficients by a positive integer. -/
def AffineForm.scale (L : AffineForm) (d : ℕ) (hd : 0 < d) : AffineForm :=
  ⟨d * L.a, (d : ℤ) * L.c, Nat.mul_pos hd L.a_pos⟩

/-- Each group is indexed by its primitive form. -/
noncomputable def primitiveGroups {k : ℕ} (L : Fin k → AffineForm) : Finset AffineForm := by
  classical
  exact Finset.univ.image (fun i => (L i).primitivePart)

inductive ClassicalFactor
  | liouville
  | moebius
  deriving DecidableEq

noncomputable def ClassicalFactor.sequence : ClassicalFactor → ArithmeticSequence
  | .liouville => OrdinaryV89.liouville
  | .moebius => OrdinaryV89.moebius

noncomputable def groupedExponent {k : ℕ} (L : Fin k → AffineForm) (e : Fin k → ℕ)
    (P : AffineForm) : ℕ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => (L i).primitivePart = P), e i

/-- The groups containing a Möbius factor. -/
noncomputable def moebiusGroups {k : ℕ} (L : Fin k → AffineForm)
    (f : Fin k → ClassicalFactor) : Finset AffineForm := by
  classical
  exact (Finset.univ.filter (fun i => f i = .moebius)).image (fun i => (L i).primitivePart)

noncomputable def contentCoefficient {k : ℕ} (L : Fin k → AffineForm)
    (f : Fin k → ClassicalFactor) (e : Fin k → ℕ) : ℂ :=
  ∏ i, (f i).sequence (L i).content ^ e i

/-- The coprimality weight is defined on signed affine arguments. -/
noncomputable def contentWeight {k : ℕ} (L : Fin k → AffineForm)
    (f : Fin k → ClassicalFactor) : IntegerSequence :=
  fun n => ∏ i ∈ Finset.univ.filter (fun i => f i = .moebius),
    if Int.gcd ((L i).content : ℤ) ((L i).primitivePart.eval n) = 1 then 1 else 0

namespace PrimitiveFormsSpec

def contentType := AffineForm → ℕ
def isPrimitiveType := AffineForm → Prop
def primitivePartType := AffineForm → AffineForm
def scaleType := (L : AffineForm) → (d : ℕ) → 0 < d → AffineForm
def primitiveGroupsType := ∀ {k : ℕ}, (Fin k → AffineForm) → Finset AffineForm
def classicalFactorType := Type
abbrev classicalFactorValue := ClassicalFactor
def sequenceType := ClassicalFactor → ArithmeticSequence
def groupedExponentType := ∀ {k : ℕ}, (Fin k → AffineForm) → (Fin k → ℕ) → AffineForm → ℕ
def moebiusGroupsType := ∀ {k : ℕ}, (Fin k → AffineForm) → (Fin k → ClassicalFactor) →
  Finset AffineForm
def contentCoefficientType := ∀ {k : ℕ}, (Fin k → AffineForm) → (Fin k → ClassicalFactor) →
  (Fin k → ℕ) → ℂ
def contentWeightType := ∀ {k : ℕ}, (Fin k → AffineForm) → (Fin k → ClassicalFactor) →
  IntegerSequence

def contentPosStatement : Prop :=
  ∀ L : AffineForm, 0 < L.content

def scaleEvalStatement : Prop :=
  ∀ (P : AffineForm) (d : ℕ) (hd : 0 < d) (n : ℤ),
    (P.scale d hd).eval n = (d : ℤ) * P.eval n

def primitiveDecompositionStatement : Prop :=
  ∀ L : AffineForm, L.primitivePart.IsPrimitive ∧
    ∃ hd : 0 < L.content, L.primitivePart.scale L.content hd = L

def primitiveDecompositionUniqueStatement : Prop :=
  ∀ (L P : AffineForm) (d : ℕ) (hd : 0 < d), P.IsPrimitive →
    P.scale d hd = L → d = L.content ∧ P = L.primitivePart

def samePrimitivePartIffStatement : Prop :=
  ∀ L M : AffineForm, L.primitivePart = M.primitivePart ↔ L.ratio = M.ratio

def primitiveGroupsStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm),
    (∀ i, (L i).primitivePart ∈ primitiveGroups L) ∧
    (∀ P ∈ primitiveGroups L, P.IsPrimitive) ∧
    Set.InjOn AffineForm.ratio (↑(primitiveGroups L) : Set AffineForm)

def positiveAffineArgumentsStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (n : ℕ),
    1 + (Finset.univ.sup fun i => (L i).c.natAbs) ≤ n → ∀ i, 0 < (L i).eval n

def moebiusMulIndicatorStatement : Prop :=
  ∀ d m : ℕ, 0 < d → 0 < m →
    moebius (d * m) = moebius d * moebius m * (if d.Coprime m then 1 else 0)

def contentWeightPeriodStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor)
    (D : ℕ), (∀ i, (L i).content ∣ D) → Function.Periodic (contentWeight L f) (D : ℤ)

def contentWeightBoundedPeriodicStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor),
    BoundedPeriodic (fun n : ℕ => contentWeight L f n)

def removeContentStatement : Prop := by
  classical
  exact ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor)
    (e : Fin k → ℕ) (n : ℤ), (∀ i, 0 < e i) → (∀ i, 0 < (L i).eval n) →
    (∏ i, zeroExtend (f i).sequence ((L i).eval n) ^ e i) =
      contentCoefficient L f e * contentWeight L f n *
        (∏ P ∈ moebiusGroups L f, zeroExtend moebius (P.eval n) ^ 2) *
        (∏ P ∈ (primitiveGroups L).filter (fun P => Odd (groupedExponent L e P)),
          zeroExtend liouville (P.eval n))

end PrimitiveFormsSpec
end OrdinaryV89
