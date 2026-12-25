import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SignMatrix

namespace Specs.JointGeometry.GEO02_C06_03

open Polynomial
open Specs.JointGeometry.GEO02_IndexDefs (interiorRoots tarskiQuery)
open Specs.JointGeometry.GEO02_C06_02 (intervalRoots queryCode)
open Specs.GEO02.EffectiveIndex
open Specs.GEO02.UnitDivision (mulEntries)
open _root_.JointGeometry (EffectiveField EffectiveOrder StorageOrder)
open _root_.JointGeometry.SignMatrix.Specs (ExponentVector SignVector signValue recover)

def encodeSign : SignType → Fin 3
  | .neg => 0
  | .zero => 1
  | .pos => 2

noncomputable def signPattern {s : ℕ} (Q : Fin s → ℝ[X]) (r : ℝ) : SignVector s :=
  fun i => encodeSign (SignType.sign ((Q i).eval r))

noncomputable def queryPolynomial {s : ℕ} (Q : Fin s → ℝ[X]) (e : ExponentVector s) : ℝ[X] :=
  ∏ i, Q i ^ (e i : ℕ)

noncomputable def patternCount {s : ℕ} (roots : Finset ℝ) (Q : Fin s → ℝ[X]) (σ : SignVector s) : ℕ :=
  (roots.filter fun r => signPattern Q r = σ).card

open scoped Classical in
noncomputable def endpointCount {s : ℕ} (P : ℝ[X]) (Q : Fin s → ℝ[X])
    (t : EReal) (included : Bool) (σ : SignVector s) : ℕ :=
  if included then
    EReal.rec 0 (fun r => if P.eval r = 0 ∧ signPattern Q r = σ then 1 else 0) 0 t
  else 0

def QueryMoments : Prop :=
  ∀ {s : ℕ} (P : ℝ[X]) (Q : Fin s → ℝ[X]) (a b : EReal) (e : ExponentVector s),
    tarskiQuery (queryPolynomial Q e) P a b =
      ∑ σ, (patternCount (interiorRoots P a b) Q σ : ℤ) *
        ∏ i, signValue (σ i) ^ (e i : ℕ)

def OpenRecovery : Prop :=
  ∀ {s : ℕ} (P : ℝ[X]) (Q : Fin s → ℝ[X]) (a b : EReal), P ≠ 0 → a < b →
    ∀ σ : SignVector s,
      recover (fun e => tarskiQuery (queryPolynomial Q e) P a b) σ =
        (patternCount (interiorRoots P a b) Q σ : ℚ)

def EndpointCounts : Prop :=
  ∀ {s : ℕ} (P : ℝ[X]) (Q : Fin s → ℝ[X]) (a b : EReal) (left right : Bool),
    P ≠ 0 → a < b → ∀ σ : SignVector s,
      patternCount (intervalRoots P a b left right) Q σ =
        patternCount (interiorRoots P a b) Q σ +
          endpointCount P Q a left σ + endpointCount P Q b right σ

def IntervalRecovery : Prop :=
  ∀ {s : ℕ} (P : ℝ[X]) (Q : Fin s → ℝ[X]) (a b : EReal) (left right : Bool),
    P ≠ 0 → a < b → ∀ σ : SignVector s,
      recover (fun e => tarskiQuery (queryPolynomial Q e) P a b) σ +
        (endpointCount P Q a left σ : ℚ) + (endpointCount P Q b right σ : ℚ) =
          (patternCount (intervalRoots P a b left right) Q σ : ℚ)

section Codes

variable {F : Type*} [Field F]

/-- Form the query polynomial using multiplication of coded sparse polynomials. -/
def queryPolynomialCode (E : EffectiveField F) (order : StorageOrder 1) :
    {s : ℕ} → (Fin s → CodedPolynomial E) → ExponentVector s → CodedPolynomial E
  | 0, _, _ => monomialCode E 0 (oneCode E)
  | _ + 1, Q, e =>
    mulEntries E.toEffectiveRing order (powEntries E order (Q 0) (e 0 : ℕ))
      (queryPolynomialCode E order (fun i => Q i.succ) (fun i => e i.succ))

variable [LinearOrder F]

def endpointCountCode (E : EffectiveField F) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) {s : ℕ} (P : CodedPolynomial E) (Q : Fin s → CodedPolynomial E)
    (t : Endpoint E) (included : Bool) (σ : SignVector s) : ℕ :=
  if included then
    match t with
    | .finite c =>
      if pointSign E O order c P = 0 ∧
        (fun i => encodeSign (pointSign E O order c (Q i))) = σ then 1 else 0
    | .bot | .top => 0
  else 0

/-- The open queries use the signed remainder algorithm. Finite included
endpoints are checked by evaluating the original polynomials. -/
def countCode (E : EffectiveField F) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) {s : ℕ} (P : CodedPolynomial E) (Q : Fin s → CodedPolynomial E)
    (a b : Endpoint E) (left right : Bool) (σ : SignVector s) : ℚ :=
  recover (fun e => queryCode E O order (queryPolynomialCode E order Q e) P a b false false) σ +
    (endpointCountCode E O order P Q a left σ : ℚ) +
    (endpointCountCode E O order P Q b right σ : ℚ)

end Codes

def CountCodeType :=
  ∀ {F : Type*} [Field F] [LinearOrder F] (E : EffectiveField F),
    EffectiveOrder E.toEffectiveRing → StorageOrder 1 → ∀ {s : ℕ},
    CodedPolynomial E → (Fin s → CodedPolynomial E) →
    Endpoint E → Endpoint E → Bool → Bool → SignVector s → ℚ

def EffectiveCount : Prop :=
  ∀ (K : Subfield ℝ) (E : EffectiveField K) (O : EffectiveOrder E.toEffectiveRing)
    (order : StorageOrder 1) {s : ℕ} (P : CodedPolynomial E) (Q : Fin s → CodedPolynomial E)
    (a b : Endpoint E) (left right : Bool),
    Valid E order P → (∀ i, Valid E order (Q i)) → polynomial E P ≠ 0 →
    realEndpoint E a < realEndpoint E b → ∀ σ : SignVector s,
      countCode E O order P Q a b left right σ =
        (patternCount (intervalRoots (realPolynomial E P)
          (realEndpoint E a) (realEndpoint E b) left right)
          (fun i => realPolynomial E (Q i)) σ : ℚ)

end Specs.JointGeometry.GEO02_C06_03
