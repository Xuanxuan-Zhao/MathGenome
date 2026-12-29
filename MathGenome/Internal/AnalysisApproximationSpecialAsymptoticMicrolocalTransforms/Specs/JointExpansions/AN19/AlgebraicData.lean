import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FiltrationData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GermAlgebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
open FourVolumes.AN05
open private holoIff expandConst from MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs
namespace JointExpansions.AN19.AlgebraicSpec
open OperatorSpec

variable {n : ℕ}
abbrev affinePolynomials (n : ℕ) := MvPolynomial (Fin n) ℂ

def complexGerm (n : ℕ) : ℂ →+* Rn n where
  toFun c := ⟨(fun _ : Cn n => c), _, ⟨Set.univ,isOpen_univ,Set.mem_univ _,
    (holoIff isOpen_univ).2 fun x _ => expandConst x c⟩, rfl⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Coordinates on the ambient analytic germ are centered at x. -/
def polynomialGerm (x : Cn n) : affinePolynomials n →+* Rn n :=
  MvPolynomial.eval₂Hom (complexGerm n) (fun i => complexGerm n (x i) + coordinateGerm i)

def pointValue (x : Cn n) := (germValue 0).comp (polynomialGerm x)

instance pointPrime (x : Cn n) : (RingHom.ker (pointValue x)).IsPrime :=
  RingHom.ker_isPrime _

abbrev ambientLocal (x : Cn n) := Localization.AtPrime (RingHom.ker (pointValue x))

def ambientComparison (x : Cn n) : ambientLocal x →+* Rn n :=
  IsLocalization.lift (M := (RingHom.ker (pointValue x)).primeCompl)
    (g := polynomialGerm x) (fun s => (germUnit _).mpr s.property)

/-- No choice of independent equations or étale parameters is required. -/
def affinePoint (n : ℕ) := Σ x : Cn n, {I : Ideal (affinePolynomials n) //
  I ≤ RingHom.ker (pointValue x)}

variable (p : affinePoint n)

def localEquations : Ideal (ambientLocal p.1) :=
  p.2.val.map (algebraMap _ (ambientLocal p.1))

abbrev algebraicLocal := ambientLocal p.1 ⧸ localEquations p

def smoothAt : Prop := IsRegularLocalRing (algebraicLocal p)

abbrev analyticLocal := Rn n ⧸ (localEquations p).map (ambientComparison p.1)

def localComparison : algebraicLocal p →+* analyticLocal p :=
  Ideal.Quotient.lift (localEquations p)
    ((Ideal.Quotient.mk _).comp (ambientComparison p.1))
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ h))

def algebraicConstants : ℂ →+* algebraicLocal p :=
  (Ideal.Quotient.mk (localEquations p)).comp
    ((algebraMap (affinePolynomials n) (ambientLocal p.1)).comp MvPolynomial.C)

section
variable {R : Type} [CommRing R] (c : ℂ →+* R)

/-- Finite-order operators on a local complex algebra, acting on the left. -/
def localOperators : Subring (AddMonoid.End R) where
  carrier := {P | (∀ z : ℂ, ∀ a, P (c z * a) = c z * P a) ∧ ∃ k, P ∈ below k}
  zero_mem' := ⟨fun _ _ => (mul_zero _).symm, 0, (below _).zero_mem⟩
  one_mem' := by
    refine ⟨fun _ _ => rfl, 1, fun a => ?_⟩
    change (1 : AddMonoid.End R) * AddMonoid.End.mulLeft a - AddMonoid.End.mulLeft a * 1 = 0
    rw [one_mul, mul_one, sub_self]
  add_mem' := by
    rintro P Q ⟨h,k,hk⟩ ⟨g,l,hl⟩
    exact ⟨fun z a => (congrArg₂ (· + ·) (h z a) (g z a)).trans (mul_add _ _ _).symm,
      max k l, (below _).add_mem (below_mono (le_max_left _ _) hk) (below_mono (le_max_right _ _) hl)⟩
  neg_mem' := by
    rintro P ⟨h,k,hk⟩
    exact ⟨fun z a => (congrArg Neg.neg (h z a)).trans (mul_neg _ _).symm, k, (below _).neg_mem hk⟩
  mul_mem' := by
    rintro P Q ⟨h,k,hk⟩ ⟨g,l,hl⟩
    exact ⟨fun z a => (congrArg P (g z a)).trans (h z _), _, below_product k l hk hl⟩

def localOrder (k : ℤ) : AddSubgroup (localOperators c) :=
  (below (R := R) (k+1).toNat).comap (localOperators c).subtype.toAddMonoidHom
end

abbrev algebraicD := ↥(localOperators (R := algebraicLocal p) (algebraicConstants p))
abbrev analyticConstants := (localComparison p).comp (algebraicConstants p)
abbrev analyticD := ↥(localOperators (analyticConstants p))

/-- The filtered ring map must extend the original action on algebraic germs.
Its existence at smooth points is a separate jet comparison problem. -/
def operatorExtension := {e : algebraicD p →+* analyticD p //
  (∀ P a, (e P).val (localComparison p a) = localComparison p (P.val a)) ∧
  ∀ k (P : algebraicD p), P ∈ localOrder (R := algebraicLocal p) (algebraicConstants p) k →
    e P ∈ localOrder (analyticConstants p) k}

variable (M : Type) [AddCommGroup M] [Module (algebraicD p) M]

def coherentLeft : Prop :=
  Module.Finite (algebraicD p) M ∧
  ∀ (r : ℕ) (f : (Fin r → algebraicD p) →ₗ[algebraicD p] M), (LinearMap.ker f).FG

variable {M} (F : ℤ → AddSubgroup M)

def goodLocalFiltration : Prop :=
  Monotone F ∧ (∃ k, F k = ⊥) ∧ (∀ m, ∃ k, m ∈ F k) ∧
  (∀ k d : ℤ, ∀ (P : algebraicD p), P ∈ localOrder (R := algebraicLocal p) (algebraicConstants p) d →
    ∀ m ∈ F k, P • m ∈ F (k+d)) ∧
  ∃ (r : ℕ) (d : Fin r → ℤ) (s : Fin r → M), (∀ j, s j ∈ F (d j)) ∧
    ∀ k, ∀ m ∈ F k, ∃ a : Fin r → algebraicD p,
      (∀ j, a j ∈ localOrder (R := algebraicLocal p) (algebraicConstants p) (k - d j)) ∧
      m - ∑ j, a j • s j ∈ F (k-1)

section
variable {D S : Type} [Ring D] [Ring S] (e : D →+* S)
  (L : Type) [AddCommGroup L] [Module D L]

/-- Present S ⊗[D] L by generators [m] over S, with additivity and
balancing relations. Neither differential operator ring need be commutative. -/
def extensionRelations : Submodule S (L →₀ S) :=
  Submodule.span S ({v | ∃ m l : L, v = Finsupp.single (m+l) 1 -
      Finsupp.single m 1 - Finsupp.single l 1} ∪
    {v | ∃ (a : D) (m : L), v = Finsupp.single (a • m) 1 - Finsupp.single m (e a)})

abbrev extendLeft := (L →₀ S) ⧸ extensionRelations e L
end

variable (e : operatorExtension p)
abbrev analytification (L : Type) [AddCommGroup L] [Module (algebraicD p) L] :=
  extendLeft e.val L

def analyticGenerator (m : M) : analytification p e M :=
  Submodule.Quotient.mk (Finsupp.single m 1)

/-- Image filtration on the balanced product, before any flatness comparison. -/
def analytifiedPiece (k : ℤ) : AddSubgroup (analytification p e M) :=
  AddSubgroup.closure {v | ∃ (d : ℤ) (P : analyticD p) (m : M),
    P ∈ localOrder (analyticConstants p) d ∧ m ∈ F (k-d) ∧
    v = P • analyticGenerator p e m}

-- Binding types
def affinePolynomialsType := type_of% (@affinePolynomials)
def complexGermType := type_of% (@complexGerm)
def polynomialGermType := type_of% (@polynomialGerm)
def pointValueType := type_of% (@pointValue)
def ambientLocalType := type_of% (@ambientLocal)
def ambientComparisonType := type_of% (@ambientComparison)
def affinePointType := type_of% (@affinePoint)
def localEquationsType := type_of% (@localEquations)
def algebraicLocalType := type_of% (@algebraicLocal)
def smoothAtType := type_of% (@smoothAt)
def analyticLocalType := type_of% (@analyticLocal)
def localComparisonType := type_of% (@localComparison)
def algebraicConstantsType := type_of% (@algebraicConstants)
def localOperatorsType := type_of% (@localOperators)
def localOrderType := type_of% (@localOrder)
def algebraicDType := type_of% (@algebraicD)
def analyticConstantsType := type_of% (@analyticConstants)
def analyticDType := type_of% (@analyticD)
def operatorExtensionType := type_of% (@operatorExtension)
def coherentLeftType := type_of% (@coherentLeft)
def goodLocalFiltrationType := type_of% (@goodLocalFiltration)
def extensionRelationsType := type_of% (@extensionRelations)
def extendLeftType := type_of% (@extendLeft)
def analytificationType := type_of% (@analytification)
def analyticGeneratorType := type_of% (@analyticGenerator)
def analytifiedPieceType := type_of% (@analytifiedPiece)

end JointExpansions.AN19.AlgebraicSpec
