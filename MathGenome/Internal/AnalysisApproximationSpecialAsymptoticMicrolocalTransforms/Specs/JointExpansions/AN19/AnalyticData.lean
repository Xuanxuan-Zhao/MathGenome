import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SheafData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Manifold
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19.AnalyticSpec

variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)

def structureSheaf (A : ComplexAtlas X) : HolomorphicRingSheaf A :=
  (Manifold.holoRingExists A).some

abbrev holomorphicGerms (x : X) := SheafSpec.ringStalk O.ring x

abbrev coordinateChart (A : ComplexAtlas X) (n : ℕ) := ↥(A.charts n)

variable {n m : ℕ}
def chartDomain (e : coordinateChart A n) : Opens X := ⟨e.val.source, e.val.open_source⟩

/-- In the frame dz_j, a covector acts complex linearly, without conjugation. -/
def cotangentPairing (ζ v : Cn n) : ℂ := ∑ j, ζ j * v j

/-- Pull back d-coordinates of a covector to e-coordinates on the overlap. -/
def cotangentChange (e : coordinateChart A n) (d : coordinateChart A m)
    (x : ↥(chartDomain e ⊓ chartDomain d)) (ζ : Cn m) : Cn n :=
  fun j => cotangentPairing ζ
    (fderiv ℂ (d.val ∘ e.val.symm) (e.val x.val) (Pi.single j 1))

abbrev fiberPolynomial (n : ℕ) := MvPolynomial (Fin n) ℂ

def fiberCoordinate (j : Fin n) : fiberPolynomial n := MvPolynomial.X j

def evaluateSymbol (p : fiberPolynomial n) (ζ : Cn n) : ℂ := MvPolynomial.eval ζ p

abbrev holomorphicCommRing (U : Opens X) : CommRing (Scalars O.ring U) :=
  { (inferInstance : Ring (Scalars O.ring U)) with
    mul_comm := fun a b => O.inj U (by rw [map_mul, map_mul, mul_comm]) }

attribute [local instance] holomorphicCommRing

abbrev polynomialOn (n : ℕ) (U : Opens X) := MvPolynomial (Fin n) (Scalars O.ring U)

def specializePolynomial {U : Opens X} (x : U) : polynomialOn O n U →+* fiberPolynomial n :=
  MvPolynomial.map ((Pi.evalRingHom _ x).comp (O.eval U))

def polynomialPredicate (n : ℕ) : TopCat.PrelocalPredicate (fun _ : X => fiberPolynomial n) where
  pred {U} f := ∃ p : polynomialOn O n U, ∀ x : U, specializePolynomial O x p = f x
  res {U V} i f h := by
    obtain ⟨p,hp⟩ := h
    refine ⟨MvPolynomial.map (O.ring.obj.map i.op).hom p, fun x => ?_⟩
    dsimp only
    rw [← hp, specializePolynomial, specializePolynomial, MvPolynomial.map_map]
    have he : ((Pi.evalRingHom _ x).comp (O.eval U)).comp (O.ring.obj.map i.op).hom =
        (Pi.evalRingHom _ (i x)).comp (O.eval V) := RingHom.ext fun a => O.res i a x
    rw [he]

/-- Local polynomial representatives allow degrees to vary between components. -/
def symbolRing (n : ℕ) (U : Opens X) : Subring (U → fiberPolynomial n) where
  carrier := {f | (polynomialPredicate O n).sheafify.pred (U := U) f}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := polynomialPredicate O n)
    ⟨0, fun x => map_zero (specializePolynomial O x)⟩
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := polynomialPredicate O n)
    ⟨1, fun x => map_one (specializePolynomial O x)⟩
  neg_mem' := by
    intro f hf
    apply (polynomialPredicate O n).sheafify_inductionOn' (fun a => -a) _ hf
    rintro V a ⟨p, hp⟩
    exact ⟨-p, fun x => (map_neg _ _).trans (congrArg Neg.neg (hp x))⟩
  add_mem' := by
    intro f g hf hg
    let P := polynomialPredicate O n
    apply P.sheafify_inductionOn₂' P P (fun a b => a+b) _ hf hg
    intro V W a b ha hb
    obtain ⟨p,hp⟩ := P.res (V.infLELeft W) a ha
    obtain ⟨q,hq⟩ := P.res (V.infLERight W) b hb
    exact ⟨p+q, fun x => (map_add _ _ _).trans (congrArg₂ (· + ·) (hp x) (hq x))⟩
  mul_mem' := by
    intro f g hf hg
    let P := polynomialPredicate O n
    apply P.sheafify_inductionOn₂' P P (fun a b => a*b) _ hf hg
    intro V W a b ha hb
    obtain ⟨p,hp⟩ := P.res (V.infLELeft W) a ha
    obtain ⟨q,hq⟩ := P.res (V.infLERight W) b hb
    exact ⟨p*q, fun x => (map_mul _ _ _).trans (congrArg₂ (· * ·) (hp x) (hq x))⟩

def symbolPresheaf (n : ℕ) : X.Presheaf RingCat.{u} where
  obj U := RingCat.of (symbolRing O n U.unop)
  map {U V} i := RingCat.ofHom ({
    toFun := fun f => ⟨fun x => f.val (i.unop x),
      (polynomialPredicate O n).sheafify.res i.unop f.val f.property⟩
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    } : symbolRing O n U.unop →+* symbolRing O n V.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def symbolSheaf (n : ℕ) : Rings X :=
  ⟨symbolPresheaf O n, by
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).mpr
    exact TopCat.subpresheafToTypes.isSheaf (polynomialPredicate O n).sheafify⟩

abbrev chartSymbols (e : coordinateChart A n) :=
  SheafSpec.ringOn (symbolSheaf O n) (chartDomain e)

def polynomialSection (n : ℕ) (U : Opens X) : polynomialOn O n U →+* symbolRing O n U where
  toFun p := ⟨fun x => specializePolynomial O x p,
    TopCat.PrelocalPredicate.sheafifyOf (P := polynomialPredicate O n) ⟨p, fun _ => rfl⟩⟩
  map_one' := Subtype.ext (funext fun x => map_one (specializePolynomial O x))
  map_zero' := Subtype.ext (funext fun x => map_zero (specializePolynomial O x))
  map_mul' p q := Subtype.ext (funext fun x => map_mul (specializePolynomial O x) p q)
  map_add' p q := Subtype.ext (funext fun x => map_add (specializePolynomial O x) p q)

def symbolVariable (U : Opens X) (j : Fin n) : symbolRing O n U :=
  polynomialSection O n U (MvPolynomial.X j)

def homogeneousSymbol {U : Opens X} (k : ℤ) (p : symbolRing O n U) : Prop :=
  ∀ x : U, ∀ α ∈ (p.val x).support, (∑ j, (α j : ℤ)) = k

variable {r s : ℕ}

/-- Sections of the shifted free module. The shift changes only the grading. -/
abbrev shiftedFree (n : ℕ) (U : Opens X) (_degrees : Fin r → ℤ) :=
  Fin r → ↥(symbolRing O n U)

def shiftedRestriction {U V : Opens X} (i : V ⟶ U) (degrees : Fin r → ℤ)
    (v : shiftedFree O n U degrees) : shiftedFree O n V degrees :=
  fun j => (symbolPresheaf O n).map i.op (v j)

/-- In slot j, |α| + degrees j = k. This also handles negative shifts. -/
def homogeneousVector {U : Opens X} (degrees : Fin r → ℤ) (k : ℤ)
    (v : shiftedFree O n U degrees) : Prop :=
  ∀ j, homogeneousSymbol O (k - degrees j) (v j)

def degreePreservingMatrix {U : Opens X} (src : Fin r → ℤ) (tgt : Fin s → ℤ)
    (a : Matrix (Fin s) (Fin r) ↥(symbolRing O n U)) : Prop :=
  ∀ i j, homogeneousSymbol O (src j - tgt i) (a i j)
-- Binding types
def structureSheafType := type_of% (@structureSheaf.{u})
def holomorphicGermsType := type_of% (@holomorphicGerms.{u})
def coordinateChartType := type_of% (@coordinateChart.{u})
def chartDomainType := type_of% (@chartDomain.{u})
def cotangentPairingType := type_of% (@cotangentPairing)
def cotangentChangeType := type_of% (@cotangentChange.{u})
def fiberPolynomialType := type_of% (@fiberPolynomial)
def fiberCoordinateType := type_of% (@fiberCoordinate)
def evaluateSymbolType := type_of% (@evaluateSymbol)
def holomorphicCommRingType := type_of% (@holomorphicCommRing.{u})
def polynomialOnType := type_of% (@polynomialOn.{u})
def specializePolynomialType := type_of% (@specializePolynomial.{u})
def polynomialPredicateType := type_of% (@polynomialPredicate.{u})
def symbolRingType := type_of% (@symbolRing.{u})
def symbolPresheafType := type_of% (@symbolPresheaf.{u})
def symbolSheafType := type_of% (@symbolSheaf.{u})
def chartSymbolsType := type_of% (@chartSymbols.{u})
def polynomialSectionType := type_of% (@polynomialSection.{u})
def symbolVariableType := type_of% (@symbolVariable.{u})
def homogeneousSymbolType := type_of% (@homogeneousSymbol.{u})
def shiftedFreeType := type_of% (@shiftedFree.{u})
def shiftedRestrictionType := type_of% (@shiftedRestriction.{u})
def homogeneousVectorType := type_of% (@homogeneousVector.{u})
def degreePreservingMatrixType := type_of% (@degreePreservingMatrix.{u})

end JointExpansions.AN19.AnalyticSpec
