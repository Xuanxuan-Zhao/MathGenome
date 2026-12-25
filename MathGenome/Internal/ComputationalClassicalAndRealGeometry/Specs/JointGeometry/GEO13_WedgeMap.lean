import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact

noncomputable section

open CategoryTheory
open JointGeometry.Spectra.Specs JointGeometry.EM.Specs
open JointGeometry.CWReplacement.Specs JointGeometry.StableWedges.Specs
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.StableExact.Specs (Cohomology)
open scoped DirectSum

universe u

namespace JointGeometry.WedgeMap.Specs

def summands (D : Family.{u}) {J : Type u} (e : J → ℕ) :
    J → ConvenientSpectrum.{u} :=
  fun i => convenientShift (e i : ℤ) (spectrum D)

def FinitePerDegree {J : Type u} (e : J → ℕ) : Prop :=
  ∀ d : ℕ, {i | e i = d}.Finite

/-- Translate an operation of degree `q - d` to a map from the degree-`d` summand.
The composition with the representing generator is the degree-`q` operation action. -/
def placeOperation (S : ShiftModel.{u}) (D : Family.{u}) (d : ℕ) (q : ℤ)
    (a : ShiftedClass S D (spectrum D) (q - d)) :
    Cohomology (convenientShift (d : ℤ) (spectrum D)) (spectrum D) q :=
  letI := S.shift
  (S.comparison (d : ℤ) (spectrum D)).hom ≫
    (shiftFunctor stableCategory (d : ℤ)).map a ≫
    (shiftFunctorAdd' stableCategory (q - d) (d : ℤ) q (sub_add_cancel q d)).inv.app _ ≫
    (S.comparison q (spectrum D)).inv

/-- Freeness on the given homogeneous classes, expressed on each degree of the
graded free module. The basis sends each coefficient to its action on the
specified representing map, using the coherent shift comparison. -/
def IsFreeBasis [Preadditive stableCategory.{u}] (S : ShiftModel.{u}) (D : Family.{u})
    {J : Type u} (E : ConvenientSpectrum.{u}) (e : J → ℕ)
    (x : ∀ i, Cohomology E (spectrum D) (e i : ℤ)) : Prop := by
  classical
  exact ∀ q : ℤ, ∃ b : (⨁ i, ShiftedClass S D (spectrum D) (q - e i)) ≃+
      Cohomology E (spectrum D) q,
    ∀ i a, b (DirectSum.of _ i a) = x i ≫ placeOperation S D (e i) q a

def IsAssembly (D : Family.{u}) {J : Type u} (E : ConvenientSpectrum.{u})
    (e : J → ℕ) (x : ∀ i, Cohomology E (spectrum D) (e i : ℤ))
    (f : stableMap E (productSpectrum (summands D e))) : Prop :=
  ∀ i, f ≫ stableLocalization.map (productProjection (summands D e) i) = x i

namespace Expected

def assembly : Prop :=
  ∀ (D : Family.{u}) {J : Type u} (E : ConvenientSpectrum.{u}) (e : J → ℕ)
    (x : ∀ i, Cohomology E (spectrum D) (e i : ℤ)),
    ∃! f : stableMap E (productSpectrum (summands D e)), IsAssembly D E e x f

def wedgeComparison : Prop :=
  ∀ (D : Family.{u}) {J : Type u} (e : J → ℕ), FinitePerDegree e →
    ∃ (C : J → ConvenientSpectrum.{u}) (r : ∀ i, C i ⟶ summands D e i)
      (h : convenientWedge C ⟶ productSpectrum (summands D e)),
      (∀ i, HasCWStructure (C i).obj) ∧
      (∀ i, convenientStableEquivalence (r i)) ∧
      (∀ i, convenientWedgeSummand C i ≫ h ≫ productProjection (summands D e) i = r i) ∧
      (∀ i k, i ≠ k → ∀ n (x : (C i).obj.stage n),
        (convenientWedgeSummand C i ≫ h ≫ productProjection (summands D e) k).hom.level n x =
          ((summands D e k).obj.stage n).point) ∧
      convenientStableEquivalence h

def productHomotopy : Prop :=
  ∀ (D : Family.{u}) {J : Type u} (e : J → ℕ) (j : ℤ),
    ∃ a : ∀ i : {i // (e i : ℤ) = j}, stablePi (summands D e i).obj j ≃+ F₂,
      ∃ b : stablePi (productSpectrum (summands D e)).obj j ≃+
          ({i // (e i : ℤ) = j} → F₂),
        ∀ x i, b x i = a i (productPiComparison (summands D e) j x i)

def cohomologyIso : Prop :=
  ∀ [Preadditive stableCategory.{u}] (S : ShiftModel.{u}) (D : Family.{u})
    {J : Type u} (E : ConvenientSpectrum.{u}) (e : J → ℕ),
    FinitePerDegree e →
    (∀ p : ℤ, p < 0 → Subsingleton (ShiftedClass S D (spectrum D) p)) →
    ∀ (x : ∀ i, Cohomology E (spectrum D) (e i : ℤ)),
      IsFreeBasis S D E e x →
      ∀ (f : stableMap E (productSpectrum (summands D e))), IsAssembly D E e x f →
      ∀ q : ℤ, ∃ b : Cohomology (productSpectrum (summands D e)) (spectrum D) q ≃+
          Cohomology E (spectrum D) q,
        ∀ a, b a = f ≫ a

end Expected
end JointGeometry.WedgeMap.Specs
