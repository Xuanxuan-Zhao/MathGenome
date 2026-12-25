import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMSpaces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Shift.ShiftedHom

noncomputable section

open CategoryTheory
open JointGeometry.Spectra.Specs JointGeometry.Homology.Specs
open JointGeometry.SpaceCofibers.Specs JointGeometry.EMSpaces.Specs

universe u

namespace JointGeometry.EM.Specs

/-- The data of the representing family, with its actual normalized structure maps. -/
structure Family where
  K : ℕ → BasedCW.{u}
  universal : ∀ n : ℕ, reducedHC F₂ (K n).space n
  sigma : ∀ n, BasedMap (suspension (K n).toBasedSpace) (K (n + 1)).toBasedSpace
  homotopyGroups : ∀ n, HasHomotopyGroups n (K n)
  represents : ∀ n, Represents n (K n) (universal n)
  suspensionIso : ∀ (X : BasedCW.{u}) (q : ℤ),
    reducedHC F₂ X.space q ≅ reducedHC F₂ (suspension X.toBasedSpace).space (q + 1)
  normalized : ∀ X q, IsSuspensionComparison X q (suspensionIso X q)
  natural : ∀ {X Y : BasedCW.{u}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (q : ℤ),
    pullback F₂ q f ≫ (suspensionIso X q).hom =
      (suspensionIso Y q).hom ≫ pullback F₂ (q + 1) (suspMap f)
  loopEquiv : ∀ n, HasBasedInverse (loopAdjoint (sigma n))
  universalSuspension : ∀ n : ℕ, pullback F₂ (n + 1 : ℤ) (sigma n) (universal (n + 1)) =
    (suspensionIso (K n) n).hom (universal n)

def spectrum (D : Family.{u}) : ConvenientSpectrum.{u} :=
  ⟨⟨fun n => (D.K n).toBasedSpace, D.sigma⟩, fun n => basedCW_isCGWH (D.K n)⟩

/-- The map of free suspension spectra obtained by extending the given zeroth-level map. -/
def suspensionSpectrumMap {X Y : BasedCW.{u}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) :
    convenientSuspensionSpectrum X ⟶ convenientSuspensionSpectrum Y :=
  ⟨StableModels.Specs.suspensionSpectrumExtension f⟩

theorem stage_zero_shift_nat (D : Family.{u}) (n : ℕ) :
    ((convenientShift (n : ℤ) (spectrum D)).obj.stage 0) = (D.K n).toBasedSpace := by
  suffices h : ∀ (n k : ℕ) (E : Spectrum.{u}),
      (forwardShift^[n] E).stage k = E.stage (k + n) by
    change (forwardShift^[n] (spectrum D).obj).stage 0 = _
    rw [h, Nat.zero_add]
    rfl
  intro n
  induction n with
  | zero => intro k E; rfl
  | succ n ih =>
    intro k E
    rw [Function.iterate_succ_apply', show (forwardShift (forwardShift^[n] E)).stage k =
      (forwardShift^[n] E).stage (k + 1) from rfl, ih]
    congr 1
    omega

/-- The class of the strict spectrum map extending a map to the representing stage. -/
def classOfMap (D : Family.{u}) (X : BasedCW.{u}) (n : ℕ)
    (f : BasedMap X.toBasedSpace (D.K n).toBasedSpace) :
    representedCohomology (convenientSuspensionSpectrum X) (spectrum D) n :=
  stableLocalization.map ⟨StableModels.Specs.suspensionSpectrumExtension
    ((stage_zero_shift_nat D n).symm ▸ f)⟩

abbrev Comparison (D : Family.{u}) :=
  ∀ (X : BasedCW.{u}) (q : ℤ), representedCohomology
    (convenientSuspensionSpectrum X) (spectrum D) q ≃ reducedHC F₂ X.space q

/-- Identify stable suspension on the canonical strict representatives. The source
model of the suspension is carried by the actual reduced suspension. -/
def IsSuspensionOnClasses (D : Family.{u}) {X Y : BasedCW.{u}}
    (h : Y.toBasedSpace = suspension X.toBasedSpace) (q : ℤ)
    (s : representedCohomology (convenientSuspensionSpectrum X) (spectrum D) q ≃
      representedCohomology (convenientSuspensionSpectrum Y) (spectrum D) (q + 1)) : Prop :=
  ∀ (n : ℕ) (hq : q = n) (f : BasedMap X.toBasedSpace (D.K n).toBasedSpace),
    s (hq.symm ▸ classOfMap D X n f) =
      (show (n + 1 : ℕ) = q + 1 by norm_cast; omega) ▸
        classOfMap D Y (n + 1) ((D.sigma n).comp (h ▸ suspMap f))

/-- The point-set connecting arrow for a CW pair, transported to the quotient. -/
def IsBoundary {X : BasedCW.{u}} (A : BasedPair X)
    (d : BasedMap (quotient A) (suspension (subspace A))) : Prop :=
  (d.comp (collapseCone A)).hom.HomotopicRel
    (coneBoundary (inclusion A)).hom {(mappingCone (inclusion A)).point}

/-- A coherent shifted realization on the specified stable localization.
The positive generator and its inverse are induced by the corresponding level shifts. -/
structure ShiftModel where
  shift : HasShift stableCategory.{u} ℤ
  positive : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}
  negative : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}
  positiveObj : ∀ E, (positive.obj E).obj = forwardShift E.obj
  negativeObj : ∀ E, (negative.obj E).obj = backwardShift E.obj
  positiveMap : ∀ {E F} (f : E ⟶ F) n, HEq ((positive.map f).hom.level n) (f.hom.level (n + 1))
  negativeMap : ∀ {E F} (f : E ⟶ F) n, HEq ((negative.map f).hom.level (n + 1)) (f.hom.level n)
  positiveIso : letI := shift
    positive ⋙ stableLocalization ≅ stableLocalization ⋙ shiftFunctor stableCategory (1 : ℤ)
  negativeIso : letI := shift
    negative ⋙ stableLocalization ≅ stableLocalization ⋙ shiftFunctor stableCategory (-1 : ℤ)
  comparison : letI := shift
    ∀ (q : ℤ) (E : ConvenientSpectrum.{u}),
      (stableLocalization.obj (convenientShift q E)) ≅ (stableLocalization.obj E)⟦q⟧

abbrev ShiftedClass (S : ShiftModel.{u}) (D : Family.{u}) (E : ConvenientSpectrum.{u}) (q : ℤ) :=
  letI := S.shift
  ShiftedHom (stableLocalization.obj E) (stableLocalization.obj (spectrum D)) q

def shiftedClassEquiv (S : ShiftModel.{u}) (D : Family.{u}) (E : ConvenientSpectrum.{u}) (q : ℤ) :
    representedCohomology E (spectrum D) q ≃ ShiftedClass S D E q :=
  (S.comparison q (spectrum D)).homToEquiv

def operationUnit (S : ShiftModel.{u}) (D : Family.{u}) : ShiftedClass S D (spectrum D) 0 :=
  letI := S.shift
  ShiftedHom.mk₀ 0 rfl (𝟙 _)

/-- Left action, with the input class applied first. Specializing E to H gives multiplication. -/
def operationAction (S : ShiftModel.{u}) (D : Family.{u}) {E : ConvenientSpectrum.{u}}
    {p q : ℤ} (a : ShiftedClass S D (spectrum D) p) (x : ShiftedClass S D E q) :
    ShiftedClass S D E (p + q) :=
  letI := S.shift
  ShiftedHom.comp x a rfl

set_option maxHeartbeats 1000000 in
open P202Specs.ChainLES P202Specs.GoodPairQuotient in
/-- Normalized agreement with ordinary reduced mod-two cohomology, including the
pair boundary via the actual quotient and its connecting arrow. -/
def IsOrdinaryComparison (D : Family.{u}) (e : Comparison D) : Prop :=
  (∀ X (n : ℕ) f, e X n (classOfMap D X n f) = pullback F₂ n f (D.universal n)) ∧
  (∀ {X Y : BasedCW.{u}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (q : ℤ)
    (x : representedCohomology (convenientSuspensionSpectrum Y) (spectrum D) q),
    e X q (stableLocalization.map (suspensionSpectrumMap f) ≫ x) = pullback F₂ q f (e Y q x)) ∧
  ∃ s : ∀ (X Y : BasedCW.{u}) (_ : Y.toBasedSpace = suspension X.toBasedSpace) (q : ℤ),
    representedCohomology (convenientSuspensionSpectrum X) (spectrum D) q ≃
      representedCohomology (convenientSuspensionSpectrum Y) (spectrum D) (q + 1),
    (∀ X Y h q, IsSuspensionOnClasses D h q (s X Y h q)) ∧
    (∀ X Y h q x, e Y (q + 1) (s X Y h q x) =
      (congrArg (fun Z : BasedSpace.{u} => reducedHC F₂ Z.space (q + 1)) h.symm ▸
        (D.suspensionIso X q).hom (e X q x))) ∧
    ∀ (X : BasedCW.{u}) (A : BasedPair X),
      ∃ (B Q T : BasedCW.{u}) (hb : B.toBasedSpace = subspace A)
        (hq : Q.toBasedSpace = quotient A) (ht : T.toBasedSpace = suspension B.toBasedSpace)
        (d : BasedMap Q.toBasedSpace T.toBasedSpace),
        IsBoundary A (cast (congrArg₂ BasedMap hq (ht.trans (congrArg suspension hb))) d) ∧
        ∀ (h : DegreewiseShortExact (reducedPairSequence F₂ (pair A))) (q : ℤ),
          let delta : reducedHC F₂ (subspace A).space q ⟶ reducedHCR F₂ (pair A) (q + 1) :=
            connecting h q (q + 1) (by simp)
          ∃ v : reducedHC F₂ (quotient A).space (q + 1) ≅ reducedHCR F₂ (pair A) (q + 1),
            HomologicalComplex.homologyMap
              ((P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map
                (P202Specs.RelativeSingularChains.projection
                  (P202Specs.SingularChains.reducedFunctor F₂ F₂) (quotientPair (pair A))).op)
              (q + 1) ≫ v.hom =
                (reducedRelativeCohomologyFunctor F₂ (q + 1)).map (quotientPairMap (pair A)).op ∧
            ∀ x : representedCohomology (convenientSuspensionSpectrum B) (spectrum D) q,
              v.hom (congrArg (fun Z : BasedSpace.{u} => reducedHC F₂ Z.space (q + 1)) hq ▸
                e Q (q + 1) (stableLocalization.map (suspensionSpectrumMap d) ≫ s B T ht q x)) =
                delta
                  (cast (congrArg (fun Z : BasedSpace.{u} => ↥(reducedHC F₂ Z.space q)) hb) (e B q x))

/-- Preservation of the stable Hom sum for the specified preadditive structure. -/
def IsAdditiveComparison (D : Family.{u}) (e : Comparison D) : Prop :=
  ∀ (P : Preadditive stableCategory.{u}) (X : BasedCW.{u}) (q : ℤ),
    letI : AddCommGroup (representedCohomology (convenientSuspensionSpectrum X) (spectrum D) q) :=
      P.homGroup (stableLocalization.obj (convenientSuspensionSpectrum X))
        (stableLocalization.obj (convenientShift q (spectrum D)))
    ∀ x y : representedCohomology (convenientSuspensionSpectrum X) (spectrum D) q,
      e X q (x + y) = e X q x + e X q y

namespace Expected

def existsFamily : Prop := Nonempty Family.{u}

def stableHomotopy : Prop :=
  ∀ D : Family.{u},
    Nonempty (stablePi (spectrum D).obj 0 ≃+ F₂) ∧
      ∀ j : ℤ, j ≠ 0 → Subsingleton (stablePi (spectrum D).obj j)

def ordinaryComparison : Prop :=
  ∀ D : Family.{u}, ∃ e : Comparison D, IsOrdinaryComparison D e

/-- The normalized representing equivalences identify the stable and ordinary sums. -/
def ordinaryComparisonAdditive : Prop :=
  ∀ D : Family.{u}, ∃ e : Comparison D, IsOrdinaryComparison D e ∧ IsAdditiveComparison D e

/-- Existence of the graded mod-two algebra and its graded module, specified
on homogeneous components by the bilinearity, unit and associativity of shifted composition. -/
def operations : Prop :=
  ∃ S : ShiftModel.{u},
    ∀ D : Family.{u},
      ∃ (G : ∀ (E : ConvenientSpectrum.{u}) (q : ℤ), AddCommGroup (ShiftedClass S D E q))
        (V : ∀ (E : ConvenientSpectrum.{u}) (q : ℤ), letI := G E q
          Module F₂ (ShiftedClass S D E q)),
        (∀ (E F : ConvenientSpectrum.{u}) (q : ℤ) (f : E ⟶ F),
          letI := G E q
          letI := G F q
          ∀ x y : ShiftedClass S D F q,
            stableLocalization.map f ≫ (x + y) =
              (stableLocalization.map f ≫ x) + (stableLocalization.map f ≫ y)) ∧
        (∀ (E : ConvenientSpectrum.{u}) (p q : ℤ),
          letI := G (spectrum D) p
          letI := G E q
          letI := G E (p + q)
          letI := V (spectrum D) p
          letI := V E q
          letI := V E (p + q)
          ∃ b : ShiftedClass S D (spectrum D) p →ₗ[F₂]
              ShiftedClass S D E q →ₗ[F₂] ShiftedClass S D E (p + q),
            ∀ a x, b a x = operationAction S D a x) ∧
        (∀ (E : ConvenientSpectrum.{u}) (q : ℤ) (x : ShiftedClass S D E q),
          (show 0 + q = q by simp) ▸ operationAction S D (operationUnit S D) x = x) ∧
        (∀ (p : ℤ) (a : ShiftedClass S D (spectrum D) p),
          (show p + 0 = p by simp) ▸ operationAction S D a (operationUnit S D) = a) ∧
        (∀ (E : ConvenientSpectrum.{u}) (p q r : ℤ)
          (a : ShiftedClass S D (spectrum D) p) (b : ShiftedClass S D (spectrum D) q)
          (x : ShiftedClass S D E r),
          (show (p + q) + r = p + (q + r) by simp [add_assoc]) ▸
              operationAction S D (operationAction S D a b) x =
            operationAction S D a (operationAction S D b x))

end Expected
end JointGeometry.EM.Specs
