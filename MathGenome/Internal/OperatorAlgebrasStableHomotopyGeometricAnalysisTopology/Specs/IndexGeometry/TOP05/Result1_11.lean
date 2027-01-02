import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresent

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableModels.Specs
open HomologicalComplex
namespace IndexGeometry.TOP05.OrdinarySpectrumSpec
open Sequential TheoriesSpec Cohomology ExactSpec OrthogonalSpec EMRepresentSpec
universe u

/-- Apply free-at-zero adjunction after moving the nth space to level zero. -/
def extend (X : CW.{u}) : ∀ (n : ℕ) (E : SequentialSpectrum.{u}),
    BasedMap X.val (E.obj.stage n) → reducedCohomology E n (space X)
  | 0, E, f => stableLocalization.map
      (show suspensionSpectrumOf (space X) ⟶ E from ⟨suspensionSpectrumExtension f⟩)
  | n+1, E, f => extend X n (forwardLevelShift E) f

variable (A : Type u) [AddCommGroup A]
abbrev ordinary (j : ℤ) (X : CW.{u}) :=
  Chains.relativeCohomology (SmashSpec.pt X.val) A j

def cohomological (ι : Family.{u}) (h : IsSpectrum (LinearizeSpec.HB A)) : Prop :=
  let E := restrict ⟨LinearizeSpec.HB A,h⟩
  ∀ P : Preadditive StableHomotopyCategory.{u}, letI := P
  ∃ e : ∀ j (X : CW.{u}), (localizeSpectrum.obj (suspensionSpectrumOf (space X)) ⟶
      localizeSpectrum.obj (levelShift j E)) ≃+ ordinary A j X,
    (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
      e j X (induced f ≫ a) =
        homologyMap ((OrdinarySpec.contra A).map (OrdinarySpec.push f).op) j (e j Y a)) ∧
    (∀ j : ℤ, j < 0 → ∀ X : CW.{u}, Subsingleton (reducedCohomology E j (space X))) ∧
    (∀ n : ℕ, ∀ X : CW.{u}, ∀ f : BasedMap X.val (K A n),
      e n X (extend X n E f) = ev ι f) ∧
    (∀ j : ℤ, j < 0 → ∀ (X : CW.{u}) (s : IsObject (suspension X.val)),
      Subsingleton (reducedCohomology E (j+1) (space (Susp X s)))) ∧
    ∀ n : ℕ, ∀ (X : CW.{u}) (s : IsObject (suspension X.val)),
      ∃ S : (localizeSpectrum.obj (suspensionSpectrumOf (space X)) ⟶
               localizeSpectrum.obj (levelShift n E)) ≃+
            (localizeSpectrum.obj (suspensionSpectrumOf (space (Susp X s))) ⟶
               localizeSpectrum.obj (levelShift (n+1 : ℕ) E)),
        (∀ f : BasedMap X.val (K A n), S (extend X n E f) =
          extend (Susp X s) (n+1) E ((sigma A h n).comp (suspMap f))) ∧
        ∀ a, Suspended (e n X a) (e (n+1 : ℕ) (Susp X s) (S a)) ∧
          ∀ {Y C : CW.{u}} {g : BasedMap X.val Y.val} (D : ConeModel g C),
            let p := (collapse g).comp D.toCone
            e (n+1 : ℕ) C (induced (X := C) (Y := Susp X s) p ≫ S a) =
              pullH p A (n+1) (e (n+1 : ℕ) (Susp X s) (S a))

def homological (h : IsSpectrum (LinearizeSpec.HB A)) : Prop :=
  let E := restrict ⟨LinearizeSpec.HB A,h⟩
  ∀ P : Presentation.{u}, ∃ (T U : Homology.Theory.{u}) (η : Homology.Comparison T U)
    (r : ∀ j X, T.H j X ≃+ reducedHomology P E j (space X))
    (e : ∀ j X, U.H j X ≃+ EMAssemblySpec.ordinary A j X),
    EMAssemblySpec.ordinaryModel A U e ∧
    (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
      r j Y (T.push j f a) = pushMap P E j f (r j X a)) ∧
    (∀ j X, Function.Bijective (η.app j X)) ∧
    ∀ j {X Y C : CW.{u}} {f : BasedMap X.val Y.val} (D : ConeModel f C) s a,
      η.app j X (Homology.boundary T.toGradedFunctor j D s a) =
        Homology.boundary U.toGradedFunctor j D s (η.app (j+1) C a)

def spectralHomological (h : IsSpectrum (LinearizeSpec.HB A)) : Prop :=
  let E := restrict ⟨LinearizeSpec.HB A,h⟩
  ∀ P : Presentation.{u}, ∃ (T U : Homology.Theory.{u}) (η : Homology.Comparison T U)
    (r : ∀ j X, T.H j X ≃+ reducedHomology P E j (space X))
    (e : ∀ j X, U.H j X ≃+ EMAssemblySpec.ordinary A j X),
    EMAssemblySpec.ordinaryModel A U e ∧
    (∀ j X s a, r (j+1) (Susp X s) (T.shift j X s a) =
      EMAssemblySpec.spectralShift P E j X s (r j X a)) ∧
    (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
      r j Y (T.push j f a) = pushMap P E j f (r j X a)) ∧
    (∀ j X, Function.Bijective (η.app j X)) ∧
    ∀ j {X Y C : CW.{u}} {f : BasedMap X.val Y.val} (D : ConeModel f C) s a,
      η.app j X (Homology.boundary T.toGradedFunctor j D s a) =
        Homology.boundary U.toGradedFunctor j D s (η.app (j+1) C a)

def homologicalWithSuspension : Prop :=
  ∀ (B : Type u) [AddCommGroup B] (h : IsSpectrum (LinearizeSpec.HB B)),
    spectralHomological B h

def result : Prop :=
  Nonempty (Preadditive StableHomotopyCategory.{u}) ∧ hasPresentation.{u} ∧
  ∃ ι : Family.{u}, Normalized ι ∧ Represents ι ∧ SuspensionLaw ι ∧ BoundaryLaw ι ∧
  ∀ (A : Type u) [AddCommGroup A], ∃ h : IsSpectrum (LinearizeSpec.HB A),
    let E := restrict ⟨LinearizeSpec.HB A,h⟩
    isOmegaSpectrum E ∧ Nonempty (stableGroup E 0 ≃+ A) ∧
    (∀ j : ℤ, j ≠ 0 → Subsingleton (stableGroup E j)) ∧
    cohomological A ι h ∧ spectralHomological A h

end IndexGeometry.TOP05.OrdinarySpectrumSpec
