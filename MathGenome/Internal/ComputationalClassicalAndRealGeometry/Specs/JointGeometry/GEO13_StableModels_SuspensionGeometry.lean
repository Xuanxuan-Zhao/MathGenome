import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels

noncomputable section

open CategoryTheory
open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs
open JointGeometry.StableModels.Specs

universe u

namespace JointGeometry.StableModels.SuspensionGeometry.Specs

private def forwardMap {E F : Spectrum.{u}} (f : E ⟶ F) :
    forwardShift E ⟶ forwardShift F where
  level n := f.level (n + 1)
  commute n := f.commute (n + 1)

/-- Advance a sequential spectrum by one level. -/
def forwardShiftFunctor : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u} where
  obj E := ⟨forwardShift E.obj, fun n => E.property (n + 1)⟩
  map f := ⟨forwardMap f.hom⟩
  map_id E := by
    apply ObjectProperty.hom_ext convenientStages
    exact SpectrumMap.ext (fun _ _ => rfl)
  map_comp f g := by
    apply ObjectProperty.hom_ext convenientStages
    exact SpectrumMap.ext (fun _ _ => rfl)

private def suspendedSpectrumMap {E F : Spectrum.{u}} (f : E ⟶ F) :
    suspendedSpectrum E ⟶ suspendedSpectrum F where
  level n := suspMap (f.level n)
  commute n t y := Quot.inductionOn y fun p =>
    congrArg (suspMk (F.stage (n + 1)) p.1) (f.commute n t p.2)

/-- Levelwise reduced suspension acts functorially on strict maps. -/
def suspensionFunctor : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u} where
  obj E := ⟨suspendedSpectrum E.obj, fun n => suspension_isCGWH _ (E.property n)⟩
  map f := ⟨suspendedSpectrumMap f.hom⟩
  map_id _ := by
    apply ObjectProperty.hom_ext convenientStages
    exact SpectrumMap.ext (fun _ x => Quot.inductionOn x fun _ => rfl)
  map_comp _ _ := by
    apply ObjectProperty.hom_ext convenientStages
    exact SpectrumMap.ext (fun _ x => Quot.inductionOn x fun _ => rfl)

/-- Reverse the suspension coordinate in odd levels. -/
def parityCoordinate (n : ℕ) (t : I) : I :=
  if n % 2 = 0 then t else unitInterval.symm t

theorem continuous_parityCoordinate (n : ℕ) : Continuous (parityCoordinate n) := by
  change Continuous (fun t : I => if n % 2 = 0 then t else unitInterval.symm t)
  split
  · exact continuous_id
  · exact unitInterval.continuous_symm

theorem parityCoordinate_boundary (n : ℕ) {t : I} (ht : t = 0 ∨ t = 1) :
    parityCoordinate n t = 0 ∨ parityCoordinate n t = 1 := by
  rcases ht with rfl | rfl <;> by_cases hn : n % 2 = 0 <;>
    simp [parityCoordinate, hn, unitInterval.symm_zero, unitInterval.symm_one]

/-- The based map on the reduced suspension induced by parityCoordinate. -/
def suspensionReflection (X : BasedSpace.{u}) (n : ℕ) :
    BasedMap (suspension X) (suspension X) :=
  suspDesc ⟨fun p => suspMk X (parityCoordinate n p.1) p.2,
    (continuous_suspMk X).comp
      (((continuous_parityCoordinate n).comp continuous_fst).prodMk continuous_snd)⟩
    (by
      rintro ⟨t, x⟩ (ht | ht | hx)
      · rcases parityCoordinate_boundary n (Or.inl ht) with h | h
        · exact suspMk_eq_point (Or.inl h)
        · exact suspMk_eq_point (Or.inr (Or.inl h))
      · rcases parityCoordinate_boundary n (Or.inr ht) with h | h
        · exact suspMk_eq_point (Or.inl h)
        · exact suspMk_eq_point (Or.inr (Or.inl h))
      · exact suspMk_eq_point (Or.inr (Or.inr hx)))

@[simp] theorem suspensionReflection_mk (X : BasedSpace.{u}) (n : ℕ) (t : I) (x : X) :
    suspensionReflection X n (suspMk X t x) = suspMk X (parityCoordinate n t) x := rfl

/-- The level comparison is the original structure map after the parity reflection. -/
def suspensionShiftLevel (E : ConvenientSpectrum.{u}) (n : ℕ) :
    BasedMap ((suspensionFunctor.obj E).obj.stage n)
      ((forwardShiftFunctor.obj E).obj.stage n) :=
  (E.obj.structureMap n).comp (suspensionReflection (E.obj.stage n) n)

abbrev coherenceSource (E : ConvenientSpectrum.{u}) (n : ℕ) :=
  (suspensionShiftLevel E (n + 1)).comp ((suspensionFunctor.obj E).obj.structureMap n)

abbrev coherenceTarget (E : ConvenientSpectrum.{u}) (n : ℕ) :=
  ((forwardShiftFunctor.obj E).obj.structureMap n).comp (suspMap (suspensionShiftLevel E n))

abbrev transitionTarget (E : ConvenientSpectrum.{u}) (n : ℕ) :=
  (suspensionReflection (E.obj.stage (n + 1)) (n + 1)).comp
    (suspMap (suspensionShiftLevel E n))

/-- A based homotopy between the two composites in each structure square,
with naturality at every time along the very same homotopy. -/
structure SuspensionShiftCoherence where
  homotopy (E : ConvenientSpectrum.{u}) (n : ℕ) :
    (coherenceSource E n).hom.HomotopyRel (coherenceTarget E n).hom
      {(suspension ((suspensionFunctor.obj E).obj.stage n)).point}
  naturality {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (n : ℕ) (s : I)
      (z : suspension ((suspensionFunctor.obj E).obj.stage n)) :
    (forwardShiftFunctor.map f).hom.level (n + 1) (homotopy E n (s, z)) =
      homotopy F n (s, suspMap ((suspensionFunctor.map f).hom.level n) z)

abbrev TensorTransitionHomotopy (E : ConvenientSpectrum.{u}) (n : ℕ) :=
  ((suspensionFunctor.obj E).obj.structureMap n).hom.HomotopyRel (transitionTarget E n).hom
    {(suspension ((suspensionFunctor.obj E).obj.stage n)).point}

namespace Expected

def suspensionFunctor_type := ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}

def forwardShiftFunctor_type := ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}

def suspensionReflection_type :=
  (X : BasedSpace.{u}) → ℕ → BasedMap (suspension X) (suspension X)

def suspensionShiftLevel_type :=
  (E : ConvenientSpectrum.{u}) → (n : ℕ) → BasedMap
    ((suspensionFunctor.obj E).obj.stage n) ((forwardShiftFunctor.obj E).obj.stage n)

def suspensionReflection_involutive : Prop :=
  ∀ (X : BasedSpace.{u}) (n : ℕ), Function.Involutive (suspensionReflection X n)

def suspensionShiftLevel_naturality : Prop :=
  ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (n : ℕ),
    ((forwardShiftFunctor.map f).hom.level n).comp (suspensionShiftLevel E n) =
      (suspensionShiftLevel F n).comp ((suspensionFunctor.map f).hom.level n)

def suspensionShiftCoherence : Prop := Nonempty (SuspensionShiftCoherence.{u})

def tensorTransitionHomotopy : Prop :=
  ∀ (E : ConvenientSpectrum.{u}) (n : ℕ), Nonempty (TensorTransitionHomotopy E n)

end Expected
end JointGeometry.StableModels.SuspensionGeometry.Specs
