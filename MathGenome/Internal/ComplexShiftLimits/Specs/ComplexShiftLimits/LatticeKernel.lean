import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Lattice
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory ProbabilityTheory TopologicalSpace

namespace ComplexShiftLimits.LatticeKernelSpec

noncomputable section

variable {s m : ℕ} {Λ : Submodule ℤ (LatticeSpec.ExponentVector s)}
variable (b : Module.Basis (Fin m) ℤ Λ)

private theorem kernelClosed : IsClosed (LatticeSpec.torusKernel b : Set (NoiseSpec.Torus s)) := by
  apply isClosed_singleton.preimage
  apply continuous_pi
  intro i
  change Continuous (fun z : NoiseSpec.Torus s =>
    ∏ j : Fin s, z j ^ (b i : LatticeSpec.ExponentVector s) j)
  exact continuous_finsetProd _ fun j _ => (continuous_apply j).zpow _

private def kernelUniv : PositiveCompacts (LatticeSpec.torusKernel b) :=
  ⟨⟨Set.univ, by
    let : CompactSpace (LatticeSpec.torusKernel b) := isCompact_iff_compactSpace.mp
      (kernelClosed b).isCompact
    exact isCompact_univ⟩, by simp⟩

/-- Haar measure on the full kernel, normalized by its total mass. -/
def torusKernelHaar : ProbabilityMeasure (LatticeSpec.torusKernel b) :=
  ⟨Measure.haarMeasure (kernelUniv b), ⟨Measure.haarMeasure_self⟩⟩

instance : (torusKernelHaar b : Measure (LatticeSpec.torusKernel b)).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

/-- A measurable right inverse of the ordered basis projection. -/
def IsMeasurableTorusSection (σ : NoiseSpec.Torus m → NoiseSpec.Torus s) : Prop :=
  Measurable σ ∧ Function.RightInverse σ (LatticeSpec.torusProjection b)

/-- Select a measurable section when available, with the constant identity as fallback. -/
def torusSection : NoiseSpec.Torus m → NoiseSpec.Torus s := by
  classical
  exact
    if h : ∃ σ, IsMeasurableTorusSection b σ then Classical.choose h else fun _ => 1

theorem measurable_torusSection : Measurable (torusSection b) := by
  unfold torusSection
  split
  · rename_i h
    exact (Classical.choose_spec h).1
  · exact measurable_const

private def sampleWith {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (ν : ProbabilityMeasure B) (f : A × B → C)
    (hf : Measurable f) : Kernel A C where
  toFun a := (ν : Measure B).map (fun e => f (a, e))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro t ht
    have h (a : A) : Measurable (fun e : B => f (a, e)) :=
      hf.comp measurable_prodMk_left
    simp_rw [Measure.map_apply (h _) ht]
    exact measurable_measure_prodMk_left (ν := (ν : Measure B)) (hf ht)

private theorem sampleWith_markov {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (ν : ProbabilityMeasure B) (f : A × B → C)
    (hf : Measurable f) : IsMarkovKernel (sampleWith ν f hf) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure ((ν : Measure B).map _))⟩

/-- Translate Haar probability on the kernel by the section value at a site. -/
def torusFibreKernelWithSection (σ : NoiseSpec.Torus m → NoiseSpec.Torus s)
    (hσ : Measurable σ) : Kernel (NoiseSpec.Torus m) (NoiseSpec.Torus s) :=
  sampleWith (torusKernelHaar b)
    (fun p => σ p.1 * (p.2 : NoiseSpec.Torus s))
    ((hσ.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd))

instance (σ : NoiseSpec.Torus m → NoiseSpec.Torus s) (hσ : Measurable σ) :
    IsMarkovKernel (torusFibreKernelWithSection b σ hσ) :=
  sampleWith_markov _ _ _

/-- Given a word, translate the independent Haar tags by its section values at each site. -/
def torusLiftKernelWithSection (σ : NoiseSpec.Torus m → NoiseSpec.Torus s)
    (hσ : Measurable σ) : Kernel (ShiftSpec.Path (NoiseSpec.Torus m))
      (ShiftSpec.Path (NoiseSpec.Torus s)) :=
  sampleWith (ShiftLimits.ProcessSpec.iid (torusKernelHaar b))
    (fun p h => σ (p.1 h) * (p.2 h : NoiseSpec.Torus s))
    (Measurable.of_eval fun h =>
      (hσ.comp ((measurable_pi_apply h).comp measurable_fst)).mul
        (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd)))

instance (σ : NoiseSpec.Torus m → NoiseSpec.Torus s) (hσ : Measurable σ) :
    IsMarkovKernel (torusLiftKernelWithSection b σ hσ) :=
  sampleWith_markov _ _ _

def torusFibreKernel : Kernel (NoiseSpec.Torus m) (NoiseSpec.Torus s) :=
  torusFibreKernelWithSection b (torusSection b) (measurable_torusSection b)

instance : IsMarkovKernel (torusFibreKernel b) :=
  inferInstanceAs (IsMarkovKernel (torusFibreKernelWithSection b _ _))

def torusLiftKernel : Kernel (ShiftSpec.Path (NoiseSpec.Torus m))
    (ShiftSpec.Path (NoiseSpec.Torus s)) :=
  torusLiftKernelWithSection b (torusSection b) (measurable_torusSection b)

instance : IsMarkovKernel (torusLiftKernel b) :=
  inferInstanceAs (IsMarkovKernel (torusLiftKernelWithSection b _ _))

/-- Sample the base word, and independently draw a Haar tag at every site. -/
def torusLiftLaw (W : ShiftSpec.ProcessLaw (NoiseSpec.Torus m)) :
    ShiftSpec.ProcessLaw (NoiseSpec.Torus s) :=
  ⟨torusLiftKernel b ∘ₘ (W : Measure _), inferInstance⟩

abbrev torusKernelHaarType := type_of% @torusKernelHaar
abbrev IsMeasurableTorusSectionType := type_of% @IsMeasurableTorusSection
abbrev torusSectionType := type_of% @torusSection
abbrev torusFibreKernelWithSectionType := type_of% @torusFibreKernelWithSection
abbrev torusLiftKernelWithSectionType := type_of% @torusLiftKernelWithSection
abbrev torusFibreKernelType := type_of% @torusFibreKernel
abbrev torusLiftKernelType := type_of% @torusLiftKernel
abbrev torusLiftLawType := type_of% @torusLiftLaw

def measurableTorusSectionStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (LatticeSpec.ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ), Measurable (torusSection b)

def torusSectionIsSectionStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (LatticeSpec.ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ), (∃ σ, IsMeasurableTorusSection b σ) →
    IsMeasurableTorusSection b (torusSection b)

def torusFibreKernelApplyStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (LatticeSpec.ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (σ : NoiseSpec.Torus m → NoiseSpec.Torus s)
    (hσ : Measurable σ) (y : NoiseSpec.Torus m),
    torusFibreKernelWithSection b σ hσ y =
      (torusKernelHaar b : Measure (LatticeSpec.torusKernel b)).map
        (fun e : LatticeSpec.torusKernel b => σ y * (e : NoiseSpec.Torus s))

def torusLiftKernelApplyStatement : Prop :=
  ∀ {s m : ℕ} {Λ : Submodule ℤ (LatticeSpec.ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (σ : NoiseSpec.Torus m → NoiseSpec.Torus s)
    (hσ : Measurable σ) (W : ShiftSpec.Path (NoiseSpec.Torus m)),
    torusLiftKernelWithSection b σ hσ W =
      (ShiftLimits.ProcessSpec.iid (torusKernelHaar b) :
        Measure (ShiftSpec.Path (LatticeSpec.torusKernel b))).map
        (fun (e : ShiftSpec.Path (LatticeSpec.torusKernel b)) h => σ (W h) * (e h : NoiseSpec.Torus s))

end

end ComplexShiftLimits.LatticeKernelSpec
