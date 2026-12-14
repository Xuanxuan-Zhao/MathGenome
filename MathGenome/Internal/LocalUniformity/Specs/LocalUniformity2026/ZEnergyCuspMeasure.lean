import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyFoundation
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace LocalUniformity.Eisenstein.ZEnergyCuspMeasureSpec

open MeasureTheory Hyperbolic ZQuotientSpec ZEnergySpec ZSeriesSpec
open KubSpec (Group)
open scoped ENNReal
attribute [local instance] ZEnergySpec.orbitBorel ZEnergySpec.torusBorel

noncomputable section

abbrev unitSquare : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ => Set.Ico 0 1)

def heightVolume (T : ℝ) : Measure (Set.Ioi T) :=
  (Measure.comap Subtype.val volume).withDensity
    (fun y => ENNReal.ofReal (1 / (y.val ^ 3)))

def cuspMap {H : Subgroup Group} {m : Integer} {T : ℝ} (e : End H m T)
    (p : Set.Ioi T × (ℂ ⧸ e.lattice)) : OrbitSpace H :=
  (e.coord (p.2, p.1)).val

/-- A fixed linear parametrization of a half-open horizontal period parallelogram. -/
structure Period {H : Subgroup Group} {m : Integer} {T : ℝ} (e : End H m T) where
  basis : Module.Basis (Fin 2) ℝ ℂ
  span_eq : (Submodule.span ℤ (Set.range basis)).toAddSubgroup = e.lattice

def Period.region {H : Subgroup Group} {m : Integer} {T : ℝ} {e : End H m T}
    (p : Period e) : Set ℂ := ZSpan.fundamentalDomain p.basis

def Period.covolume {H : Subgroup Group} {m : Integer} {T : ℝ} {e : End H m T}
    (p : Period e) : ℝ≥0∞ := volume p.region

def periodStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ} (e : End H m T),
    ∃ p : Period e, MeasurableSet p.region ∧
      IsAddFundamentalDomain e.lattice p.region volume ∧
      0 < p.covolume ∧ p.covolume < ∞ ∧
      MeasurePreserving p.basis.equivFun.symm (volume.restrict unitSquare)
        (p.covolume⁻¹ • volume.restrict p.region) ∧
      MeasurePreserving (QuotientAddGroup.mk : ℂ → ℂ ⧸ e.lattice)
        (p.covolume⁻¹ • volume.restrict p.region) e.horizontalMeasure

def cuspVolumeStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ} (e : End H m T) (d : VolumeFrame H)
    (p : Period e), Geometry H m → 2 ≤ T →
      Measure.map (cuspMap e) (p.covolume • (heightVolume T).prod e.horizontalMeasure) =
        d.measure.restrict (cuspRegion H e.representative T)

def heightNullStatement : Prop :=
  ∀ T : ℝ, 2 ≤ T →
    ae ((heightVolume T).restrict {y | 2 * T < y.val}) =
      ae (Measure.comap Subtype.val (volume.restrict (Set.Ioi (2 * T))))

end
end LocalUniformity.Eisenstein.ZEnergyCuspMeasureSpec
