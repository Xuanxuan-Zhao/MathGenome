import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Green
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Disk
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarmonicRemovable
import Batteries.Tactic.OpenPrivate

open Set
open D12Complex (SphereCoordinate sphereCoordinate HasNormalizedLogPole
  IsLeastPositiveGreen)
open D12Complex.HarmonicRemovable (harmonicOn_congr)
open scoped ENNReal

noncomputable section

namespace YeChenII

abbrev diskGreen : GreenSpec.diskGreen_type := GreenSpec.diskGreen

abbrev diskGreenExtended : GreenSpec.diskGreenExtended_type := GreenSpec.diskGreenExtended

abbrev sphereChartRegion : GreenSpec.sphereChartRegion_type := GreenSpec.sphereChartRegion

abbrev SphereHarmonicOn : GreenSpec.SphereHarmonicOn_type := GreenSpec.SphereHarmonicOn

abbrev HasSphereLogPole : GreenSpec.HasSphereLogPole_type := GreenSpec.HasSphereLogPole

abbrev IsSpherePositiveGreen : GreenSpec.IsSpherePositiveGreen_type := GreenSpec.IsSpherePositiveGreen

abbrev IsSphereLeastPositiveGreen : GreenSpec.IsSphereLeastPositiveGreen_type := GreenSpec.IsSphereLeastPositiveGreen

abbrev HasSphereGreen : GreenSpec.HasSphereGreen_type := GreenSpec.HasSphereGreen

abbrev HasPlaneGreen : GreenSpec.HasPlaneGreen_type := GreenSpec.HasPlaneGreen

abbrev sphereGreen : GreenSpec.sphereGreen_type := GreenSpec.sphereGreen

abbrev planeGreen : GreenSpec.planeGreen_type := GreenSpec.planeGreen

abbrev sphereGreenExtended : GreenSpec.sphereGreenExtended_type := GreenSpec.sphereGreenExtended

abbrev planeGreenExtended : GreenSpec.planeGreenExtended_type := GreenSpec.planeGreenExtended

abbrev sphericalLaplacianIn : GreenSpec.sphericalLaplacianIn_type := GreenSpec.sphericalLaplacianIn

abbrev HasPlaneGreenLaplacian : GreenSpec.HasPlaneGreenLaplacian_type := GreenSpec.HasPlaneGreenLaplacian

abbrev HasSphereGreenLaplacian : GreenSpec.HasSphereGreenLaplacian_type := GreenSpec.HasSphereGreenLaplacian

open private zeroExtendedGreen from MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Green

private theorem logPole_congr {U : Set ℂ} {x : ℂ} {u v : ℂ → ℝ}
    (hu : HasNormalizedLogPole U x u) (heq : EqOn u v (U \ {x})) :
    HasNormalizedLogPole U x v := by
  obtain ⟨r, hr, hsub, H, hH, he⟩ := hu
  refine ⟨r, hr, hsub, H, hH, fun z hz => ?_⟩
  exact (he hz).trans (congrArg (· + Real.log ‖z - x‖) (heq ⟨hsub hz.1, hz.2⟩))

private theorem spherePositiveGreen_congr {U : Set S} {x : S} {u v : S → ℝ}
    (hu : IsSpherePositiveGreen U x u) (heq : EqOn u v (U \ {x})) :
    IsSpherePositiveGreen U x v := by
  obtain ⟨hopen, hx, hh, hp, hpos⟩ := hu
  refine ⟨hopen, hx, ⟨hh.1, ?_⟩, ?_, fun y hy => heq hy ▸ hpos y hy⟩
  · intro c
    exact harmonicOn_congr (hh.2 c) (fun _ hz => heq hz.2)
  · obtain ⟨c, hc, hp⟩ := hp
    refine ⟨c, hc, logPole_congr hp (fun z hz => ?_)⟩
    apply heq
    refine ⟨hz.1.2, ?_⟩
    intro he
    apply hz.2
    have hEq : (sphereCoordinate c).symm z = x := he
    rw [← hEq, (sphereCoordinate c).right_inv hz.1.1]
    exact mem_singleton z

private theorem chooseGreen_eqOn {X : Type} {P : Set X} {least : (X → ℝ) → Prop}
    (h : ∃ u, least u) :
    EqOn (zeroExtendedGreen P least) (Classical.choose h) P := by
  classical
  intro y hy
  simp [zeroExtendedGreen, hy, h]

theorem sphereGreen_isLeast {U : Set S} {x : S} (h : HasSphereGreen U x) :
    IsSphereLeastPositiveGreen (connectedComponentIn U x) x (sphereGreen U x) := by
  obtain ⟨hU, _, hex⟩ := h
  have hchosen := Classical.choose_spec hex
  have he : EqOn (sphereGreen U x) (Classical.choose hex)
      (connectedComponentIn U x \ {x}) := by
    intro y hy
    simpa [sphereGreen, GreenSpec.sphereGreen, hU] using chooseGreen_eqOn hex hy
  exact ⟨spherePositiveGreen_congr hchosen.1 he.symm,
    fun v hv y hy => he hy ▸ hchosen.2 v hv y hy⟩

theorem planeGreen_isLeast {U : Set ℂ} {x : ℂ} (h : HasPlaneGreen U x) :
    IsLeastPositiveGreen (connectedComponentIn U x) x (planeGreen U x) := by
  obtain ⟨hU, _, hex⟩ := h
  have hchosen := Classical.choose_spec hex
  have he : EqOn (planeGreen U x) (Classical.choose hex)
      (connectedComponentIn U x \ {x}) := by
    intro y hy
    simpa [planeGreen, GreenSpec.planeGreen, hU] using chooseGreen_eqOn hex hy
  refine ⟨⟨harmonicOn_congr hchosen.1.1 he.symm, logPole_congr hchosen.1.2.1 he.symm,
    fun y hy => he hy ▸ hchosen.1.2.2 y hy⟩,
    fun v hv y hy => he hy ▸ hchosen.2 v hv y hy⟩

theorem sphereGreen_eqOn_of_isLeast {U : Set S} {x : S} {u : S → ℝ}
    (h : HasSphereGreen U x)
    (hu : IsSphereLeastPositiveGreen (connectedComponentIn U x) x u) :
    EqOn (sphereGreen U x) u (connectedComponentIn U x \ {x}) := by
  intro y hy
  have hg := sphereGreen_isLeast h
  exact le_antisymm (hg.2 u hu.1 y hy) (hu.2 _ hg.1 y hy)

theorem planeGreen_eqOn_of_isLeast {U : Set ℂ} {x : ℂ} {u : ℂ → ℝ}
    (h : HasPlaneGreen U x)
    (hu : IsLeastPositiveGreen (connectedComponentIn U x) x u) :
    EqOn (planeGreen U x) u (connectedComponentIn U x \ {x}) := by
  intro y hy
  have hg := planeGreen_isLeast h
  exact le_antisymm (hg.2 u hu.1 y hy) (hu.2 _ hg.1 y hy)

theorem sphereGreen_eq_zero {U : Set S} {x y : S}
    (hy : y ∉ connectedComponentIn U x \ {x}) : sphereGreen U x y = 0 := by
  classical
  by_cases hU : IsOpen U <;> simp [GreenSpec.sphereGreen, zeroExtendedGreen, hU, hy]

theorem planeGreen_eq_zero {U : Set ℂ} {x y : ℂ}
    (hy : y ∉ connectedComponentIn U x \ {x}) : planeGreen U x y = 0 := by
  classical
  by_cases hU : IsOpen U <;> simp [GreenSpec.planeGreen, zeroExtendedGreen, hU, hy]

@[simp]
theorem sphereGreenExtended_pole {U : Set S} {x : S} (h : HasSphereGreen U x) :
    sphereGreenExtended U x x = ⊤ := by
  simp [GreenSpec.sphereGreenExtended, h]

@[simp]
theorem planeGreenExtended_pole {U : Set ℂ} {x : ℂ} (h : HasPlaneGreen U x) :
    planeGreenExtended U x x = ⊤ := by
  simp [GreenSpec.planeGreenExtended, h]

theorem sphereGreenExtended_of_ne {U : Set S} {x y : S} (hy : y ≠ x) :
    sphereGreenExtended U x y = ENNReal.ofReal (sphereGreen U x y) := by
  simp [GreenSpec.sphereGreenExtended, hy]

theorem planeGreenExtended_of_ne {U : Set ℂ} {x y : ℂ} (hy : y ≠ x) :
    planeGreenExtended U x y = ENNReal.ofReal (planeGreen U x y) := by
  simp [GreenSpec.planeGreenExtended, hy]

end YeChenII
