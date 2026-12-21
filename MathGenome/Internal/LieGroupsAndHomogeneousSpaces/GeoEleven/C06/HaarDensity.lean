import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityChange
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarProbability
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarDensity
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

open Set MeasureTheory Filter Module
open scoped ContDiff Manifold ENNReal Topology
open private chartMap chartMap_det contDiff_det_clm from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityChange
open private chartCoefficient_continuousOn from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityMeasure

namespace GeoEleven.HaarDensity

open Specs.GeoEleven.HaarDensity
open Specs.GeoEleven.DensityDefs (DensityValue DensityFieldValue IsPositiveValue
  pullbackValue coordinateAbsDet)
open Specs.GeoEleven.DensityMeasure (IsDensityMeasure)

noncomputable abbrev leftDensity := @leftDensityValue

section Group

variable {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "𝕀" => 𝓘(ℝ, E)
local notation "φ" => extChartAt 𝕀

private theorem leftDifferential_apply (g x : G) (v : TangentSpace 𝕀 x) :
    leftDifferentialValue g x v = mfderiv 𝕀 𝕀 (fun y : G => g * y) x v := rfl

private theorem leftDifferential_comp (a g x : G) :
    (leftDifferentialValue (E := E) g x).trans (leftDifferentialValue a (g * x)) =
      leftDifferentialValue (a * g) x := by
  ext v
  simp only [LinearEquiv.trans_apply, leftDifferential_apply]
  have h := mfderiv_comp x
    ((contMDiff_mul_left (I := 𝕀) (n := ∞) (a := a)).mdifferentiableAt (by simp) :
      MDifferentiableAt 𝕀 𝕀 (fun y : G => a * y) (g * x))
    ((contMDiff_mul_left (I := 𝕀) (n := ∞) (a := g)).mdifferentiableAt (by simp) :
      MDifferentiableAt 𝕀 𝕀 (fun y : G => g * y) x)
  have hfun : (fun y : G => a * y) ∘ (fun y : G => g * y) = fun y => (a * g) * y :=
    funext fun y => (mul_assoc a g y).symm
  rw [hfun] at h
  exact (DFunLike.congr_fun h v).symm

theorem leftDensity_at_one : leftDensity_at_oneType (E := E) (G := G) := by
  intro u
  have he : (leftDifferentialValue (E := E) (1 : G) 1 :
      TangentSpace 𝕀 (1 : G) ≃ₗ[ℝ] TangentSpace 𝕀 (1 : G)) = LinearEquiv.refl ℝ _ := by
    ext v
    rw [leftDifferential_apply, show (fun y : G => 1 * y) = id from funext one_mul, mfderiv_id]
    rfl
  apply Subtype.ext
  funext ι inst b
  change u.val (b.map (leftDifferentialValue (1 : G)⁻¹ 1)) = u.val b
  rw [inv_one, he]
  congr 1

theorem leftDensity_invariant : leftDensity_invariantType (E := E) (G := G) := by
  intro u g x
  apply Subtype.ext
  funext ι inst b
  change u.val ((b.map (leftDifferentialValue g x)).map
    (leftDifferentialValue (g * x)⁻¹ (g * x))) = u.val (b.map (leftDifferentialValue x⁻¹ x))
  apply congrArg (fun c => u.val c)
  ext i
  let L := leftDifferentialValue (E := E) g x
  change leftDifferentialValue (g * x)⁻¹ (g * x) (L (b i)) =
    leftDifferentialValue x⁻¹ x (b i)
  have hcomp := DFunLike.congr_fun (leftDifferential_comp (E := E) (g * x)⁻¹ g x) (b i)
  have he : (g * x)⁻¹ * g = x⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact hcomp.trans (congrArg
    (fun a : G => (leftDifferentialValue (E := E) a x (b i) : TangentSpace 𝕀 (1 : G))) he)


/-- Translation back to the identity, with the two arguments expressed in the same chart. -/
private noncomputable def translateInCharts (p : G) (y z : E) : E :=
  φ (1 : G) (((φ p).symm y)⁻¹ * (φ p).symm z)

private theorem translateInCharts_contDiffAt {p : G} {y : E} (hy : y ∈ (φ p).target) :
    ContDiffAt ℝ ∞ (Function.uncurry (translateInCharts p)) (y, y) := by
  have h := (contMDiffOn_extChartAt_symm (I := 𝕀) (n := ∞) p _ hy).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hy)
  have hfst : ContMDiffAt 𝓘(ℝ, E × E) 𝕀 ∞ Prod.fst (y, y) :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, E × E) 𝕀 ∞ Prod.snd (y, y) :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
  have h₁ := h.comp (y, y) hfst
  have h₂ := h.comp (y, y) hsnd
  have hmul := h₁.inv.mul h₂
  have hone : ((φ p).symm y)⁻¹ * (φ p).symm y ∈ (φ (1 : G)).source := by
    simpa using (mem_extChartAt_source (I := 𝕀) (1 : G))
  have hout : ContMDiffAt 𝕀 𝕀 ∞ (φ (1 : G))
      (((φ p).symm y)⁻¹ * (φ p).symm y) :=
    (contMDiffOn_extChartAt (I := 𝕀) (n := ∞) (x := (1 : G)) _ (by simpa using hone)).contMDiffAt
      (by simpa using (isOpen_extChartAt_source _).mem_nhds hone)
  exact contMDiffAt_iff_contDiffAt.mp (hout.comp (y, y) hmul)

private theorem leftDensity_chartCoefficient
    (u : DensityValue (TangentSpace 𝕀 (1 : G))) {p x : G} (hx : x ∈ (φ p).source) :
    DensityField.chartCoefficient 𝕀 (leftDensity u) (finBasis ℝ E) p x =
      |(fderiv ℝ (translateInCharts p (φ p x)) (φ p x)).det| *
        u.val (DensityField.chartFrame 𝕀 (finBasis ℝ E)
          (mem_extChartAt_source (I := 𝕀) (1 : G))) := by
  let b := finBasis ℝ E
  let f : G → G := fun z => x⁻¹ * z
  have hq : f x ∈ (φ (1 : G)).source := by
    simpa [f] using mem_extChartAt_source (I := 𝕀) (1 : G)
  let c := DensityField.chartFrame 𝕀 b hq
  let a := DensityField.chartFrame 𝕀 b hx
  let L := leftDifferentialValue (E := E) x⁻¹ x
  have hL : L.toLinearMap = (mfderiv 𝕀 𝕀 f x).toLinearMap := rfl
  have hf : ContMDiffAt 𝕀 𝕀 ∞ f x := contMDiff_mul_left.contMDiffAt
  have hdet := chartMap_det b b (ContinuousLinearEquiv.refl ℝ E) (fun _ => rfl) hx hq hf
  have hmap : chartMap (ContinuousLinearEquiv.refl ℝ E) f p (1 : G) =
      translateInCharts p (φ p x) := by
    funext z
    change φ (1 : G) (x⁻¹ * (φ p).symm z) = _
    simp only [translateInCharts, (φ p).left_inv hx]
  rw [hmap, ← hL] at hdet
  rw [DensityField.chartCoefficient_of_mem (leftDensity u) b hx]
  change u.val (a.map L) = _
  have hc : u.val c =
      u.val (DensityField.chartFrame 𝕀 b (mem_extChartAt_source (I := 𝕀) (1 : G))) := by
    generalize he : f x = z at hq c ⊢
    obtain rfl : z = 1 := he ▸ inv_mul_cancel x
    rfl
  rw [← hc, (u.property.change c (a.map L)), ← hdet]
  rfl

theorem leftDensity_smooth_positive : leftDensity_smooth_positiveType (E := E) (G := G) := by
  intro u hu
  refine ⟨?_, fun x ι inst b => hu (b.map (leftDifferentialValue x⁻¹ x))⟩
  intro p x hx
  let B := u.val (DensityField.chartFrame 𝕀 (finBasis ℝ E)
    (mem_extChartAt_source (I := 𝕀) (1 : G)))
  let F : E → E → E := translateInCharts p
  have hy := (φ p).map_source hx
  have hd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (F y) y) (φ p x) :=
    (translateInCharts_contDiffAt hy).fderiv contDiffAt_id (by simp)
  have hdet : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ (F y) y).det) (φ p x) :=
    contDiff_det_clm.contDiffAt.comp _ hd
  have hn : (fderiv ℝ (F (φ p x)) (φ p x)).det ≠ 0 := by
    intro hzero
    have hcoef := leftDensity_chartCoefficient u hx
    change DensityField.chartCoefficient 𝕀 (leftDensity u) (finBasis ℝ E) p x =
      |(fderiv ℝ (F (φ p x)) (φ p x)).det| * B at hcoef
    rw [hzero, abs_zero, zero_mul, DensityField.chartCoefficient_of_mem] at hcoef
    · exact (hu ((DensityField.chartFrame 𝕀 (finBasis ℝ E) hx).map
        (leftDifferentialValue x⁻¹ x))).ne' hcoef
    · exact hx
  have hformula : ContDiffAt ℝ ∞ (fun y => |(fderiv ℝ (F y) y).det| * B) (φ p x) :=
    (hdet.abs hn).mul contDiffAt_const
  have hchart : ContMDiffAt 𝕀 𝕀 ∞ (φ p) x :=
    (contMDiffOn_extChartAt (I := 𝕀) (n := ∞) (x := p) _ (by simpa using hx)).contMDiffAt
      (by simpa using (isOpen_extChartAt_source p).mem_nhds hx)
  exact ((contMDiffAt_iff_contDiffAt.mpr hformula).comp x hchart).contMDiffWithinAt.congr
    (fun z hz => leftDensity_chartCoefficient u hz) (leftDensity_chartCoefficient u hx)

end Group

section GroupMeasure

variable {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace E] [BorelSpace E]

local notation "𝕀" => 𝓘(ℝ, E)

private theorem leftDensityMeasure_isHaar
    {u : DensityValue (TangentSpace 𝕀 (1 : G))} {μ : Measure G}
    (hu : IsPositiveValue u) (hμ : IsDensityMeasure (leftDensity u) μ) : μ.IsHaarMeasure := by
  let d := leftDensity u
  obtain ⟨hs, hp⟩ := leftDensity_smooth_positive u hu
  obtain ⟨_, _, hfinite, hopen⟩ := densityMeasure_regular d μ hs hp hμ
  refine { lt_top_of_isCompact := fun _ hK => hfinite _ hK
           open_pos := fun U hU hne => (hopen U hU hne).ne'
           map_mul_left_eq_self := ?_ }
  intro g
  let e := leftDiffeomorphValue (E := E) g
  let f := e.toHomeomorph.toOpenPartialHomeomorph
  have hsource : f.source = univ := rfl
  have htarget : f.target = univ := rfl
  have hder (x : G) (_ : x ∈ f.source) : (mfderiv 𝕀 𝕀 f x).IsInvertible :=
    e.isInvertible_mfderiv (by simp)
  have hpb (x : f.source) : Specs.GeoEleven.DensityChange.pullbackDensity f f.source hder d x =
      d x.1 := by
    have hL : (hder x.1 x.2).choose.toLinearEquiv = leftDifferentialValue (E := E) g x.1 := by
      ext v
      exact DFunLike.congr_fun (hder x.1 x.2).choose_spec v
    change pullbackValue (hder x.1 x.2).choose.toLinearEquiv (d (g * x.1)) = d x.1
    rw [hL]
    exact leftDensity_invariant u g x.1
  have hmap := densityMeasure_preserving rfl f hder d d μ μ
    e.contMDiff.contMDiffOn e.symm.contMDiff.contMDiffOn hs hs hp hp hμ hμ hpb
  simp only [hsource, htarget, Measure.restrict_univ] at hmap
  change Measure.map (⇑f) μ = μ
  exact hmap

theorem existsUnique_leftDensityMeasure : existsUnique_leftDensityMeasureType (E := E) (G := G) := by
  intro u hu
  obtain ⟨hs, hp⟩ := leftDensity_smooth_positive u hu
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_densityMeasure (leftDensity u) hs hp
  exact ⟨μ, ⟨hμ, leftDensityMeasure_isHaar hu hμ⟩, fun ν hν => huniq ν hν.1⟩

theorem leftHaar_eq_smul : leftHaar_eq_smulType (E := E) (G := G) := by
  intro u μ ν hu hμ hν
  have hleft := leftDensityMeasure_isHaar hu hμ
  borelize G
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝕀 ∞
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (H := E) (M := G)
  exact AN06.Groups.Haar.haar_unique μ ν
    ((C06.HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μ).mpr hleft)
    ((C06.HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure ν).mpr hν)

end GroupMeasure

section Manifold

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]

local notation "𝕀" => 𝓘(ℝ, E)
local notation "φ" => extChartAt 𝕀

theorem density_eq_of_measure : density_eq_of_measureType (E := E) (M := M) := by
  classical
  intro d u μ hd hu hdp hup hμd hμu
  funext p
  let b := finBasis ℝ E
  let V := (φ p).target
  let U := (φ p).source
  let coeff (v : DensityFieldValue (M := M) 𝕀) (y : E) :=
    ENNReal.ofReal (DensityField.chartCoefficient 𝕀 v b p ((φ p).symm y))
  have hV : IsOpen V := isOpen_extChartAt_target p
  have hU : IsOpen U := isOpen_extChartAt_source p
  have hcont (v : DensityFieldValue (M := M) 𝕀) (hv : DensityField.IsSmooth 𝕀 v) :
      ContinuousOn (coeff v) V :=
    ENNReal.continuous_ofReal.comp_continuousOn (chartCoefficient_continuousOn v hv p)
  have hwd : (b.addHaar.restrict V).withDensity (coeff d) =
      (b.addHaar.restrict V).withDensity (coeff u) := by
    ext t ht
    let F : M → E := U.piecewise (φ p) (fun _ => 0)
    have hF : Measurable F :=
      (continuousOn_extChartAt (I := 𝕀) p).measurable_piecewise
        continuous_const.continuousOn hU.measurableSet
    let s := U ∩ F ⁻¹' t
    have hs : MeasurableSet s := hU.measurableSet.inter (hF ht)
    have hsU : s ⊆ U := inter_subset_left
    have hst : (φ p) '' s = t ∩ V := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxU, hxt⟩, rfl⟩
        refine ⟨?_, (φ p).map_source hxU⟩
        change F x ∈ t at hxt
        rwa [show F x = φ p x from piecewise_eq_of_mem U _ _ hxU] at hxt
      · rintro ⟨hyt, hyV⟩
        have hxU := (φ p).map_target hyV
        exact ⟨(φ p).symm y, ⟨hxU, by
          change F ((φ p).symm y) ∈ t
          rw [show F ((φ p).symm y) = φ p ((φ p).symm y) from piecewise_eq_of_mem U _ _ hxU,
            (φ p).right_inv hyV]
          exact hyt⟩, (φ p).right_inv hyV⟩
    rw [withDensity_apply _ ht, withDensity_apply _ ht, Measure.restrict_restrict ht, ← hst]
    change Specs.GeoEleven.DensityMeasure.chartIntegral b d p s =
      Specs.GeoEleven.DensityMeasure.chartIntegral b u p s
    exact (hμd p s hs hsU).symm.trans (hμu p s hs hsU)
  have hae := (withDensity_eq_iff_of_sigmaFinite
    ((hcont d hd).aemeasurable hV.measurableSet)
    ((hcont u hu).aemeasurable hV.measurableSet)).mp hwd
  have heq := Measure.eqOn_open_of_ae_eq hae hV (hcont d hd) (hcont u hu)
  have hp := mem_extChartAt_source (I := 𝕀) p
  have hb := heq ((φ p).map_source hp)
  change ENNReal.ofReal (DensityField.chartCoefficient 𝕀 d b p ((φ p).symm (φ p p))) =
    ENNReal.ofReal (DensityField.chartCoefficient 𝕀 u b p ((φ p).symm (φ p p))) at hb
  rw [(φ p).left_inv hp, DensityField.chartCoefficient_of_mem d b hp,
    DensityField.chartCoefficient_of_mem u b hp] at hb
  exact Density.ext_at (DensityField.chartFrame 𝕀 b hp)
    ((ENNReal.ofReal_eq_ofReal_iff (hdp p _).le (hup p _).le).mp hb)

end Manifold

section Scaling

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Scale every frame value by the same real coefficient. -/
def scaleDensity (c : ℝ) (u : DensityValue V) : DensityValue V :=
  ⟨fun b => c * u.val b, {
    change := fun b v => by
      change c * u.val v = _ * (c * u.val b)
      rw [u.property.change b v]
      ring
    reindex := fun b e => congrArg (c * ·) (u.property.reindex b e) }⟩

end Scaling

open private coordinateAbsDet_eq_zero_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityDefs

section GroupMeasure

variable {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace E] [BorelSpace E]

local notation "𝕀" => 𝓘(ℝ, E)

theorem leftDensityMeasure_scale {u : DensityValue (TangentSpace 𝕀 (1 : G))}
    {μ : Measure G} {c : ℝ} (hc : 0 < c) (hμ : IsDensityMeasure (leftDensity u) μ) :
    IsDensityMeasure (leftDensity (scaleDensity c u)) (ENNReal.ofReal c • μ) :=
  densityMeasure_smul _ _ μ c hc hμ (fun _ _ _ _ => rfl)

theorem existsUnique_densityOf_leftHaar : existsUnique_densityOf_leftHaarType (E := E) (G := G) := by
  intro ν hν
  let b := DensityField.chartFrame 𝕀 (finBasis ℝ E) (mem_extChartAt_source (I := 𝕀) (1 : G))
  let u := Density.fromBasis b 1
  have hu : IsPositiveValue u := by
    intro ι inst a
    let e := Specs.GeoEleven.DensityDefs.frameEquiv a b
    let b' := b.reindex e.symm
    have hb : u.val b = 1 := Density.fromBasis_apply_self b 1
    have hpos : 0 < coordinateAbsDet a b' (Equiv.refl ι) LinearMap.id := by
      apply lt_of_le_of_ne
      · exact abs_nonneg _
      · exact Ne.symm fun hz => (coordinateAbsDet_eq_zero_iff a b' LinearMap.id).mp hz
          Function.injective_id
    rw [u.property.change b' a, u.property.reindex b e.symm, hb, mul_one]
    exact hpos
  obtain ⟨μ, hμ, _⟩ := existsUnique_leftDensityMeasure u hu
  obtain ⟨c, ⟨hc, hνc⟩, _⟩ := leftHaar_eq_smul u μ ν hu hμ.1 hν
  let v := scaleDensity c u
  have hv : IsPositiveValue v := fun a => mul_pos hc (hu a)
  have hvν : IsDensityMeasure (leftDensity v) ν := hνc ▸ leftDensityMeasure_scale hc hμ.1
  refine ⟨v, ⟨hv, hvν⟩, ?_⟩
  rintro w ⟨hw, hwν⟩
  obtain ⟨hws, hwp⟩ := leftDensity_smooth_positive w hw
  obtain ⟨hvs, hvp⟩ := leftDensity_smooth_positive v hv
  have h := density_eq_of_measure _ _ ν hws hvs hwp hvp hwν hvν
  have h₁ := congrFun h 1
  rwa [leftDensity_at_one w, leftDensity_at_one v] at h₁

end GroupMeasure

end GeoEleven.HaarDensity
