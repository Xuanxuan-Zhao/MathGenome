import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Projectivization
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Spin.Projectivization

open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.Projectivization.Expected
open Bundle Set Topology
open SmoothManifolds.ModelData (Euclidean)
open P202Specs.RealProjectiveHomology (quotientMap)
open scoped Bundle

abbrev MetricBundle := @Specs.Geo0702.Spin.Projectivization.MetricBundle

abbrev UnitVectors := @MetricBundle.UnitVectors
abbrev antipodal := @MetricBundle.antipodal
abbrev Space := @MetricBundle.Space
abbrev quotient := @MetricBundle.quotient
abbrev projection := @MetricBundle.projection
abbrev tautological := @MetricBundle.tautological
abbrev tautologicalMetric := @MetricBundle.tautologicalMetric
abbrev tautologicalDual := @MetricBundle.tautologicalDual
abbrev orthogonalComplement := @MetricBundle.orthogonalComplement
abbrev subbundleTopology := @MetricBundle.subbundleTopology
abbrev dualMetric := @MetricBundle.dualMetric

universe u v w
variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type w}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  (B : MetricBundle m ι E)

@[simp] private theorem projection_quotient (v : B.UnitVectors) :
    B.projection (B.quotient v) = v.1.proj := rfl

private theorem metric_cast (x y : Y) (h : x = y) (a b : E x) :
    B.metric y (cast (congrArg E h) a) (cast (congrArg E h) b) = B.metric x a b := by
  subst y
  rfl

theorem unitGenerator_unit : unitGenerator_unitType := by
  intro Y _ ι E _ _ m _ B l
  have h : l.out.1.proj = B.projection l := congrArg B.projection (Quotient.out_eq l)
  exact (metric_cast B _ _ h l.out.1.2 l.out.1.2).trans l.out.2

private theorem unit_ne_zero (v : B.UnitVectors) : v.1.2 ≠ 0 := by
  intro h
  have hv := v.2
  rw [h, map_zero] at hv
  exact zero_ne_one hv

private theorem generator_ne_zero (l : B.Space) : B.unitGenerator l ≠ 0 := by
  intro h
  have hl := unitGenerator_unit B l
  rw [h, map_zero] at hl
  exact zero_ne_one hl

omit [TopologicalSpace Y] in
private theorem span_cast (x y : Y) (h : x = y) (a : E x) :
    ℝ ∙ cast (congrArg E h) a = h ▸ (ℝ ∙ a) := by
  subst y
  rfl

private theorem pointedSpan_invariant (a b : B.UnitVectors) (h : B.antipodalSetoid a b) :
    (⟨a.1.proj, ℝ ∙ a.1.2⟩ : Sigma fun y => Submodule ℝ (E y)) =
      ⟨b.1.proj, ℝ ∙ b.1.2⟩ := by
  change a = b ∨ a = B.antipodal b at h
  rcases h with rfl | rfl
  · rfl
  · congr 1
    change ℝ ∙ (-b.1.2) = ℝ ∙ b.1.2
    simpa using Submodule.span_singleton_smul_eq (R := ℝ) (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero) : IsUnit (-1 : ℝ)) b.1.2

theorem tautological_at_quotient : tautological_at_quotientType := by
  intro Y _ ι E _ _ m _ B v
  have h := pointedSpan_invariant B (B.quotient v).out v
    (Quotient.exact (Quotient.out_eq (B.quotient v)))
  have he := Sigma.ext_iff.mp h
  have hrec (x y : Y) (e : x = y) (L : Submodule ℝ (E x)) :
      HEq (e ▸ L : Submodule ℝ (E y)) L := by subst y; rfl
  apply eq_of_heq
  exact (heq_of_eq (span_cast (E := E) _ _ he.1 _)).trans
    ((hrec _ _ he.1 _).trans he.2)

private def chartLinear (i : ι) (y : Y) (hy : y ∈ (B.chart i).baseSet) :
    E y ≃ₗ[ℝ] Euclidean (m + 1) :=
  letI := B.linear i
  (B.chart i).linearEquivAt ℝ y hy

@[simp] private theorem chartLinear_apply (i : ι) (v : TotalSpace (Euclidean (m + 1)) E)
    (h : v.proj ∈ (B.chart i).baseSet) :
    chartLinear B i v.proj h v.2 = ((B.chart i) v).2 := by
  letI := B.linear i
  exact (B.chart i).linearEquivAt_apply (R := ℝ) v.proj h v.2

@[simp] private theorem chartLinear_symm (i : ι) (y : Y) (h : y ∈ (B.chart i).baseSet)
    (a : Euclidean (m + 1)) :
    (chartLinear B i y h).symm a = (B.chart i).symm y a := by
  letI := B.linear i
  exact (B.chart i).linearEquivAt_symm_apply (R := ℝ) y h a

include B in
private theorem fiberDim (y : Y) : Module.finrank ℝ (E y) = m + 1 := by
  obtain ⟨i, hi⟩ := B.covers y
  simpa [Module.finrank_fin_fun] using (chartLinear B i y hi).finrank_eq

include B in
private theorem fiberFinite (y : Y) : FiniteDimensional ℝ (E y) := by
  obtain ⟨i, hi⟩ := B.covers y
  exact (chartLinear B i y hi).symm.finiteDimensional

def metricDuality (l : B.Space) : B.duality l := by
  letI := fiberFinite B (B.projection l)
  refine ⟨LinearEquiv.ofBijective (B.toDual l) ?_, rfl⟩
  suffices hi : Function.Injective (B.toDual l) from
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hi⟩
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hn
  have hpos := B.positive (B.projection l) x.1 (by
    intro h
    exact hn (Subtype.ext h))
  have hzero := congrArg (fun f : B.tautologicalDual l => f x) (LinearMap.mem_ker.mp hx)
  exact (ne_of_gt hpos) hzero

theorem orthogonalSplitting : orthogonalSplittingType := by
  intro Y _ ι E _ _ m _ B l
  letI := fiberFinite B (B.projection l)
  let v := B.unitGenerator l
  let f := B.metric (B.projection l) v
  have hf : f v = 1 := unitGenerator_unit B l
  let s : ℝ →ₗ[ℝ] B.tautological l :=
    LinearMap.toSpanSingleton ℝ _ ⟨v, Submodule.mem_span_singleton_self v⟩
  have hproj (x : B.tautological l) : s (f x.1) = x := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    apply Subtype.ext
    change (f (x : E (B.projection l))) • v = x.1
    rw [← hc, map_smul, hf, smul_eq_mul, mul_one]
  have hker : LinearMap.ker (s.comp f) = B.orthogonalComplement l := by
    ext x
    change s (f x) = 0 ↔ f x = 0
    have hs : Function.Injective s := by
      intro a b hab
      have hv := congrArg (fun x : B.tautological l => f x.1) hab
      change f (a • v) = f (b • v) at hv
      simpa [hf] using hv
    simpa only [map_zero] using (hs.eq_iff (a := f x) (b := 0))
  have hc := LinearMap.isCompl_of_proj (f := s.comp f) hproj
  rw [hker] at hc
  refine ⟨hc, ?_⟩
  have hd := Submodule.finrank_add_eq_of_isCompl hc
  rw [show Module.finrank ℝ (B.tautological l) = 1 from
    finrank_span_singleton (generator_ne_zero B l), fiberDim B] at hd
  omega

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData

def underlyingMetricBundle {n : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
    (D : SmoothVectorBundle S (m + 1) ι E) (g : SmoothFiberMetric D) :
    MetricBundle.UnderlyingMetricBundle D g := by
  let T : MetricBundle m ι E := {
    chart := D.trivialization
    covers := fun y => by
      obtain ⟨i, hi⟩ := D.covers y
      exact ⟨i, D.trivialization_baseSet i ▸ hi⟩
    linear := D.linear
    metric := g.form
    symmetric := g.symmetric
    positive := g.positive
    continuousMetric := by
      intro i
      let e := D.trivialization i
      have expand (x : Euclidean (m + 1)) :
          x = ∑ j : Fin (m + 1), x j • Pi.single j 1 := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hin (p : e.baseSet) : p.val ∈ D.baseSet i :=
        D.trivialization_baseSet i ▸ p.property
      letI := D.linear i
      have hGram (j k : Fin (m + 1)) : Continuous (fun p : e.baseSet =>
          g.form p.val (e.symm p.val (Pi.single j 1)) (e.symm p.val (Pi.single k 1))) := by
        rw [continuous_iff_continuousAt]
        intro p
        exact ((g.smooth i j k p (hin p)).1).comp continuous_subtype_val.continuousAt
      change Continuous (fun p : e.baseSet × Euclidean (m + 1) × Euclidean (m + 1) =>
        g.form p.1.val (e.symm p.1.val p.2.1) (e.symm p.1.val p.2.2))
      have hcont : Continuous (fun p : e.baseSet × Euclidean (m + 1) × Euclidean (m + 1) =>
          ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
            p.2.1 j * (p.2.2 k * g.form p.1.val (e.symm p.1.val (Pi.single j 1))
              (e.symm p.1.val (Pi.single k 1)))) := by
        apply continuous_finsetSum _ (fun j _ => continuous_finsetSum _ (fun k _ => ?_))
        exact ((continuous_apply j).comp continuous_snd.fst).mul
          (((continuous_apply k).comp continuous_snd.snd).mul ((hGram j k).comp continuous_fst))
      convert hcont using 1
      funext p
      nth_rw 1 [expand p.2.1, expand p.2.2]
      simp only [← Trivialization.linearEquivAt_symm_apply (R := ℝ) e p.1.val p.1.property,
        map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    }
  exact ⟨T, rfl, rfl⟩


/-- A unit vector in a bundle chart is put into the standard sphere by
radial normalization. The inverse normalizes using the bundle metric. -/
private abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

private abbrev Sphere (m : ℕ) := P202Specs.SpheresDisks.sphere m

private def euclideanCoordinates (m : ℕ) : Euclidean (m + 1) ≃ₗ[ℝ] V m :=
  (WithLp.linearEquiv 2 ℝ (Euclidean (m + 1))).symm

private def chartPairing (i : ι) (p : (B.chart i).baseSet) :
    LinearMap.BilinForm ℝ (V m) :=
  let e := (euclideanCoordinates m).symm.trans (chartLinear B i p p.2).symm
  (B.metric p.val).compl₁₂ e.toLinearMap e.toLinearMap

private theorem chartPairing_pos (i : ι) (p : (B.chart i).baseSet) {x : V m} (hx : x ≠ 0) :
    0 < chartPairing B i p x x := by
  apply B.positive
  exact fun h => hx (by
    let e := (euclideanCoordinates m).symm.trans (chartLinear B i p p.2).symm
    exact e.injective (h.trans e.map_zero.symm))

private theorem continuous_chartPairing (i : ι) :
    Continuous (fun p : (B.chart i).baseSet × V m × V m =>
      chartPairing B i p.1 p.2.1 p.2.2) := by
  have h := (B.continuousMetric i).comp (continuous_fst.prodMk
    (((PiLp.continuous_ofLp 2 _).comp continuous_snd.fst).prodMk
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd.snd)))
  convert h using 1
  funext p
  change _ = B.metric p.1.val ((B.chart i).symm p.1.val (WithLp.ofLp p.2.1))
    ((B.chart i).symm p.1.val (WithLp.ofLp p.2.2))
  simp [chartPairing, LinearMap.compl₁₂, euclideanCoordinates]

private abbrev ChartSphere (i : ι) :=
  {p : (B.chart i).baseSet × V m // chartPairing B i p.1 p.2 p.2 = 1}

private def ambientChart (i : ι) :
    ((TotalSpace.proj (F := Euclidean (m + 1)) (E := E)) ⁻¹' (B.chart i).baseSet :
      Set (TotalSpace (Euclidean (m + 1)) E)) ≃ₜ (B.chart i).baseSet × V m :=
  ((B.chart i).preimageHomeomorph (Subset.rfl)).trans
    ((Homeomorph.refl _).prodCongr
      ⟨(euclideanCoordinates m).toEquiv, PiLp.continuous_toLp 2 _, PiLp.continuous_ofLp 2 _⟩)

private def chartSphere (i : ι) :
    {v : B.UnitVectors // v.val.proj ∈ (B.chart i).baseSet} ≃ₜ ChartSphere B i := by
  let e := ambientChart B i
  let s : {v : B.UnitVectors // v.val.proj ∈ (B.chart i).baseSet} ≃ₜ
      {q : ((TotalSpace.proj (F := Euclidean (m + 1)) (E := E)) ⁻¹' (B.chart i).baseSet :
        Set (TotalSpace (Euclidean (m + 1)) E)) // B.metric q.val.proj q.val.2 q.val.2 = 1} :=
    { toFun := fun (v : {v : B.UnitVectors // v.val.proj ∈ (B.chart i).baseSet}) => ⟨⟨v.1.val, v.2⟩, v.1.2⟩
      invFun := fun q => ⟨⟨q.1.val, q.2⟩, q.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        have h : Continuous (fun v : {v : B.UnitVectors // v.val.proj ∈ (B.chart i).baseSet} =>
            (v.val.val : TotalSpace (Euclidean (m + 1)) E)) :=
          (show Continuous (fun v : B.UnitVectors => v.val) from continuous_subtype_val).comp
            continuous_subtype_val
        exact (h.subtype_mk _).subtype_mk _
      continuous_invFun := by
        have h : Continuous (fun q :
            {q : ((TotalSpace.proj (F := Euclidean (m + 1)) (E := E)) ⁻¹' (B.chart i).baseSet :
              Set (TotalSpace (Euclidean (m + 1)) E)) // B.metric q.val.proj q.val.2 q.val.2 = 1} =>
            q.val.val) := continuous_subtype_val.comp continuous_subtype_val
        exact (h.subtype_mk (p := fun v : TotalSpace (Euclidean (m + 1)) E =>
          B.metric v.proj v.2 v.2 = 1) _).subtype_mk _ }
  refine s.trans (e.subtype ?_)
  intro q
  change _ ↔ chartPairing B i (e q).1 (e q).2 (e q).2 = 1
  have he : e q = (⟨q.val.proj, q.2⟩,
      euclideanCoordinates m (chartLinear B i q.val.proj q.2 q.val.2)) := by
    simp [e, ambientChart]
    rfl
  rw [he]
  change _ ↔ B.metric q.val.proj
    ((chartLinear B i q.val.proj q.2).symm ((euclideanCoordinates m).symm
      (euclideanCoordinates m (chartLinear B i q.val.proj q.2 q.val.2))))
    ((chartLinear B i q.val.proj q.2).symm ((euclideanCoordinates m).symm
      (euclideanCoordinates m (chartLinear B i q.val.proj q.2 q.val.2)))) = 1
  simp only [LinearEquiv.symm_apply_apply]

private theorem bilinear_smul_sq {W : Type*} [AddCommGroup W] [Module ℝ W]
    (g : LinearMap.BilinForm ℝ W) (c : ℝ) (x : W) :
    g (c • x) (c • x) = c ^ 2 * g x x := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private theorem chartSphere_ne_zero (i : ι) (p : ChartSphere B i) : p.1.2 ≠ 0 := by
  intro h
  have h₁ := p.2
  rw [h, map_zero] at h₁
  exact zero_ne_one h₁

private theorem standardSphere_norm (s : Sphere m) : ‖s.val‖ = 1 := by
  simp

private def toStandardSphere (i : ι) (p : ChartSphere B i) : Sphere m :=
  ⟨‖p.1.2‖⁻¹ • p.1.2, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (chartSphere_ne_zero B i p))]⟩

private theorem standardSphere_nonzero (s : Sphere m) : s.val ≠ 0 := by
  intro h
  simpa [h] using standardSphere_norm s

private def fromStandardSphere (i : ι) (q : (B.chart i).baseSet × Sphere m) :
    ChartSphere B i :=
  ⟨(q.1, (√(chartPairing B i q.1 q.2.val q.2.val))⁻¹ • q.2.val), by
    have h := chartPairing_pos B i q.1 (standardSphere_nonzero q.2)
    change chartPairing B i q.1
      ((√(chartPairing B i q.1 q.2.val q.2.val))⁻¹ • q.2.val)
      ((√(chartPairing B i q.1 q.2.val q.2.val))⁻¹ • q.2.val) = 1
    rw [bilinear_smul_sq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']⟩

private def radialHomeomorph (i : ι) : ChartSphere B i ≃ₜ (B.chart i).baseSet × Sphere m where
  toFun p := (p.1.1, toStandardSphere B i p)
  invFun := fromStandardSphere B i
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have hn := norm_pos_iff.mpr (chartSphere_ne_zero B i p)
    have hq : chartPairing B i p.1.1 p.1.2 p.1.2 = 1 := p.2
    dsimp only [fromStandardSphere, toStandardSphere]
    rw [bilinear_smul_sq, hq, mul_one, Real.sqrt_sq (inv_nonneg.mpr hn.le),
      inv_inv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  right_inv q := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    have h := chartPairing_pos B i q.1 (standardSphere_nonzero q.2)
    dsimp only [fromStandardSphere, toStandardSphere]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      standardSphere_norm, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]
  continuous_toFun := by
    have hv : Continuous (fun p : ChartSphere B i => p.val.2) := continuous_subtype_val.snd
    have hs : Continuous (toStandardSphere B i) :=
      ((hv.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (chartSphere_ne_zero B i p))).smul hv).subtype_mk _
    exact continuous_subtype_val.fst.prodMk hs
  continuous_invFun := by
    have hval : Continuous (fun p : (B.chart i).baseSet × Sphere m => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hn : Continuous (fun p : (B.chart i).baseSet × Sphere m =>
        (√(chartPairing B i p.1 p.2.val p.2.val))⁻¹) := by
      apply Continuous.inv₀
      · exact ((continuous_chartPairing B i).comp
          (continuous_fst.prodMk (hval.prodMk hval))).sqrt
      · intro q
        exact (Real.sqrt_pos.2 (chartPairing_pos B i q.1 (standardSphere_nonzero q.2))).ne'
    exact (continuous_fst.prodMk (hn.smul hval)).subtype_mk _

private def sphereChart (i : ι) :
    {v : B.UnitVectors // v.val.proj ∈ (B.chart i).baseSet} ≃ₜ (B.chart i).baseSet × Sphere m :=
  (chartSphere B i).trans (radialHomeomorph B i)



private theorem sphereChart_fst (i : ι) (v : B.UnitVectors)
    (h : v.val.proj ∈ (B.chart i).baseSet) :
    (sphereChart B i ⟨v, h⟩).1.val = v.val.proj := by
  change (ambientChart B i ⟨v.val, h⟩).1.val = _
  simp [ambientChart]

private theorem sphereChart_snd (i : ι) (v : B.UnitVectors)
    (h : v.val.proj ∈ (B.chart i).baseSet) :
    (sphereChart B i ⟨v, h⟩).2.val =
      ‖euclideanCoordinates m ((B.chart i) v.val).2‖⁻¹ •
        euclideanCoordinates m ((B.chart i) v.val).2 := by
  change ‖(ambientChart B i ⟨v.val, h⟩).2‖⁻¹ • (ambientChart B i ⟨v.val, h⟩).2 = _
  have hcoord : (ambientChart B i ⟨v.val, h⟩).2 =
      euclideanCoordinates m ((B.chart i) v.val).2 := by
    simp [ambientChart]
    rfl
  rw [hcoord]

private theorem sphereChart_antipodal (i : ι) (v : B.UnitVectors)
    (h : v.val.proj ∈ (B.chart i).baseSet) :
    sphereChart B i ⟨B.antipodal v, h⟩ =
      ((sphereChart B i ⟨v, h⟩).1,
        P202Specs.RealProjectiveHomology.antipodal m (sphereChart B i ⟨v, h⟩).2) := by
  apply Prod.ext
  · apply Subtype.ext
    exact (sphereChart_fst B i (B.antipodal v) h).trans (sphereChart_fst B i v h).symm
  · apply Subtype.ext
    change (sphereChart B i ⟨B.antipodal v, h⟩).2.val = -(sphereChart B i ⟨v, h⟩).2.val
    rw [sphereChart_snd B i (B.antipodal v) h, sphereChart_snd B i v h,
      ← chartLinear_apply B i v.val h,
      ← chartLinear_apply B i (B.antipodal v).val h]
    change ‖euclideanCoordinates m (chartLinear B i v.val.proj h (-v.val.2))‖⁻¹ •
        euclideanCoordinates m (chartLinear B i v.val.proj h (-v.val.2)) = _
    simp

include B in
private theorem continuous_base : Continuous
    (TotalSpace.proj (F := Euclidean (m + 1)) (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i, hi⟩ := B.covers x.proj
  exact (B.chart i).continuousAt_proj ((B.chart i).mem_source.mpr hi)

private theorem quotientMap_projective : IsQuotientMap B.quotient :=
  isQuotientMap_quotient_mk'

theorem continuous_projection : Continuous B.projection :=
  (quotientMap_projective B).continuous_iff.mpr
    ((continuous_base B).comp (show Continuous (fun v : B.UnitVectors => v.val) from
      continuous_subtype_val))

private theorem standard_quotient : IsOpenQuotientMap (quotientMap m : Sphere m → _) := by
  let q : Sphere m → P202Specs.RealProjectiveHomology.Space m := quotientMap m
  let neg : Sphere m → Sphere m := P202Specs.RealProjectiveHomology.antipodal m
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  refine ⟨hq.surjective, hq.continuous, fun s hs => hq.isOpen_preimage.mp ?_⟩
  have he : q ⁻¹' (q '' s) = s ∪ neg ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, e⟩
      have h := Quotient.exact e
      change y.val = x.val ∨ y.val = -x.val at h
      rcases h with h | h
      · exact Or.inl ((Subtype.ext h : y = x) ▸ hy)
      · exact Or.inr (show neg x ∈ s from (Subtype.ext h : y = neg x) ▸ hy)
    · rintro (h | h)
      · exact ⟨x, h, rfl⟩
      · exact ⟨neg x, h, Quotient.sound (Or.inr rfl)⟩
  rw [he]
  have hn : Continuous neg :=
    (continuous_neg.comp continuous_subtype_val).subtype_mk _
  exact hs.union (hs.preimage hn)

private def quotientHomeomorph {X Y₀ Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y₀] [TopologicalSpace Z]
    {f : X → Y₀} {g : X → Z} (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (h : ∀ a b, f a = f b ↔ g a = g b) :
    { e : Y₀ ≃ₜ Z // ∀ x, e (f x) = g x } := by
  let F : Y₀ → Z := fun y => g (hf.surjective y).choose
  have hF (x : X) : F (f x) = g x := (h _ _).mp (hf.surjective (f x)).choose_spec
  have hbij : Function.Bijective F := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := hf.surjective a
      obtain ⟨y, rfl⟩ := hf.surjective b
      exact (h x y).mpr ((hF x).symm.trans (hab.trans (hF y)))
    · intro z
      obtain ⟨x, rfl⟩ := hg.surjective z
      exact ⟨f x, hF x⟩
  let e := Equiv.ofBijective F hbij
  refine ⟨⟨e, hf.continuous_iff.mpr ?_, hg.continuous_iff.mpr ?_⟩, hF⟩
  · have he : e ∘ f = g := funext hF
    exact he.symm ▸ hg.continuous
  · have he : e.symm ∘ g = f := funext fun x => e.symm_apply_eq.mpr (hF x).symm
    exact he.symm ▸ hf.continuous

def projectiveChart (i : ι) : B.ProjectiveChart i := by
  let U := B.projection ⁻¹' (B.chart i).baseSet
  let f := U.restrictPreimage B.quotient
  have hf : IsQuotientMap f :=
    (quotientMap_projective B).restrictPreimage_isOpen
      ((B.chart i).open_baseSet.preimage (continuous_projection B))
  let c := sphereChart B i
  let g := Prod.map (id : (B.chart i).baseSet → (B.chart i).baseSet) (quotientMap m) ∘ c
  have hg : IsQuotientMap g :=
    ((IsOpenQuotientMap.id.prodMap (standard_quotient (m := m))).isQuotientMap).comp
      c.isQuotientMap
  have h (a b : {v : B.UnitVectors // v.val.proj ∈ (B.chart i).baseSet}) :
      f a = f b ↔ g a = g b := by
    constructor
    · intro h₁
      have hq := Quotient.exact (congrArg Subtype.val h₁ : B.quotient a.val = B.quotient b.val)
      change a.val = b.val ∨ a.val = B.antipodal b.val at hq
      rcases hq with hq | hq
      · exact congrArg g (Subtype.ext hq)
      · have ha : a = ⟨B.antipodal b.val, b.2⟩ := Subtype.ext hq
        change Prod.map id (quotientMap m) (c a) = Prod.map id (quotientMap m) (c b)
        rw [ha, show c ⟨B.antipodal b.val, b.2⟩ = _ from sphereChart_antipodal B i b.val b.2]
        exact Prod.ext rfl (Quotient.sound (Or.inr rfl))
    · intro h₁
      have hb : (c a).1 = (c b).1 := congrArg (fun p : (B.chart i).baseSet × MetricBundle.StandardProjective m => p.1) h₁
      have hs := Quotient.exact (congrArg Prod.snd h₁ :
        quotientMap m (c a).2 = quotientMap m (c b).2)
      change (c a).2.val = (c b).2.val ∨ (c a).2.val = -(c b).2.val at hs
      apply Subtype.ext
      apply Quotient.sound
      change a.val = b.val ∨ a.val = B.antipodal b.val
      rcases hs with hs | hs
      · exact Or.inl (congrArg Subtype.val (c.injective (Prod.ext hb (Subtype.ext hs))))
      · right
        have hh : c a = c ⟨B.antipodal b.val, b.2⟩ := by
          rw [show c ⟨B.antipodal b.val, b.2⟩ = _ from sphereChart_antipodal B i b.val b.2]
          exact Prod.ext hb (Subtype.ext hs)
        exact congrArg Subtype.val (c.injective hh)
  obtain ⟨e, he⟩ := quotientHomeomorph hf hg h
  refine ⟨e, ?_, ?_⟩
  · intro l
    obtain ⟨v, rfl⟩ := hf.surjective l
    rw [he]
    exact sphereChart_fst B i v.val v.2
  · intro v hv
    have hh := he ⟨v, hv⟩
    change e ⟨B.quotient v, hv⟩ = g ⟨v, hv⟩ at hh
    refine ⟨(c ⟨v, hv⟩).2, congrArg Prod.snd hh, ?_⟩
    rw [show (c ⟨v, hv⟩).2.val = _ from sphereChart_snd B i v hv]
    have hu : euclideanCoordinates m ((B.chart i) v.val).2 ≠ 0 := by
      rw [← chartLinear_apply B i v.val hv]
      exact fun hz => unit_ne_zero B v
        (((euclideanCoordinates m).injective (hz.trans (map_zero _).symm)) |> fun h =>
          (chartLinear B i v.val.proj hv).injective (h.trans (map_zero _).symm))
    change ℝ ∙ ((euclideanCoordinates m).symm
      (‖euclideanCoordinates m ((B.chart i) v.val).2‖⁻¹ •
        euclideanCoordinates m ((B.chart i) v.val).2)) = _
    rw [map_smul, LinearEquiv.symm_apply_apply]
    exact Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hu))) _



private def normalizeFiber (y : Y) (v : E y) (hv : v ≠ 0) : B.UnitVectors :=
  ⟨⟨y, (√(B.metric y v v))⁻¹ • v⟩, by
    have h := B.positive y v hv
    change B.metric y ((√(B.metric y v v))⁻¹ • v) ((√(B.metric y v v))⁻¹ • v) = 1
    rw [bilinear_smul_sq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']⟩

private theorem same_line_unit (y : Y) {a b : E y} (ha : B.metric y a a = 1)
    (hb : B.metric y b b = 1) (h : (ℝ ∙ a : Submodule ℝ (E y)) = ℝ ∙ b) :
    a = b ∨ a = -b := by
  have hm : a ∈ ℝ ∙ b := h ▸ Submodule.mem_span_singleton_self a
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
  rw [bilinear_smul_sq, hb, mul_one] at ha
  have hc : (c - 1) * (c + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hc with h | h
  · left
    rw [sub_eq_zero.mp h, one_smul]
  · right
    have : c = -1 := by linarith
    rw [this, neg_one_smul]

private def fiberLine (y : Y) (l : {l : B.Space // B.projection l = y}) : B.FiberLines y :=
  ⟨l.2 ▸ B.tautological l.1, by
    have h : Module.finrank ℝ (B.tautological l.val) = 1 :=
      finrank_span_singleton (generator_ne_zero B l.val)
    obtain ⟨l, hl⟩ := l
    dsimp at hl ⊢
    subst y
    exact h⟩

private theorem fiberLine_at_unit (y : Y) (v : E y) (hv : B.metric y v v = 1) :
    (fiberLine B y ⟨B.quotient ⟨⟨y, v⟩, hv⟩, rfl⟩).val = ℝ ∙ v :=
  tautological_at_quotient B ⟨⟨y, v⟩, hv⟩

theorem representsFiberLines : representsFiberLinesType := by
  intro Y _ ι E _ _ m _ B y
  have hbij : Function.Bijective (fiberLine B y) := by
    constructor
    · rintro ⟨l, hl⟩ ⟨k, hk⟩
      revert hl hk
      refine Quotient.inductionOn₂ l k ?_
      rintro ⟨⟨p, a⟩, ha⟩ ⟨⟨q, b⟩, hb⟩ hp hq h
      change p = y at hp
      change q = y at hq
      subst p
      subst q
      have hspan : (ℝ ∙ a : Submodule ℝ (E y)) = ℝ ∙ b :=
        (fiberLine_at_unit B y a ha).symm.trans
          ((congrArg Subtype.val h).trans (fiberLine_at_unit B y b hb))
      apply Subtype.ext
      apply Quotient.sound
      rcases same_line_unit B y ha hb hspan with h | h
      · exact Or.inl (Subtype.ext (congrArg (fun x : E y =>
          (⟨y, x⟩ : TotalSpace (Euclidean (m + 1)) E)) h))
      · exact Or.inr (Subtype.ext (congrArg (fun x : E y =>
          (⟨y, x⟩ : TotalSpace (Euclidean (m + 1)) E)) h))
    · rintro ⟨L, hL⟩
      obtain ⟨x, hx, hspan⟩ := (finrank_eq_one_iff' (K := ℝ)).mp hL
      have hx' : x.val ≠ 0 := fun h => hx (Subtype.ext h)
      let z : E y := (√(B.metric y x.val x.val))⁻¹ • x.val
      have hz : B.metric y z z = 1 := (normalizeFiber B y x.val hx').2
      refine ⟨⟨B.quotient ⟨⟨y, z⟩, hz⟩, rfl⟩, Subtype.ext ?_⟩
      refine (fiberLine_at_unit B y z hz).trans ?_
      change ℝ ∙ ((√(B.metric y x.val x.val))⁻¹ • x.val) = L
      rw [Submodule.span_singleton_smul_eq
        (isUnit_iff_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.2 (B.positive y x.val hx')).ne'))]
      apply le_antisymm
      · exact Submodule.span_le.mpr (singleton_subset_iff.mpr x.2)
      · intro a ha
        obtain ⟨r, he⟩ := hspan ⟨a, ha⟩
        exact Submodule.mem_span_singleton.mpr ⟨r, congrArg Subtype.val he⟩
  exact ⟨Equiv.ofBijective _ hbij, fun _ => rfl⟩



private theorem continuous_unit_base :
    Continuous (fun v : B.UnitVectors => v.val.proj) :=
  (continuous_base B).comp continuous_subtype_val

private theorem continuous_antipodal : Continuous B.antipodal := by
  rw [continuous_iff_continuousAt]
  intro v
  obtain ⟨i, hi⟩ := B.covers v.val.proj
  let W : Set B.UnitVectors := {w | w.val.proj ∈ (B.chart i).baseSet}
  have hW : IsOpen W := (B.chart i).open_baseSet.preimage (continuous_unit_base B)
  refine ContinuousOn.continuousAt (s := W) ?_ (hW.mem_nhds hi)
  rw [continuousOn_iff_continuous_domRestrict]
  let c := sphereChart B i
  let neg : Sphere m → Sphere m := P202Specs.RealProjectiveHomology.antipodal m
  have hn : Continuous neg :=
    (continuous_neg.comp continuous_subtype_val).subtype_mk _
  have hc : Continuous (fun w : W =>
      (c.symm ((c w).1, neg (c w).2)).val) :=
    continuous_subtype_val.comp (c.symm.continuous.comp
      (c.continuous.fst.prodMk (hn.comp c.continuous.snd)))
  convert hc using 1
  funext w
  exact congrArg Subtype.val
    (c.toEquiv.eq_symm_apply.mpr (sphereChart_antipodal B i w.val w.2))

theorem openQuotient : IsOpenQuotientMap B.quotient := by
  have hq := quotientMap_projective B
  refine ⟨hq.surjective, hq.continuous, fun s hs => hq.isOpen_preimage.mp ?_⟩
  have he : B.quotient ⁻¹' (B.quotient '' s) = s ∪ B.antipodal ⁻¹' s := by
    ext v
    constructor
    · rintro ⟨w, hw, e⟩
      have hh := Quotient.exact e
      change w = v ∨ w = B.antipodal v at hh
      rcases hh with rfl | rfl
      · exact Or.inl hw
      · exact Or.inr hw
    · rintro (h | h)
      · exact ⟨v, h, rfl⟩
      · exact ⟨B.antipodal v, h, Quotient.sound (Or.inr rfl)⟩
  rw [he]
  exact hs.union (hs.preimage (continuous_antipodal B))

theorem localUnitFrames : localUnitFramesType := by
  intro Y _ ι E _ _ m _ B l
  obtain ⟨v, rfl⟩ := (openQuotient B).surjective l
  obtain ⟨i, hi⟩ := B.covers v.val.proj
  let W : Set B.UnitVectors := {w | w.val.proj ∈ (B.chart i).baseSet}
  have hW : IsOpen W := (B.chart i).open_baseSet.preimage (continuous_unit_base B)
  let c := sphereChart B i
  let a : V m := (c ⟨v, hi⟩).2.val
  let H : Set W := {w | 0 < inner ℝ a (c w).2.val}
  have hH : IsOpen H := isOpen_lt continuous_const
    (continuous_inner.comp (continuous_const.prodMk (continuous_subtype_val.comp c.continuous.snd)))
  let S : Set B.UnitVectors := Subtype.val '' H
  have hS : IsOpen S := hW.isOpenMap_subtype_val _ hH
  have hv : v ∈ S := ⟨⟨v, hi⟩, by
    change 0 < inner ℝ a a
    rw [real_inner_self_eq_norm_sq, standardSphere_norm (c ⟨v, hi⟩).2]
    norm_num, rfl⟩
  have hinj : Function.Injective (fun w : S => B.quotient w.val) := by
    intro u w he
    have hh := Quotient.exact he
    change u.val = w.val ∨ u.val = B.antipodal w.val at hh
    rcases hh with hh | hh
    · exact Subtype.ext hh
    · exfalso
      obtain ⟨u', hu', hu⟩ := u.property
      obtain ⟨w', hw', hw⟩ := w.property
      have he' : u' = (⟨B.antipodal w'.val, w'.2⟩ : W) :=
        Subtype.ext (hu.trans (hh.trans (congrArg B.antipodal hw.symm)))
      change 0 < inner ℝ a (c u').2.val at hu'
      change 0 < inner ℝ a (c w').2.val at hw'
      rw [he', show c ⟨B.antipodal w'.val, w'.2⟩ = _ from
        sphereChart_antipodal B i w'.val w'.2] at hu'
      change 0 < inner ℝ a (- (c w').2.val) at hu'
      rw [inner_neg_right] at hu'
      exact (not_lt.mpr (neg_nonpos.mpr hw'.le)) hu'
  let U := B.quotient '' S
  have hU : IsOpen U := (openQuotient B).isOpenMap _ hS
  let f : S → U := fun w => ⟨B.quotient w.val, ⟨w.val, w.property, rfl⟩⟩
  have hf : IsQuotientMap f :=
    ((openQuotient B).isOpenMap.comp hS.isOpenMap_subtype_val |>.subtype_mk _).isQuotientMap
      (((openQuotient B).continuous.comp continuous_subtype_val).subtype_mk _)
      (fun q => by
        obtain ⟨w, hw, e⟩ := q.property
        exact ⟨⟨w, hw⟩, Subtype.ext e⟩)
  let e := (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨hf, fun _ _ h => hinj (congrArg Subtype.val h)⟩).homeomorph
  refine ⟨U, hU, ⟨v, hv, rfl⟩, fun q => (e.symm q).val,
    continuous_subtype_val.comp e.symm.continuous, ?_⟩
  intro q
  exact congrArg Subtype.val (e.apply_symm_apply q)



open Specs.Geo0702.Spin.Projectivization
  (standardMetric OrthogonalTransitions FromOrthogonalTransitions)

private theorem continuous_standardMetric : Continuous (fun p :
    Euclidean (m + 1) × Euclidean (m + 1) => standardMetric m p.1 p.2) :=
  (show Continuous (fun p : V m × V m => inner ℝ p.1 p.2) from continuous_inner).comp
    (((PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp continuous_fst).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp continuous_snd))

def fromOrthogonalTransitions (Z : VectorBundleCore ℝ Y (Euclidean (m + 1)) ι)
    (h : OrthogonalTransitions Z) : FromOrthogonalTransitions Z := by
  let T : MetricBundle m ι Z.Fiber := {
    chart := Z.localTriv
    covers := fun y => ⟨Z.indexAt y, Z.mem_baseSet_at y⟩
    linear := fun i => inferInstanceAs ((Z.localTriv i).IsLinear ℝ)
    metric := fun _ => standardMetric m
    symmetric := fun _ x y => real_inner_comm (euclideanCoordinates m y) (euclideanCoordinates m x)
    positive := fun _ x hx => by
      change 0 < inner ℝ (euclideanCoordinates m x) (euclideanCoordinates m x)
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (fun he => hx
        ((euclideanCoordinates m).injective (he.trans (map_zero _).symm))))
    continuousMetric := by
      intro i
      have hc : Continuous (fun p : (Z.localTriv i).baseSet × Euclidean (m + 1) × Euclidean (m + 1) =>
          standardMetric m p.2.1 p.2.2) :=
        continuous_standardMetric.comp continuous_snd
      convert hc using 1
      funext p
      rw [Z.localTriv_symm_apply i p.1.2, Z.localTriv_symm_apply i p.1.2]
      exact h i (Z.indexAt p.1.val) p.1 p.1.2 (Z.mem_baseSet_at p.1.val) _ _
  }
  exact ⟨T, rfl, fun _ => rfl⟩

abbrev dualTopology := @MetricBundle.dualTopology

private structure FramePatch (U : Set B.Space) (i : ι) where
  openSet : IsOpen U
  inChart : ∀ p : U, B.projection p.val ∈ (B.chart i).baseSet
  vector : ∀ p : U, E (B.projection p.val)
  unit : ∀ p, B.metric (B.projection p.val) (vector p) (vector p) = 1
  span_eq : ∀ p, (ℝ ∙ vector p : Submodule ℝ (E (B.projection p.val))) = B.tautological p.val
  continuous_vector : Continuous (fun p : U =>
    (TotalSpace.mk' (Euclidean (m + 1)) (B.projection p.val) (vector p) :
      TotalSpace (Euclidean (m + 1)) E))

private theorem exists_framePatch (l : B.Space) :
    ∃ (U : Set B.Space) (i : ι), l ∈ U ∧ Nonempty (FramePatch B U i) := by
  obtain ⟨U, hU, hl, s, hs, hq⟩ := localUnitFrames B l
  obtain ⟨i, hi⟩ := B.covers (B.projection l)
  let W := U ∩ B.projection ⁻¹' (B.chart i).baseSet
  let f : W → U := fun w => ⟨w.val, w.2.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have he (w : W) : (s (f w)).val.proj = B.projection w.val :=
    congrArg B.projection (hq (f w))
  let v : ∀ p : W, E (B.projection p.val) := fun p =>
    cast (congrArg E (he p)) (s (f p)).val.2
  have hu (p : W) : B.metric (B.projection p.val) (v p) (v p) = 1 :=
    (metric_cast B _ _ (he p) _ _).trans (s (f p)).property
  refine ⟨W, i, ⟨hl, hi⟩, ⟨⟨hU.inter ((B.chart i).open_baseSet.preimage
    (continuous_projection B)), fun p => p.2.2, v, hu, ?_, ?_⟩⟩⟩
  · intro p
    have hspan := tautological_at_quotient B (s (f p))
    have hsub (a b : B.Space) (e : a = b) :
        (congrArg B.projection e) ▸ B.tautological a = B.tautological b := by
      subst b
      rfl
    exact (span_cast (E := E) _ _ (he p) _).trans
      ((congrArg (fun L : Submodule ℝ (E (s (f p)).val.proj) => (he p) ▸ L) hspan.symm).trans
        (hsub _ _ (hq (f p))))
  · have hc := (show Continuous (fun w : B.UnitVectors => w.val) from
      continuous_subtype_val).comp (hs.comp hf)
    have heq : (fun p : W => TotalSpace.mk' (Euclidean (m + 1)) (B.projection p.val) (v p)) =
        fun p => (s (f p)).val := by
      funext p
      exact TotalSpace.mk_cast (he p) _
    exact heq.symm ▸ hc

namespace FramePatch

variable {B} {U : Set B.Space} {i : ι} (P : FramePatch B U i)

private def basisChange (p : U) : E (B.projection p.val) ≃ₗ[ℝ] Euclidean (m + 1) :=
  chartLinear B i _ (P.inChart p)

private def coordinates (p : U) : Euclidean (m + 1) := P.basisChange p (P.vector p)

private theorem coordinates_continuous : Continuous P.coordinates := by
  have h := (B.chart i).continuousOn.comp_continuous P.continuous_vector
    (fun p => (B.chart i).mem_source.mpr (P.inChart p))
  exact h.snd

private def base (p : U) : (B.chart i).baseSet := ⟨B.projection p.val, P.inChart p⟩

private theorem base_continuous : Continuous P.base :=
  ((continuous_projection B).comp continuous_subtype_val).subtype_mk _

private def evaluate (p : U) : E (B.projection p.val) →ₗ[ℝ] ℝ :=
  B.metric (B.projection p.val) (P.vector p)

private theorem evaluate_unit (p : U) : P.evaluate p (P.vector p) = 1 := P.unit p

private theorem complement_eq_ker (p : U) :
    B.orthogonalComplement p.val = LinearMap.ker (P.evaluate p) := by
  have hs : B.unitGenerator p.val ∈ ℝ ∙ P.vector p := by
    rw [P.span_eq p]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hs
  have hcn : c ≠ 0 := by
    intro h
    exact generator_ne_zero B p.val (by rw [← hc, h, zero_smul])
  ext w
  change B.metric (B.projection p.val) (B.unitGenerator p.val) w = 0 ↔ P.evaluate p w = 0
  rw [← hc, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero]
  exact or_iff_right hcn

private theorem evaluate_in_coordinates {A : Type*} [TopologicalSpace A]
    {p : A → U} (hp : Continuous p) {x : A → Euclidean (m + 1)} (hx : Continuous x) :
    Continuous (fun a => P.evaluate (p a) ((P.basisChange (p a)).symm (x a))) := by
  have h := (B.continuousMetric i).comp ((P.base_continuous.comp hp).prodMk
    ((P.coordinates_continuous.comp hp).prodMk hx))
  convert h using 1
  funext a
  simp only [Function.comp_apply, evaluate, base]
  rw [← chartLinear_symm B i _ (P.inChart (p a)) (P.coordinates (p a)),
    ← chartLinear_symm B i _ (P.inChart (p a)) (x a)]
  change _ = B.metric _ ((P.basisChange (p a)).symm (P.basisChange (p a) (P.vector (p a))))
    ((P.basisChange (p a)).symm (x a))
  rw [LinearEquiv.symm_apply_apply]

private def restrict {W : Set B.Space} (hWU : W ⊆ U) (hW : IsOpen W) : FramePatch B W i where
  openSet := hW
  inChart p := P.inChart ⟨p.val, hWU p.2⟩
  vector p := P.vector ⟨p.val, hWU p.2⟩
  unit p := P.unit ⟨p.val, hWU p.2⟩
  span_eq p := P.span_eq ⟨p.val, hWU p.2⟩
  continuous_vector := P.continuous_vector.comp (continuous_subtype_val.subtype_mk _)

private abbrev Over (F : ∀ l, Submodule ℝ (E (B.projection l))) (U : Set B.Space) :=
  { p : TotalSpace (Euclidean (m + 1)) (fun l => ↥(F l)) // p.proj ∈ U }

private theorem continuous_subbundle_inclusion
    (F : ∀ l, Submodule ℝ (E (B.projection l))) :
    letI := B.subbundleTopology F
    Continuous (fun p : TotalSpace (Euclidean (m + 1)) (fun l => ↥(F l)) =>
      (p.proj, (⟨B.projection p.proj, p.2.val⟩ : TotalSpace (Euclidean (m + 1)) E))) := by
  letI := B.subbundleTopology F
  exact continuous_induced_dom

private theorem over_base_continuous (F : ∀ l, Submodule ℝ (E (B.projection l))) :
    letI := B.subbundleTopology F
    Continuous (fun p : Over F U => (⟨p.val.proj, p.2⟩ : U)) := by
  letI := B.subbundleTopology F
  have h : Continuous (fun p : TotalSpace (Euclidean (m + 1)) (fun l => ↥(F l)) =>
      p.proj) := (continuous_subbundle_inclusion F).fst
  exact (h.comp continuous_subtype_val).subtype_mk _

private theorem over_coordinates_continuous (F : ∀ l, Submodule ℝ (E (B.projection l))) :
    letI := B.subbundleTopology F
    Continuous (fun p : Over F U => P.basisChange ⟨p.val.proj, p.2⟩ p.val.2.val) := by
  letI := B.subbundleTopology F
  have hv : Continuous (fun p : Over F U =>
      (TotalSpace.mk' (Euclidean (m + 1)) (B.projection p.val.proj) p.val.2.val :
        TotalSpace (Euclidean (m + 1)) E)) :=
    (continuous_subbundle_inclusion F).snd.comp continuous_subtype_val
  have h := (B.chart i).continuousOn.comp_continuous hv
    (fun p => (B.chart i).mem_source.mpr (P.inChart ⟨p.val.proj, p.2⟩))
  exact h.snd

private theorem continuous_pack {A : Type*} [TopologicalSpace A]
    (F : ∀ l, Submodule ℝ (E (B.projection l))) {p : A → U} (hp : Continuous p)
    (f : ∀ a, F (p a).val)
    (hc : Continuous (fun a => P.basisChange (p a) (f a).val)) :
    letI := B.subbundleTopology F
    Continuous (fun a => (TotalSpace.mk' (Euclidean (m + 1)) (p a).val (f a) :
      TotalSpace (Euclidean (m + 1)) (fun l => ↥(F l)))) := by
  letI := B.subbundleTopology F
  apply continuous_induced_rng.mpr
  have hv : Continuous (fun a => (TotalSpace.mk' (Euclidean (m + 1)) (B.projection (p a).val)
      (f a).val : TotalSpace (Euclidean (m + 1)) E)) := by
    let e := (B.chart i).preimageHomeomorph (Subset.rfl (s := (B.chart i).baseSet))
    have h := continuous_subtype_val.comp (e.symm.continuous.comp
      ((P.base_continuous.comp hp).prodMk hc))
    convert h using 1
    funext a
    simp only [Function.comp_apply, e, Trivialization.preimageHomeomorph_symm_apply, base]
    rw [← (B.chart i).mk_symm (P.inChart (p a))]
    congr 1
    rw [← chartLinear_symm]
    exact ((P.basisChange (p a)).symm_apply_apply _).symm
  exact (continuous_subtype_val.comp hp).prodMk hv

private def lineCoordinates (p : U) : B.tautological p.val ≃ₗ[ℝ] ℝ := by
  let f := (P.evaluate p).comp (B.tautological p.val).subtype
  let g := LinearMap.toSpanSingleton ℝ _ (⟨P.vector p, P.span_eq p ▸
    Submodule.mem_span_singleton_self _⟩ : B.tautological p.val)
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · apply LinearMap.ext
    intro x
    change P.evaluate p (x • P.vector p) = x
    simp [P.evaluate_unit p]
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (P.evaluate p x.val) • P.vector p = x.val
    have hx : x.val ∈ ℝ ∙ P.vector p := (P.span_eq p).symm ▸ x.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    rw [← hc, map_smul, P.evaluate_unit, smul_eq_mul, mul_one]

end FramePatch

theorem tautologicalCharts : tautologicalChartsType := by
  intro Y _ ι E _ _ m _ B l
  obtain ⟨U, i, hl, ⟨P⟩⟩ := exists_framePatch B l
  refine ⟨U, P.openSet, hl, P.lineCoordinates, ?_, ?_⟩
  · letI := B.subbundleTopology B.tautological
    have h := P.evaluate_in_coordinates (FramePatch.over_base_continuous (U := U) B.tautological)
      (P.over_coordinates_continuous B.tautological)
    change Continuous (fun a : FramePatch.Over B.tautological U =>
      P.evaluate ⟨a.val.proj, a.2⟩ a.val.2.val)
    simpa only [LinearEquiv.symm_apply_apply] using h
  · letI := B.subbundleTopology B.tautological
    apply P.continuous_pack B.tautological continuous_fst
    change Continuous (fun q : U × ℝ => P.basisChange q.1 (q.2 • P.vector q.1))
    simp only [map_smul]
    exact continuous_snd.smul (P.coordinates_continuous.comp continuous_fst)



namespace FramePatch

variable {B} {U : Set B.Space} {i : ι} (P : FramePatch B U i)

private def functional (p : U) : Euclidean (m + 1) →ₗ[ℝ] ℝ :=
  (P.evaluate p).comp (P.basisChange p).symm.toLinearMap

private theorem exists_pivot (p : U) :
    ∃ j : Fin (m + 1), P.functional p (Pi.single j 1) ≠ 0 := by
  by_contra! h
  have hz (x : Euclidean (m + 1)) : P.functional p x = 0 := by
    have hx : x = ∑ j : Fin (m + 1), x j • Pi.single j 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    simp [h]
  have hu : P.functional p (P.coordinates p) = 1 := by
    change P.evaluate p ((P.basisChange p).symm (P.basisChange p (P.vector p))) = 1
    rw [LinearEquiv.symm_apply_apply, P.evaluate_unit]
  exact zero_ne_one ((hz _).symm.trans hu)

private theorem insertZero_sub (j : Fin (m + 1)) (x : Euclidean (m + 1)) :
    j.insertNth (0 : ℝ) (j.removeNth x) = x - x j • Pi.single j 1 := by
  funext k
  refine Fin.succAboveCases j ?_ (fun r => ?_) k
  · simp
  · simp [Fin.removeNth]

private def complementVector (p : U) (j : Fin (m + 1))
    (hj : P.functional p (Pi.single j 1) ≠ 0) (u : Euclidean m) : B.orthogonalComplement p.val :=
  let x := j.insertNth (0 : ℝ) u
  let a : Euclidean (m + 1) := Pi.single j 1
  ⟨(P.basisChange p).symm (x - (P.functional p x / P.functional p a) • a), by
    rw [P.complement_eq_ker p]
    change P.functional p (x - (P.functional p x / P.functional p a) • a) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hj, sub_self]⟩

private def complementCoordinates (j : Fin (m + 1))
    (hj : ∀ p : U, P.functional p (Pi.single j 1) ≠ 0) (p : U) :
    B.orthogonalComplement p.val ≃ₗ[ℝ] Euclidean m where
  toFun x := j.removeNth (P.basisChange p x.val)
  invFun u := P.complementVector p j (hj p) u
  left_inv x := by
    apply Subtype.ext
    let z := P.basisChange p x.val
    have hker : P.functional p z = 0 := by
      obtain ⟨x, hx⟩ := x
      rw [P.complement_eq_ker] at hx
      change P.evaluate p ((P.basisChange p).symm (P.basisChange p x)) = 0
      rw [LinearEquiv.symm_apply_apply]
      exact hx
    apply (P.basisChange p).injective
    change P.basisChange p ((P.basisChange p).symm
      (j.insertNth (0 : ℝ) (j.removeNth z) -
        (P.functional p (j.insertNth (0 : ℝ) (j.removeNth z)) /
          P.functional p (Pi.single j 1)) • Pi.single j 1)) = z
    rw [LinearEquiv.apply_symm_apply, insertZero_sub, map_sub, map_smul, hker,
      zero_sub, smul_eq_mul, neg_div, mul_div_cancel_right₀ _ (hj p), neg_smul, sub_neg_eq_add,
      sub_add_cancel]
  right_inv u := by
    funext k
    change (P.basisChange p ((P.basisChange p).symm
      (j.insertNth (0 : ℝ) u - (P.functional p (j.insertNth (0 : ℝ) u) /
        P.functional p (Pi.single j 1)) • Pi.single j 1))) (j.succAbove k) = u k
    rw [LinearEquiv.apply_symm_apply]
    simp
  map_add' x y := by
    change j.removeNth (P.basisChange p (x.val + y.val)) =
      j.removeNth (P.basisChange p x.val) + j.removeNth (P.basisChange p y.val)
    rw [map_add]
    rfl
  map_smul' c x := by
    change j.removeNth (P.basisChange p (c • x.val)) = c • j.removeNth (P.basisChange p x.val)
    rw [map_smul]
    rfl

private theorem continuous_insertZero (j : Fin (m + 1)) :
    Continuous (fun u : Euclidean m => Fin.insertNth (α := fun _ => ℝ) j 0 u) := by
  apply continuous_pi
  intro k
  refine Fin.succAboveCases j ?_ (fun r => ?_) k
  · simpa only [Fin.insertNth_apply_same] using
      (continuous_const : Continuous (fun _ : Euclidean m => (0 : ℝ)))
  · simpa only [Fin.insertNth_apply_succAbove] using
      (continuous_apply r : Continuous (fun x : Euclidean m => x r))

end FramePatch

theorem complementCharts : complementChartsType := by
  intro Y _ ι E _ _ m _ B l
  obtain ⟨U, i, hl, ⟨P⟩⟩ := exists_framePatch B l
  obtain ⟨j, hj⟩ := P.exists_pivot ⟨l, hl⟩
  let H : Set U := {p | P.functional p (Pi.single j 1) ≠ 0}
  have hH : IsOpen H := isOpen_ne_fun (P.evaluate_in_coordinates continuous_id continuous_const)
    continuous_const
  let W : Set B.Space := Subtype.val '' H
  have hW : IsOpen W := P.openSet.isOpenMap_subtype_val _ hH
  have hWU : W ⊆ U := fun _ ⟨q, _, e⟩ => e ▸ q.2
  let Q := P.restrict hWU hW
  have hjQ (p : W) : Q.functional p (Pi.single j 1) ≠ 0 := by
    obtain ⟨q, hq, e⟩ := p.2
    have hqp : (⟨p.val, hWU p.2⟩ : U) = q := Subtype.ext e.symm
    change P.functional ⟨p.val, hWU p.2⟩ (Pi.single j 1) ≠ 0
    rw [hqp]
    exact hq
  refine ⟨W, hW, ⟨⟨l, hl⟩, hj, rfl⟩, Q.complementCoordinates j hjQ, ?_, ?_⟩
  · letI := B.subbundleTopology B.orthogonalComplement
    have hc := Q.over_coordinates_continuous B.orthogonalComplement
    exact continuous_pi (fun k => (continuous_apply (j.succAbove k)).comp hc)
  · letI := B.subbundleTopology B.orthogonalComplement
    apply Q.continuous_pack B.orthogonalComplement continuous_fst
    let x : W × Euclidean m → Euclidean (m + 1) := fun p => j.insertNth (0 : ℝ) p.2
    let a : Euclidean (m + 1) := Pi.single j 1
    have hx : Continuous x := (FramePatch.continuous_insertZero j).comp continuous_snd
    have he : Continuous (fun p : W × Euclidean m => Q.functional p.1 (x p)) :=
      Q.evaluate_in_coordinates continuous_fst hx
    have hd : Continuous (fun p : W × Euclidean m => Q.functional p.1 a) :=
      Q.evaluate_in_coordinates continuous_fst continuous_const
    have h := hx.sub ((he.div hd (fun p => hjQ p.1)).smul
      (continuous_const : Continuous (fun _ : W × Euclidean m => a)))
    change Continuous (fun p : W × Euclidean m =>
      Q.basisChange p.1 ((Q.basisChange p.1).symm
        (x p - (Q.functional p.1 (x p) / Q.functional p.1 a) • a)))
    change Continuous (fun p : W × Euclidean m =>
      x p - (Q.functional p.1 (x p) / Q.functional p.1 a) • a) at h
    simpa only [LinearEquiv.apply_symm_apply] using h

theorem dualCharts : dualChartsType := by
  intro Y _ ι E _ _ m _ B d l
  obtain ⟨U, hU, hl, e, he, hi⟩ := tautologicalCharts B l
  letI := B.dualTopology d
  let T := TotalSpace (Euclidean (m + 1)) (fun l => ↥(B.tautological l))
  letI : TopologicalSpace T := B.subbundleTopology B.tautological
  let f : TotalSpace (Euclidean (m + 1)) B.tautologicalDual → T :=
    fun p => TotalSpace.mk p.proj ((d p.proj).val.symm p.2)
  have hf : Continuous f := continuous_induced_dom
  refine ⟨U, hU, hl, fun q => (d q.val).val.symm.trans (e q), ?_, ?_⟩
  · have hfu : Continuous (fun p : {p : TotalSpace (Euclidean (m + 1)) B.tautologicalDual //
        p.proj ∈ U} => (⟨f p.val, p.2⟩ : {p : T // p.proj ∈ U})) :=
      (hf.comp continuous_subtype_val).subtype_mk _
    exact he.comp hfu
  · apply continuous_induced_rng.mpr
    change Continuous (fun p : U × ℝ =>
      (TotalSpace.mk p.1.val ((d p.1.val).val.symm ((d p.1.val).val ((e p.1).symm p.2))) : T))
    simpa only [LinearEquiv.symm_apply_apply] using hi



abbrev orthogonalComplementMetric := @MetricBundle.orthogonalComplementMetric

def fiberHomeomorphism (y : Y) : B.FiberHomeomorphism y := by
  classical
  let i := (B.covers y).choose
  have hi : y ∈ (B.chart i).baseSet := (B.covers y).choose_spec
  obtain ⟨e, hb, -⟩ := projectiveChart B i
  let S := B.projection ⁻¹' (B.chart i).baseSet
  let p : (B.chart i).baseSet := ⟨y, hi⟩
  have hmem (l : {l : B.Space // B.projection l = y}) : l.val ∈ S := by
    change B.projection l.val ∈ (B.chart i).baseSet
    rw [l.2]
    exact hi
  let a : {l : B.Space // B.projection l = y} ≃ₜ {l : S // B.projection l.val = y} :=
    { toFun := fun l => ⟨⟨l.val, hmem l⟩, l.2⟩
      invFun := fun l => ⟨l.val.val, l.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk hmem).subtype_mk (fun l => l.2)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let b : {q : (B.chart i).baseSet × MetricBundle.StandardProjective m // q.1 = p} ≃ₜ
      MetricBundle.StandardProjective m :=
    { toFun := fun q => q.val.2
      invFun := fun z => ⟨(p, z), rfl⟩
      left_inv := fun q => Subtype.ext (Prod.ext q.2.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.snd
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  exact a.trans ((e.subtype (fun l => by
    rw [← hb l]
    constructor
    · intro h
      exact Subtype.ext (show (e l).1.val = p.val from h)
    · intro h
      exact congrArg (fun q : (B.chart i).baseSet => q.val) h)).trans b)

open Specs.Geo0702.Spin.Lines (Sign RealMetricLine)

private abbrev PatchIndex := Σ U : Set B.Space, Σ i : ι, FramePatch B U i

private theorem patch_change_frame (a b : PatchIndex B) (l : B.Space)
    (ha : l ∈ a.1) (hb : l ∈ b.1) :
    b.2.2.vector ⟨l, hb⟩ =
      a.2.2.evaluate ⟨l, ha⟩ (b.2.2.vector ⟨l, hb⟩) • a.2.2.vector ⟨l, ha⟩ := by
  have h : b.2.2.vector ⟨l, hb⟩ ∈ ℝ ∙ a.2.2.vector ⟨l, ha⟩ := by
    rw [a.2.2.span_eq, ← b.2.2.span_eq ⟨l, hb⟩]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  rw [← hc, map_smul, a.2.2.evaluate_unit, smul_eq_mul, mul_one]

private def patchSign (a b : PatchIndex B) (l : B.Space) (ha : l ∈ a.1) (hb : l ∈ b.1) :
    Sign :=
  ⟨a.2.2.evaluate ⟨l, ha⟩ (b.2.2.vector ⟨l, hb⟩), by
    have h := same_line_unit B _ (b.2.2.unit ⟨l, hb⟩) (a.2.2.unit ⟨l, ha⟩)
      ((b.2.2.span_eq ⟨l, hb⟩).trans (a.2.2.span_eq ⟨l, ha⟩).symm)
    change _ ∈ Metric.sphere (0 : ℝ) 1
    rw [Metric.mem_sphere, dist_zero_right]
    rcases h with h | h
    · rw [h, a.2.2.evaluate_unit, norm_one]
    · rw [h, map_neg, a.2.2.evaluate_unit, norm_neg, norm_one]⟩

private def patchTransition (a b : PatchIndex B) (l : B.Space) : Sign := by
  classical
  exact if h : l ∈ a.1 ∩ b.1 then patchSign B a b l h.1 h.2 else 1

@[simp] private theorem patchTransition_apply (a b : PatchIndex B) (l : B.Space)
    (ha : l ∈ a.1) (hb : l ∈ b.1) :
    patchTransition B a b l = patchSign B a b l ha hb := by
  unfold patchTransition
  exact dite_eq_left (show l ∈ a.1 ∩ b.1 from ⟨ha, hb⟩)

private theorem patchTransition_continuous (a b : PatchIndex B) :
    ContinuousOn (patchTransition B a b) (a.1 ∩ b.1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let p : (a.1 ∩ b.1 : Set B.Space) → a.1 := fun l => ⟨l.val, l.2.1⟩
  let q : (a.1 ∩ b.1 : Set B.Space) → b.1 := fun l => ⟨l.val, l.2.2⟩
  have hp : Continuous p := continuous_subtype_val.subtype_mk _
  have hq : Continuous q := continuous_subtype_val.subtype_mk _
  let x := fun l => a.2.2.basisChange (p l) (b.2.2.vector (q l))
  have hx : Continuous x := by
    have h := (B.chart a.2.1).continuousOn.comp_continuous (b.2.2.continuous_vector.comp hq)
      (fun l => (B.chart a.2.1).mem_source.mpr (a.2.2.inChart (p l)))
    exact h.snd
  have hh := a.2.2.evaluate_in_coordinates hp hx
  have hc : Continuous (fun l : (a.1 ∩ b.1 : Set B.Space) =>
      a.2.2.evaluate (p l) (b.2.2.vector (q l))) := by
    dsimp only [x] at hh
    simpa only [LinearEquiv.symm_apply_apply] using hh
  have he : (a.1 ∩ b.1 : Set B.Space).domRestrict (patchTransition B a b) =
      fun l => (patchSign B a b l.val l.2.1 l.2.2) := by
    funext l
    exact patchTransition_apply B a b l.val l.2.1 l.2.2
  rw [he]
  exact hc.subtype_mk _

private def lineTransitions : RealMetricLine B.Space (PatchIndex B) where
  baseSet := fun a => a.1
  isOpen_baseSet := fun a => a.2.2.openSet
  covers l := by
    obtain ⟨U, i, hl, ⟨P⟩⟩ := exists_framePatch B l
    exact ⟨⟨U, i, P⟩, hl⟩
  g := patchTransition B
  continuousOn_g := patchTransition_continuous B
  self a l ha := by
    rw [patchTransition_apply B a a l ha ha]
    apply Subtype.ext
    exact a.2.2.evaluate_unit ⟨l, ha⟩
  comp a b c l ha hb hc := by
    rw [patchTransition_apply B a b l ha hb, patchTransition_apply B b c l hb hc,
      patchTransition_apply B a c l ha hc]
    apply Subtype.ext
    change a.2.2.evaluate ⟨l, ha⟩ (b.2.2.vector ⟨l, hb⟩) *
      b.2.2.evaluate ⟨l, hb⟩ (c.2.2.vector ⟨l, hc⟩) =
      a.2.2.evaluate ⟨l, ha⟩ (c.2.2.vector ⟨l, hc⟩)
    conv_rhs => rw [patch_change_frame B b c l hb hc, map_smul, smul_eq_mul, mul_comm]

def tautologicalPresentation :
    Σ κ : Type (max u v w), B.TautologicalPresentation κ :=
  ⟨PatchIndex B, {
    transitions := lineTransitions B
    frame := fun a p => ⟨a.2.2.vector p, a.2.2.span_eq p ▸ Submodule.mem_span_singleton_self _⟩
    unit := fun a p => a.2.2.unit p
    continuous_frame := fun a => continuous_induced_rng.mpr
      (continuous_subtype_val.prodMk a.2.2.continuous_vector)
    change_frame := fun a b l ha hb => by
      have h := patch_change_frame B a b l ha hb
      apply Subtype.ext
      change _ = (patchTransition B a b l : ℝ) • a.2.2.vector ⟨l, ha⟩
      rw [patchTransition_apply B a b l ha hb]
      exact h
  }⟩


end Geo0702.Spin.Projectivization
