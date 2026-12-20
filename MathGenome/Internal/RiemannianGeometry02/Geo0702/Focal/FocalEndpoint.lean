import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalEndpoint
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalMatrix
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

noncomputable section

namespace Geo0702.Focal.FocalEndpoint

open Set Filter
open scoped Topology
open ContinuousLinearMap

private theorem apply_limit {E G α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter α}
    {L : α → E →L[ℝ] G} {L₀ : E →L[ℝ] G} {x : α → E} {x₀ : E}
    (hL : Tendsto L l (𝓝 L₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun t => L t (x t)) l (𝓝 (L₀ x₀)) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := G)).continuous.continuousAt.tendsto.comp
    (hL.prodMk_nhds hx)

private theorem operator_limit {E G α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ E]
    {l : Filter α} {L : α → E →L[ℝ] G} {L₀ : E →L[ℝ] G}
    (hL : ∀ x, Tendsto (fun t => L t x) l (𝓝 (L₀ x))) :
    Tendsto L l (𝓝 L₀) := by
  classical
  let e := Module.finBasis ℝ E
  let S (A : E →L[ℝ] G) :=
    ∑ i, smulRightL ℝ E G (e.coord i).toContinuousLinearMap (A (e i))
  have hS (A : E →L[ℝ] G) : S A = A := by
    ext x
    change (∑ i, smulRightL ℝ E G (e.coord i).toContinuousLinearMap (A (e i))) x = A x
    rw [sum_apply]
    change (∑ i, (e.coord i x) • A (e i)) = A x
    calc
      _ = A (∑ i, (e.repr x i) • e i) := by simp only [map_sum, map_smul, Module.Basis.coord_apply]
      _ = A x := congrArg A (e.sum_repr x)
  have h : Tendsto (fun t => S (L t)) l (𝓝 (S L₀)) := by
    apply tendsto_finsetSum
    intro i _
    exact (smulRightL ℝ E G (e.coord i).toContinuousLinearMap).continuous.continuousAt.tendsto.comp
      (hL (e i))
  simpa only [hS] using h

private theorem slope_limit {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter α} {r : α → ℝ} {U : ℝ → E} {v : E} {s : Set ℝ}
    (hr : Tendsto r l (𝓝[s \ {0}] 0)) (hU : HasDerivWithinAt U v s 0) (h0 : U 0 = 0) :
    Tendsto (fun t => (r t)⁻¹ • U (r t)) l (𝓝 v) := by
  simpa only [Function.comp_def, slope_def_module, sub_zero, h0] using
    (hasDerivWithinAt_iff_tendsto_slope.mp hU).comp hr

/-- Rescaling the complementary rows gives a family converging to the identity.
Its inverse is continuous there, so the entire coefficient vector has a limit. -/
private theorem factor_limit {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {l : Filter α} {r : α → ℝ}
    {A : α → E →L[ℝ] E} {L H : E →L[ℝ] E} {w F : α → E} {w₀ v : E}
    (hsplit : ∀ x, L x + H x = x)
    (hL : ∀ x, Tendsto (fun t => L (A t x)) l (𝓝 (L x)))
    (hH : ∀ x, Tendsto (fun t => (r t)⁻¹ • H (A t x)) l (𝓝 (H x)))
    (hwL : Tendsto (fun t => L (w t)) l (𝓝 w₀))
    (hwH : Tendsto (fun t => (r t)⁻¹ • H (w t)) l (𝓝 v))
    (hF : ∀ t, A t (F t) = w t) :
    Tendsto F l (𝓝 (w₀ + v)) := by
  let M (t : α) := L.comp (A t) + (r t)⁻¹ • H.comp (A t)
  let y (t : α) := L (w t) + (r t)⁻¹ • H (w t)
  have hM : Tendsto M l (𝓝 (1 : E →L[ℝ] E)) := by
    apply operator_limit
    intro x
    change Tendsto (fun t => L (A t x) + (r t)⁻¹ • H (A t x)) l (𝓝 x)
    simpa only [hsplit] using (hL x).add (hH x)
  have hy : Tendsto y l (𝓝 (w₀ + v)) := hwL.add hwH
  have hMF (t : α) : M t (F t) = y t := by
    simp only [M, y, add_apply, smul_apply, comp_apply, hF]
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hinv : Tendsto (fun t => Ring.inverse (M t)) l (𝓝 (1 : E →L[ℝ] E)) := by
    simpa [Function.comp_def] using (NormedRing.inverse_continuousAt (1 : (E →L[ℝ] E)ˣ)).tendsto.comp hM
  have hu : ∀ᶠ t in l, IsUnit (M t) := by
    apply hM.eventually
    exact Units.nhds (1 : (E →L[ℝ] E)ˣ)
  have h := apply_limit hinv hy
  change Tendsto (fun t => Ring.inverse (M t) (y t)) l (𝓝 (w₀ + v)) at h
  apply h.congr'
  filter_upwards [hu] with t ht
  rw [← hMF t]
  exact congrArg (fun U : E →L[ℝ] E => U (F t)) (Ring.inverse_mul_cancel _ ht)

open Specs.Geo0702.Index.ParallelReduction

/-- Continuity of the coordinate pairing for the finite-product model. -/
private theorem dot_limit {m : ℕ} {α : Type*} {l : Filter α}
    {X Y : α → Fin m → ℝ} {x y : Fin m → ℝ}
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun t => dot (X t) (Y t)) l
      (𝓝 (dot x y)) := by
  apply tendsto_finsetSum
  intro i _
  exact ((continuous_apply i).continuousAt.tendsto.comp hx).mul
    ((continuous_apply i).continuousAt.tendsto.comp hy)

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.MetricData P202.GeodesicData
open P202.Geometry
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
open Specs.Geo0702.Focal.FocalData
open Specs.Geo0702.Focal.FocalEndpoint

open private fieldRegular_c1 from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexData
open private piece_smooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.IndexParts
open private dot_single from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ParallelReduction
open private initial_isometry pairing_projection projection_split projection_image projection_normal
  pairing_neg_left from MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalMatrix

universe u

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  {D : EmbeddedSubmanifold S T f g h} {b : ℝ}

private theorem clamp_at (c : NormalSegment D b) (x : Icc (0 : ℝ) b → Euclidean m)
    (t : Icc (0 : ℝ) b) : clampCoordinates c.segment x t.val = x t :=
  congrArg x (projIcc_of_mem c.segment.ordered.le t.property)

private theorem coordinate_right_derivative (c : NormalSegment D b)
    (P : (t : Icc (0 : ℝ) b) → Euclidean m ≃ₗ[ℝ] TangentSpace T (c.segment.phase t).1)
    (hiso : ∀ t x y, pairing h (c.segment.phase t).1 (P t x) (P t y) = dot x y)
    (hpar : ∀ x t, t ∈ Icc (0 : ℝ) b →
      HasCovariantDerivativeWithinAt D.geometry.ambientLeviCivita
        (fun s => (c.segment.phaseRepresentative s).1)
        (c.segment.fieldRepresentative (fun s => P s x)) (Icc 0 b) t 0)
    (W : c.admissibleFields) :
    ∃ δ > (0 : ℝ), ∃ d : Euclidean m,
      HasDerivWithinAt
        (clampCoordinates c.segment (fun t => (P t).symm (W.val.val t))) d (Icc 0 δ) 0 := by
  let γ := c.segment
  let C := D.geometry.ambientLeviCivita
  let V := W.val.val
  have hreg : IsPiecewiseRegular 1 γ V := W.val.property
  obtain ⟨Q, hQ⟩ := hreg
  let j : Fin (Q.interiorNodes + 1) := 0
  let δ := Q.node j.succ
  have hfirst : Q.node j.castSucc = 0 := Q.first
  have hδ : 0 < δ := hfirst ▸ Q.strictMono (Fin.castSucc_lt_succ (i := j))
  have he : Q.piece j = Icc 0 δ := by simp only [Partition.piece, hfirst, δ]
  have hsub : Icc 0 δ ⊆ Icc 0 b := he ▸ Q.piece_subset j
  have ht : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hu := uniqueDiffOn_Icc hδ 0 ht
  have hs := piece_smooth γ Q j
  rw [hfirst] at hs
  have hz : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hc := FirstVariation.variation_coordinateC1On_slice hs hz
  have hcont := FirstVariation.variation_continuousOn_slice hs hz
  have hv := fieldRegular_c1 le_rfl (hQ j)
  rw [he] at hv
  obtain ⟨d, hd⟩ := CurveCovariantDerivative.exists_covariantDerivative C ht hc hcont hv
  let p (s : ℝ) := projIcc 0 b γ.ordered.le s
  refine ⟨δ, hδ, (P (p 0)).symm d, hasDerivWithinAt_pi.mpr fun k => ?_⟩
  have hp := SecondVariation.hasCovariantDerivativeWithinAt_mono C
    (hpar (Pi.single k 1) 0 (hsub ht)) hsub
  have hpair := ParallelTransport.metric_pairing_deriv C h D.geometry.isAmbientLeviCivita.2 ht hu hd hp
  have hform (s : ℝ) (hs : s ∈ Icc 0 δ) :
      pairing h (baseCurve γ s) (extendField γ V s)
        (γ.fieldRepresentative (fun t => P t (Pi.single k 1)) s) =
      (clampCoordinates γ (fun t => (P t).symm (V t)) s) k := by
    rw [extendField, ite_eq_left (show 0 ≤ s ∧ s ≤ b from hsub hs)]
    change pairing h (γ.phase (p s)).1 (V (p s)) (P (p s) (Pi.single k 1)) =
      (P (p s)).symm (V (p s)) k
    rw [← (P (p s)).apply_symm_apply (V (p s)), hiso, dot_single, LinearEquiv.symm_apply_apply]
  have hval : pairing h (baseCurve γ 0) d
      (γ.fieldRepresentative (fun t => P t (Pi.single k 1)) 0) = ((P (p 0)).symm d) k := by
    change pairing h (γ.phase (p 0)).1 d (P (p 0) (Pi.single k 1)) = _
    rw [← (P (p 0)).apply_symm_apply d, hiso, dot_single, LinearEquiv.symm_apply_apply]
  change HasDerivWithinAt (fun s => pairing h (baseCurve γ s) (extendField γ V s)
      (γ.fieldRepresentative (fun t => P t (Pi.single k 1)) s))
      (pairing h (baseCurve γ 0) d (γ.fieldRepresentative (fun t => P t (Pi.single k 1)) 0) +
        pairing h (baseCurve γ 0) (extendField γ V 0) 0) (Icc 0 δ) 0 at hpair
  rw [LinearMap.BilinForm.zero_right, add_zero, hval] at hpair
  exact hpair.congr (fun s hs => (hform s hs).symm) (hform 0 ht).symm

theorem focalEndpoint : FocalEndpoint.{u} := by
  classical
  intro n m M N _ _ S T f g h D b c P i E K pr nr A B hiso haxis hpar hinit hder hbij hnf W
  letI : AddCommGroup (TangentSpace T (f c.point)) :=
    Submodule.addCommGroup (pointDerivations (germEvaluation T (f c.point)))
  letI : AddCommGroup (TangentSpace S c.point) :=
    Submodule.addCommGroup (pointDerivations (germEvaluation S c.point))
  let γ := c.segment
  let A₀ : E →L[ℝ] E := (A γ.left).toContinuousLinearMap
  let B₀ : E →L[ℝ] E := (B γ.left).toContinuousLinearMap
  let H : E →L[ℝ] E := 1 - A₀
  have hsplit (x : E) : A₀ x + H x = x := by simp [H, add_sub_cancel]
  have hA (x : E) : K (A₀ x).val = D.immersion.differential c.point (pr (K x.val)) :=
    (hinit x).1
  have hB (x : E) : K (B₀ x).val =
      -(D.immersion.differential c.point (D.geometry.shape c.point c.normal (pr (K x.val)))) +
        (nr (K x.val)).val := (hinit x).2
  have hApr (x : E) : pr (K (A₀ x).val) = pr (K x.val) := by
    rw [hA, projection_image c]
  have hBpr (x : E) : pr (K (B₀ x).val) = -D.geometry.shape c.point c.normal (pr (K x.val)) := by
    rw [hB, map_add, map_neg, projection_image c, projection_normal c, add_zero]
  have hAA (x : E) : A₀ (A₀ x) = A₀ x := by
    apply Subtype.ext
    apply K.injective
    rw [hA (A₀ x), hApr, hA x]
  have hAH (x : E) : A₀ (H x) = 0 := by
    change A₀ (x - A₀ x) = 0
    rw [map_sub, hAA, sub_self]
  have hHA (x : E) : H (A₀ x) = 0 := by
    change A₀ x - A₀ (A₀ x) = 0
    rw [hAA, sub_self]
  have hHB (x : E) : H (B₀ x) = H x := by
    apply Subtype.ext
    apply K.injective
    change K ((B₀ x).val - (A₀ (B₀ x)).val) = K (x.val - (A₀ x).val)
    rw [map_sub, map_sub, hA (B₀ x), hBpr, hB, hA x, map_neg]
    have hd := projection_split c (K x.val)
    change D.immersion.differential c.point (pr (K x.val)) + (nr (K x.val)).val = K x.val at hd
    calc
      _ = (nr (K x.val)).val := by abel
      _ = _ := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hd)
  let J := {t : Icc (0 : ℝ) b // 0 < t.val}
  let r (t : J) := t.val.val
  let l : Filter J := comap r (𝓝 0)
  have hr : Tendsto r l (𝓝 0) := tendsto_comap
  have hI (t : J) : r t ∈ Icc 0 b := t.val.property
  have hpos (t : J) : 0 < r t := t.property
  have hrI : Tendsto r l (𝓝[Icc 0 b] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hI⟩
  have hrI' : Tendsto r l (𝓝[Icc 0 b \ {0}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall fun t => ⟨hI t, (hpos t).ne'⟩⟩
  have hW := (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c W.val.val).mp W.property
  let w (t : Icc (0 : ℝ) b) : E := ⟨(P t).symm (W.val.val t), by
    change (P t).symm (W.val.val t) i = 0
    rw [← dot_single ((P t).symm (W.val.val t)) i, ← hiso t, LinearEquiv.apply_symm_apply, haxis]
    exact (h.symmetric _ _ _).trans (hW.1 t)⟩
  let w₀ := w γ.left
  obtain ⟨x, hx⟩ := hW.2
  have hwK : K w₀.val = c.initialValue W.val.val := by
    change c.initialFiber (P γ.left ((P γ.left).symm _)) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hwpr : pr (K w₀.val) = c.initialProjection W.val.val := by rw [hwK]; rfl
  have hwL : A₀ w₀ = w₀ := by
    apply Subtype.ext
    apply K.injective
    rw [hA, hwK, ← hx, projection_image c]
  have hwH : H w₀ = 0 := by
    change w₀ - A₀ w₀ = 0
    rw [hwL, sub_self]
  let R : Euclidean m →L[ℝ] E := E.subtype.leftInverse.toContinuousLinearMap
  have hR (v : E) : R v.val = v := LinearMap.leftInverse_apply_of_inj E.ker_subtype v
  let p (t : ℝ) := projIcc 0 b γ.ordered.le t
  have hp (t : Icc (0 : ℝ) b) : p t.val = t := projIcc_of_mem γ.ordered.le t.property
  have hp0 : p 0 = γ.left := hp γ.left
  let Aw (v : E) (t : ℝ) := A (p t) v
  have hAd (v : E) : HasDerivWithinAt (Aw v) (B₀ v) (Icc 0 b) 0 := by
    have hd := R.hasFDerivAt.comp_hasDerivWithinAt 0 (hder v γ.left).1
    change HasDerivWithinAt (fun t => R (Aw v t).val) (R (B₀ v).val) (Icc 0 b) 0 at hd
    simpa only [hR] using hd
  have hAt (v : E) : Tendsto (fun t : J => A t.val v) l (𝓝 (A₀ v)) := by
    have hd := (hAd v).continuousWithinAt.tendsto.comp hrI
    have heq : (Aw v ∘ r) = fun t : J => A t.val v :=
      funext fun t => congrArg (fun s => A s v) (hp t.val)
    rwa [heq, show Aw v 0 = A₀ v from congrArg (fun s => A s v) hp0] at hd
  have hBt (v : E) : Tendsto (fun t : J => B t.val v) l (𝓝 (B₀ v)) := by
    have hd := R.hasFDerivAt.comp_hasDerivWithinAt 0 (hder v γ.left).2
    have ht := hd.continuousWithinAt.tendsto.comp hrI
    have heq (t : J) : R (clampCoordinates γ (fun s => (B s v).val) (r t)) = B t.val v := by
      rw [show r t = t.val.val from rfl, clamp_at, hR]
    change Tendsto (fun t : J => R (clampCoordinates γ (fun s => (B s v).val) (r t))) l
      (𝓝 (R (clampCoordinates γ (fun s => (B s v).val) γ.left.val))) at ht
    rw [clamp_at, hR] at ht
    exact ht.congr' (Eventually.of_forall heq)
  have hHL (v : E) : Tendsto (fun t : J => (r t)⁻¹ • H (A t.val v)) l (𝓝 (H v)) := by
    have hd := H.hasFDerivAt.comp_hasDerivWithinAt 0 (hAd v)
    have hzero : (H ∘ Aw v) 0 = 0 := by
      change H (A (p 0) v) = 0
      rw [hp0]
      exact hHA v
    have ht := slope_limit hrI' hd hzero
    have heq (t : J) : (r t)⁻¹ • (H ∘ Aw v) (r t) = (r t)⁻¹ • H (A t.val v) := by
      change (r t)⁻¹ • H (A (p t.val.val) v) = _
      rw [hp]
    simpa only [hHB] using ht.congr' (Eventually.of_forall heq)
  obtain ⟨δ, hδ, d, hd⟩ := coordinate_right_derivative c P hiso hpar W
  have hrδ : Tendsto r l (𝓝[Icc 0 δ \ {0}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hr, ?_⟩
    filter_upwards [hr.eventually (gt_mem_nhds hδ)] with t ht
    exact ⟨⟨(hpos t).le, ht.le⟩, (hpos t).ne'⟩
  let wReal (t : ℝ) := w (p t)
  have hwd : HasDerivWithinAt wReal (R d) (Icc 0 δ) 0 := by
    have hz := R.hasFDerivAt.comp_hasDerivWithinAt 0 hd
    change HasDerivWithinAt (fun t => R (wReal t).val) (R d) (Icc 0 δ) 0 at hz
    simpa only [hR] using hz
  have hwReal0 : wReal 0 = w₀ := congrArg w hp0
  have hwRealAt (t : J) : wReal (r t) = w t.val := congrArg w (hp t.val)
  have hwt : Tendsto (fun t : J => w t.val) l (𝓝 w₀) := by
    have ht := hwd.continuousWithinAt.tendsto.comp (hrδ.mono_right (nhdsWithin_mono _ sdiff_subset))
    rw [hwReal0] at ht
    exact ht.congr' (Eventually.of_forall hwRealAt)
  have hwHt : Tendsto (fun t : J => (r t)⁻¹ • H (w t.val)) l (𝓝 (H (R d))) := by
    have hh := H.hasFDerivAt.comp_hasDerivWithinAt 0 hwd
    have h0 : (H ∘ wReal) 0 = 0 := (congrArg H hwReal0).trans hwH
    have ht := slope_limit hrδ hh h0
    exact ht.congr' (Eventually.of_forall fun t => congrArg (fun z => (r t)⁻¹ • H z) (hwRealAt t))
  let e (t : J) := LinearEquiv.ofBijective (A t.val) ((hbij t.val t.property).mpr (hnf t.val t.property))
  let F (t : J) := (e t).symm (w t.val)
  have hF (t : J) : A t.val (F t) = w t.val := (e t).apply_symm_apply _
  have hFactorL (v : E) : Tendsto (fun t : J => A₀ (A t.val v)) l (𝓝 (A₀ v)) := by
    have ht := A₀.continuous.continuousAt.tendsto.comp (hAt v)
    change Tendsto (fun t : J => A₀ (A t.val v)) l (𝓝 (A₀ (A₀ v))) at ht
    rwa [hAA] at ht
  have hFieldL : Tendsto (fun t : J => A₀ (w t.val)) l (𝓝 w₀) := by
    have ht := A₀.continuous.continuousAt.tendsto.comp hwt
    change Tendsto (fun t : J => A₀ (w t.val)) l (𝓝 (A₀ w₀)) at ht
    rwa [hwL] at ht
  have hF₀ : Tendsto F l (𝓝 (w₀ + H (R d))) :=
    factor_limit (r := r) (A := fun t => (A t.val).toContinuousLinearMap)
      (w := fun t => w t.val) hsplit hFactorL hHL hFieldL hwHt hF
  have hbound : ∃ C : ℝ, ∀ᶠ t in l, ‖F t‖ ≤ C := by
    refine ⟨‖w₀ + H (R d)‖ + 1, ?_⟩
    exact (hF₀.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ ht => ht.le
  have hproj : A₀ (w₀ + H (R d)) = w₀ := by rw [map_add, hwL, hAH, add_zero]
  have hLA : Tendsto (fun t : J => (A₀ (F t)).val) l (𝓝 w₀.val) := by
    have ht := (E.subtypeL.comp A₀).continuous.continuousAt.tendsto.comp hF₀
    simpa only [Function.comp_def, comp_apply, Submodule.subtypeL_apply, hproj] using ht
  have hBop : Tendsto (fun t : J => (B t.val).toContinuousLinearMap) l (𝓝 B₀) :=
    operator_limit hBt
  have hLB : Tendsto (fun t : J => (B t.val (F t)).val) l (𝓝 (B₀ (w₀ + H (R d))).val) :=
    E.subtypeL.continuous.continuousAt.tendsto.comp (apply_limit hBop hF₀)
  have hLW : Tendsto (fun t : J => (A t.val (F t)).val) l (𝓝 w₀.val) := by
    have ht : Tendsto (fun t : J => (w t.val).val) l (𝓝 w₀.val) :=
      E.subtypeL.continuous.continuousAt.tendsto.comp hwt
    simpa only [hF] using ht
  have hval : dot w₀.val (B₀ (w₀ + H (R d))).val =
      -pairing g c.point (D.geometry.shape c.point c.normal (c.initialProjection W.val.val))
        (c.initialProjection W.val.val) := by
    rw [← hiso γ.left, ← initial_isometry c]
    change pairing h (f c.point) (K w₀.val) (K (B₀ (w₀ + H (R d))).val) = _
    have hsym : pairing h (f c.point) (K w₀.val) (K (B₀ (w₀ + H (R d))).val) =
        pairing h (f c.point) (K (B₀ (w₀ + H (R d))).val) (K w₀.val) := h.symmetric _ _ _
    rw [hsym, hwK, ← hx, pairing_projection c, hBpr]
    have hn : pr (K (H (R d)).val) = 0 := by
      change pr (K ((R d).val - (A₀ (R d)).val)) = 0
      rw [map_sub, map_sub, hApr, sub_self]
    rw [Submodule.coe_add, map_add, map_add, hn, add_zero, hwpr]
    have heq : c.initialProjection W.val.val = x := by
      change pr (c.initialValue W.val.val) = x
      rw [← hx, projection_image c]
    rw [← heq]
    exact pairing_neg_left g c.point _ _
  have hboundary := dot_limit hLW hLB
  rw [hval] at hboundary
  refine ⟨F, ?_, hbound, hLA, hboundary⟩
  intro t
  rw [hF]
  exact (P t.val).apply_symm_apply _

end Geo0702.Focal.FocalEndpoint
