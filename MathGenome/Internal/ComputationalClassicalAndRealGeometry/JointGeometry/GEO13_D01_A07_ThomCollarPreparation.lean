import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A07_ThomCollarPreparation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeSmoothing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransverseHomotopy
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Examples.SpheresAndTori
import Batteries.Tactic.OpenPrivate

open Set Function Filter Topology
open scoped unitInterval ContDiff Matrix.Norms.Elementwise
open SmoothManifolds (ModelKind productChart_source productChart_val maximalExtension_isContDiffAtlas maximalExtension_isMaximal
  subset_maximalExtension manifoldContDiffAt_iff_oneChart)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.FrameData
open SmoothManifolds.MapClassData SmoothManifolds.BoundaryData
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.EuclideanTubularData (NormalTotal normalAddition)
open _root_.Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)

namespace JointGeometry.ThomNullbordism

open JointGeometry.ThomNullbordism.Specs JointGeometry.PTCollapse.Specs JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open UniversalBundle RelativeSmoothing RelativeTransverse

open private innerImage innerImage_open from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse_Closed

private theorem cubePoint_pointInCube {q : ℕ} {L : ℝ} (hL : 0 < L)
    {y : Fin q → ℝ} (hy : ∀ i, |y i| ≤ L) :
    cubePoint L (pointInCube L y) = y := by
  funext i
  obtain ⟨h₀, h₁⟩ := abs_le.mp (hy i)
  have h : (y i / L + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    have hl : -1 ≤ y i / L := (le_div_iff₀ hL).mpr (by simpa using h₀)
    have hr : y i / L ≤ 1 := (div_le_iff₀ hL).mpr (by simpa using h₁)
    constructor <;> linarith
  simp only [cubePoint, pointInCube, Set.projIcc_of_mem zero_le_one h]
  field_simp
  ring
private theorem continuous_pointInCube {q : ℕ} (L : ℝ) :
    Continuous (pointInCube (q := q) L) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun y : Fin q → ℝ => y i) := continuous_apply i
  exact continuous_projIcc.comp (((hc.div_const L).add_const 1).div_const 2)

private theorem pointInCube_mem_boundary {q : ℕ} {L : ℝ} (hL : 0 < L)
    {y : Fin q → ℝ} (hy : ¬ ∀ i, |y i| < L) :
    pointInCube L y ∈ Cube.boundary (Fin q) := by
  push Not at hy
  obtain ⟨i, hi⟩ := hy
  refine ⟨i, ?_⟩
  rcases le_abs.mp hi with h | h
  · right
    change Set.projIcc 0 1 zero_le_one ((y i / L + 1) / 2) = 1
    apply Set.projIcc_of_right_le
    have h' : 1 ≤ y i / L := (le_div_iff₀ hL).mpr (by simpa using h)
    linarith
  · left
    change Set.projIcc 0 1 zero_le_one ((y i / L + 1) / 2) = 0
    apply Set.projIcc_of_le_left
    have h' : y i / L ≤ -1 := (div_le_iff₀ hL).mpr (by linarith)
    linarith

private theorem exists_smoothing_regions {X : Type} [TopologicalSpace X] [NormalSpace X]
    {n N : ℕ} (H : C(X, FiniteThom n (Fin N))) {O A F : Set X}
    (hO : IsOpen O) (hA : IsOpen A) (hF : IsClosed F)
    (hzeros : H ⁻¹' zeroSection n N ⊆ O)
    (hfixed : (H ⁻¹' zeroSection n N) ∩ F ⊆ A) :
    ∃ V U : Set X, IsOpen V ∧ IsOpen U ∧ H ⁻¹' zeroSection n N ⊆ V ∧
      closure V ⊆ U ∧ U ⊆ O ∧ U ⊆ {x | H x ≠ basepoint onSphere} ∧
      F ∩ closure V ⊆ A := by
  let : T1Space (FiniteThom n (Fin N)) :=
    (RelativeSmoothing.coordinates_isClosedEmbedding n N).isEmbedding.t1Space
  let W := (O ∩ {x | H x ≠ basepoint onSphere}) ∩ (A ∪ Fᶜ)
  have hW : IsOpen W := (hO.inter
    (isClosed_singleton.preimage H.continuous).isOpen_compl).inter (hA.union hF.isOpen_compl)
  have hZW : H ⁻¹' zeroSection n N ⊆ W := by
    intro x hx
    refine ⟨⟨hzeros hx, ?_⟩, ?_⟩
    · intro he
      exact RelativeSmoothing.basepoint_not_mem_zeroSection n N (he ▸ hx)
    · by_cases h : x ∈ F
      · exact Or.inl (hfixed ⟨hx, h⟩)
      · exact Or.inr h
  obtain ⟨V, hV, hZV, hc⟩ := normal_exists_closure_subset
    ((RelativeSmoothing.isClosed_zeroSection n N).preimage H.continuous) hW hZW
  refine ⟨V, W, hV, hW, hZV, hc, fun _ h => h.1.1, fun _ h => h.1.2, ?_⟩
  intro x hx
  exact (hc hx.2).2.resolve_right (fun hxF => hxF hx.1)


private theorem carrier_in_openTubeImage {d n : ℕ} {E : Embedded d n}
    (U : Placement E) : E.carrier ⊆ openTubeImage U := by
  intro y hy
  let p : E.carrier := ⟨y, hy⟩
  refine ⟨SmoothManifolds.EuclideanTubularData.normalZero E.manifold Subtype.val p, ?_, ?_⟩
  · change squaredLength (0 : Euclidean (d + n)) < U.radius ^ 2
    simpa [squaredLength] using (sq_pos_of_pos U.radius_pos)
  · change y = y + 0
    simp

private theorem openTubeImage_isOpen {d n : ℕ} {E : Embedded d n} (U : Placement E) :
    IsOpen (openTubeImage U) := innerImage_open U

private theorem openTubeImage_inside {d n : ℕ} {E : Embedded d n} (U : Placement E)
    {y : Euclidean (d + n)} (hy : y ∈ openTubeImage U) :
    ∀ i, |y i| < U.extent := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact U.inside z hz.le

private theorem extended_endpoint_zero_iff {d n N : ℕ} {E : Embedded d n}
    (U : Placement E) (g : CubicalLoop (d + n) (finiteThomStage n N))
    (hg : ∀ x, g x ∈ zeroSection n N ↔ cubePoint U.extent x ∈ E.carrier)
    (y : Euclidean (d + n)) :
    g (pointInCube U.extent y) ∈ zeroSection n N ↔ y ∈ E.carrier := by
  classical
  by_cases hy : ∀ i, |y i| < U.extent
  · rw [hg, cubePoint_pointInCube U.extent_pos (fun i => (hy i).le)]
  · constructor
    · intro hz
      have he := g.property _ (pointInCube_mem_boundary U.extent_pos hy)
      change g (pointInCube U.extent y) = basepoint onSphere at he
      rw [he] at hz
      exact (basepoint_not_mem_zeroSection n N hz).elim
    · intro h
      exact (hy (openTubeImage_inside U (carrier_in_openTubeImage U h))).elim

private noncomputable def extendHomotopy {q n N : ℕ} (L : ℝ)
    (H : C(I × (Fin q → I), finiteThomStage n N)) :
    C(ℝ × Euclidean q, FiniteThom n (Fin N)) :=
  H.comp ⟨fun p => (Set.projIcc 0 1 zero_le_one |p.1|, pointInCube L p.2),
    (continuous_projIcc.comp continuous_fst.abs).prodMk
      ((continuous_pointInCube L).comp continuous_snd)⟩

section BallSmoothing

open Metric
open scoped Manifold

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def ballProjection {R : ℝ} (hR : 0 < R) (x : X) :
    closedBall (0 : X) R :=
  ⟨(R / max R ‖x‖) • x, by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR.le (hR.trans_le (le_max_left _ _)).le)]
    have hd : 0 < max R ‖x‖ := hR.trans_le (le_max_left _ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le⟩

private theorem ballProjection_continuous {R : ℝ} (hR : 0 < R) :
    Continuous (ballProjection (X := X) hR) := by
  apply Continuous.subtype_mk
  exact (continuous_const.div (continuous_const.max continuous_norm)
    (fun x => (hR.trans_le (le_max_left _ _)).ne')).smul continuous_id

private theorem ballProjection_of_mem {R : ℝ} (hR : 0 < R) {x : X}
    (hx : x ∈ closedBall (0 : X) R) : (ballProjection hR x).val = x := by
  rw [mem_closedBall, dist_zero_right] at hx
  change (R / max R ‖x‖) • x = x
  rw [max_eq_left hx, div_self hR.ne', one_smul]

private noncomputable def ballModel {R : ℝ} (hR : 0 < R) :
    ModelWithCorners ℝ X (closedBall (0 : X) R) := by
  let e : PartialEquiv (closedBall (0 : X) R) X :=
    { toFun := Subtype.val
      invFun := ballProjection hR
      source := univ
      target := closedBall 0 R
      map_source' := fun {x} _ => x.property
      map_target' := fun {_} _ => mem_univ _
      left_inv' := fun {x} _ => Subtype.ext (ballProjection_of_mem hR x.property)
      right_inv' := fun {_} hx => ballProjection_of_mem hR hx }
  exact ModelWithCorners.ofConvexRange e rfl (convex_closedBall 0 R)
    continuous_subtype_val (ballProjection_continuous hR)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self hR)⟩

private theorem smoothOn_ballModel_iff {R : ℝ} (hR : 0 < R)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : closedBall (0 : X) R → Y) (V : Set (closedBall (0 : X) R)) :
    ContMDiffOn (ballModel (X := X) hR) 𝓘(ℝ, Y) ∞ f V ↔
    ContDiffOn ℝ ∞ (f ∘ ballProjection hR)
      ((ballProjection (X := X) hR) ⁻¹' V ∩ closedBall (0 : X) R) := by
  have hr : range (ballModel (X := X) hR) = closedBall (0 : X) R :=
    Subtype.range_coe
  have hchart (x : closedBall (0 : X) R) :
      extChartAt (ballModel hR) x = (ballModel hR).toPartialEquiv := by
    simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq]
  have hs (x : closedBall (0 : X) R) :
      ContMDiffWithinAt (ballModel (X := X) hR) 𝓘(ℝ, Y) ∞ f V x ↔
        ContDiffWithinAt ℝ ∞ (f ∘ ballProjection hR)
          (ballProjection (X := X) hR ⁻¹' V ∩ closedBall (0 : X) R) x.val := by
    rw [contMDiffWithinAt_iff_source, hchart, hr, contMDiffWithinAt_iff_contDiffWithinAt]
    rfl
  constructor
  · intro hf x hx
    have e : ballProjection hR x = (⟨x, hx.2⟩ : closedBall (0 : X) R) :=
      Subtype.ext (ballProjection_of_mem hR hx.2)
    exact (hs ⟨x, hx.2⟩).mp (hf ⟨x, hx.2⟩ (e ▸ hx.1))
  · intro hf x hx
    apply (hs x).mpr
    apply hf x.val
    refine ⟨?_, x.property⟩
    change ballProjection hR x.val ∈ V
    rw [show ballProjection hR x.val = x from Subtype.ext (ballProjection_of_mem hR x.property)]
    exact hx


private theorem ballProjection_on_sphere {R : ℝ} (hR : 0 < R) {x : X}
    (hx : x ∉ ball (0 : X) R) : (ballProjection hR x).val ∉ ball (0 : X) R := by
  rw [mem_ball, dist_zero_right, not_lt] at hx
  rw [mem_ball, dist_zero_right]
  change ¬ ‖(R / max R ‖x‖) • x‖ < R
  have hn : 0 < ‖x‖ := hR.trans_le hx
  rw [max_eq_right hx, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hR.le hn.le), div_mul_cancel₀ _ hn.ne']
  exact lt_irrefl _

/-- Apply relative smoothing in a compact Euclidean model and recover the
ordinary Euclidean extensions on its interior. -/
private theorem smoothThom_in_ball [FiniteDimensional ℝ X] {n N : ℕ}
    (f : C(X, FiniteThom n (Fin N))) {R : ℝ} (hR : 0 < R) {O A F : Set X}
    (hO : IsOpen O) (hA : IsOpen A) (hF : IsClosed F)
    (hOR : O ⊆ ball (0 : X) R)
    (hfR : ∀ x ∉ ball (0 : X) R, f x = basepoint onSphere)
    (hzeros : f ⁻¹' zeroSection n N ⊆ O)
    (hfixed : (f ⁻¹' zeroSection n N) ∩ F ⊆ A)
    (hsm : ContDiffOn ℝ ∞ (coordinates ∘ f) A) :
    ∃ (g : C(X, FiniteThom n (Fin N))) (V : Set X),
      IsOpen V ∧ V ⊆ O ∧ g ⁻¹' zeroSection n N ⊆ V ∧
      (∀ x ∈ V, g x ≠ basepoint onSphere) ∧
      ContDiffOn ℝ ∞ (coordinates ∘ g) V ∧ EqOn g f (F ∪ Oᶜ) := by
  obtain ⟨V, U, hV, hU, hzV, hcVU, hUO, hUbp, hFA⟩ :=
    exists_smoothing_regions (H := f) hO hA hF hzeros hfixed
  let D := closedBall (0 : X) R
  let j : C(D, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let p : C(X, D) := ⟨ballProjection hR, ballProjection_continuous hR⟩
  let fD := f.comp j
  let r := ballModel (X := X) hR
  have hvO : V ⊆ O := subset_closure.trans (hcVU.trans hUO)
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hpa {x : X} (hx : x ∈ D) : j (p x) = x := ballProjection_of_mem hR hx
  have hsmD : smoothOn r (coordinates ∘ fD) (j ⁻¹' A) := by
    apply (smoothOn_ballModel_iff hR _ _).mpr
    intro x hx
    have hs : (ballProjection hR ⁻¹' (j ⁻¹' A) ∩ closedBall (0 : X) R) ⊆ A := by
      rintro y ⟨hy, hyD⟩
      change j (p y) ∈ A at hy
      rwa [hpa hyD] at hy
    exact ((hsm.mono hs) x hx).congr
      (fun y hy => congrArg (coordinates ∘ f) (hpa hy.2))
      (congrArg (coordinates ∘ f) (hpa hx.2))
  have hclosure : closure (j ⁻¹' V) ⊆ j ⁻¹' closure V :=
    closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage j.continuous)
  obtain ⟨gD, hh, hgsm, _, hgbp, hgz⟩ :=
    relativeSmoothing n N X D D r fD (j ⁻¹' V) (j ⁻¹' U) (j ⁻¹' A) (j ⁻¹' F) 1
      (hV.preimage j.continuous) (hU.preimage j.continuous)
      (hA.preimage j.continuous) (hF.preimage j.continuous)
      (fun _ hx => hzV hx) (hclosure.trans (preimage_mono hcVU))
      (fun _ hx => hUbp hx) (fun _ hx => hFA ⟨hx.1, hclosure hx.2⟩)
      hsmD zero_lt_one
  let g := gD.comp p
  have hsame (x : D) (hx : j x ∈ F ∨ j x ∉ U) : gD x = fD x := by
    simpa only [ContinuousMap.HomotopyWith.apply_one] using
      hh.eq_fst 1 (show x ∈ (j ⁻¹' U)ᶜ ∪ j ⁻¹' F from hx.symm)
  have houtside (x : X) (hx : x ∉ ball (0 : X) R) : g x = basepoint onSphere := by
    have hp := ballProjection_on_sphere hR hx
    exact (hsame (p x) (Or.inr fun h => hp (hOR (hUO h)))).trans (hfR _ hp)
  refine ⟨g, V, hV, hvO, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hrx : x ∈ ball (0 : X) R
    · change gD (p x) ∈ zeroSection n N at hx
      have h := hgz 1 (p x) (by simpa only [ContinuousMap.HomotopyWith.apply_one] using hx)
      change j (p x) ∈ V at h
      simpa only [hpa (ball_subset_closedBall hrx)] using h
    · exact (basepoint_not_mem_zeroSection n N (houtside x hrx ▸ hx)).elim
  · intro x hx
    have hpU : j (p x) ∈ U := by
      rw [hpa (ball_subset_closedBall (hOR (hvO hx)))]
      exact hcVU (subset_closure hx)
    change gD (p x) ≠ basepoint onSphere
    simpa only [ContinuousMap.HomotopyWith.apply_one] using hgbp 1 (p x) hpU
  · apply ((smoothOn_ballModel_iff hR _ _).mp hgsm).mono
    intro x hx
    have hd := ball_subset_closedBall (hOR (hvO hx))
    exact ⟨show j (p x) ∈ V by rwa [hpa hd], hd⟩
  · intro x hx
    by_cases hrx : x ∈ ball (0 : X) R
    · have hd := ball_subset_closedBall hrx
      have hs : j (p x) ∈ F ∨ j (p x) ∉ U := by
        rw [hpa hd]
        exact hx.imp_right fun ho hu => ho (hUO hu)
      exact (hsame (p x) hs).trans (congrArg f (hpa hd))
    · exact (houtside x hrx).trans (hfR x hrx).symm

end BallSmoothing


private def spatialCube (q : ℕ) (L : ℝ) : Set (Euclidean q) :=
  {y | ∀ i, |y i| < L}

private theorem spatialCube_open (q : ℕ) (L : ℝ) : IsOpen (spatialCube q L) := by
  rw [show spatialCube q L = ⋂ i : Fin q, {y : Euclidean q | |y i| < L} by
    ext y
    simp [spatialCube]]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt ((continuous_apply i).abs) continuous_const)

private def fixedTimes : Set ℝ := {t | |t| ≤ 1 / 4} ∪ {t | 3 / 4 ≤ |t|}

private theorem fixedTimes_closed : IsClosed fixedTimes :=
  (isClosed_le continuous_abs continuous_const).union (isClosed_le continuous_const continuous_abs)

private theorem extendHomotopy_initial {q n N : ℕ} {L : ℝ}
    {g : CubicalLoop q (finiteThomStage n N)}
    {H : C(I × (Fin q → I), finiteThomStage n N)}
    (h₀ : ∀ (t : I), (t : ℝ) ≤ 1 / 3 → ∀ x, H (t, x) = g x)
    {t : ℝ} (ht : |t| ≤ 1 / 3) (y : Euclidean q) :
    extendHomotopy L H (t, y) = g (pointInCube L y) := by
  refine h₀ (Set.projIcc 0 1 zero_le_one |t|) ?_ (pointInCube L y)
  rw [Set.projIcc_of_mem zero_le_one ⟨abs_nonneg t, ht.trans (by norm_num)⟩]
  exact ht

private theorem extendHomotopy_final {q n N : ℕ} {L : ℝ}
    {H : C(I × (Fin q → I), finiteThomStage n N)}
    (h₁ : ∀ (t : I), 2 / 3 ≤ (t : ℝ) → ∀ x, H (t, x) = (finiteThomStage n N).point)
    {t : ℝ} (ht : 2 / 3 ≤ |t|) (y : Euclidean q) :
    extendHomotopy L H (t, y) = basepoint onSphere := by
  refine h₁ (Set.projIcc 0 1 zero_le_one |t|) ?_ (pointInCube L y)
  change 2 / 3 ≤ (Set.projIcc 0 1 zero_le_one |t| : ℝ)
  by_cases ht' : |t| ≤ 1
  · rwa [Set.projIcc_of_mem zero_le_one ⟨abs_nonneg t, ht'⟩]
  · rw [Set.projIcc_of_right_le zero_le_one (le_of_not_ge ht')]
    norm_num

private theorem extendHomotopy_spatial {q n N : ℕ} {L : ℝ} (hL : 0 < L)
    {H : C(I × (Fin q → I), finiteThomStage n N)}
    (hside : ∀ (t : I) (x : Fin q → I), x ∈ Cube.boundary (Fin q) →
      H (t, x) = (finiteThomStage n N).point)
    {t : ℝ} {y : Euclidean q} (hy : y ∉ spatialCube q L) :
    extendHomotopy L H (t, y) = basepoint onSphere :=
  hside (Set.projIcc 0 1 zero_le_one |t|) _ (pointInCube_mem_boundary hL hy)

/-- Smooth the clamped homotopy in ordinary coordinates, keeping both
time collars and the complement of the open spatial cube fixed. -/
private theorem exists_smoothed_euclidean_homotopy {d n N : ℕ} {E : Embedded d n}
    (U : Placement E) (g : CubicalLoop (d + n) (finiteThomStage n N))
    (H : C(I × (Fin (d + n) → I), finiteThomStage n N))
    (h₀ : ∀ (t : I), (t : ℝ) ≤ 1 / 3 → ∀ x, H (t, x) = g x)
    (h₁ : ∀ (t : I), 2 / 3 ≤ (t : ℝ) → ∀ x, H (t, x) = (finiteThomStage n N).point)
    (hside : ∀ (t : I) (x : Fin (d + n) → I), x ∈ Cube.boundary (Fin (d + n)) →
      H (t, x) = (finiteThomStage n N).point)
    (hg : ∀ x, g x ∈ zeroSection n N ↔ cubePoint U.extent x ∈ E.carrier)
    (hsm : ContDiffOn ℝ ∞ (fun y => coordinates (g (pointInCube U.extent y))) (openTubeImage U)) :
    ∃ (K : C(ℝ × Euclidean (d + n), FiniteThom n (Fin N))) (V : Set (ℝ × Euclidean (d + n))),
      IsOpen V ∧ V ⊆ Prod.snd ⁻¹' spatialCube (d + n) U.extent ∧
      K ⁻¹' zeroSection n N ⊆ V ∧
      (∀ x ∈ V, K x ≠ basepoint onSphere) ∧
      ContDiffOn ℝ ∞ (coordinates ∘ K) V ∧
      (∀ t y, |t| ≤ 1 / 4 → K (t, y) = g (pointInCube U.extent y)) ∧
      (∀ t y, 3 / 4 ≤ |t| → K (t, y) = basepoint onSphere) ∧
      (∀ t y, y ∉ spatialCube (d + n) U.extent → K (t, y) = basepoint onSphere) := by
  let f := extendHomotopy U.extent H
  let O : Set (ℝ × Euclidean (d + n)) := {t : ℝ | |t| < 1} ×ˢ spatialCube (d + n) U.extent
  let A : Set (ℝ × Euclidean (d + n)) :=
    ({t : ℝ | |t| < 1 / 3} ×ˢ openTubeImage U) ∪ (Prod.fst ⁻¹' {t : ℝ | 2 / 3 < |t|})
  let F : Set (ℝ × Euclidean (d + n)) := Prod.fst ⁻¹' fixedTimes
  have hO : IsOpen O := (isOpen_lt continuous_abs continuous_const).prod (spatialCube_open _ _)
  have hAi : IsOpen ({t : ℝ | |t| < 1 / 3} ×ˢ openTubeImage U) :=
    (isOpen_lt continuous_abs continuous_const).prod (openTubeImage_isOpen U)
  have hAo : IsOpen (Prod.fst ⁻¹' {t : ℝ | 2 / 3 < |t|} :
      Set (ℝ × Euclidean (d + n))) :=
    (isOpen_lt continuous_const continuous_abs).preimage continuous_fst
  have hA : IsOpen A := hAi.union hAo
  have hF : IsClosed F := fixedTimes_closed.preimage continuous_fst
  have hb (x : ℝ × Euclidean (d + n)) (hx : x ∉ O) : f x = basepoint onSphere := by
    by_cases hy : x.2 ∈ spatialCube (d + n) U.extent
    · have ht : 1 ≤ |x.1| := not_lt.mp (fun hl => hx ⟨hl, hy⟩)
      exact extendHomotopy_final h₁ ((by norm_num : (2 : ℝ) / 3 ≤ 1).trans ht) x.2
    · exact extendHomotopy_spatial U.extent_pos hside hy
  have hz : f ⁻¹' zeroSection n N ⊆ O := by
    intro x hx
    by_contra hxO
    exact basepoint_not_mem_zeroSection n N (hb x hxO ▸ hx)
  have hfix : (f ⁻¹' zeroSection n N) ∩ F ⊆ A := by
    rintro ⟨t, y⟩ ⟨hz, ht | ht⟩
    · have ht' : |t| < 1 / 3 := lt_of_le_of_lt ht (by norm_num)
      have hgy : g (pointInCube U.extent y) ∈ zeroSection n N :=
        extendHomotopy_initial h₀ ht'.le y ▸ hz
      refine Or.inl ⟨ht', carrier_in_openTubeImage U ?_⟩
      exact (extended_endpoint_zero_iff U g hg y).mp hgy
    · exact Or.inr (lt_of_lt_of_le (by norm_num : (2 : ℝ) / 3 < 3 / 4) ht)
  have hsmA : ContDiffOn ℝ ∞ (coordinates ∘ f) A := by
    rintro ⟨t, y⟩ (hy | hy)
    · have hs := (hsm.contDiffAt ((openTubeImage_isOpen U).mem_nhds hy.2)).comp
        (t, y) contDiff_snd.contDiffAt
      refine (hs.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hAi.mem_nhds hy] with z hz
      exact congrArg coordinates (extendHomotopy_initial h₀ (le_of_lt hz.1) z.2)
    · refine ((contDiffAt_const (c := coordinates (basepoint onSphere : FiniteThom n (Fin N)))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hAo.mem_nhds hy] with z hz
      exact congrArg coordinates (extendHomotopy_final h₁ (le_of_lt hz) z.2)
  let R := max 1 U.extent + 1
  have hR : 0 < R := by
    have h := le_max_left (1 : ℝ) U.extent
    dsimp [R]
    linarith
  have hOR : O ⊆ Metric.ball 0 R := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    constructor
    · exact (lt_of_le_of_lt (le_of_lt ht) (by dsimp [R]; linarith [le_max_left (1 : ℝ) U.extent]))
    · have h := (pi_norm_le_iff_of_nonneg U.extent_pos.le).mpr
        (fun i => (Real.norm_eq_abs (y i)).symm ▸ (le_of_lt (hy i)))
      exact lt_of_le_of_lt h (by dsimp [R]; linarith [le_max_right (1 : ℝ) U.extent])
  obtain ⟨K, V, hV, hVO, hKV, hKbp, hKsm, hKfix⟩ :=
    smoothThom_in_ball f hR hO hA hF hOR (fun x hx => hb x (fun hxO => hx (hOR hxO)))
      hz hfix hsmA
  refine ⟨K, V, hV, fun x hx => (hVO hx).2, hKV, hKbp, hKsm, ?_, ?_, ?_⟩
  · intro t y ht
    exact (hKfix (show (t, y) ∈ F ∪ Oᶜ from Or.inl (Or.inl ht))).trans (extendHomotopy_initial h₀
      (ht.trans (by norm_num)) y)
  · intro t y ht
    exact (hKfix (show (t, y) ∈ F ∪ Oᶜ from Or.inl (Or.inr ht))).trans (extendHomotopy_final h₁
      ((by norm_num : (2 : ℝ) / 3 ≤ 3 / 4).trans ht) y)
  · intro t y hy
    exact (hKfix (show (t, y) ∈ F ∪ Oᶜ from Or.inr (fun h => hy h.2))).trans (extendHomotopy_spatial U.extent_pos hside hy)


section Cylinder

open SmoothManifolds.SphereTorusData SmoothManifolds.SphereTorus
open SmoothManifolds.ProductData SmoothManifolds.TransverseHomotopyData
open SmoothManifolds.TransverseHomotopy
open scoped BigOperators

private theorem compact_sphereModel (q : ℕ) : CompactSpace (Sphere q) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Euclidean (q + 1)) 1).of_isClosed_subset
  · exact isClosed_eq (continuous_squareSum (q + 1)) continuous_const
  · intro x hx
    change squareSum x = 1 at hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h := Finset.single_le_sum (f := fun j : Fin (q + 1) => (x j)^2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    change (x i)^2 ≤ squareSum x at h
    rw [hx] at h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith

private noncomputable def sphereModel (q : ℕ) : SmoothManifold q .euclidean (Sphere q) where
  topologicalManifold := ⟨inferInstance, inferInstance, _, (hemisphereAtlas_isContDiffAtlas q).1⟩
  smoothStructure := ⟨maximalExtension ⊤ (hemisphereAtlas q),
    maximalExtension_isMaximal (hemisphereAtlas_isContDiffAtlas q)⟩

private noncomputable def spatialChart (q : ℕ) : ModelChart q .euclidean (Sphere q) :=
  hemisphereChart 0 true

private theorem spatialChart_mem (q : ℕ) :
    spatialChart q ∈ (sphereModel q).smoothStructure.val :=
  subset_maximalExtension (hemisphereAtlas_isContDiffAtlas q)
    ⟨0, true, hemisphereChart_spec 0 true⟩

private def closedSpatialCube (q : ℕ) (L : ℝ) : Set (Euclidean q) :=
  {y | ∀ i, |y i| ≤ L}

private theorem closedSpatialCube_compact (q : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    IsCompact (closedSpatialCube q L) := by
  have he : closedSpatialCube q L = Metric.closedBall 0 L := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hL]
    simp only [Real.norm_eq_abs, closedSpatialCube, mem_ofPred_eq]
  rw [he]
  exact isCompact_closedBall _ _

private noncomputable def spatialScale (q : ℕ) (L : ℝ) : ℝ :=
  Real.sqrt (q * L^2) + 1

private theorem spatialScale_pos (q : ℕ) (L : ℝ) : 0 < spatialScale q L := by
  unfold spatialScale
  linarith [Real.sqrt_nonneg (q * L^2)]

private noncomputable def spatialToChart {q : ℕ} (L : ℝ) (y : Euclidean q) :
    ModelSpace q .euclidean :=
  ⟨(spatialScale q L)⁻¹ • y, mem_univ _⟩

private theorem spatialToChart_target {q : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {y : Euclidean q} (hy : y ∈ closedSpatialCube q L) :
    spatialToChart L y ∈ (spatialChart q).target := by
  change squareSum ((spatialScale q L)⁻¹ • y) < 1
  let R := spatialScale q L
  have hR : 0 < R := spatialScale_pos q L
  have hsq : squareSum y ≤ q * L^2 := by
    calc
      _ ≤ ∑ _ : Fin q, L^2 := by
        unfold squareSum
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : |y i| ≤ L := hy i
        have hh := mul_le_mul hi hi (abs_nonneg _) hL
        simpa only [← pow_two, sq_abs] using hh
      _ = _ := by simp
  have hs : q * L^2 < R^2 := by
    have h := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg q) (sq_nonneg L))
    have hn := Real.sqrt_nonneg (q * L^2)
    dsimp [R, spatialScale]
    nlinarith
  have hscale : squareSum (R⁻¹ • y) = squareSum y / R^2 := by
    unfold squareSum
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow, div_eq_mul_inv]
    rw [mul_comm]
  change squareSum (R⁻¹ • y) < 1
  rw [hscale, div_lt_iff₀ (sq_pos_of_pos hR), one_mul]
  exact hsq.trans_lt hs

private noncomputable def intoSpatialSphere {q : ℕ} (L : ℝ) (y : Euclidean q) : Sphere q :=
  (spatialChart q).symm (spatialToChart L y)

private theorem intoSpatialSphere_in_source {q : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {y : Euclidean q} (hy : y ∈ closedSpatialCube q L) :
    intoSpatialSphere L y ∈ (spatialChart q).source :=
  (spatialChart q).map_target (spatialToChart_target hL hy)

private theorem spatial_coord_intoSphere {q : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {y : Euclidean q} (hy : y ∈ closedSpatialCube q L) :
    spatialScale q L • ((spatialChart q) (intoSpatialSphere L y)).val = y := by
  unfold intoSpatialSphere
  rw [(spatialChart q).right_inv (spatialToChart_target hL hy)]
  change spatialScale q L • ((spatialScale q L)⁻¹ • y) = y
  rw [smul_smul, mul_inv_cancel₀ (spatialScale_pos q L).ne', one_smul]

private theorem intoSpatialSphere_continuousOn {q : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    ContinuousOn (intoSpatialSphere L) (closedSpatialCube q L) := by
  have hc : Continuous (spatialToChart (q := q) L) :=
    ((continuous_const : Continuous (fun _ : Euclidean q => (spatialScale q L)⁻¹)).smul
      (continuous_id : Continuous (id : Euclidean q → Euclidean q))).subtype_mk _
  apply (spatialChart q).symm.continuousOn.comp
  · exact hc.continuousOn
  · exact fun _ hy => spatialToChart_target hL hy

private theorem intoSpatialSphere_recover {q : ℕ} (L : ℝ) {p : Sphere q}
    (hp : p ∈ (spatialChart q).source) :
    intoSpatialSphere L (spatialScale q L • ((spatialChart q) p).val) = p := by
  have h : spatialToChart L (spatialScale q L • ((spatialChart q) p).val) = spatialChart q p := by
    apply Subtype.ext
    change (spatialScale q L)⁻¹ • (spatialScale q L • ((spatialChart q) p).val) = _
    rw [smul_smul, inv_mul_cancel₀ (spatialScale_pos q L).ne', one_smul]
  unfold intoSpatialSphere
  rw [h, (spatialChart q).left_inv hp]

private noncomputable def sphereCylinderMap {q n N : ℕ} (L : ℝ)
    (K : C(ℝ × Euclidean q, FiniteThom n (Fin N))) :
    I × Sphere q → FiniteThom n (Fin N) := by
  classical
  exact fun p => if p.2 ∈ (spatialChart q).source then
    K (p.1.val, spatialScale q L • ((spatialChart q) p.2).val)
  else basepoint onSphere

private theorem sphereCylinderMap_continuous {q n N : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (K : C(ℝ × Euclidean q, FiniteThom n (Fin N)))
    (hK : ∀ t y, y ∉ spatialCube q L → K (t, y) = basepoint onSphere) :
    Continuous (sphereCylinderMap L K) := by
  classical
  let c := spatialChart q
  let D := intoSpatialSphere L '' closedSpatialCube q L
  have hD : IsClosed D :=
    ((closedSpatialCube_compact q hL).image_of_continuousOn
      (intoSpatialSphere_continuousOn hL)).isClosed
  have hDs : D ⊆ c.source := by
    rintro p ⟨y, hy, rfl⟩
    exact intoSpatialSphere_in_source hL hy
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.2 ∈ c.source
  · have hc : ContinuousAt (fun x : I × Sphere q => (x.1.val, spatialScale q L • (c x.2).val)) p :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
        ((continuousAt_const : ContinuousAt (fun _ : I × Sphere q => spatialScale q L) p).smul
          (continuous_subtype_val.continuousAt.comp ((c.continuousAt hp).comp continuous_snd.continuousAt)))
    apply (K.continuous.continuousAt.comp hc).congr
    filter_upwards [(c.open_source.preimage continuous_snd).mem_nhds hp] with x hx
    simp [sphereCylinderMap, c, show x.2 ∈ (spatialChart q).source from hx]
  · apply (continuousAt_const (y := (basepoint onSphere : FiniteThom n (Fin N)))).congr
    have hn : p.2 ∉ D := fun h => hp (hDs h)
    filter_upwards [(hD.isOpen_compl.preimage continuous_snd).mem_nhds hn] with x hx
    symm
    by_cases hc : x.2 ∈ c.source
    · rw [sphereCylinderMap, ite_eq_left hc]
      apply hK
      intro hy
      apply hx
      exact ⟨_, fun i => (hy i).le, intoSpatialSphere_recover L hc⟩
    · exact ite_eq_right hc


private noncomputable def chartCylinderCoord {q : ℕ} (L : ℝ) (x : I × Sphere q) :
    ℝ × Euclidean q :=
  (x.1.val, spatialScale q L • ((spatialChart q) x.2).val)

private def cylinderPatch (q : ℕ) : Set (I × Sphere q) :=
  Prod.snd ⁻¹' (spatialChart q).source

private theorem cylinderPatch_open (q : ℕ) : IsOpen (cylinderPatch q) :=
  (spatialChart q).open_source.preimage continuous_snd

private theorem chartCylinderCoord_continuousOn {q : ℕ} (L : ℝ) :
    ContinuousOn (chartCylinderCoord (q := q) L) (cylinderPatch q) := by
  refine (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk ?_
  exact (continuous_const : Continuous fun _ : I × Sphere q => spatialScale q L).continuousOn.smul
    (continuous_subtype_val.continuousOn.comp
      ((spatialChart q).continuousOn.comp continuous_snd.continuousOn (fun _ hx => hx))
      (fun _ _ => mem_univ _))

private def sphereCylinderRegion {q : ℕ} (L : ℝ) (W : Set (ℝ × Euclidean q)) :
    Set (I × Sphere q) :=
  cylinderPatch q ∩ chartCylinderCoord L ⁻¹' W

private theorem sphereCylinderRegion_open {q : ℕ} {L : ℝ} {W : Set (ℝ × Euclidean q)}
    (hW : IsOpen W) : IsOpen (sphereCylinderRegion L W) :=
  (chartCylinderCoord_continuousOn L).isOpen_inter_preimage (cylinderPatch_open q) hW

private theorem sphereCylinderMap_on_patch {q n N : ℕ} {L : ℝ}
    {K : C(ℝ × Euclidean q, FiniteThom n (Fin N))} {x : I × Sphere q}
    (hx : x ∈ cylinderPatch q) :
    sphereCylinderMap L K x = K (chartCylinderCoord L x) := by
  classical
  unfold sphereCylinderMap
  exact ite_eq_left hx

private theorem cylinder_region_smooth {q n N : ℕ} {L : ℝ}
    (K : C(ℝ × Euclidean q, FiniteThom n (Fin N)))
    {W : Set (ℝ × Euclidean q)} (hW : IsOpen W)
    (hK : ContDiffOn ℝ ∞ (coordinates ∘ K) W)
    (C : ProductCoordinates 1 .halfSpace q .euclidean .halfSpace)
    (S : SmoothManifold (1 + q) .halfSpace (I × Sphere q))
    (hS : S.smoothStructure.val = maximalExtension ⊤
      (productAtlas C intervalManifold.smoothStructure.val (sphereModel q).smoothStructure.val))
    (SV : SmoothManifold (1 + q) .halfSpace (sphereCylinderRegion L W))
    (hSV : SV.smoothStructure.val = maximalExtension ⊤
      (openSubsetAtlas S.smoothStructure.val _ (sphereCylinderRegion_open hW))) :
    VectorSmooth SV.smoothStructure.val (fun x => coordinates (sphereCylinderMap L K x.val)) := by
  intro x
  obtain ⟨c, a, hc, hx, ha, he⟩ : ∃ (c : ModelChart 1 .halfSpace I) (a : Euclidean 1 → ℝ),
      c ∈ intervalManifold.smoothStructure.val ∧ x.val.1 ∈ c.source ∧
      ContDiff ℝ ∞ a ∧ ∀ t : I, a (c t).val = t.val := by
    by_cases ht : (x.val.1 : ℝ) < 1
    · exact ⟨intervalLeftChart, fun v => v 0, intervalLeftChart_mem _ rfl, ht,
        contDiff_apply ℝ _ 0, fun _ => rfl⟩
    · have ht' : 0 < (x.val.1 : ℝ) := by linarith
      refine ⟨intervalRightChart, fun v => 1 - v 0, intervalRightChart_mem _ rfl, ?_,
        contDiff_const.sub (contDiff_apply ℝ _ 0), ?_⟩
      · rwa [intervalRightChart_source]
      · intro t
        change 1 - (1 - t.val) = t.val
        ring
  let d := productChart C c (spatialChart q)
  have hd : d ∈ S.smoothStructure.val :=
    cylinder_productChart_mem _ _ _ _ hS hc (spatialChart_mem q)
  have hxd : x.val ∈ d.source := by
    rw [productChart_source]
    exact ⟨hx, x.property.1⟩
  let hne : Nonempty (sphereCylinderRegion L W) := ⟨x⟩
  let e := d.subtypeRestr (s := ⟨_, sphereCylinderRegion_open hW⟩) hne
  have hem : e ∈ SV.smoothStructure.val := by
    rw [hSV]
    have hA := (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ S.smoothStructure.property.1 (sphereCylinderRegion L W)
      (sphereCylinderRegion_open hW))
    exact subset_maximalExtension hA ⟨hne, d, hd, rfl⟩
  have hxe : x ∈ e.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hxd
  let D := fun v : Euclidean (1 + q) =>
    (a (C.linearEquiv.symm v).1, spatialScale q L • (C.linearEquiv.symm v).2)
  have hD : ContDiff ℝ ∞ D :=
    (ha.comp (contDiff_fst.comp C.linearEquiv.symm.contDiff)).prodMk
      ((contDiff_const (c := spatialScale q L)).smul (contDiff_snd.comp C.linearEquiv.symm.contDiff))
  have hcoords (y : sphereCylinderRegion L W) : D (e y).val = chartCylinderCoord L y.val := by
    change D (d y.val).val = _
    simp only [D, d, productChart_val, ContinuousLinearEquiv.symm_apply_apply, he, chartCylinderCoord]
  refine SmoothManifolds.BundleOperations.vectorSmoothAt_of_chart SV _ x e hem hxe
    (D ⁻¹' W) (hW.preimage hD.continuous) (show D (e x).val ∈ W by rw [hcoords]; exact x.property.2)
    ((coordinates ∘ K) ∘ D) (hK.comp hD.contDiffOn (fun _ hz => hz)) ?_
  exact Eventually.of_forall fun y =>
    (congrArg (coordinates ∘ K) (hcoords y)).trans
      (congrArg coordinates (sphereCylinderMap_on_patch y.property.1)).symm


private theorem cylinder_slice_coordinates {q : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (C : ProductCoordinates 1 .halfSpace q .euclidean .halfSpace)
    (t : I) {y : Euclidean q} (hy : y ∈ closedSpatialCube q L) :
    ((productChart C intervalLeftChart (spatialChart q)) (t, intoSpatialSphere L y)).val =
      C.linearEquiv ((intervalLeftChart t).val, (spatialScale q L)⁻¹ • y) := by
  rw [productChart_val]
  unfold intoSpatialSphere
  rw [(spatialChart q).right_inv (spatialToChart_target hL hy)]
  rfl

private theorem cylinder_slice_extension {q k : ℕ} {a : ModelKind} {X : Type}
    [TopologicalSpace X] {L : ℝ} (hL : 0 ≤ L)
    (C : ProductCoordinates 1 .halfSpace q .euclidean .halfSpace)
    (t : I) (e : ModelChart k a X) (j : X → Euclidean q)
    (hj : MapsTo j univ (closedSpatialCube q L)) {x : X}
    (h : LocalCoordinateExtension ⊤ (fun p => (e p).val) j x) :
    LocalCoordinateExtension ⊤ (fun p => (e p).val)
      (fun p => ((productChart C intervalLeftChart (spatialChart q))
        (t, intoSpatialSphere L (j p))).val) x := by
  obtain ⟨U, hU, hxU, J, hJ, heJ⟩ := h
  refine ⟨U, hU, hxU,
    fun v => C.linearEquiv ((intervalLeftChart t).val, (spatialScale q L)⁻¹ • J v),
    C.linearEquiv.contDiff.contDiffOn.comp
      (contDiffOn_const.prodMk ((contDiffOn_const (c := (spatialScale q L)⁻¹)).smul hJ))
      (mapsTo_univ _ _), ?_⟩
  filter_upwards [heJ] with p hp
  rw [hp, cylinder_slice_coordinates hL C t (hj (mem_univ p))]

private theorem cylinder_slice_smooth_of_coordinates {q k : ℕ} {a : ModelKind} {X : Type}
    [TopologicalSpace X] {L : ℝ} (hL : 0 ≤ L)
    (C : ProductCoordinates 1 .halfSpace q .euclidean .halfSpace)
    (S : SmoothManifold (1 + q) .halfSpace (I × Sphere q))
    (hS : S.smoothStructure.val = maximalExtension ⊤
      (productAtlas C intervalManifold.smoothStructure.val (sphereModel q).smoothStructure.val))
    (P : SmoothManifold k a X) (A : SmoothManifold q .euclidean (Euclidean q))
    (hA : euclideanChart q ∈ A.smoothStructure.val)
    (t : I) (ht : (t : ℝ) < 1) (j : X → Euclidean q)
    (hj : MapsTo j univ (closedSpatialCube q L)) (hs : IsSmoothMap P A j) :
    IsSmoothMap P S (fun x => (t, intoSpatialSphere L (j x))) := by
  intro x
  obtain ⟨e, he, he_x⟩ := P.smoothStructure.property.1.1 x
  let c := productChart C intervalLeftChart (spatialChart q)
  have hc : c ∈ S.smoothStructure.val :=
    cylinder_productChart_mem _ _ _ _ hS (intervalLeftChart_mem _ rfl) (spatialChart_mem q)
  have hcx : (t, intoSpatialSphere L (j x)) ∈ c.source := by
    rw [productChart_source]
    exact ⟨ht, intoSpatialSphere_in_source hL (hj (mem_univ _))⟩
  have hcont : Continuous j := continuous_iff_continuousAt.mpr fun p => (hs p).1
  have hcont' := (intoSpatialSphere_continuousOn hL).comp_continuous hcont
    (fun p => hj (mem_univ p))
  refine (manifoldContDiffAt_iff_oneChart ⊤ _ _ P.smoothStructure.property.1
    S.smoothStructure.property.1 _ x).mpr
    ⟨(continuous_const.prodMk hcont').continuousAt, e, he, c, hc, he_x, hcx, ?_⟩
  exact cylinder_slice_extension hL C t e j hj ((hs x).2 e he _ hA he_x (mem_univ _))

private theorem smooth_lift_to_open {m k : ℕ} {a b : ModelKind} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (P : SmoothManifold k a X)
    (S : SmoothManifold m b Y) {V : Set Y} (hV : IsOpen V)
    (SV : SmoothManifold m b V) (hSV : SV.smoothStructure.val = maximalExtension ⊤
      (openSubsetAtlas S.smoothStructure.val V hV))
    (j : X → Y) (hj : IsSmoothMap P S j) (hjV : ∀ p, j p ∈ V) :
    IsSmoothMap P SV (fun p => ⟨j p, hjV p⟩) := by
  intro p
  obtain ⟨e, he, hep⟩ := P.smoothStructure.property.1.1 p
  obtain ⟨c, hc, hcp⟩ := S.smoothStructure.property.1.1 (j p)
  let hne : Nonempty V := ⟨⟨j p, hjV p⟩⟩
  let d := c.subtypeRestr (s := ⟨V,hV⟩) hne
  have hd : d ∈ SV.smoothStructure.val := by
    rw [hSV]
    exact subset_maximalExtension (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _
      S.smoothStructure.property.1 V hV) ⟨hne, c, hc, rfl⟩
  have hdp : (⟨j p, hjV p⟩ : V) ∈ d.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hcp
  exact (manifoldContDiffAt_iff_oneChart ⊤ _ _ P.smoothStructure.property.1
    SV.smoothStructure.property.1 _ p).mpr
    ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hj p).1, e, he, d, hd,
      hep, hdp, (hj p).2 e he c hc hep hcp⟩

open SmoothManifolds.FiniteRegularityData (chartDerivative)

private theorem immersion_of_postcomp {m k l : ℕ} {a b c : ModelKind} {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (P : SmoothManifold m a X) (S : SmoothManifold k b Y) (T : SmoothManifold l c Z)
    (f : X → Y) (g : Y → Z) (hf : IsSmoothMap P S f) (hg : IsSmoothMap S T g)
    (h : IsImmersion P T (g ∘ f)) : IsImmersion P S f := by
  intro p
  obtain ⟨e, he, hep⟩ := P.smoothStructure.property.1.1 p
  obtain ⟨d, hd, hdp⟩ := S.smoothStructure.property.1.1 (f p)
  obtain ⟨c, hc, hcp⟩ := T.smoothStructure.property.1.1 (g (f p))
  have h1 := SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ f le_top hf
  apply (SmoothManifolds.MapClasses.chart_invariants P S f h1 p e d he hd hep hdp).2.1.mpr
  have hgf : ManifoldContDiff 1 P.smoothStructure.val T.smoothStructure.val (g ∘ f) :=
    SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ _ le_top
      (SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ S.smoothStructure.property.1.1 f g hf hg)
  have hi := (SmoothManifolds.MapClasses.chart_invariants P T (g ∘ f) hgf p e c
    he hc hep hcp).2.1.mp (h p)
  have hD := SmoothManifolds.FiniteRegularity.chartDerivative_comp ⊤ le_top e d c f g p
    hep (hf p).1 ((hf p).2 e he d hd hep hdp) ((hg (f p)).2 d hd c hc hdp hcp)
  rw [hD] at hi
  intro u v huv
  apply hi
  exact congrArg (chartDerivative d c g (f p)) huv


private theorem cylinder_slice_immersion_of_coordinates {q k : ℕ} {a : ModelKind} {X : Type}
    [TopologicalSpace X] {L : ℝ} (hL : 0 ≤ L)
    (C : ProductCoordinates 1 .halfSpace q .euclidean .halfSpace)
    (S : SmoothManifold (1 + q) .halfSpace (I × Sphere q))
    (hS : S.smoothStructure.val = maximalExtension ⊤
      (productAtlas C intervalManifold.smoothStructure.val (sphereModel q).smoothStructure.val))
    (P : SmoothManifold k a X) (A : SmoothManifold q .euclidean (Euclidean q))
    (hA : euclideanChart q ∈ A.smoothStructure.val)
    (t : I) (ht : (t : ℝ) < 1) (j : X → Euclidean q)
    (hj : MapsTo j univ (closedSpatialCube q L))
    (hs : IsSmoothMap P A j) (hi : IsImmersion P A j) :
    IsImmersion P S (fun x => (t, intoSpatialSphere L (j x))) := by
  intro p
  let f : X → I × Sphere q := fun x => (t, intoSpatialSphere L (j x))
  let d := productChart C intervalLeftChart (spatialChart q)
  have hd : d ∈ S.smoothStructure.val :=
    cylinder_productChart_mem _ _ _ _ hS (intervalLeftChart_mem _ rfl) (spatialChart_mem q)
  have hdp : f p ∈ d.source := by
    rw [productChart_source]
    exact ⟨ht, intoSpatialSphere_in_source hL (hj (mem_univ _))⟩
  obtain ⟨e, he, hep⟩ := P.smoothStructure.property.1.1 p
  have hsm : IsSmoothMap P S f := cylinder_slice_smooth_of_coordinates
    hL C S hS P A hA t ht j hj hs
  have hf₁ := SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ f le_top hsm
  have hj₁ := SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ j le_top hs
  apply (SmoothManifolds.MapClasses.chart_invariants P S f hf₁ p e d he hd hep hdp).2.1.mpr
  have hinj := (SmoothManifolds.MapClasses.chart_invariants P A j hj₁ p e
    (euclideanChart q) he hA hep (mem_univ _)).2.1.mp (hi p)
  let D : Euclidean (1 + q) →L[ℝ] Euclidean q :=
    spatialScale q L • ((ContinuousLinearMap.snd ℝ (Euclidean 1) (Euclidean q)).comp
      C.linearEquiv.symm.toContinuousLinearMap)
  have heq (x : X) : D (d (f x)).val = j x := by
    rw [show (d (f x)).val =
      C.linearEquiv ((intervalLeftChart t).val, (spatialScale q L)⁻¹ • j x) from
      cylinder_slice_coordinates hL C t (hj (mem_univ x))]
    change spatialScale q L • (C.linearEquiv.symm
      (C.linearEquiv ((intervalLeftChart t).val, (spatialScale q L)⁻¹ • j x))).2 = j x
    rw [C.linearEquiv.symm_apply_apply, smul_smul,
      mul_inv_cancel₀ (spatialScale_pos q L).ne', one_smul]
  obtain ⟨G, hG, hg⟩ := SmoothManifolds.FiniteRegularity.chartDerivative_exists ⊤ le_top
    e d f p ((hsm p).2 e he d hd hep hdp)
  have hcomp := SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e
    (fun x => ((euclideanChart q) (j x)).val) p hep
    (D.comp (chartDerivative e d f p))
    ⟨D ∘ G, D.hasFDerivAt.comp _ hG,
      (hg.fun_comp D).trans (Eventually.of_forall heq)⟩
  change chartDerivative e (euclideanChart q) j p = _ at hcomp
  rw [hcomp] at hinj
  intro u v huv
  apply hinj
  exact congrArg D huv


open _root_.Specs.Geo06.TangentDifferential (differentialValue)
open _root_.Specs.Geo06.TransverseInverseImage (TransverseAt)

open private differential_range_eq_fderiv_range finrank_comp_le
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseParameter
open private smooth_transverseAt_subatlas_iff smoothFromAtlas smoothFromAtlas_map
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TransverseInverseImage
open private atlas_one from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorConstantRank
open private boundary_lift_regular
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds

set_option maxHeartbeats 1500000 in
/-- A smooth Euclidean probe supplying all fiber directions suffices for
transversality of the map on the larger source. -/
private theorem transverse_of_probe {q m n N : ℕ} {a : ModelKind} {X : Type}
    [TopologicalSpace X] {D : Set (Euclidean q)}
    (P : SmoothManifold q .euclidean D) (S : SmoothManifold m a X)
    (B : BundleModels n N) (f : X → OpenDisk n N) (hf : IsSmoothMap S B.total f)
    (s : D → X) (hs : IsSmoothMap P S s) (y : D) (hy : f (s y) ∈ openZero n N)
    (c : ModelChart q .euclidean D) (hc : c ∈ P.smoothStructure.val) (hcy : y ∈ c.source)
    (hcoord : ∀ z : D, (c z).val = z.val)
    {W : Set (Euclidean q)} (hW : IsOpen W) (hyW : y.val ∈ W)
    (G : Euclidean q → Euclidean N) (hG : ContDiffOn ℝ ∞ G W)
    (hEq : (fun z : D => G z.val) =ᶠ[𝓝 y] (ParameterSpecs.scaledVector ∘ (f ∘ s)))
    (hRank : n ≤ Module.finrank ℝ (fderiv ℝ G y.val).toLinearMap.range) :
    TransverseAt S.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
      B.zero.smoothStructure.property.1.1 f (s y) hy := by
  obtain ⟨T, hT⟩ := JointGeometry.Smooth.euclideanAtlasExists N
  have hv := smooth_scaledVector B T hT
  obtain ⟨hfs, hfscomp⟩ :=
    Geo06.TangentDifferential.differential_comp_eq P S B.total s f hs hf y
  obtain ⟨hF, hFcomp⟩ :=
    Geo06.TangentDifferential.differential_comp_eq P B.total T
      (f ∘ s) ParameterSpecs.scaledVector hfs hv y
  let L := differentialValue P S s hs y
  let J := differentialValue S B.total f hf (s y)
  let D := differentialValue B.total T ParameterSpecs.scaledVector hv (f (s y))
  let H := differentialValue P T (ParameterSpecs.scaledVector ∘ (f ∘ s)) hF y
  have hrank : Module.finrank ℝ H.range =
      Module.finrank ℝ (fderiv ℝ G (c y).val).toLinearMap.range :=
    differential_range_eq_fderiv_range P T _ hF y c hc hcy hT W G hW
      (hcoord y |>.symm ▸ hyW) hG (by simpa only [hcoord] using hEq)
  rw [hcoord y] at hrank
  have hrank' : n ≤ Module.finrank ℝ H.range := by rw [hrank]; exact hRank
  have he : H = (D.comp J).comp L :=
    hFcomp.trans (congrArg (fun F => D.comp F) hfscomp)
  have hrank'' : n ≤ Module.finrank ℝ ((D.comp J).comp L).range :=
    he ▸ hrank'
  let U₀ := SmoothManifolds.TangentData.pointDerivations
    (SmoothManifolds.TangentData.germEvaluation P y)
  let V₀ := SmoothManifolds.TangentData.pointDerivations
    (SmoothManifolds.TangentData.germEvaluation S (s y))
  let W₀ := SmoothManifolds.TangentData.pointDerivations
    (SmoothManifolds.TangentData.germEvaluation T (ParameterSpecs.scaledVector (f (s y))))
  have hle : Module.finrank ℝ ((D.comp J).comp L).range ≤ Module.finrank ℝ (D.comp J).range :=
    @finrank_comp_le U₀ V₀ W₀ U₀.addCommGroup U₀.module V₀.addCommGroup V₀.module
      W₀.addCommGroup W₀.module
      (Geo06.TangentDerivations.tangent_dimension T (ParameterSpecs.scaledVector (f (s y)))).1
      (D.comp J) L
  exact transverse_of_scaledVector_rank B T S f hf (s y) hy hv (hrank''.trans hle)

private theorem exists_cylinder_slice_probe {q : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (C : ProductCoordinates 1 .halfSpace q .euclidean .halfSpace)
    (S : SmoothManifold (1 + q) .halfSpace (I × Sphere q))
    (hS : S.smoothStructure.val = maximalExtension ⊤
      (productAtlas C intervalManifold.smoothStructure.val (sphereModel q).smoothStructure.val))
    (A : SmoothManifold q .euclidean (Euclidean q)) (hA : euclideanChart q ∈ A.smoothStructure.val)
    {W : Set (ℝ × Euclidean q)} (hW : IsOpen W) (hWO : W ⊆ Prod.snd ⁻¹' spatialCube q L)
    (SV : SmoothManifold (1 + q) .halfSpace (sphereCylinderRegion L W))
    (hSV : SV.smoothStructure.val = maximalExtension ⊤
      (openSubsetAtlas S.smoothStructure.val _ (sphereCylinderRegion_open hW)))
    (x : sphereCylinderRegion L W) (ht : (x.val.1 : ℝ) < 1) :
    ∃ (D : Set (Euclidean q)) (P : SmoothManifold q .euclidean D)
      (c : ModelChart q .euclidean D) (y : D)
      (s : D → sphereCylinderRegion L W),
      c ∈ P.smoothStructure.val ∧ y ∈ c.source ∧
      (∀ z : D, (c z).val = z.val) ∧ IsSmoothMap P SV s ∧ s y = x ∧
      y.val = (chartCylinderCoord L x.val).2 ∧
      (∀ z : D, (s z).val.1 = x.val.1 ∧
        chartCylinderCoord L (s z).val = (x.val.1.val, z.val)) := by
  let t := x.val.1
  let y := (chartCylinderCoord L x.val).2
  let D : Set (Euclidean q) := (fun z => (t.val, z)) ⁻¹' W
  have hD : IsOpen D := hW.preimage (continuous_const.prodMk continuous_id)
  have hy : y ∈ D := x.property.2
  let yD : D := ⟨y, hy⟩
  obtain ⟨P, _, hP, hPA⟩ := SmoothManifolds.exists_openSubset_smoothManifold A D hD
  let c := (euclideanChart q).subtypeRestr (s := ⟨D, hD⟩) ⟨yD⟩
  have hc : c ∈ P.smoothStructure.val := by
    rw [hP]
    exact subset_maximalExtension (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _
      A.smoothStructure.property.1 D hD) ⟨⟨yD⟩, _, hA, rfl⟩
  have hcy : yD ∈ c.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_univ _
  have hcube (z : D) : z.val ∈ closedSpatialCube q L :=
    fun i => (hWO z.property i).le
  let j : D → I × Sphere q := fun z => (t, intoSpatialSphere L z.val)
  have hjQ : IsSmoothMap P S j :=
    cylinder_slice_smooth_of_coordinates hL C S hS P A hA t ht Subtype.val
      (fun z _ => hcube z) hPA
  have hcoord (z : D) : chartCylinderCoord L (j z) = (t.val, z.val) :=
    Prod.ext rfl (spatial_coord_intoSphere hL (hcube z))
  have hjV (z : D) : j z ∈ sphereCylinderRegion L W :=
    ⟨intoSpatialSphere_in_source hL (hcube z), by
      change chartCylinderCoord L (j z) ∈ W
      rw [hcoord]
      exact z.property⟩
  let s : D → sphereCylinderRegion L W := fun z => ⟨j z, hjV z⟩
  have hsy : s yD = x := by
    apply Subtype.ext
    exact Prod.ext rfl (intoSpatialSphere_recover L x.property.1)
  exact ⟨D, P, c, yD, s, hc, hcy, fun _ => rfl,
    smooth_lift_to_open P S (sphereCylinderRegion_open hW) SV hSV j hjQ hjV,
    hsy, rfl, fun z => ⟨rfl, hcoord z⟩⟩


set_option maxHeartbeats 1500000 in
/-- Endpoint jets are tested along a spatial slice. The same slice lies in
the intrinsic face when its time is an endpoint. -/
private theorem cylinder_fixed_tests {d n N : ℕ} {E : Embedded d n} (U : Placement E)
    (g : CubicalLoop (d + n) (finiteThomStage n N))
    (K : C(ℝ × Euclidean (d + n), FiniteThom n (Fin N)))
    (hK₀ : ∀ t y, |t| ≤ 1 / 4 → K (t, y) = g (pointInCube U.extent y))
    (hK₁ : ∀ t y, 3 / 4 ≤ |t| → K (t, y) = basepoint onSphere)
    (hg : ∀ x, g x ∈ zeroSection n N ↔ cubePoint U.extent x ∈ E.carrier)
    (hsm : ContDiffOn ℝ ∞ (fun y => coordinates (g (pointInCube U.extent y))) (openTubeImage U))
    (hRank : ∀ p : E.carrier, n ≤ Module.finrank ℝ ((fderiv ℝ (fun y =>
      (coordinates (g (pointInCube U.extent y))).2.2) p.val).toLinearMap.range))
    (C : ProductCoordinates 1 .halfSpace (d + n) .euclidean .halfSpace)
    (S : SmoothManifold (1 + (d + n)) .halfSpace (I × Sphere (d + n)))
    (hS : S.smoothStructure.val = maximalExtension ⊤
      (productAtlas C intervalManifold.smoothStructure.val
        (sphereModel (d + n)).smoothStructure.val))
    {W : Set (ℝ × Euclidean (d + n))} (hW : IsOpen W)
    (hWO : W ⊆ Prod.snd ⁻¹' spatialCube (d + n) U.extent)
    (SV : SmoothManifold (1 + (d + n)) .halfSpace (sphereCylinderRegion U.extent W))
    (hSV : SV.smoothStructure.val = maximalExtension ⊤
      (openSubsetAtlas S.smoothStructure.val _ (sphereCylinderRegion_open hW)))
    (B : BundleModels n N)
    (fV : sphereCylinderRegion U.extent W → OpenDisk n N)
    (hVeq : ∀ x, (fV x).val = sphereCylinderMap U.extent K x.val)
    (hf : IsSmoothMap SV B.total fV)
    (hface : IsContDiffAtlas ⊤ (boundaryAtlas SV.smoothStructure.val)) :
    (∀ (x : sphereCylinderRegion U.extent W) (_hxF : x.val.1.val ∈ fixedTimes)
       (hx : fV x ∈ openZero n N),
      TransverseAt SV.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 fV x hx) ∧
    (∀ (x : atlasBoundary SV.smoothStructure.val) (_hxF : x.val.val.1.val ∈ fixedTimes)
       (hx : fV x.val ∈ openZero n N),
      TransverseAt hface.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 (fun q => fV q.val) x hx) := by
  let q := d + n
  let V := sphereCylinderRegion U.extent W
  let G : Euclidean q → Euclidean N := fun y => (coordinates (g (pointInCube U.extent y))).2.2
  have hG : ContDiffOn ℝ ∞ G (openTubeImage U) := hsm.snd.snd
  have hprobe (x : V) (htF : x.val.1.val ∈ fixedTimes) (hx : fV x ∈ openZero n N) :
      ∃ (D : Set (Euclidean q)) (P : SmoothManifold q .euclidean D)
        (c : ModelChart q .euclidean D) (y : D) (s : D → V),
        c ∈ P.smoothStructure.val ∧ y ∈ c.source ∧
        (∀ z : D, (c z).val = z.val) ∧ IsSmoothMap P SV s ∧ s y = x ∧
        y.val ∈ E.carrier ∧ (∀ z : D, (s z).val.1 = x.val.1) ∧
        (∀ z : D, G z.val = ParameterSpecs.scaledVector (fV (s z))) := by
    have hzero : K (chartCylinderCoord U.extent x.val) ∈ zeroSection n N := by
      change (fV x).val ∈ zeroSection n N at hx
      rwa [hVeq, sphereCylinderMap_on_patch x.property.1] at hx
    have ht₀ : |(x.val.1 : ℝ)| ≤ 1 / 4 := by
      rcases htF with ht | ht
      · exact ht
      · exact (basepoint_not_mem_zeroSection n N (hK₁ _ _ ht ▸ hzero)).elim
    have ht : (x.val.1 : ℝ) < 1 := (le_abs_self _).trans_lt (ht₀.trans_lt (by norm_num))
    obtain ⟨D, P, c, y, s, hc, hy, hcoord, hs, hsy, hycoord, hj⟩ :=
      exists_cylinder_slice_probe U.extent_pos.le C S hS E.ambient E.standard hW hWO SV hSV x ht
    refine ⟨D, P, c, y, s, hc, hy, hcoord, hs, hsy, ?_, fun z => (hj z).1, ?_⟩
    · apply (extended_endpoint_zero_iff U g hg y.val).mp
      rw [hycoord, ← hK₀ _ _ ht₀]
      exact hzero
    · intro z
      change G z.val = (coordinates (fV (s z)).val).2.2
      rw [hVeq, sphereCylinderMap_on_patch (s z).property.1, (hj z).2, hK₀ _ _ ht₀]
  constructor
  · intro x hxF hx
    obtain ⟨D, P, c, y, s, hc, hy, hcoord, hs, rfl, hyE, _, hEq⟩ := hprobe x hxF hx
    exact transverse_of_probe P SV B fV hf s hs y hx c hc hy hcoord (openTubeImage_isOpen U)
      (carrier_in_openTubeImage U hyE) G hG (Eventually.of_forall hEq) (hRank ⟨y.val, hyE⟩)
  · intro x hxF hx
    let := SV.topologicalManifold.hausdorff
    let := SV.topologicalManifold.secondCountable
    let SB := smoothFromAtlas hface
    have hi := (Geo06.RegularLevelSubmanifolds.finite_boundary_atlas ⊤ le_top _
      SV.smoothStructure.property.1).2
    have hSB : IsSmoothMap SB SV Subtype.val := smoothFromAtlas_map hface SV _ hi
    let fb : atlasBoundary SV.smoothStructure.val → OpenDisk n N := fV ∘ Subtype.val
    have hfb : IsSmoothMap SB B.total fb :=
      SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ SV.smoothStructure.property.1.1 _ _ hSB hf
    obtain ⟨D, P, c, y, s, hc, hy, hcoord, hs, hsy, hyE, htime, hEq⟩ := hprobe x.val hxF hx
    have hboundary : atlasBoundary SV.smoothStructure.val =
        Subtype.val ⁻¹' (({0, 1} : Set I) ×ˢ (univ : Set (Sphere q))) := by
      rw [Geo06.RegularLevelSubmanifolds.atlasBoundary_eq_intrinsicBoundary SV,
        intrinsicBoundary_openRestriction S (sphereCylinderRegion_open hW) SV hSV]
      exact congrArg (fun T : Set (I × Sphere q) => (Subtype.val : V → I × Sphere q) ⁻¹' T)
        (cylinder_boundary (sphereModel q) intervalManifold C S rfl hS)
    have hsb (z : D) : s z ∈ atlasBoundary SV.smoothStructure.val := by
      have hx' := (Set.ext_iff.mp hboundary x.val).mp x.property
      apply (Set.ext_iff.mp hboundary (s z)).mpr
      change (s z).val.1 ∈ ({0, 1} : Set I) ∧ _
      rw [htime]
      exact ⟨hx'.1, mem_univ _⟩
    let sb : D → atlasBoundary SV.smoothStructure.val := fun z => ⟨s z, hsb z⟩
    have hbSm := boundary_lift_regular le_top SV.smoothStructure.property.1 hs hsb
    have hmax := P.smoothStructure.property.2 _
      (maximalExtension_isContDiffAtlas P.smoothStructure.property.1)
      (subset_maximalExtension P.smoothStructure.property.1)
    have hsbSm : IsSmoothMap P SB sb := by
      have h := (SmoothManifolds.manifoldContDiff_maximalExtension_iff ⊤ _ _
        P.smoothStructure.property.1 hface sb).mpr hbSm
      rwa [hmax] at h
    have e : sb y = x := Subtype.ext hsy
    have htz : fb (sb y) ∈ openZero n N := e.symm ▸ hx
    have ht := transverse_of_probe P SB B fb hfb sb hsbSm y htz c hc hy hcoord
      (openTubeImage_isOpen U) (carrier_in_openTubeImage U hyE) G hG
      (Eventually.of_forall hEq) (hRank ⟨y.val, hyE⟩)
    have ht' : TransverseAt SB.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 fb x hx := e ▸ ht
    have hr : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
    exact (smooth_transverseAt_subatlas_iff SB B.total B.zero (atlas_one hr hface)
      (atlas_one hr B.total.smoothStructure.property.1) (atlas_one hr B.zero.smoothStructure.property.1)
      (subset_maximalExtension hface) subset_rfl subset_rfl hfb B.zero_embedding.1
      x hx).mpr ((Geo06.TransverseInverseImage.smooth_transverseAt_iff SB B.total (openZero n N) B.zero
        fb hfb B.zero_embedding.1 x hx).mp ht')


private theorem cylinder_incoming {d n N : ℕ} {E : Embedded d n} (U : Placement E)
    (g : CubicalLoop (d + n) (finiteThomStage n N))
    (K : C(ℝ × Euclidean (d + n), FiniteThom n (Fin N)))
    (hK₀ : ∀ t y, |t| ≤ 1 / 4 → K (t, y) = g (pointInCube U.extent y))
    (hK₁ : ∀ t y, 3 / 4 ≤ |t| → K (t, y) = basepoint onSphere)
    (hg : ∀ x, g x ∈ zeroSection n N ↔ cubePoint U.extent x ∈ E.carrier)
    (C : ProductCoordinates 1 .halfSpace (d + n) .euclidean .halfSpace)
    (S : SmoothManifold (1 + (d + n)) .halfSpace (I × Sphere (d + n)))
    (hS : S.smoothStructure.val = maximalExtension ⊤
      (productAtlas C intervalManifold.smoothStructure.val (sphereModel (d + n)).smoothStructure.val))
    (SB : SmoothManifold ((1 + (d + n)) - 1) .euclidean (intrinsicBoundary S))
    (hSB : SmoothManifolds.BoundaryRegularLevelData.IsNaturalBoundaryStructure S SB) :
    ∃ i : E.carrier → intrinsicBoundary S,
      IsSmoothEmbedding E.manifold SB i ∧
      range i = {x | sphereCylinderMap U.extent K x.val ∈ zeroSection n N} := by
  have hBoundary := cylinder_boundary (sphereModel (d + n)) intervalManifold C S rfl hS
  let j : E.carrier → I × Sphere (d + n) := fun p => (0, intoSpatialSphere U.extent p.val)
  have hc (p : E.carrier) : p.val ∈ closedSpatialCube (d + n) U.extent :=
    fun l => (openTubeImage_inside U (carrier_in_openTubeImage U p.property) l).le
  have hjBoundary (p : E.carrier) : j p ∈ intrinsicBoundary S := by
    exact (Set.ext_iff.mp hBoundary (j p)).mpr ⟨by simp [j], mem_univ _⟩
  let i : E.carrier → intrinsicBoundary S := fun p => ⟨j p, hjBoundary p⟩
  have hj : IsSmoothMap E.manifold S j :=
    cylinder_slice_smooth_of_coordinates U.extent_pos.le C S hS
      E.manifold E.ambient E.standard 0 (by norm_num) Subtype.val (fun p _ => hc p) E.embedding.1
  have hi : IsSmoothMap E.manifold SB i :=
    boundary_lift_smooth S SB E.manifold hSB j hj hjBoundary
  have hjimm : IsImmersion E.manifold S j :=
    cylinder_slice_immersion_of_coordinates U.extent_pos.le C S hS
      E.manifold E.ambient E.standard 0 (by norm_num) Subtype.val (fun p _ => hc p)
      E.embedding.1 E.embedding.2.2.1
  have hiimm : IsImmersion E.manifold SB i :=
    immersion_of_postcomp E.manifold SB S i Subtype.val hi hSB.1 hjimm
  have hinj : Injective i := by
    intro a b h
    have h' := congrArg (fun x : intrinsicBoundary S =>
      spatialScale (d + n) U.extent • ((spatialChart (d + n)) x.val.2).val) h
    change spatialScale (d + n) U.extent • ((spatialChart _) (intoSpatialSphere U.extent a.val)).val =
      spatialScale (d + n) U.extent • ((spatialChart _) (intoSpatialSphere U.extent b.val)).val at h'
    rw [spatial_coord_intoSphere U.extent_pos.le (hc a),
      spatial_coord_intoSphere U.extent_pos.le (hc b)] at h'
    exact Subtype.ext h'
  let : CompactSpace E.carrier := isCompact_iff_compactSpace.mp E.compact
  have hic : Continuous i := continuous_iff_continuousAt.mpr fun p => (hi p).1
  refine ⟨i, ⟨hi, hinj, hiimm, (hic.isClosedEmbedding hinj).isEmbedding.toHomeomorph,
    fun _ => rfl⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    change sphereCylinderMap U.extent K (j p) ∈ zeroSection n N
    have hp : j p ∈ cylinderPatch (d + n) :=
      intoSpatialSphere_in_source U.extent_pos.le (hc p)
    rw [sphereCylinderMap_on_patch hp]
    change K (0, spatialScale (d + n) U.extent •
      ((spatialChart _) (intoSpatialSphere U.extent p.val)).val) ∈ zeroSection n N
    rw [spatial_coord_intoSphere U.extent_pos.le (hc p), hK₀ _ _ (by norm_num)]
    exact (extended_endpoint_zero_iff U g hg _).mpr p.property
  · intro hz
    change sphereCylinderMap U.extent K x.val ∈ zeroSection n N at hz
    have hp : x.val ∈ cylinderPatch (d + n) := by
      by_contra hn
      have hbase : sphereCylinderMap U.extent K x.val = basepoint onSphere := by
        classical
        exact ite_eq_right hn
      exact basepoint_not_mem_zeroSection n N (hbase ▸ hz)
    rw [sphereCylinderMap_on_patch hp] at hz
    have hx := (Set.ext_iff.mp hBoundary x.val).mp x.property
    have ht : x.val.1 = 0 := by
      rcases (show x.val.1 ∈ ({0, 1} : Set I) from hx.1) with h | h
      · exact h
      · have hn : K (chartCylinderCoord U.extent x.val) = basepoint onSphere := by
          change K (x.val.1.val, _) = basepoint onSphere
          rw [show x.val.1 = 1 from h]
          exact hK₁ _ _ (by norm_num)
        exact (basepoint_not_mem_zeroSection n N (hn ▸ hz)).elim
    let y := (chartCylinderCoord U.extent x.val).2
    have hy : y ∈ E.carrier := by
      apply (extended_endpoint_zero_iff U g hg y).mp
      rw [← hK₀ 0 _ (by norm_num)]
      have he : chartCylinderCoord U.extent x.val = (0, y) := Prod.ext
        (by change x.val.1.val = 0; rw [ht]; rfl) rfl
      rwa [← he]
    refine ⟨⟨y, hy⟩, Subtype.ext (Prod.ext ht.symm ?_)⟩
    exact intoSpatialSphere_recover U.extent hp


private theorem assemblePreparedNullbordism {d n N m : ℕ} {E : Embedded d n}
    (hm : m = (d + 1) + n)
    {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold m .halfSpace M)
    (SB : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S))
    (hSB : SmoothManifolds.BoundaryRegularLevelData.IsNaturalBoundaryStructure S SB)
    (B : BundleModels n N) (f : C(M, FiniteThom n (Fin N)))
    {V F : Set M} (hV : IsOpen V) (hF : IsClosed F)
    (hb : intrinsicBoundary S ⊆ interior F)
    (hz : f ⁻¹' zeroSection n N ⊆ V)
    (hf : ∀ x ∈ V, f x ≠ basepoint onSphere)
    (SV : SmoothManifold m .halfSpace V)
    (hSV : SV.smoothStructure.val = maximalExtension ⊤ (openSubsetAtlas S.smoothStructure.val V hV))
    (hface : IsContDiffAtlas ⊤ (boundaryAtlas SV.smoothStructure.val))
    (i : E.carrier → intrinsicBoundary S)
    (hi : IsSmoothEmbedding E.manifold SB i)
    (hiR : range i = {x | f x.val ∈ zeroSection n N}) :
    let fV : V → OpenDisk n N := fun x => ⟨f x.val, hf x.val x.property⟩
    IsSmoothMap SV B.total fV →
    (∀ (x : V) (_hxF : x.val ∈ F) (hx : fV x ∈ openZero n N),
      TransverseAt SV.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 fV x hx) →
    (∀ (x : atlasBoundary SV.smoothStructure.val) (_hxF : x.val.val ∈ F)
        (hx : fV x.val ∈ openZero n N),
      TransverseAt hface.1 B.total.smoothStructure.property.1.1 B.zero.smoothStructure.property.1.1
        (fun q => fV q.val) x hx) →
    Nonempty (PreparedNullbordism E N) := by
  subst m
  dsimp only
  intro hsm hfull hboundary
  exact ⟨{
    M := M
    topology := inferInstance
    compact := inferInstance
    S := S
    SB := SB
    boundaryAtlas_natural := hSB
    B := B
    f := f
    V := V
    F := F
    V_open := hV
    F_closed := hF
    boundary_fixed := hb
    zeros_in_V := hz
    avoids_basepoint := hf
    SV := SV
    SV_atlas := hSV
    smooth_restriction := hsm
    face_atlas := hface
    transverse_fixed := hfull
    transverse_face_fixed := hboundary
    incoming := i
    incoming_embedding := hi
    incoming_range := hiR }⟩

set_option maxHeartbeats 1000000 in
/-- A collared finite Thom nullhomotopy yields the compact source and smooth
fixed boundary data required by relative transversality. -/
theorem prepareNullbordism : prepareNullbordismType := by
  intro d n N E U g H h₀ h₁ hside hg hsm hRank
  obtain ⟨K, W, hW, hWO, hKz, hKbp, hKsm, hK₀, hK₁, hKs⟩ :=
    exists_smoothed_euclidean_homotopy U g H h₀ h₁ hside hg hsm
  let q := d + n
  let : CompactSpace (Sphere q) := compact_sphereModel q
  obtain ⟨C, _⟩ := SmoothManifolds.exists_leftHalfSpace_productCoordinates 0 q
  obtain ⟨S, _, hS⟩ := SmoothManifolds.exists_product_smoothManifold
    intervalManifold (sphereModel q) C
  obtain ⟨SB, hSB⟩ := cylinder_natural_boundary_exists S
  have hBoundary := cylinder_boundary (sphereModel q) intervalManifold C S rfl hS
  let f : C(I × Sphere q, FiniteThom n (Fin N)) :=
    ⟨sphereCylinderMap U.extent K, sphereCylinderMap_continuous U.extent_pos.le K hKs⟩
  let F : Set (I × Sphere q) := (fun x => (x.1 : ℝ)) ⁻¹' fixedTimes
  let V := sphereCylinderRegion U.extent W
  have hF : IsClosed F := fixedTimes_closed.preimage (continuous_subtype_val.comp continuous_fst)
  have hFboundary : intrinsicBoundary S ⊆ interior F := by
    intro x hx
    have hx' : x.1 ∈ ({0, 1} : Set I) :=
      ((Set.ext_iff.mp hBoundary x).mp hx).1
    apply interior_maximal (t := (fun z : I × Sphere q => (z.1 : ℝ)) ⁻¹'
      ({t : ℝ | |t| < 1 / 4} ∪ {t : ℝ | 3 / 4 < |t|}))
    · intro z hz
      change |z.1.val| ≤ 1 / 4 ∨ 3 / 4 ≤ |z.1.val|
      rcases hz with hz | hz
      · exact Or.inl (le_of_lt hz)
      · exact Or.inr (le_of_lt hz)
    · exact ((isOpen_lt continuous_abs continuous_const).union
        (isOpen_lt continuous_const continuous_abs)).preimage
          (continuous_subtype_val.comp continuous_fst)
    · rcases hx' with ht | ht
      · left
        change |x.1.val| < 1 / 4
        rw [show x.1 = 0 from ht]
        norm_num
      · right
        change (3 : ℝ) / 4 < |x.1.val|
        rw [show x.1 = 1 from ht]
        norm_num
  have hV : IsOpen V := sphereCylinderRegion_open hW
  have hz : f ⁻¹' zeroSection n N ⊆ V := by
    intro x hx
    have hp : x ∈ cylinderPatch q := by
      by_contra hn
      classical
      have he : f x = basepoint onSphere := ite_eq_right hn
      exact basepoint_not_mem_zeroSection n N (he ▸ hx)
    refine ⟨hp, hKz ?_⟩
    change K (chartCylinderCoord U.extent x) ∈ zeroSection n N
    exact sphereCylinderMap_on_patch hp ▸ hx
  have hf : ∀ x ∈ V, f x ≠ basepoint onSphere := by
    intro x hx
    change sphereCylinderMap U.extent K x ≠ basepoint onSphere
    rw [sphereCylinderMap_on_patch hx.1]
    exact hKbp _ hx.2
  obtain ⟨SV, _, hSV, _⟩ := SmoothManifolds.exists_openSubset_smoothManifold S V hV
  obtain ⟨B⟩ := bundleModels n N
  let fV : V → OpenDisk n N := fun x => ⟨f x.val, hf x.val x.property⟩
  have hfV : IsSmoothMap SV B.total fV :=
    (smooth_openDisk_iff_coordinates SV B fV).mpr (cylinder_region_smooth K hW hKsm C S hS SV hSV)
  have hface : IsContDiffAtlas ⊤ (boundaryAtlas SV.smoothStructure.val) :=
    (Geo06.RegularLevelSubmanifolds.finite_boundary_atlas ⊤ le_top _
      SV.smoothStructure.property.1).1
  obtain ⟨hfull, hface'⟩ :=
    cylinder_fixed_tests U g K hK₀ hK₁ hg hsm hRank C S hS hW hWO SV hSV B fV
      (fun _ => rfl) hfV hface
  obtain ⟨i, hi, hiR⟩ := cylinder_incoming U g K hK₀ hK₁ hg C S hS SB hSB
  exact assemblePreparedNullbordism (by omega) S SB hSB B f hV hF hFboundary hz hf SV hSV hface
    i hi hiR hfV hfull hface'

end Cylinder

end JointGeometry.ThomNullbordism
