import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TubularUniqueness
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TubularParametrizations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! GEO-06 D02.05. -/

set_option autoImplicit false

noncomputable section

open Classical

namespace Geo06.TubularUniqueness

open Set Filter MeasureTheory
open scoped Topology Interval

/-- Compactness of the parameter interval gives an open common spatial domain. -/
private theorem isOpen_forall_interval {X : Type*} [TopologicalSpace X]
    {O : Set (ℝ × X)} (hO : IsOpen O) :
    IsOpen {x | ∀ t ∈ Icc (0 : ℝ) 1, (t, x) ∈ O} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨V, U, _, hU, hV, hxU, hVU⟩ :=
    generalized_tube_lemma (isCompact_Icc (α := ℝ) (a := 0) (b := 1))
      isCompact_singleton hO
      (by
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        obtain rfl := mem_singleton_iff.mp hy
        exact hx t ht)
  exact mem_of_superset (hU.mem_nhds (hxU rfl)) (fun y hy t ht => hVU ⟨hV ht, hy⟩)

universe u v w

section ParameterIntegral

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

private def parameterDerivative {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : ℝ × X → Y) (z : ℝ × X) : X →L[ℝ] Y :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ X)

omit [ProperSpace X] in
private theorem parameterDerivative_contDiffOn
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ × X → Y} {O : Set (ℝ × X)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (parameterDerivative f) O := by
  exact (ContinuousLinearMap.compL ℝ X (ℝ × X) Y).flip
    (ContinuousLinearMap.inr ℝ ℝ X) |>.contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hO (by simp))

private theorem hasFDerivAt_interval_parameterIntegral
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : ℝ × X → Y} {O : Set (ℝ × X)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O)
    {x : X} (hx : ∀ t ∈ Icc (0 : ℝ) 1, (t, x) ∈ O) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, f (t, y))
      (∫ t in (0 : ℝ)..1, parameterDerivative f (t, x)) x := by
  let K := Icc (0 : ℝ) 1
  let U := {y | ∀ t ∈ K, (t, y) ∈ O}
  have hU : IsOpen U := isOpen_forall_interval hO
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hball : Metric.closedBall x (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hKO : K ×ˢ Metric.closedBall x (r / 2) ⊆ O := fun _ h => hball h.2 _ h.1
  have hd := parameterDerivative_contDiffOn hO hf
  obtain ⟨C, hC⟩ := ((isCompact_Icc (α := ℝ) (a := 0) (b := 1)).prod
      (isCompact_closedBall x (r / 2))).bddAbove_image (hd.continuousOn.mono hKO).norm
  have hslice {V : Type u} [NormedAddCommGroup V] [CompleteSpace V] {g : ℝ × X → V}
      (hg : ContinuousOn g O) {y : X} (hy : y ∈ U) :
      IntegrableOn (fun t => g (t, y)) K volume :=
    (hg.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hy t ht)).integrableOn_compact isCompact_Icc
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict K) (s := Metric.ball x (r / 2))
    (bound := fun _ => C) (Metric.ball_mem_nhds x (half_pos hr))
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (hslice hf.continuousOn hy).aestronglyMeasurable
  · exact hslice hf.continuousOn hx
  · exact (hslice hd.continuousOn hx).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with t ht
    intro y hy
    exact hC ⟨(t, y), ⟨ht, Metric.ball_subset_closedBall hy⟩, rfl⟩
  · exact (continuousOn_const.integrableOn_compact isCompact_Icc :
      IntegrableOn (fun _ : ℝ => C) K volume)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with t ht
    intro y hy
    have hty := hKO (show (t, y) ∈ K ×ˢ Metric.closedBall x (r / 2) from
      ⟨ht, Metric.ball_subset_closedBall hy⟩)
    exact ((hf.contDiffAt (hO.mem_nhds hty)).differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right t y)

/-- A smooth coefficient integrated over a fixed compact interval is smooth. -/
private theorem interval_parameterIntegral_contDiffOn
    {O : Set (ℝ × X)} (hO : IsOpen O) :
    ∀ {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      {f : ℝ × X → Y}, ContDiffOn ℝ (⊤ : ℕ∞) f O →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ t in (0 : ℝ)..1, f (t, x))
        {x | ∀ t ∈ Icc (0 : ℝ) 1, (t, x) ∈ O} := by
  let U := {x | ∀ t ∈ Icc (0 : ℝ) 1, (t, x) ∈ O}
  have hU : IsOpen U := isOpen_forall_interval hO
  have go (j : ℕ) :
      ∀ {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        {f : ℝ × X → Y}, ContDiffOn ℝ (⊤ : ℕ∞) f O →
        ContDiffOn ℝ j (fun x => ∫ t in (0 : ℝ)..1, f (t, x)) U := by
    induction j with
    | zero =>
      intro Y _ _ _ f hf
      rw [Nat.cast_zero, contDiffOn_zero]
      intro x hx
      exact (hasFDerivAt_interval_parameterIntegral hO hf hx).continuousAt.continuousWithinAt
    | succ j ih =>
      intro Y _ _ _ f hf
      have hd := fun x (hx : x ∈ U) =>
        hasFDerivAt_interval_parameterIntegral hO hf (x := x) hx
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (ih (parameterDerivative_contDiffOn hO hf)).congr (fun x hx => (hd x hx).fderiv)
  intro Y _ _ _ f hf
  exact contDiffOn_infty.mpr (fun j => go j hf)

end ParameterIntegral

section FiberDivision

variable {B E Y : Type u}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [ProperSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private def verticalDerivative (W : B × E → Y) (z : B × E) : E →L[ℝ] Y :=
  (fderiv ℝ W z).comp (ContinuousLinearMap.inr ℝ B E)

/-- The domain on which the whole radial segment remains inside the chart. -/
private def radialDomain (O : Set (B × E)) : Set (B × E) :=
  {z | ∀ u ∈ Icc (0 : ℝ) 1, (z.1, u • z.2) ∈ O}

private def radialAverage (W : B × E → Y) (z : B × E) : E →L[ℝ] Y :=
  ∫ u in (0 : ℝ)..1, verticalDerivative W (z.1, u • z.2)

private theorem radialAverage_contDiffOn
    {O : Set (B × E)} (hO : IsOpen O) {W : B × E → Y}
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) W O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialAverage W) (radialDomain O) := by
  let scale : ℝ × (B × E) → B × E := fun q => (q.2.1, q.1 • q.2.2)
  have hs : ContDiff ℝ (⊤ : ℕ∞) scale := by
    dsimp [scale]
    fun_prop
  have hD : ContDiffOn ℝ (⊤ : ℕ∞) (verticalDerivative W) O := by
    exact ((ContinuousLinearMap.compL ℝ E (B × E) Y).flip
      (ContinuousLinearMap.inr ℝ B E)).contDiff.comp_contDiffOn
      (hW.fderiv_of_isOpen hO (by simp))
  exact interval_parameterIntegral_contDiffOn (hO.preimage hs.continuous)
    (hD.comp hs.contDiffOn (mapsTo_preimage _ _))

omit [ProperSpace B] [ProperSpace E] in
private theorem radialAverage_zero (W : B × E → Y) (x : B) :
    radialAverage W (x, 0) = verticalDerivative W (x, 0) := by
  simp [radialAverage]

omit [ProperSpace B] [ProperSpace E] in
/-- Fiberwise Hadamard division, with the full base coordinate as parameter. -/
private theorem radialAverage_apply
    {O : Set (B × E)} (hO : IsOpen O) {W : B × E → Y}
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) W O) {z : B × E} (hz : z ∈ radialDomain O) :
    radialAverage W z z.2 = W z - W (z.1, 0) := by
  let path : ℝ → B × E := fun u => (z.1, u • z.2)
  have hp (u : ℝ) : HasDerivAt path (0, z.2) u := by
    simpa [path] using HasDerivAt.prodMk (hasDerivAt_const u z.1)
      ((hasDerivAt_id u).smul_const z.2)
  have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (W ∘ path) (verticalDerivative W (path u) z.2) u :=
    ((hW.contDiffAt (hO.mem_nhds (hz u hu))).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt u (hp u)
  have hpath : Continuous path := by dsimp [path]; fun_prop
  have hcont : ContinuousOn (fun u => verticalDerivative W (path u)) (Icc (0 : ℝ) 1) :=
    ((ContinuousLinearMap.compL ℝ E (B × E) Y).flip
      (ContinuousLinearMap.inr ℝ B E)).continuous.comp_continuousOn
      ((hW.fderiv_of_isOpen hO (m := (0 : ℕ∞)) (by simp)).continuousOn.comp
        hpath.continuousOn hz)
  have hint : IntervalIntegrable (fun u => verticalDerivative W (path u)) volume 0 1 :=
    (by simpa only [uIcc_of_le zero_le_one] using hcont :
      ContinuousOn (fun u => verticalDerivative W (path u)) (uIcc (0 : ℝ) 1)).intervalIntegrable
  let heval : (E →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y z.2
  have hEq : (∫ u in (0 : ℝ)..1, verticalDerivative W (path u) z.2) = radialAverage W z z.2 := by
    simpa only [heval, radialAverage, path, ContinuousLinearMap.apply_apply] using
      heval.intervalIntegral_comp_comm hint
  rw [← hEq]
  have hd' : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (W ∘ path) (verticalDerivative W (path u) z.2) u := by
    rw [uIcc_of_le zero_le_one]
    exact hd
  have hint' : IntervalIntegrable (fun u => verticalDerivative W (path u) z.2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact heval.continuous.comp_continuousOn hcont
  simpa [path] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hint'

end FiberDivision

section CoordinateTransition

variable {B E : Type u}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [ProperSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]

private def coordinateScale (q : ℝ × (B × E)) : B × E :=
  (q.2.1, q.1 • q.2.2)

omit [ProperSpace B] [ProperSpace E] [CompleteSpace E] in
private theorem coordinateScale_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (@coordinateScale B E _ _ ) := by
  unfold coordinateScale
  fun_prop

omit [ProperSpace B] [ProperSpace E] [CompleteSpace E] in
private theorem isOpen_radialDomain {O : Set (B × E)} (hO : IsOpen O) :
    IsOpen (radialDomain O) :=
  isOpen_forall_interval (hO.preimage coordinateScale_contDiff.continuous)

/-- Coordinate extension of the conjugation by fiber homotheties.
The same function supplies an extension across negative times. -/
private theorem coordinateConjugation_contDiffOn
    {O : Set (B × E)} (hO : IsOpen O)
    {F : B × E → B × E} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F O)
    (hzero : ∀ x, (x, 0) ∈ O → F (x, 0) = (x, 0))
    (hvertical : ∀ x, (x, 0) ∈ O →
      verticalDerivative (Prod.snd ∘ F) (x, 0) = ContinuousLinearMap.id ℝ E) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (B × E) =>
        if q.1 = 0 then q.2 else ((F (coordinateScale q)).1, q.1⁻¹ • (F (coordinateScale q)).2))
      (coordinateScale ⁻¹' radialDomain O) := by
  let U := coordinateScale ⁻¹' radialDomain O
  have hscale : ContDiff ℝ (⊤ : ℕ∞) (@coordinateScale B E _ _) :=
    coordinateScale_contDiff
  have hO' : MapsTo coordinateScale U O := by
    intro q hq
    have h := (show ∀ v ∈ Icc (0 : ℝ) 1, ((coordinateScale q).1, v • (coordinateScale q).2) ∈ O from hq)
      1 (by simp)
    simpa only [one_smul, Prod.mk.eta] using h
  have hW : ContDiffOn ℝ (⊤ : ℕ∞) (Prod.snd ∘ F) O := contDiff_snd.comp_contDiffOn hF
  have hD := (radialAverage_contDiffOn hO hW).comp hscale.contDiffOn (mapsTo_preimage _ _)
  have hL := (hD.clm_apply (contDiff_snd.snd.contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (B × E) => q.2.2) U))
  have hbase := contDiff_fst.comp_contDiffOn (hF.comp hscale.contDiffOn hO')
  apply (hbase.prodMk hL).congr
  intro q hq
  have hx : (q.2.1, 0) ∈ O := by
    have hh := (show coordinateScale q ∈ radialDomain O from hq) 0 (by simp)
    simpa only [coordinateScale, zero_smul] using hh
  by_cases ht : q.1 = 0
  · rw [ite_eq_left ht]
    symm
    have hsc : coordinateScale q = (q.2.1, 0) := by simp [coordinateScale, ht]
    change ((F (coordinateScale q)).1,
      radialAverage (Prod.snd ∘ F) (coordinateScale q) q.2.2) = q.2
    rw [hsc, radialAverage_zero, hvertical _ hx, hzero _ hx]
    rfl
  · rw [ite_eq_right ht]
    symm
    have heq := radialAverage_apply hO hW (show coordinateScale q ∈ radialDomain O from hq)
    change radialAverage (Prod.snd ∘ F) (coordinateScale q) (q.1 • q.2.2) =
      (F (coordinateScale q)).2 - (F (q.2.1, 0)).2 at heq
    rw [hzero _ hx, sub_zero, map_smul] at heq
    change ((F (coordinateScale q)).1,
      radialAverage (Prod.snd ∘ F) (coordinateScale q) q.2.2) =
      ((F (coordinateScale q)).1, q.1⁻¹ • (F (coordinateScale q)).2)
    rw [← heq, smul_smul, inv_mul_cancel₀ ht, one_smul]

end CoordinateTransition

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData SmoothManifolds.TangentData
open Bundle
open Specs.Geo06.TubularParametrizations
open Specs.Geo06.TubularUniqueness

section OpenDiffeomorphism

variable {d e l : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A partial homeomorphism whose two directions are smooth on their open domains. -/
private def IsSmoothPartialHomeomorph
    (A : Set (ModelChart d a X)) (B : Set (ModelChart e b Y))
    (f : OpenPartialHomeomorph X Y) : Prop :=
  ManifoldSmoothOn A B f f.source ∧ ManifoldSmoothOn B A f.symm f.target

private theorem IsSmoothPartialHomeomorph.symm
    {A : Set (ModelChart d a X)} {B : Set (ModelChart e b Y)} {f : OpenPartialHomeomorph X Y}
    (hf : IsSmoothPartialHomeomorph A B f) : IsSmoothPartialHomeomorph B A f.symm :=
  ⟨hf.2, hf.1⟩

private theorem IsSmoothPartialHomeomorph.trans
    {A : Set (ModelChart d a X)} {B : Set (ModelChart e b Y)} {C : Set (ModelChart l c Z)}
    {f : OpenPartialHomeomorph X Y} {g : OpenPartialHomeomorph Y Z}
    (hf : IsSmoothPartialHomeomorph A B f) (hg : IsSmoothPartialHomeomorph B C g)
    (hB : IsAtlas B) : IsSmoothPartialHomeomorph A C (f.trans g) := by
  constructor
  · intro x hx
    have hxs : x ∈ f.source ∧ f x ∈ g.source := hx
    exact (ManifoldMaps.manifoldContDiffOn_comp _ A B C hB f g _
      g.source (f.trans g).open_source g.open_source
      (fun _ h => h.2) (fun y hy => hf.1 y hy.1) hg.1) x hx
  · intro z hz
    have hzt : z ∈ g.target ∧ g.symm z ∈ f.target := hz
    exact (ManifoldMaps.manifoldContDiffOn_comp _ C B A hB g.symm f.symm _
      f.target (f.trans g).open_target f.open_target
      (fun _ h => h.2) (fun y hy => hg.2 y hy.1) hf.2) z hz

private theorem IsSmoothPartialHomeomorph.restrOpen
    {A : Set (ModelChart d a X)} {B : Set (ModelChart e b Y)} {f : OpenPartialHomeomorph X Y}
    (hf : IsSmoothPartialHomeomorph A B f) {U : Set X} (hU : IsOpen U) :
    IsSmoothPartialHomeomorph A B (f.restrOpen U hU) := by
  refine ⟨fun x hx => hf.1 x hx.1, fun y hy => hf.2 y ?_⟩
  exact hy.1

end OpenDiffeomorphism

section TubeDiffeomorphism

variable {m n r : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
    {ι : Type v} {E : s → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}

private def tubeInverse [Nonempty (TotalSpace (Euclidean r) E)] (θ : Tube B A) :
    M → TotalSpace (Euclidean r) E :=
  fun x => if hx : x ∈ θ.target then ((θ.bijOn.equiv θ.map).symm ⟨x, hx⟩).val
    else Classical.choice inferInstance

private theorem tubeInverse_smooth [Nonempty (TotalSpace (Euclidean r) E)] (θ : Tube B A) :
    ManifoldSmoothOn A.smoothStructure.val B.totalManifold.smoothStructure.val
      (tubeInverse θ) θ.target := by
  apply (ManifoldMaps.manifoldContDiff_restrict_open _ _ _ _ _ θ.open_target).mpr
  have eq : (fun x : θ.target => tubeInverse θ x.val) =
      (fun x : θ.target => ((θ.bijOn.equiv θ.map).symm x).val) := by
    funext x
    simp only [tubeInverse, dite_eq_left x.property]
  rw [eq]
  exact θ.inverse_smooth

private def tubePartialHomeomorph [Nonempty (TotalSpace (Euclidean r) E)] (θ : Tube B A) :
    OpenPartialHomeomorph (TotalSpace (Euclidean r) E) M where
  toFun := θ.map
  invFun := tubeInverse θ
  source := θ.source
  target := θ.target
  map_source' := θ.bijOn.mapsTo
  map_target' := by
    intro x hx
    simpa only [tubeInverse, dite_eq_left hx] using ((θ.bijOn.equiv θ.map).symm ⟨x, hx⟩).property
  left_inv' := by
    intro z hz
    have h := congrArg Subtype.val ((θ.bijOn.equiv θ.map).symm_apply_apply ⟨z, hz⟩)
    rw [tubeInverse, dite_eq_left (θ.bijOn.mapsTo hz)]
    exact h
  right_inv' := by
    intro x hx
    have h := congrArg Subtype.val ((θ.bijOn.equiv θ.map).apply_symm_apply ⟨x, hx⟩)
    rw [tubeInverse, dite_eq_left hx]
    exact h
  open_source := θ.open_source
  open_target := θ.open_target
  continuousOn_toFun := fun z hz => (θ.smooth z hz).1.continuousWithinAt
  continuousOn_invFun := fun x hx => (tubeInverse_smooth θ x hx).1.continuousWithinAt

private theorem tubePartialHomeomorph_smooth [Nonempty (TotalSpace (Euclidean r) E)]
    (θ : Tube B A) :
    IsSmoothPartialHomeomorph B.totalManifold.smoothStructure.val A.smoothStructure.val
      (tubePartialHomeomorph θ) :=
  ⟨θ.smooth, tubeInverse_smooth θ⟩

private def tubeOfPartialHomeomorph (h : OpenPartialHomeomorph (TotalSpace (Euclidean r) E) M)
    (hh : IsSmoothPartialHomeomorph B.totalManifold.smoothStructure.val A.smoothStructure.val h)
    (hzero : ∀ p : s, (⟨p, 0⟩ : TotalSpace (Euclidean r) E) ∈ h.source)
    (hfix : ∀ p : s, h ⟨p, 0⟩ = p.val) : Tube B A where
  source := h.source
  target := h.target
  open_source := h.open_source
  open_target := h.open_target
  map := h
  bijOn := h.toPartialEquiv.bijOn
  smooth := hh.1
  inverse_smooth := by
    have eq : (fun x : h.target => ((h.toPartialEquiv.bijOn.equiv h).symm x).val) =
        (fun x : h.target => h.symm x.val) := by
      funext x
      let y := (h.toPartialEquiv.bijOn.equiv h).symm x
      apply h.injOn y.property (h.map_target x.property)
      exact (congrArg Subtype.val ((h.toPartialEquiv.bijOn.equiv h).apply_symm_apply x)).trans
        (h.right_inv x.property).symm
    rw [eq]
    exact (ManifoldMaps.manifoldContDiff_restrict_open _ _ _ _ _ h.open_target).mp hh.2
  zero_mem := hzero
  zero_eq := hfix

end TubeDiffeomorphism

/-- It suffices to compare tubes on the canonical normal quotient. -/
theorem tubular_uniqueness_of_normalized
    (h : normalized_tubes_isotopicType.{u}) : tubular_uniquenessType.{u,v,w} := by
  intro m n r₀ r₁ a b M _ s S A N ι₀ ι₁ E₀ E₁ _ _ _ _ _ _
    B₀ B₁ hS hA hi θ₀ θ₁
  obtain ⟨τ₀, h₀⟩ := Geo06.TubularParametrizations.normalize_exists θ₀
  obtain ⟨τ₁, h₁⟩ := Geo06.TubularParametrizations.normalize_exists θ₁
  exact ⟨τ₀, τ₁, h₀, h₁, h hS hA hi τ₀ τ₁⟩

section LocalDifferential

open SmoothManifolds (CurveSide PointDerivation)
open SmoothManifolds.DifferentialData
open private localDifferential_existsUnique localDifferential_curve pullbackSmoothGerm
  pullbackSmoothGerm_rep from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TubularParametrizations

variable {d e l : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {P : SmoothManifold d a X} {Q : SmoothManifold e b Y} {R : SmoothManifold l c Z}
    {x : X} {y : Y} {z : Z} {f : X → Y} {g : Y → Z}

/-- The derivative of a smooth germ at `x`, with its image point specified
explicitly so that the linear maps use fixed tangent spaces. -/
private def IsLocalDifferential (P : SmoothManifold d a X) (Q : SmoothManifold e b Y)
    (f : X → Y) (x : X) (y : Y) (L : TangentSpace P x →ₗ[ℝ] TangentSpace Q y) : Prop :=
  f x = y ∧
    ∀ (v : TangentSpace P x) (j : SmoothGerm Q y) (k : SmoothGerm P x)
      (r : Y → ℝ), Germ.ofFun r = j.val → Germ.ofFun (r ∘ f) = k.val →
        (L v).val j = v.val k

private theorem isLocalDifferential_existsUnique (hxy : f x = y)
    (hf : ManifoldSmoothAt P.smoothStructure.val Q.smoothStructure.val f x) :
    ∃! L, IsLocalDifferential P Q f x y L := by
  subst y
  obtain ⟨L, hL, hu⟩ := localDifferential_existsUnique hf
  exact ⟨L, ⟨rfl, hL⟩, fun K hK => hu K hK.2⟩

private theorem IsLocalDifferential.comp
    {L : TangentSpace P x →ₗ[ℝ] TangentSpace Q y}
    {K : TangentSpace Q y →ₗ[ℝ] TangentSpace R z}
    (hL : IsLocalDifferential P Q f x y L) (hK : IsLocalDifferential Q R g y z K)
    (hg : ManifoldSmoothAt Q.smoothStructure.val R.smoothStructure.val g y) :
    IsLocalDifferential P R (g ∘ f) x z (K.comp L) := by
  obtain ⟨rfl, hL⟩ := hL
  obtain ⟨rfl, hK⟩ := hK
  refine ⟨rfl, ?_⟩
  intro v j k r hj hk
  let q := pullbackSmoothGerm hg j
  have hq := pullbackSmoothGerm_rep hg j hj
  change (K (L v)).val j = v.val k
  rw [hK (L v) j q r hj hq]
  exact hL v q k (r ∘ g) hq hk

private theorem IsLocalDifferential.congr
    {L : TangentSpace P x →ₗ[ℝ] TangentSpace Q y} {f' : X → Y}
    (hL : IsLocalDifferential P Q f x y L) (h : f =ᶠ[𝓝 x] f') :
    IsLocalDifferential P Q f' x y L := by
  refine ⟨h.eq_of_nhds.symm.trans hL.1, ?_⟩
  intro v j k r hj hk
  exact hL.2 v j k r hj ((Germ.coe_eq.mpr (h.fun_comp r)).trans hk)

private theorem IsLocalDifferential.curve
    {L : TangentSpace P x →ₗ[ℝ] TangentSpace Q y}
    (hL : IsLocalDifferential P Q f x y L)
    (hf : ManifoldSmoothAt P.smoothStructure.val Q.smoothStructure.val f x)
    {γ : ℝ → X} {v : TangentSpace P x}
    (hγ : CurveRepresentsDerivation P x .twoSided γ v) :
    CurveRepresentsDerivation Q y .twoSided (f ∘ γ) (L v) := by
  obtain ⟨rfl, hL⟩ := hL
  exact localDifferential_curve hf hL hγ

end LocalDifferential

section SmoothTime

open private chart_germ_of_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps

variable {d e l : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {P : SmoothManifold d a X} {Q : SmoothManifold e b Y} {R : SmoothManifold l c Z}

private def TimeChartExtension (h : ℝ × X → Y) (z : ℝ × X)
    (j : ModelChart d a X) (k : ModelChart e b Y) : Prop :=
  ∃ V : Set (ℝ × Euclidean d), IsOpen V ∧ (z.1, (j z.2).val) ∈ V ∧
    ∃ G : ℝ × Euclidean d → Euclidean e, ContDiffOn ℝ (⊤ : ℕ∞) G V ∧
      (fun q : ℝ × X => G (q.1, (j q.2).val)) =ᶠ[𝓝 z] fun q => (k (h q)).val

private def SmoothTimeAt (P : SmoothManifold d a X) (Q : SmoothManifold e b Y)
    (h : ℝ × X → Y) (z : ℝ × X) : Prop :=
  ContinuousAt h z ∧ ∀ j ∈ P.smoothStructure.val, ∀ k ∈ Q.smoothStructure.val,
    z.2 ∈ j.source → h z ∈ k.source → TimeChartExtension h z j k

private theorem TimeChartExtension.chart_precomp
    {h : ℝ × X → Y} {z : ℝ × X}
    {j j' : ModelChart d a X} {k : ModelChart e b Y}
    (hh : TimeChartExtension h z j k) (hj : ChartContDiffAt ⊤ j' j id z.2) :
    TimeChartExtension h z j' k := by
  obtain ⟨U, hU, hzU, J, hJ, hEqJ⟩ := hj
  obtain ⟨W, hW, hzW, F, hF, hEqF⟩ := hh
  let K : ℝ × Euclidean d → ℝ × Euclidean d := fun v => (v.1, J v.2)
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K (Prod.snd ⁻¹' U) :=
    contDiff_fst.contDiffOn.prodMk
      (hJ.comp contDiff_snd.contDiffOn (mapsTo_preimage _ _))
  have hzJ : J (j' z.2).val = (j z.2).val := hEqJ.eq_of_nhds
  refine ⟨Prod.snd ⁻¹' U ∩ K ⁻¹' W,
    hK.continuousOn.isOpen_inter_preimage (hU.preimage continuous_snd) hW,
    ⟨hzU, by change (z.1, J (j' z.2).val) ∈ W; rwa [hzJ]⟩,
    F ∘ K, hF.comp (hK.mono inter_subset_left) (fun _ hx => hx.2), ?_⟩
  have hEq := hEqJ.comp_tendsto continuous_snd.continuousAt
  exact ((EventuallyEq.rfl.prodMk hEq).fun_comp F).trans hEqF

private theorem TimeChartExtension.chart_postcomp
    {h : ℝ × X → Y} {z : ℝ × X} {g : Y → Z}
    {j : ModelChart d a X} {k : ModelChart e b Y} {j' : ModelChart l c Z}
    (hh : TimeChartExtension h z j k) (hcont : ContinuousAt h z)
    (hg : ChartContDiffAt ⊤ k j' g (h z)) :
    TimeChartExtension (g ∘ h) z j j' := by
  obtain ⟨U, hU, hzU, F, hF, hEqF⟩ := hh
  obtain ⟨V, hV, hzV, G, hG, hEqG⟩ := hg
  have hAt : F (z.1, (j z.2).val) = (k (h z)).val := hEqF.eq_of_nhds
  refine ⟨U ∩ F ⁻¹' V, hF.continuousOn.isOpen_inter_preimage hU hV,
    ⟨hzU, by change F (z.1, (j z.2).val) ∈ V; rwa [hAt]⟩,
    G ∘ F, hG.comp (hF.mono inter_subset_left) (fun _ hx => hx.2), ?_⟩
  exact (hEqF.fun_comp G).trans (hEqG.comp_tendsto hcont)

private theorem smoothTimeAt_of_oneChart {h : ℝ × X → Y} {z : ℝ × X}
    (hf : ContinuousAt h z)
    {j : ModelChart d a X} (hj : j ∈ P.smoothStructure.val) (hzj : z.2 ∈ j.source)
    {k : ModelChart e b Y} (hk : k ∈ Q.smoothStructure.val) (hzk : h z ∈ k.source)
    (hh : TimeChartExtension h z j k) : SmoothTimeAt P Q h z := by
  refine ⟨hf, fun j' hj' k' hk' hzj' hzk' => ?_⟩
  have hsrc := chart_germ_of_compatible (P.smoothStructure.property.1.2 j' hj' j hj) hzj' hzj
  have htgt := chart_germ_of_compatible (Q.smoothStructure.property.1.2 k hk k' hk') hzk hzk'
  exact (hh.chart_precomp hsrc).chart_postcomp hf htgt

private theorem SmoothTimeAt.postcomp {h : ℝ × X → Y} {z : ℝ × X} {g : Y → Z}
    (hh : SmoothTimeAt P Q h z)
    (hg : ManifoldSmoothAt Q.smoothStructure.val R.smoothStructure.val g (h z)) :
    SmoothTimeAt P R (g ∘ h) z := by
  refine ⟨hg.1.comp hh.1, fun j hj k hk hzj hzk => ?_⟩
  obtain ⟨k', hk', hzk'⟩ := Q.smoothStructure.property.1.1 (h z)
  exact (hh.2 j hj k' hk' hzj hzk').chart_postcomp hh.1 (hg.2 k' hk' k hk hzk' hzk)

private theorem SmoothTimeAt.slice {h : ℝ × X → Y} {t : ℝ} {x : X}
    (hh : SmoothTimeAt P Q h (t, x)) :
    ManifoldSmoothAt P.smoothStructure.val Q.smoothStructure.val (fun y => h (t, y)) x := by
  let K : X → ℝ × X := fun y => (t, y)
  have hK : Continuous K := continuous_const.prodMk continuous_id
  refine ⟨hh.1.comp_of_eq hK.continuousAt rfl, fun j hj k hk hxj hxk => ?_⟩
  obtain ⟨W, hW, hzW, F, hF, hEq⟩ := hh.2 j hj k hk hxj hxk
  let L : Euclidean d → ℝ × Euclidean d := fun v => (t, v)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L := contDiff_const.prodMk contDiff_id
  exact ⟨L ⁻¹' W, hW.preimage hL.continuous, hzW, F ∘ L,
    hF.comp hL.contDiffOn (mapsTo_preimage _ _), hEq.comp_tendsto hK.continuousAt⟩

private theorem smoothFamilyOn_of_smoothTimeAt {h : ℝ × X → Y} {U : Set X}
    (hh : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ U, SmoothTimeAt P Q h z) :
    IsSmoothFamilyOn P Q h U := by
  intro z hz
  refine ⟨(hh z hz).1.continuousWithinAt, fun j hj k hk hzj hzk => ?_⟩
  obtain ⟨V, hV, hzV, G, hG, hEq⟩ := (hh z hz).2 j hj k hk hzj hzk
  exact ⟨V, hV, hzV, G, hG, hEq.filter_mono nhdsWithin_le_nhds⟩

end SmoothTime

section BundleScale

variable {m r : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold m a P} {ι : Type v} {E : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E)

private def scaleBundle (t : ℝ) (z : TotalSpace (Euclidean r) E) :
    TotalSpace (Euclidean r) E :=
  ⟨z.proj, t • z.snd⟩

private theorem scaleBundle_chart (i : ι) (c : ModelChart m a P) (t : ℝ)
    (z : TotalSpace (Euclidean r) E) (hz : z.proj ∈ (B.trivialization i).baseSet) :
    let C := B.coordinates.linearEquiv
    let k := bundleChart B.coordinates (B.trivialization i) c
    (k (scaleBundle t z)).val = C (coordinateScale (t, C.symm (k z).val)) := by
  let e := B.trivialization i
  let : e.IsLinear ℝ := B.linear i
  intro C k
  change (bundleChart B.coordinates e c (scaleBundle t z)).val =
    C (coordinateScale (t, C.symm (bundleChart B.coordinates e c z).val))
  rw [bundleChart_val B.coordinates e c (scaleBundle t z) hz,
    bundleChart_val B.coordinates e c z hz]
  simp only [C, ContinuousLinearEquiv.symm_apply_apply, coordinateScale]
  congr 1
  change ((c z.proj).val, (e ⟨z.proj, t • z.snd⟩).2) =
    ((c z.proj).val, t • (e ⟨z.proj, z.snd⟩).2)
  rw [← e.linearEquivAt_apply (R := ℝ) z.proj hz, ← e.linearEquivAt_apply (R := ℝ) z.proj hz,
    LinearEquiv.map_smul]

private theorem scaleBundle_smoothTimeAt (q : ℝ × TotalSpace (Euclidean r) E) :
    SmoothTimeAt B.totalManifold B.totalManifold
      (fun q : ℝ × TotalSpace (Euclidean r) E => scaleBundle q.1 q.2) q := by
  obtain ⟨i, hi⟩ := B.covers q.2.proj
  obtain ⟨c, hc, hqc⟩ := S.smoothStructure.property.1.1 q.2.proj
  let e := B.trivialization i
  let k := bundleChart B.coordinates e c
  let H : ℝ × TotalSpace (Euclidean r) E → TotalSpace (Euclidean r) E :=
    fun y => scaleBundle y.1 y.2
  have hk : k ∈ B.totalManifold.smoothStructure.val := B.chart_mem i c hc
  have hbase : q.2.proj ∈ e.baseSet := by simpa only [e, B.trivialization_baseSet] using hi
  have hqk : q.2 ∈ k.source :=
    (mem_bundleChart_source B.coordinates e c q.2).mpr ⟨hbase, hqc⟩
  have hsource (y : ℝ × TotalSpace (Euclidean r) E) (hy : y.2 ∈ k.source) :
      H y ∈ k.source :=
    (mem_bundleChart_source B.coordinates e c (H y)).mpr
      ((mem_bundleChart_source B.coordinates e c y.2).mp hy)
  let C := B.coordinates.linearEquiv
  let F : ℝ × Euclidean (m + r) → Euclidean (m + r) :=
    fun y => C (coordinateScale (y.1, C.symm y.2))
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    C.contDiff.comp (coordinateScale_contDiff.comp
      (contDiff_fst.prodMk (C.symm.contDiff.comp contDiff_snd)))
  have heq : (fun y : ℝ × TotalSpace (Euclidean r) E => F (y.1, (k y.2).val))
      =ᶠ[𝓝 q] (fun y => (k (H y)).val) := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (k.open_source.mem_nhds hqk)]
      with y hy
    exact (scaleBundle_chart B i c y.1 y.2 ((mem_bundleChart_source _ _ _ _).mp hy).1).symm
  have hcoord : ContinuousAt (fun y => (k (H y)).val) q := by
    apply ContinuousAt.congr _ heq
    exact hF.continuous.continuousAt.comp
      (continuous_fst.continuousAt.prodMk
        ((continuous_subtype_val.continuousAt.comp (k.continuousAt hqk)).comp
          continuous_snd.continuousAt))
  have hhomeo : ContinuousAt H q := by
    have hcont : ContinuousAt (fun y => k (H y)) q :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hcoord
    have hcomp : ContinuousAt (fun y => k.symm (k (H y))) q :=
      ContinuousAt.comp (f := fun y => k (H y))
        (k.symm.continuousAt (k.map_source (hsource q hqk))) hcont
    apply hcomp.congr
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (k.open_source.mem_nhds hqk)]
      with y hy
    exact k.left_inv (hsource y hy)
  exact smoothTimeAt_of_oneChart hhomeo hk hqk hk (hsource q hqk)
    ⟨univ, isOpen_univ, mem_univ _, F, hF.contDiffOn, heq⟩

private def bundleScalingHomeomorph (t : ℝ) (ht : t ≠ 0) :
    TotalSpace (Euclidean r) E ≃ₜ TotalSpace (Euclidean r) E where
  toFun := scaleBundle t
  invFun := scaleBundle t⁻¹
  left_inv := by
    rintro ⟨p, v⟩
    change TotalSpace.mk p (t⁻¹ • (t • v)) = TotalSpace.mk p v
    rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
  right_inv := by
    rintro ⟨p, v⟩
    change TotalSpace.mk p (t • (t⁻¹ • v)) = TotalSpace.mk p v
    rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
  continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
    ((scaleBundle_smoothTimeAt B (t, x)).slice).1
  continuous_invFun := continuous_iff_continuousAt.mpr fun x =>
    ((scaleBundle_smoothTimeAt B (t⁻¹, x)).slice).1

private theorem bundleScalingHomeomorph_smooth (t : ℝ) (ht : t ≠ 0) :
    IsSmoothPartialHomeomorph B.totalManifold.smoothStructure.val
      B.totalManifold.smoothStructure.val (bundleScalingHomeomorph B t ht).toOpenPartialHomeomorph :=
  ⟨fun x _ => (scaleBundle_smoothTimeAt B (t, x)).slice,
    fun x _ => (scaleBundle_smoothTimeAt B (t⁻¹, x)).slice⟩

end BundleScale

section NormalTransition

open SmoothManifolds.DifferentialData

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
    {N : NormalBundle S A Subtype.val}

local instance normalTotalTopology (N : NormalBundle S A Subtype.val) :
    TopologicalSpace (NormalTotal N) := normalTopology N

local instance normalTotalNonempty (N : NormalBundle S A Subtype.val) [Nonempty s] :
    Nonempty (NormalTotal N) := ⟨⟨Classical.choice inferInstance, 0⟩⟩

private abbrev normalZero (p : s) : NormalTotal N := ⟨p, 0⟩

private abbrev normalTubeHomeomorph [Nonempty s] (τ : NormalizedTube N) :
    OpenPartialHomeomorph (NormalTotal N) M :=
  tubePartialHomeomorph τ.tube

private abbrev normalTransition [Nonempty s] (τ₀ τ₁ : NormalizedTube N) :
    OpenPartialHomeomorph (NormalTotal N) (NormalTotal N) :=
  (normalTubeHomeomorph τ₁).trans (normalTubeHomeomorph τ₀).symm

private theorem normalTransition_smooth [Nonempty s] (τ₀ τ₁ : NormalizedTube N) :
    IsSmoothPartialHomeomorph (normalBundle N).totalManifold.smoothStructure.val
      (normalBundle N).totalManifold.smoothStructure.val (normalTransition τ₀ τ₁) :=
  (tubePartialHomeomorph_smooth τ₁.tube).trans
    (tubePartialHomeomorph_smooth τ₀.tube).symm A.smoothStructure.property.1.1

private theorem normalTransition_zero_mem [Nonempty s] (τ₀ τ₁ : NormalizedTube N) (p : s) :
    normalZero (N := N) p ∈ (normalTransition τ₀ τ₁).source := by
  refine ⟨τ₁.tube.zero_mem p, ?_⟩
  change τ₁.tube.map ⟨p, 0⟩ ∈ τ₀.tube.target
  rw [τ₁.tube.zero_eq p, ← τ₀.tube.zero_eq p]
  exact τ₀.tube.bijOn.mapsTo (τ₀.tube.zero_mem p)

private theorem normalTransition_zero [Nonempty s] (τ₀ τ₁ : NormalizedTube N) (p : s) :
    normalTransition τ₀ τ₁ (normalZero (N := N) p) = normalZero p := by
  change (normalTubeHomeomorph τ₀).symm (τ₁.tube.map ⟨p, 0⟩) = normalZero p
  rw [τ₁.tube.zero_eq p, ← τ₀.tube.zero_eq p]
  exact (normalTubeHomeomorph τ₀).left_inv (τ₀.tube.zero_mem p)

/-- A partial diffeomorphism has an injective derivative at every point of its source. -/
private theorem IsLocalDifferential.injective_of_partialHomeomorph
    {d e : ℕ} {c k : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {P : SmoothManifold d c X} {Q : SmoothManifold e k Y}
    {f : OpenPartialHomeomorph X Y} (hf : IsSmoothPartialHomeomorph
      P.smoothStructure.val Q.smoothStructure.val f)
    {x : X} (hx : x ∈ f.source) {y : Y}
    {L : TangentSpace P x →ₗ[ℝ] TangentSpace Q y}
    (hL : IsLocalDifferential P Q f x y L) :
    Function.Injective L := by
  have hy : y ∈ f.target := hL.1 ▸ f.map_source hx
  have hxy : f.symm y = x := by rw [← hL.1, f.left_inv hx]
  obtain ⟨K, hK, _⟩ := isLocalDifferential_existsUnique hxy (hf.2 y hy)
  have heq : (f.symm ∘ f) =ᶠ[𝓝 x] id := by
    filter_upwards [f.open_source.mem_nhds hx] with p hp
    exact f.left_inv hp
  have hk := (hL.comp hK (hf.2 y hy)).congr heq
  have hid : IsLocalDifferential P P id x x (LinearMap.id : TangentSpace P x →ₗ[ℝ] TangentSpace P x) :=
    ⟨rfl, TangentDifferential.differential_id P x⟩
  have ⟨_, hD, hu⟩ := isLocalDifferential_existsUnique (P := P) (Q := P) (f := id) rfl
    (ManifoldMaps.manifoldContDiff_id _ _ P.smoothStructure.property.1 x)
  have hinv : K.comp L = LinearMap.id := (hu _ hk).trans (hu _ hid).symm
  exact Function.LeftInverse.injective (g := K) (fun v => DFunLike.congr_fun hinv v)

private theorem normalized_localDifferential [Nonempty s] (τ : NormalizedTube N) (p : s)
    (L : TangentSpace (normalBundle N).totalManifold (normalZero p) →ₗ[ℝ] TangentSpace A p.val)
    (hL : IsLocalDifferential (normalBundle N).totalManifold A τ.tube.map (normalZero p) p.val L)
    (v : NormalFiber N p) {w : TangentSpace (normalBundle N).totalManifold (normalZero p)}
    (hw : IsVerticalTangent (normalBundle N) p v w) :
    normalProjection N p (L w) = v := by
  have hrep : τ.tube.IsVerticalImage p v (L w) :=
    hL.curve (τ.tube.smooth _ (τ.tube.zero_mem p)) hw
  obtain ⟨D, hD, hval⟩ := τ.normalized p v
  obtain ⟨K, _, hK⟩ := Geo06.TubularParametrizations.verticalImage_existsUnique τ.tube p v
  have heq : L w = D := (hK _ hrep).trans (hK _ hD).symm
  simpa only [heq] using hval

set_option maxHeartbeats 800000 in
/-- The difference between the derivative of the transition applied to a
vertical velocity and the original velocity is tangent to the zero section. -/
private theorem normalTransition_vertical_difference [Nonempty s]
    (hi : IsSmoothMap S A Subtype.val) (τ₀ τ₁ : NormalizedTube N) (p : s)
    (L : TangentSpace (normalBundle N).totalManifold (normalZero p) →ₗ[ℝ]
      TangentSpace (normalBundle N).totalManifold (normalZero p))
    (hL : IsLocalDifferential (normalBundle N).totalManifold (normalBundle N).totalManifold
      (normalTransition τ₀ τ₁) (normalZero p) (normalZero p) L)
    (J : TangentSpace S p →ₗ[ℝ] TangentSpace (normalBundle N).totalManifold (normalZero p))
    (hJ : IsLocalDifferential S (normalBundle N).totalManifold
      normalZero p (normalZero p) J)
    (v : NormalFiber N p) {w : TangentSpace (normalBundle N).totalManifold (normalZero p)}
    (hw : IsVerticalTangent (normalBundle N) p v w) :
    L w - w ∈ LinearMap.range J := by
  let f₀ := normalTubeHomeomorph τ₀
  let f₁ := normalTubeHomeomorph τ₁
  let F := normalTransition τ₀ τ₁
  let B := normalBundle N
  let q := normalZero (N := N) p
  have h₀ : ManifoldSmoothAt B.totalManifold.smoothStructure.val A.smoothStructure.val f₀ q :=
    τ₀.tube.smooth _ (τ₀.tube.zero_mem p)
  have h₁ : ManifoldSmoothAt B.totalManifold.smoothStructure.val A.smoothStructure.val f₁ q :=
    τ₁.tube.smooth _ (τ₁.tube.zero_mem p)
  obtain ⟨L₀, hL₀, _⟩ := isLocalDifferential_existsUnique (τ₀.tube.zero_eq p) h₀
  obtain ⟨L₁, hL₁, huniq⟩ := isLocalDifferential_existsUnique (τ₁.tube.zero_eq p) h₁
  have hLeq : (f₀ ∘ F) =ᶠ[𝓝 q] f₁ := by
    filter_upwards [F.open_source.mem_nhds (normalTransition_zero_mem τ₀ τ₁ p)] with x hx
    have htarget : f₁ x ∈ f₀.target := hx.2
    exact f₀.right_inv htarget
  have hLcomp : L₀.comp L = L₁ :=
    (huniq _ ((hL.comp hL₀ h₀).congr hLeq)).trans (huniq _ hL₁).symm
  have hJcomp : L₀.comp J = N.differential p := by
    have h := (hJ.comp hL₀ h₀).congr (Eventually.of_forall τ₀.tube.zero_eq)
    obtain ⟨D, _, hD⟩ := isLocalDifferential_existsUnique (f := Subtype.val) rfl (hi p)
    exact (hD _ h).trans (hD _ ⟨rfl, N.isDifferential p⟩).symm
  have h₀w := normalized_localDifferential τ₀ p L₀ hL₀ v hw
  have h₁w := normalized_localDifferential τ₁ p L₁ hL₁ v hw
  have heq : L₀ (L w) = L₁ w := DFunLike.congr_fun hLcomp w
  let prj := normalProjection N p
  have hker : prj (L₀ (L w - w)) = 0 :=
    calc
      prj (L₀ (L w - w)) = prj (L₀ (L w) - L₀ w) := congrArg prj (map_sub L₀ (L w) w)
      _ = prj (L₀ (L w)) - prj (L₀ w) := prj.map_sub _ _
      _ = prj (L₁ w) - prj (L₀ w) := congrArg (fun z => prj z - prj (L₀ w)) heq
      _ = v - v := congrArg₂ (· - ·) h₁w h₀w
      _ = 0 := sub_self v
  obtain ⟨j, hj⟩ := (Submodule.Quotient.mk_eq_zero _).mp hker
  have hinj : Function.Injective L₀ := hL₀.injective_of_partialHomeomorph
    (tubePartialHomeomorph_smooth τ₀.tube) (τ₀.tube.zero_mem p)
  refine ⟨j, hinj ?_⟩
  change (L₀.comp J) j = L₀ (L w - w)
  exact (DFunLike.congr_fun hJcomp j).trans hj

end NormalTransition

section BundleCoordinates

open SmoothManifolds.BoundaryData SmoothManifolds.ProductData
open SmoothManifolds (coordinateDerivationEquiv coordinateDerivationMap coordinateGerm
  curve_coordinate_values)
open SmoothManifolds.DifferentialData


variable {m r : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold m a P} {ι : Type v} {E : P → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (i : ι) (c : ModelChart m a P)

private def splitBundleChart (z : TotalSpace (Euclidean r) E) :
    Euclidean m × Euclidean r :=
  B.coordinates.linearEquiv.symm ((bundleChart B.coordinates (B.trivialization i) c) z).val

private theorem splitBundleChart_apply (z : TotalSpace (Euclidean r) E)
    (hz : z.proj ∈ (B.trivialization i).baseSet) :
    splitBundleChart B i c z = ((c z.proj).val, (B.trivialization i z).2) := by
  rw [splitBundleChart, bundleChart_val _ _ _ _ hz, ContinuousLinearEquiv.symm_apply_apply]

private theorem splitBundleChart_zero (p : P) (hp : p ∈ (B.trivialization i).baseSet) :
    splitBundleChart B i c ⟨p, 0⟩ = ((c p).val, 0) := by
  let := B.linear i
  rw [splitBundleChart_apply B i c ⟨p, 0⟩ hp]
  rw [← (B.trivialization i).linearEquivAt_apply (R := ℝ) p hp (0 : E p), map_zero]

private theorem splitBundleChart_zero_iff (z : TotalSpace (Euclidean r) E)
    (hz : z.proj ∈ (B.trivialization i).baseSet) :
    (splitBundleChart B i c z).2 = 0 ↔ z = ⟨z.proj, 0⟩ := by
  let := B.linear i
  rw [splitBundleChart_apply B i c z hz]
  rcases z with ⟨p, v⟩
  change (B.trivialization i ⟨p, v⟩).2 = 0 ↔ TotalSpace.mk p v = TotalSpace.mk p 0
  rw [← (B.trivialization i).linearEquivAt_apply (R := ℝ) p hz v]
  constructor
  · intro hv
    have h : (B.trivialization i).linearEquivAt ℝ p hz v =
        (B.trivialization i).linearEquivAt ℝ p hz 0 :=
      hv.trans ((B.trivialization i).linearEquivAt ℝ p hz).map_zero.symm
    rw [((B.trivialization i).linearEquivAt ℝ p hz).injective h]
  · rintro h
    have hv := TotalSpace.mk_inj.mp h
    rw [hv, map_zero]

private theorem bundleChart_interior
    (hS : intrinsicBoundary S = ∅) (hc : c ∈ S.smoothStructure.val)
    {z : TotalSpace (Euclidean r) E}
    (hz : z ∈ (bundleChart B.coordinates (B.trivialization i) c).source) :
    ((bundleChart B.coordinates (B.trivialization i) c) z).val ∈
      interior (modelSet (m + r) (productKind m a r .euclidean)) := by
  have ⟨hb, hzc⟩ := (mem_bundleChart_source _ _ _ _).mp hz
  have hcz : (c z.proj).val ∈ interior (modelSet m a) := by
    by_contra h
    have hm : z.proj ∈ intrinsicBoundary S :=
      ⟨c, hc, hzc, (SmoothManifolds.mem_modelFace_iff_not_mem_interior (c z.proj)).mpr h⟩
    rw [hS] at hm
    exact hm
  let C := B.coordinates.linearEquiv
  have hOpen : IsOpen (C.symm ⁻¹' (interior (modelSet m a) ×ˢ (univ : Set (Euclidean r)))) :=
    (isOpen_interior.prod isOpen_univ).preimage C.symm.continuous
  have hSub : C.symm ⁻¹' (interior (modelSet m a) ×ˢ (univ : Set (Euclidean r))) ⊆
      modelSet (m + r) (productKind m a r .euclidean) := by
    intro y hy
    change C.symm y ∈ interior (modelSet m a) ×ˢ (univ : Set (Euclidean r)) at hy
    have hy' := (B.coordinates.mem_model (C.symm y)).mpr
      ⟨interior_subset hy.1, by simp [modelSet]⟩
    simpa only [C, ContinuousLinearEquiv.apply_symm_apply] using hy'
  apply interior_maximal hSub hOpen
  rw [mem_preimage, bundleChart_val _ _ _ _ hb]
  exact ⟨by simpa only [C, ContinuousLinearEquiv.symm_apply_apply] using hcz, mem_univ _⟩

private theorem isChartCoordinates_coordinateDerivationEquiv
    {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (P : SmoothManifold n a X) (p : X) (k : ModelChart n a X)
    (hk : k ∈ P.smoothStructure.val) (hp : p ∈ k.source) :
    IsChartCoordinates P p k (coordinateDerivationEquiv P p k hk hp) :=
  ⟨coordinateGerm P p k hk hp, fun _ => rfl, fun _ _ => rfl⟩

private theorem coordinateDerivationMap_of_curve
    {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {P : SmoothManifold n a X} {p : X} {k : ModelChart n a X}
    (hk : k ∈ P.smoothStructure.val) (hp : p ∈ k.source)
    {γ : ℝ → X} {v : TangentSpace P p} {w : Euclidean n}
    (hγ : CurveRepresentsDerivation P p .twoSided γ v)
    (hvel : HasDerivAt (fun t => (k (γ t)).val) w 0) :
    coordinateDerivationMap P p k hk hp v = w :=
  funext (curve_coordinate_values P p k hk hp .twoSided γ v hγ w hvel.hasDerivWithinAt)

private theorem bundleChart_fiberRay_hasDeriv (p : P) (hp : p ∈ (B.trivialization i).baseSet)
    (v : E p) :
    let C := B.coordinates.linearEquiv
    let k := bundleChart B.coordinates (B.trivialization i) c
    HasDerivAt (fun t => (k (fiberRay p v t)).val)
      (C (0, (B.trivialization i ⟨p, v⟩).2)) 0 := by
  let := B.linear i
  intro C k
  let z := (B.trivialization i ⟨p, v⟩).2
  have h : HasDerivAt (fun t : ℝ => ((c p).val, t • z)) (0, z) 0 := by
    simpa using HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (c p).val)
      ((hasDerivAt_id (0 : ℝ)).smul_const z)
  apply (C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  change ((bundleChart B.coordinates (B.trivialization i) c) (fiberRay p v t)).val = _
  rw [bundleChart_val _ _ _ _ hp]
  change C ((c p).val, (B.trivialization i ⟨p, t • v⟩).2) = C ((c p).val, t • z)
  rw [← (B.trivialization i).linearEquivAt_apply (R := ℝ) p hp (t • v),
    map_smul, (B.trivialization i).linearEquivAt_apply]

private theorem bundleChart_zeroSection_derivative
    {p : P} (hc : c ∈ S.smoothStructure.val) (hpc : p ∈ c.source)
    (hpi : p ∈ (B.trivialization i).baseSet)
    (J : TangentSpace S p →ₗ[ℝ] TangentSpace B.totalManifold ⟨p, 0⟩)
    (hJ : IsLocalDifferential S B.totalManifold (fun q => ⟨q, 0⟩) p ⟨p, 0⟩ J)
    (v : TangentSpace S p) :
    let C := B.coordinates.linearEquiv
    let k := bundleChart B.coordinates (B.trivialization i) c
    let hk := B.chart_mem i c hc
    let hpk := (mem_bundleChart_source B.coordinates (B.trivialization i) c _).mpr ⟨hpi, hpc⟩
    (C.symm (coordinateDerivationMap B.totalManifold ⟨p, 0⟩ k hk hpk (J v))).2 = 0 := by
  intro C k hk hpk
  let H : Euclidean m →L[ℝ] Euclidean (m + r) :=
    C.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euclidean m) (Euclidean r))
  have hEq : (fun q : P => H (c q).val) =ᶠ[𝓝 p] (fun q => (k ⟨q, 0⟩).val) := by
    filter_upwards [(B.trivialization i).open_baseSet.mem_nhds hpi] with q hq
    exact (congrArg C (splitBundleChart_zero B i c q hq)).symm.trans
      (C.apply_symm_apply _)
  have hder := TangentDifferential.differential_jacobian S B.totalManifold
    (fun q => ⟨q, 0⟩) B.zero_smooth p J hJ.2 c k hc hk hpc hpk
    (coordinateDerivationEquiv S p c hc hpc) (coordinateDerivationEquiv B.totalManifold ⟨p, 0⟩ k hk hpk)
    (isChartCoordinates_coordinateDerivationEquiv S p c hc hpc)
    (isChartCoordinates_coordinateDerivationEquiv B.totalManifold ⟨p, 0⟩ k hk hpk)
    univ H isOpen_univ (mem_univ _) H.contDiff.contDiffOn hEq v
  rw [H.fderiv] at hder
  change coordinateDerivationMap B.totalManifold ⟨p, 0⟩ k hk hpk (J v) =
    C (coordinateDerivationEquiv S p c hc hpc v, 0) at hder
  rw [hder, ContinuousLinearEquiv.symm_apply_apply]

end BundleCoordinates

section ChartTransition

open SmoothManifolds.BoundaryData SmoothManifolds.ProductData
open SmoothManifolds (coordinateDerivationMap)
open SmoothManifolds.DifferentialData

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
    {N : NormalBundle S A Subtype.val} [Nonempty s]

local instance : TopologicalSpace (NormalTotal N) := normalTopology N

private theorem chartTransition_verticalDerivative
    (hi : IsSmoothMap S A Subtype.val) (τ₀ τ₁ : NormalizedTube N) (p : s)
    (i : s) (c : ModelChart m a s) (hc : c ∈ S.smoothStructure.val)
    (hpc : p ∈ c.source) (hpi : p ∈ ((normalBundle N).trivialization i).baseSet)
    (F : Euclidean m × Euclidean (n - m) → Euclidean m × Euclidean (n - m))
    (hF : DifferentiableAt ℝ F ((c p).val, 0))
    (hEq : F ∘ splitBundleChart (normalBundle N) i c =ᶠ[𝓝 (normalZero (N := N) p)]
      splitBundleChart (normalBundle N) i c ∘ normalTransition τ₀ τ₁) :
    verticalDerivative (Prod.snd ∘ F) ((c p).val, 0) =
      ContinuousLinearMap.id ℝ (Euclidean (n - m)) := by
  let B := normalBundle N
  let C := B.coordinates.linearEquiv
  let e := B.trivialization i
  let k := bundleChart B.coordinates e c
  let : e.IsLinear ℝ := B.linear i
  let O := normalZero (N := N) p
  have hk : k ∈ B.totalManifold.smoothStructure.val := B.chart_mem i c hc
  have hpk : O ∈ k.source := (mem_bundleChart_source _ _ _ _).mpr ⟨hpi, hpc⟩
  let T := coordinateDerivationMap B.totalManifold O k hk hpk
  let Lc := (ContinuousLinearMap.snd ℝ (Euclidean m) (Euclidean (n - m))).comp
    C.symm.toContinuousLinearMap
  let Tv := Lc.toLinearMap.comp T
  let G := normalTransition τ₀ τ₁
  have hG : ManifoldSmoothAt B.totalManifold.smoothStructure.val
      B.totalManifold.smoothStructure.val G O :=
    (normalTransition_smooth τ₀ τ₁).1 _ (normalTransition_zero_mem τ₀ τ₁ p)
  obtain ⟨L, hL, _⟩ := isLocalDifferential_existsUnique (normalTransition_zero τ₀ τ₁ p) hG
  obtain ⟨J, hJ, _⟩ := isLocalDifferential_existsUnique
    (f := normalZero (N := N)) rfl (B.zero_smooth p)
  ext d : 1
  let v := (e.linearEquivAt ℝ p hpi).symm d
  have hv : (e ⟨p, v⟩).2 = d := by
    rw [← e.linearEquivAt_apply (R := ℝ) p hpi v]
    exact (e.linearEquivAt ℝ p hpi).apply_symm_apply d
  obtain ⟨w, hw, _⟩ := Geo06.TubularParametrizations.verticalTangent_existsUnique B p v
  have hγ := bundleChart_fiberRay_hasDeriv B i c p hpi v
  change HasDerivAt (fun u => (k (fiberRay p v u)).val) (C (0, (e ⟨p, v⟩).2)) 0 at hγ
  rw [hv] at hγ
  have hwcoord : T w = C (0, d) := coordinateDerivationMap_of_curve hk hpk hw hγ
  have hwVert : Tv w = d := by
    change (C.symm (T w)).2 = d
    rw [hwcoord, C.symm_apply_apply]
  obtain ⟨j, hj⟩ := normalTransition_vertical_difference hi τ₀ τ₁ p L hL J hJ v hw
  have hjVert : Tv (J j) = 0 := bundleChart_zeroSection_derivative B i c hc hpc hpi J hJ j
  have hwnormal : Tv (L w) = d := by
    have hsub := map_sub Tv (L w) w
    apply sub_eq_zero.mp
    calc
      Tv (L w) - d = Tv (L w) - Tv w := congrArg (fun z => Tv (L w) - z) hwVert.symm
      _ = Tv (L w - w) := hsub.symm
      _ = Tv (J j) := congrArg Tv hj.symm
      _ = 0 := hjVert
  have hsplit : HasDerivAt (splitBundleChart B i c ∘ fiberRay p v) (0, d) 0 := by
    have hd := C.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hγ
    change HasDerivAt (splitBundleChart B i c ∘ fiberRay p v) (C.symm (C (0, d))) 0 at hd
    rwa [C.symm_apply_apply] at hd
  have hbase : splitBundleChart B i c (fiberRay p v 0) = ((c p).val, 0) := by
    have hz : fiberRay p v 0 = O := by simp [fiberRay, O, normalZero]
    rw [hz]
    exact splitBundleChart_zero B i c p hpi
  have hh := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hsplit hbase.symm
  have he := hEq.comp_tendsto (show Tendsto (fiberRay p v) (𝓝 0) (𝓝 O) from
    by
      have h := hw.1.2.1
      rw [ContinuousWithinAt, curveParameterSet, nhdsWithin_univ, hw.1.1] at h
      exact h)
  have houtput : HasDerivAt (fun u => (k (G (fiberRay p v u))).val)
      (C (fderiv ℝ F ((c p).val, 0) (0, d))) 0 := by
    apply (C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hh).congr_of_eventuallyEq
    filter_upwards [he] with u hu
    change F (splitBundleChart B i c (fiberRay p v u)) =
      splitBundleChart B i c (G (fiberRay p v u)) at hu
    change (k (G (fiberRay p v u))).val = C (F (splitBundleChart B i c (fiberRay p v u)))
    rw [hu]
    exact (C.apply_symm_apply _).symm
  have hwL : T (L w) = C (fderiv ℝ F ((c p).val, 0) (0, d)) :=
    coordinateDerivationMap_of_curve hk hpk (hL.curve hG hw) houtput
  let snd := ContinuousLinearMap.snd ℝ (Euclidean m) (Euclidean (n - m))
  have hD := (snd.hasFDerivAt.comp ((c p).val, (0 : Euclidean (n - m))) hF.hasFDerivAt).fderiv
  change (fderiv ℝ (⇑snd ∘ F) ((c p).val, 0)) (0, d) = d
  rw [hD]
  change (fderiv ℝ F ((c p).val, 0) (0, d)).2 = d
  change (C.symm (T (L w))).2 = d at hwnormal
  simpa only [hwL, C.symm_apply_apply] using hwnormal

end ChartTransition

section LocalConjugation

open SmoothManifolds.BoundaryData
open SmoothManifolds.ProductData

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
    {N : NormalBundle S A Subtype.val} [Nonempty s]

local instance : TopologicalSpace (NormalTotal N) := normalTopology N

private def normalConjugation (τ₀ τ₁ : NormalizedTube N) (q : ℝ × NormalTotal N) : NormalTotal N :=
  if q.1 = 0 then q.2
  else scaleBundle q.1⁻¹ (normalTransition τ₀ τ₁ (scaleBundle q.1 q.2))

private theorem normalConjugation_zeroSection (τ₀ τ₁ : NormalizedTube N) (t : ℝ) (p : s) :
    normalConjugation τ₀ τ₁ (t, normalZero (N := N) p) = normalZero p := by
  have hs (u : ℝ) : scaleBundle u (normalZero (N := N) p) = normalZero p := by
    change TotalSpace.mk p (u • (0 : NormalFiber N p)) = TotalSpace.mk p 0
    rw [smul_zero]
  simp only [normalConjugation, hs, normalTransition_zero, ite_self]

omit [Nonempty s] in
/-- The open coordinate source identifies the boundaryless bundle chart
locally with an open subset of the product of two Euclidean spaces. -/
private theorem exists_splitBundleChart_open (hS : intrinsicBoundary S = ∅)
    {i : s} {c : ModelChart m a s} (hc : c ∈ S.smoothStructure.val)
    (V : Set (NormalTotal N)) (hV : IsOpen V)
    (hVk : V ⊆ (bundleChart (normalBundle N).coordinates ((normalBundle N).trivialization i) c).source)
    {z : NormalTotal N} (hz : z ∈ V) :
    ∃ O : Set (Euclidean m × Euclidean (n - m)), IsOpen O ∧
      splitBundleChart (normalBundle N) i c z ∈ O ∧
      O ⊆ (splitBundleChart (normalBundle N) i c) '' V ∧
      ∀ y ∈ V, splitBundleChart (normalBundle N) i c y ∈ O := by
  let B := normalBundle N
  let k := bundleChart B.coordinates (B.trivialization i) c
  let C := B.coordinates.linearEquiv
  have himage : IsOpen (k '' V) := (k.isOpen_image_iff_of_subset_source hVk).mpr hV
  obtain ⟨G, hG, hGincl⟩ := isOpen_induced_iff.mp himage
  let O := C ⁻¹' (G ∩ interior (modelSet (m + (n - m)) (productKind m a (n - m) .euclidean)))
  have hVO (y : NormalTotal N) (hy : y ∈ V) : splitBundleChart B i c y ∈ O := by
    have hky : k y ∈ k '' V := mem_image_of_mem k hy
    rw [← hGincl] at hky
    change C (C.symm (k y).val) ∈ G ∩ interior (modelSet _ _)
    rw [C.apply_symm_apply]
    exact ⟨hky, bundleChart_interior B i c hS hc (hVk hy)⟩
  refine ⟨O, (hG.inter isOpen_interior).preimage C.continuous, hVO z hz, ?_, hVO⟩
  intro x hx
  have hx' : C x ∈ G ∧ C x ∈ interior
      (modelSet (m + (n - m)) (productKind m a (n - m) .euclidean)) := hx
  let y : ModelSpace (m + (n - m)) (productKind m a (n - m) .euclidean) :=
    ⟨C x, interior_subset hx'.2⟩
  have hy : y ∈ k '' V := by rw [← hGincl]; exact hx'.1
  obtain ⟨q, hq, heq⟩ := hy
  refine ⟨q, hq, ?_⟩
  change C.symm (k q).val = x
  rw [heq]
  exact C.symm_apply_apply x

private theorem normalConjugation_locallySmooth (hS : intrinsicBoundary S = ∅)
    (hi : IsSmoothMap S A Subtype.val) (τ₀ τ₁ : NormalizedTube N) (p : s) :
    ∃ Ω : Set (ℝ × NormalTotal N), IsOpen Ω ∧
      (∀ t : ℝ, (t, normalZero (N := N) p) ∈ Ω) ∧
      ∀ q ∈ Ω,
        SmoothTimeAt (normalBundle N).totalManifold (normalBundle N).totalManifold
          (normalConjugation τ₀ τ₁) q ∧
        scaleBundle q.1 q.2 ∈ (normalTransition τ₀ τ₁).source := by
  let B := normalBundle N
  let G := normalTransition τ₀ τ₁
  let H := normalConjugation τ₀ τ₁
  let o := normalZero (N := N) p
  obtain ⟨i, hi'⟩ := B.covers p
  obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p
  let e := B.trivialization i
  let k := bundleChart B.coordinates e c
  let C := B.coordinates.linearEquiv
  let ψ := splitBundleChart B i c
  have hk : k ∈ B.totalManifold.smoothStructure.val := B.chart_mem i c hc
  have hpi : p ∈ e.baseSet := by simpa only [e, B.trivialization_baseSet] using hi'
  have hok : o ∈ k.source := (mem_bundleChart_source _ _ _ _).mpr ⟨hpi, hpc⟩
  have hor : o ∈ G.source := normalTransition_zero_mem τ₀ τ₁ p
  have hGo : G o = o := normalTransition_zero τ₀ τ₁ p
  have hsG := (normalTransition_smooth τ₀ τ₁).1 o hor
  obtain ⟨U, hU, hoU, F₀, hF₀, hEq⟩ :=
    hsG.2 k hk k hk hok (hGo.symm ▸ hok)
  have hcψ : ContinuousOn ψ k.source :=
    C.symm.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn k.continuousOn)
  have hrestrict : ∀ᶠ z in 𝓝 o,
      z ∈ k.source ∧ z ∈ G.source ∧ G z ∈ k.source ∧ (k z).val ∈ U ∧
        F₀ (k z).val = (k (G z)).val := by
    filter_upwards [k.open_source.mem_nhds hok, G.open_source.mem_nhds hor,
      hsG.1.preimage_mem_nhds (k.open_source.mem_nhds (hGo.symm ▸ hok)),
      (continuous_subtype_val.continuousAt.comp (k.continuousAt hok)).preimage_mem_nhds
        (hU.mem_nhds hoU), hEq] with z hz hzs hGz hUz hzEq
    exact ⟨hz, hzs, hGz, hUz, hzEq⟩
  obtain ⟨V, hVsub, hV, hoV⟩ := mem_nhds_iff.mp hrestrict
  have hVk : V ⊆ k.source := fun z hz => (hVsub hz).1
  obtain ⟨O, hO, hoO, hOV, hVO⟩ :=
    exists_splitBundleChart_open hS hc V hV hVk hoV
  let F := C.symm ∘ F₀ ∘ C
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F O := by
    apply C.symm.contDiff.comp_contDiffOn
    apply hF₀.comp C.contDiff.contDiffOn
    intro x hx
    obtain ⟨q, hqV, rfl⟩ := hOV hx
    change C (C.symm (k q).val) ∈ U
    rw [C.apply_symm_apply]
    exact (hVsub hqV).2.2.2.1
  have hFψ (z : NormalTotal N) (hz : z ∈ V) : F (ψ z) = ψ (G z) := by
    change C.symm (F₀ (C (C.symm (k z).val))) = C.symm (k (G z)).val
    rw [C.apply_symm_apply, (hVsub hz).2.2.2.2]
  have hZero (x : Euclidean m) (hx : (x, 0) ∈ O) :
      ∃ j : s, normalZero (N := N) j ∈ V ∧ (c j).val = x := by
    obtain ⟨z, hz, heq⟩ := hOV hx
    have hzbase := (mem_bundleChart_source _ _ _ _).mp (hVk hz)
    have hz0 : z = normalZero z.proj :=
      (splitBundleChart_zero_iff B i c z hzbase.1).mp (congrArg Prod.snd heq)
    refine ⟨z.proj, hz0 ▸ hz, ?_⟩
    exact ((congrArg Prod.fst (splitBundleChart_apply B i c z hzbase.1)).symm).trans
      (congrArg Prod.fst heq)
  have hF₀line (x : Euclidean m) (hx : (x, 0) ∈ O) : F (x, 0) = (x, 0) := by
    obtain ⟨j, hj, hjx⟩ := hZero x hx
    have hjbase := (mem_bundleChart_source _ _ _ _).mp (hVk hj)
    have hcoord := splitBundleChart_zero B i c j hjbase.1
    have h := hFψ (normalZero j) hj
    rw [normalTransition_zero τ₀ τ₁ j] at h
    change F (splitBundleChart B i c (normalZero j)) = _ at h
    simpa only [ψ, hcoord, hjx] using h
  have hFD (x : Euclidean m) (hx : (x, 0) ∈ O) :
      verticalDerivative (Prod.snd ∘ F) (x, 0) = ContinuousLinearMap.id ℝ _ := by
    obtain ⟨j, hj, rfl⟩ := hZero x hx
    have hjbase := (mem_bundleChart_source _ _ _ _).mp (hVk hj)
    apply chartTransition_verticalDerivative hi τ₀ τ₁ j i c hc hjbase.2 hjbase.1 F
      ((hF.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
    filter_upwards [hV.mem_nhds hj] with z hz
    exact hFψ z hz
  let K : ℝ × (Euclidean m × Euclidean (n - m)) → Euclidean m × Euclidean (n - m) :=
    fun q => if q.1 = 0 then q.2 else
      ((F (coordinateScale q)).1, q.1⁻¹ • (F (coordinateScale q)).2)
  let W := coordinateScale ⁻¹' radialDomain O
  have hW : IsOpen W := (isOpen_radialDomain hO).preimage coordinateScale_contDiff.continuous
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K W :=
    coordinateConjugation_contDiffOn hO hF hF₀line hFD
  let ϕ : ℝ × NormalTotal N → ℝ × (Euclidean m × Euclidean (n - m)) :=
    fun q => (q.1, ψ q.2)
  have hϕ : ContinuousOn ϕ (Prod.snd ⁻¹' k.source) :=
    continuous_fst.continuousOn.prodMk (hcψ.comp continuous_snd.continuousOn (mapsTo_preimage _ _))
  let Ω := Prod.snd ⁻¹' k.source ∩ ϕ ⁻¹' W
  have hΩ : IsOpen Ω :=
    hϕ.isOpen_inter_preimage (k.open_source.preimage continuous_snd) hW
  have hScale (t : ℝ) (z : NormalTotal N) (hz : z ∈ k.source) :
      ψ (scaleBundle t z) = coordinateScale (t, ψ z) := by
    have hs := scaleBundle_chart B i c t z ((mem_bundleChart_source _ _ _ _).mp hz).1
    change (k (scaleBundle t z)).val = C (coordinateScale (t, ψ z)) at hs
    change C.symm (k (scaleBundle t z)).val = _
    rw [hs, C.symm_apply_apply]
  have hSource (t : ℝ) (z : NormalTotal N) (hz : z ∈ k.source) :
      scaleBundle t z ∈ k.source :=
    (mem_bundleChart_source _ _ _ (scaleBundle t z)).mpr
      ((mem_bundleChart_source _ _ _ z).mp hz)
  have hInject : InjOn ψ k.source := fun z hz y hy he =>
    k.injOn hz hy (Subtype.ext (C.symm.injective he))
  have hScaled (q : ℝ × NormalTotal N) (hq : q ∈ Ω) : scaleBundle q.1 q.2 ∈ V := by
    have hw : coordinateScale (ϕ q) ∈ radialDomain O := hq.2
    have hwork := hw 1 (by simp)
    have hx : coordinateScale (ϕ q) ∈ O := by simpa only [one_smul, Prod.mk.eta] using hwork
    obtain ⟨x, hxV, hxEq⟩ := hOV hx
    have heq : scaleBundle q.1 q.2 = x :=
      hInject (hSource q.1 q.2 hq.1) (hVk hxV) ((hScale q.1 q.2 hq.1).trans hxEq.symm)
    exact heq.symm ▸ hxV
  have hHk (q : ℝ × NormalTotal N) (hq : q ∈ Ω) : H q ∈ k.source := by
    by_cases ht : q.1 = 0
    · change normalConjugation τ₀ τ₁ q ∈ k.source
      rw [normalConjugation, ite_eq_left ht]
      exact hq.1
    · change normalConjugation τ₀ τ₁ q ∈ k.source
      rw [normalConjugation, ite_eq_right ht]
      exact hSource _ _ (hVsub (hScaled q hq)).2.2.1
  have hHψ (q : ℝ × NormalTotal N) (hq : q ∈ Ω) : ψ (H q) = K (ϕ q) := by
    have hScaled' := hScaled q hq
    by_cases ht : q.1 = 0
    · simp only [H, normalConjugation, K, ϕ, ht, ite_true]
    · change ψ (normalConjugation τ₀ τ₁ q) =
        (if q.1 = 0 then ψ q.2 else
          ((F (coordinateScale (ϕ q))).1, q.1⁻¹ • (F (coordinateScale (ϕ q))).2))
      rw [normalConjugation, ite_eq_right ht, ite_eq_right ht]
      rw [hScale _ _ (hVsub hScaled').2.2.1,
        ← hFψ _ hScaled', hScale q.1 q.2 hq.1]
      rfl
  refine ⟨Ω, hΩ, ?_, ?_⟩
  · intro t
    refine ⟨hok, ?_⟩
    change coordinateScale (t, ψ o) ∈ radialDomain O
    have hoψ : ψ o = ((c p).val, 0) := splitBundleChart_zero B i c p hpi
    intro u _
    change ψ o ∈ O at hoO
    simpa only [coordinateScale, hoψ, smul_zero] using hoO
  · intro q hq
    refine ⟨?_, (hVsub (hScaled q hq)).2.1⟩
    let L : ℝ × Euclidean (m + (n - m)) → ℝ × (Euclidean m × Euclidean (n - m)) :=
      fun x => (x.1, C.symm x.2)
    have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
      contDiff_fst.prodMk (C.symm.contDiff.comp contDiff_snd)
    have hKL : ContDiffOn ℝ (⊤ : ℕ∞) (C ∘ K ∘ L) (L ⁻¹' W) :=
      C.contDiff.comp_contDiffOn (hK.comp hL.contDiffOn (mapsTo_preimage _ _))
    have hLoc : (q.1, (k q.2).val) ∈ L ⁻¹' W := hq.2
    have heq : (fun y : ℝ × NormalTotal N => (C ∘ K ∘ L) (y.1, (k y.2).val)) =ᶠ[𝓝 q]
        (fun y => (k (H y)).val) := by
      filter_upwards [hΩ.mem_nhds hq] with z hz
      change C (K (ϕ z)) = (k (H z)).val
      rw [← hHψ z hz]
      exact C.apply_symm_apply _
    have hcont : ContinuousAt H q := by
      let input : ℝ × NormalTotal N → ℝ × Euclidean (m + (n - m)) :=
        fun y => (y.1, (k y.2).val)
      have hin : ContinuousAt input q :=
        continuous_fst.continuousAt.prodMk ((continuous_subtype_val.continuousAt.comp
          (k.continuousAt hq.1)).comp continuous_snd.continuousAt)
      have hh : ContinuousAt (C ∘ K ∘ L) (input q) :=
        hKL.continuousOn.continuousAt ((hW.preimage hL.continuous).mem_nhds hLoc)
      have hcoord : ContinuousAt (fun y => (k (H y)).val) q :=
        (hh.comp hin).congr heq
      have hout : ContinuousAt (fun y => k (H y)) q :=
        Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hcoord
      have hcomp : ContinuousAt (fun y => k.symm (k (H y))) q :=
        ContinuousAt.comp (f := fun y => k (H y))
          (k.symm.continuousAt (k.map_source (hHk q hq))) hout
      apply hcomp.congr
      filter_upwards [hΩ.mem_nhds hq] with z hz
      exact k.left_inv (hHk z hz)
    exact smoothTimeAt_of_oneChart hcont hk hq.1 hk (hHk q hq)
      ⟨L ⁻¹' W, hW.preimage hL.continuous, hLoc, C ∘ K ∘ L, hKL, heq⟩

end LocalConjugation

section NormalSlices

open SmoothManifolds.DifferentialData

variable {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} {S : SmoothManifold m a s} {A : SmoothManifold n b M}
    {N : NormalBundle S A Subtype.val} [Nonempty s]

local instance : TopologicalSpace (NormalTotal N) := normalTopology N

omit [Nonempty s] in
private theorem scaleBundle_zero (t : ℝ) (p : s) :
    scaleBundle t (normalZero (N := N) p) = normalZero p := by
  change TotalSpace.mk p (t • (0 : NormalFiber N p)) = TotalSpace.mk p 0
  rw [smul_zero]

set_option maxHeartbeats 800000 in
private theorem normalized_conjugation_slice
    (hi : IsSmoothMap S A Subtype.val) (τ₀ τ₁ : NormalizedTube N)
    (t : ℝ) (ht : t ≠ 0) (τ : Tube (normalBundle N) A)
    (heq : τ.map = fun z => τ₀.tube.map (normalConjugation τ₀ τ₁ (t, z))) :
    ∀ p v, ∃ w, τ.IsVerticalImage p v w ∧ normalProjection N p w = v := by
  intro p v
  let B := normalBundle N
  let q := normalZero (N := N) p
  let F := normalTransition τ₀ τ₁
  let f := τ₀.tube.map
  let σ : NormalTotal N → NormalTotal N := scaleBundle t
  let κ : NormalTotal N → NormalTotal N := scaleBundle t⁻¹
  have hσ := (scaleBundle_smoothTimeAt B (t, q)).slice
  have hκ := (scaleBundle_smoothTimeAt B (t⁻¹, q)).slice
  have hF := (normalTransition_smooth τ₀ τ₁).1 q (normalTransition_zero_mem τ₀ τ₁ p)
  have hf := τ₀.tube.smooth q (τ₀.tube.zero_mem p)
  obtain ⟨K, hK, _⟩ := isLocalDifferential_existsUnique (scaleBundle_zero t p) hσ
  obtain ⟨I, hI, _⟩ := isLocalDifferential_existsUnique (scaleBundle_zero t⁻¹ p) hκ
  obtain ⟨L, hL, _⟩ := isLocalDifferential_existsUnique (normalTransition_zero τ₀ τ₁ p) hF
  obtain ⟨J, hJ, hJuniq⟩ := isLocalDifferential_existsUnique
    (f := normalZero (N := N)) rfl (B.zero_smooth p)
  obtain ⟨T, hT, _⟩ := isLocalDifferential_existsUnique (τ₀.tube.zero_eq p) hf
  obtain ⟨w, hw, _⟩ := Geo06.TubularParametrizations.verticalTangent_existsUnique B p v
  have hKw : IsVerticalTangent B p (t • v) (K w) := by
    have h := hK.curve hσ hw
    have hfun : σ ∘ fiberRay p v = fiberRay p (t • v) := by
      funext u
      change TotalSpace.mk p (t • (u • v)) = TotalSpace.mk p (u • (t • v))
      rw [smul_smul, smul_smul, mul_comm]
    change CurveRepresentsDerivation B.totalManifold q .twoSided (σ ∘ fiberRay p v) (K w) at h
    rw [hfun] at h
    exact h
  obtain ⟨j, hj⟩ := normalTransition_vertical_difference hi τ₀ τ₁ p L hL J hJ (t • v) hKw
  have hIJK : I.comp J = J := by
    apply hJuniq
    exact (hJ.comp hI hκ).congr (Eventually.of_forall (scaleBundle_zero t⁻¹))
  have hIK : I.comp K = LinearMap.id := by
    obtain ⟨D, _, hD⟩ := isLocalDifferential_existsUnique (P := B.totalManifold)
      (Q := B.totalManifold) (x := q) (f := id) rfl
      (ManifoldMaps.manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1 q)
    have hh := (hK.comp hI hκ).congr
      (Eventually.of_forall (bundleScalingHomeomorph B t ht).left_inv)
    exact (hD _ hh).trans (hD _ ⟨rfl, TangentDifferential.differential_id B.totalManifold q⟩).symm
  have hTJ : T.comp J = N.differential p := by
    obtain ⟨D, _, hD⟩ := isLocalDifferential_existsUnique (f := Subtype.val) rfl (hi p)
    have hh := (hJ.comp hT hf).congr (Eventually.of_forall τ₀.tube.zero_eq)
    exact (hD _ hh).trans (hD _ ⟨rfl, N.isDifferential p⟩).symm
  have hEq1 : I (L (K w)) = w + J j := by
    have hh : L (K w) = K w + J j :=
      (sub_eq_iff_eq_add.mp hj.symm).trans (add_comm (J j) (K w))
    calc
      I (L (K w)) = I (K w + J j) := congrArg I hh
      _ = I (K w) + I (J j) := map_add I _ _
      _ = w + J j := congrArg₂ (· + ·) (DFunLike.congr_fun hIK w) (DFunLike.congr_fun hIJK j)
  have hrep := hT.curve hf (hI.curve hκ (hL.curve hF hKw))
  have hrep' : τ.IsVerticalImage p v (T (I (L (K w)))) := by
    have hfun : f ∘ κ ∘ F ∘ fiberRay p (t • v) = τ.map ∘ fiberRay p v := by
      funext u
      have hsc : fiberRay p (t • v) u = σ (fiberRay p v u) := by
        change TotalSpace.mk p (u • (t • v)) = TotalSpace.mk p (t • (u • v))
        rw [smul_smul, smul_smul, mul_comm]
      rw [heq]
      change f (κ (F (fiberRay p (t • v) u))) =
        f (normalConjugation τ₀ τ₁ (t, fiberRay p v u))
      rw [hsc, normalConjugation, ite_eq_right ht]
    have hrep'' : CurveRepresentsDerivation A p.val .twoSided
        (f ∘ κ ∘ F ∘ fiberRay p (t • v)) (T (I (L (K w)))) := hrep
    rw [hfun] at hrep''
    exact hrep''
  refine ⟨_, hrep', ?_⟩
  let prj := normalProjection N p
  have hproj : prj ((N.differential p) j) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨j, rfl⟩
  have hnorm := normalized_localDifferential τ₀ p T hT v hw
  calc
    prj (T (I (L (K w)))) = prj (T (w + J j)) := congrArg (prj ∘ T) hEq1
    _ = prj (T w + T (J j)) := congrArg prj (map_add T _ _)
    _ = prj (T w) + prj (T (J j)) := map_add prj _ _
    _ = v + prj ((N.differential p) j) :=
      congrArg₂ (· + ·) hnorm (congrArg prj (DFunLike.congr_fun hTJ j))
    _ = v := by rw [hproj, add_zero]

end NormalSlices

open SmoothManifolds.BoundaryData

set_option maxHeartbeats 1500000 in
/-- Tubular uniqueness on the canonical normal bundle, relative to the zero section. -/
theorem normalized_tubes_isotopic : normalized_tubes_isotopicType.{u} := by
  intro m n a b M _ s S A N hS _ hi τ₀ τ₁
  let := normalTopology N
  by_cases hs : Nonempty s
  · let := hs
    let : Nonempty (NormalTotal N) := ⟨⟨Classical.choice hs, 0⟩⟩
    let B := normalBundle N
    let F := normalTransition τ₀ τ₁
    let H₀ := normalConjugation τ₀ τ₁
    let H := τ₀.tube.map ∘ H₀
    choose W hW hWzero hWgood using
      (fun p : s => normalConjugation_locallySmooth hS hi.2 τ₀ τ₁ p)
    let O (p : s) := W p ∩ H₀ ⁻¹' τ₀.tube.source
    have hO (p : s) : IsOpen (O p) :=
      (show ContinuousOn H₀ (W p) from fun q hq =>
        ((hWgood p q hq).1.1).continuousWithinAt).isOpen_inter_preimage (hW p) τ₀.tube.open_source
    let V (p : s) : Set (NormalTotal N) := {z | ∀ t ∈ Icc (0 : ℝ) 1, (t, z) ∈ O p}
    have hV (p : s) : IsOpen (V p) := isOpen_forall_interval (hO p)
    let U := (⋃ p : s, V p) ∩ (τ₀.tube.source ∩ τ₁.tube.source)
    have hU : IsOpen U := (isOpen_iUnion hV).inter
      (τ₀.tube.open_source.inter τ₁.tube.open_source)
    have hzero (p : s) : normalZero (N := N) p ∈ U := by
      refine ⟨mem_iUnion.mpr ⟨p, ?_⟩, τ₀.tube.zero_mem p, τ₁.tube.zero_mem p⟩
      intro t _
      exact ⟨hWzero p t, by
        change normalConjugation τ₀ τ₁ (t, normalZero (N := N) p) ∈ τ₀.tube.source
        rw [normalConjugation_zeroSection]
        exact τ₀.tube.zero_mem p⟩
    have hgood (z : NormalTotal N) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        SmoothTimeAt B.totalManifold B.totalManifold H₀ (t, z) ∧
          scaleBundle t z ∈ F.source ∧ H₀ (t, z) ∈ τ₀.tube.source := by
      obtain ⟨p, hp⟩ := mem_iUnion.mp hz.1
      have h := hp t ht
      obtain ⟨h1, h2⟩ := hWgood p (t, z) h.1
      exact ⟨h1, h2, h.2⟩
    have hzeroH (p : s) (t : ℝ) : H (t, normalZero (N := N) p) = p.val := by
      change τ₀.tube.map (normalConjugation τ₀ τ₁ (t, normalZero p)) = _
      rw [normalConjugation_zeroSection, τ₀.tube.zero_eq]
    have hH₀ (z : NormalTotal N) : H (0, z) = τ₀.tube.map z := by
      simp [H, H₀, normalConjugation]
    refine ⟨U, hU, hzero, (fun _ h => h.2.1), (fun _ h => h.2.2), H, ?_,
      (fun z _ => hH₀ z), ?_, ?_⟩
    · apply smoothFamilyOn_of_smoothTimeAt
      rintro ⟨t, z⟩ ⟨ht, hz⟩
      obtain ⟨ha, _, hb⟩ := hgood z hz t ht
      exact ha.postcomp (τ₀.tube.smooth _ hb)
    · intro z hz
      have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
      have hGz := (hgood z hz 1 h₁).2.1
      have hscale (x : NormalTotal N) : scaleBundle 1 x = x := by
        rcases x with ⟨p, v⟩
        change TotalSpace.mk p ((1 : ℝ) • v) = TotalSpace.mk p v
        rw [one_smul]
      rw [hscale] at hGz
      change τ₀.tube.map (normalConjugation τ₀ τ₁ (1, z)) = τ₁.tube.map z
      simp only [normalConjugation, one_ne_zero, ite_false, inv_one, hscale]
      exact (normalTubeHomeomorph τ₀).right_inv hGz.2
    · intro t ht
      by_cases htz : t = 0
      · subst t
        let f := normalTubeHomeomorph τ₀
        let g := f.restrOpen U hU
        have hg := (tubePartialHomeomorph_smooth τ₀.tube).restrOpen hU
        have hgs : g.source = U := inter_eq_right.mpr (fun _ hz => hz.2.1)
        let τ := tubeOfPartialHomeomorph g hg (fun p => hgs.symm ▸ hzero p) τ₀.tube.zero_eq
        exact ⟨⟨τ, τ₀.normalized⟩, hgs, funext (fun z => (hH₀ z).symm)⟩
      · let σ := (bundleScalingHomeomorph B t htz).toOpenPartialHomeomorph
        let κ := (bundleScalingHomeomorph B t⁻¹ (inv_ne_zero htz)).toOpenPartialHomeomorph
        let f := (((σ.trans F).trans κ).trans (normalTubeHomeomorph τ₀))
        have hfEq : ⇑f = (fun z => H (t, z)) := by
          funext z
          change τ₀.tube.map (scaleBundle (t⁻¹) (F (scaleBundle t z))) =
            τ₀.tube.map (normalConjugation τ₀ τ₁ (t, z))
          rw [normalConjugation, ite_eq_right htz]
        have hUf : U ⊆ f.source := by
          intro z hz
          have h := (hgood z hz t ht).2
          refine ⟨⟨⟨mem_univ _, h.1⟩, mem_univ _⟩, ?_⟩
          change scaleBundle t⁻¹ (F (scaleBundle t z)) ∈ τ₀.tube.source
          simpa only [H₀, normalConjugation, ite_eq_right htz] using h.2
        have hB := B.totalManifold.smoothStructure.property.1.1
        have hf : IsSmoothPartialHomeomorph B.totalManifold.smoothStructure.val
            A.smoothStructure.val f :=
          (((bundleScalingHomeomorph_smooth B t htz).trans (normalTransition_smooth τ₀ τ₁) hB).trans
            (bundleScalingHomeomorph_smooth B t⁻¹ (inv_ne_zero htz)) hB).trans
            (tubePartialHomeomorph_smooth τ₀.tube) hB
        let g := f.restrOpen U hU
        have hgs : g.source = U := inter_eq_right.mpr hUf
        let τ := tubeOfPartialHomeomorph g (hf.restrOpen hU)
          (fun p => hgs.symm ▸ hzero p) (fun p => congrFun hfEq (normalZero p) |>.trans (hzeroH p t))
        exact ⟨⟨τ, normalized_conjugation_slice hi.2 τ₀ τ₁ t htz τ hfEq⟩, hgs, hfEq⟩
  · have hempty (z : NormalTotal N) : False := hs ⟨z.proj⟩
    refine ⟨τ₀.tube.source, τ₀.tube.open_source, τ₀.tube.zero_mem, Subset.rfl,
      (fun z _ => (hempty z).elim), (fun q => τ₀.tube.map q.2), ?_, ?_, ?_, ?_⟩
    · intro z _
      exact (hempty z.2).elim
    · intros
      rfl
    · intro z _
      exact (hempty z).elim
    · intro t _
      exact ⟨τ₀, rfl, rfl⟩

/-- The original two tubular parametrizations may have distinct source bundles. -/
theorem tubular_uniqueness : tubular_uniquenessType.{u,v,w} :=
  tubular_uniqueness_of_normalized normalized_tubes_isotopic

end Geo06.TubularUniqueness
