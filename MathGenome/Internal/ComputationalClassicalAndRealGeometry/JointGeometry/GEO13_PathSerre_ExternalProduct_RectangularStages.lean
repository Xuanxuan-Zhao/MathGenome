import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ExternalProduct_RectangularStages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathLayers
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SubcomplexNeighborhoods

import Mathlib.Algebra.Homology.HomologySequenceLemmas

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set

universe u

namespace JointGeometry.PathSerre.ExternalProduct

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.PathSerre.ProductDiagonalSpecs (productStage endpointProductStage)
open JointGeometry.PathSerre.ExternalProductSpecs
open P202Specs.RelativeFundamentalClass.Triple (subspaceInclusion)

open JointGeometry.PathSerre.RectangularStageSpecs hiding stageRectangle IsRectangularSimplex rectangularChains fullStageChains rectangularComplex rectangularInclusion rectangularToFullStage rectangularToFullStage_comp simplex_eventually_rectangular isRectangularSimplex_previous_iff isRectangularSimplex_of_two_rectangles productStageInclusion_range isRectangularSimplex_face rectangularChains_le_fullStageChains isRectangularSimplex_succ_iff

abbrev stageRectangle := @JointGeometry.PathSerre.RectangularStageSpecs.stageRectangle.{u}
abbrev IsRectangularSimplex := @JointGeometry.PathSerre.RectangularStageSpecs.IsRectangularSimplex.{u}
abbrev rectangularChains := @JointGeometry.PathSerre.RectangularStageSpecs.rectangularChains.{u}
abbrev fullStageChains := @JointGeometry.PathSerre.RectangularStageSpecs.fullStageChains.{u}
abbrev rectangularComplex := @JointGeometry.PathSerre.RectangularStageSpecs.rectangularComplex.{u}
abbrev rectangularInclusion := @JointGeometry.PathSerre.RectangularStageSpecs.rectangularInclusion.{u}
abbrev rectangularToFullStage := @JointGeometry.PathSerre.RectangularStageSpecs.rectangularToFullStage.{u}
theorem rectangularToFullStage_comp : type_of% @JointGeometry.PathSerre.RectangularStageSpecs.rectangularToFullStage_comp.{u} := @JointGeometry.PathSerre.RectangularStageSpecs.rectangularToFullStage_comp.{u}
theorem isRectangularSimplex_face : type_of% @JointGeometry.PathSerre.RectangularStageSpecs.isRectangularSimplex_face.{u} := @JointGeometry.PathSerre.RectangularStageSpecs.isRectangularSimplex_face.{u}
theorem simplex_eventually_rectangular : type_of% @JointGeometry.PathSerre.RectangularStageSpecs.simplex_eventually_rectangular.{u} := @JointGeometry.PathSerre.RectangularStageSpecs.simplex_eventually_rectangular.{u}
theorem rectangularChains_le_fullStageChains : type_of% @JointGeometry.PathSerre.RectangularStageSpecs.rectangularChains_le_fullStageChains.{u} := @JointGeometry.PathSerre.RectangularStageSpecs.rectangularChains_le_fullStageChains.{u}
theorem productStageInclusion_range : type_of% @JointGeometry.PathSerre.RectangularStageSpecs.productStageInclusion_range.{u} := @JointGeometry.PathSerre.RectangularStageSpecs.productStageInclusion_range.{u}
theorem isRectangularSimplex_previous_iff : type_of% @JointGeometry.PathSerre.RectangularStageSpecs.isRectangularSimplex_previous_iff.{u} := @JointGeometry.PathSerre.RectangularStageSpecs.isRectangularSimplex_previous_iff.{u}
theorem isRectangularSimplex_of_two_rectangles : type_of% @JointGeometry.PathSerre.RectangularStageSpecs.isRectangularSimplex_of_two_rectangles.{u} := @JointGeometry.PathSerre.RectangularStageSpecs.isRectangularSimplex_of_two_rectangles.{u}
theorem isRectangularSimplex_succ_iff : type_of% @JointGeometry.PathSerre.RectangularStageSpecs.isRectangularSimplex_succ_iff.{u} := @JointGeometry.PathSerre.RectangularStageSpecs.isRectangularSimplex_succ_iff.{u}

section RectangleNeighborhood

open scoped unitInterval

/-- A neighborhood deformation with a continuous control function. -/
structure NeighborhoodDeformation {X : Type*} [TopologicalSpace X] (A : Set X) where
  control : C(X, unitInterval)
  zero_iff : ∀ x, control x = 0 ↔ x ∈ A
  deform : C(X × unitInterval, X)
  start : ∀ x, deform (x,0) = x
  fixed : ∀ x ∈ A, ∀ t, deform (x,t) = x
  finish : ∀ x, control x < 1 → deform (x,1) ∈ A
  stays : ∀ x t, control (deform (x,t)) ≤ control x

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def scaledTime (t a b : unitInterval) : unitInterval :=
  if h : (a : ℝ) = 0 then 0 else
    ⟨(t : ℝ) * min 1 ((b : ℝ) / (a : ℝ)), by
      have h₀ := div_nonneg b.property.1 a.property.1
      exact ⟨mul_nonneg t.property.1 (le_min zero_le_one h₀),
        (mul_le_mul_of_nonneg_right t.property.2 (le_min zero_le_one h₀)).trans
          (by simpa only [one_mul] using (min_le_left (1 : ℝ) (b / a)))⟩⟩

private theorem scaledTime_zero (a b : unitInterval) : scaledTime 0 a b = 0 := by
  by_cases h : (a : ℝ) = 0
  · simp [scaledTime, h]
  · apply Subtype.ext
    simp [scaledTime, h]

private theorem scaledTime_full {a b : unitInterval} (ha : a ≠ 0) (h : a ≤ b) :
    scaledTime 1 a b = 1 := by
  have ha' : (a : ℝ) ≠ 0 := fun h => ha (Subtype.ext h)
  have hp : 0 < (a : ℝ) := lt_of_le_of_ne a.property.1 (Ne.symm ha')
  apply Subtype.ext
  have hdiv : (1 : ℝ) ≤ (b : ℝ) / (a : ℝ) := (le_div_iff₀ hp).mpr (by
    simpa only [one_mul] using (show (a : ℝ) ≤ (b : ℝ) from h))
  simp [scaledTime, ha', min_eq_left hdiv]

private theorem scaledTime_of_zero_other {t a : unitInterval} (ha : a ≠ 0) :
    scaledTime t a 0 = 0 := by
  have ha' : (a : ℝ) ≠ 0 := fun h => ha (Subtype.ext h)
  apply Subtype.ext
  simp [scaledTime, ha']

/-- At a fixed point of the homotopy, continuity is uniform in the time chosen
by an arbitrary function. This applies to the indeterminate ratio at a corner
of the product neighborhood. -/
private theorem continuousAt_deform_fixed {S : Type*} [TopologicalSpace S]
    {A : Set X} (D : NeighborhoodDeformation A) {z : S} {x : S → X}
    (hx : ContinuousAt x z) (ha : x z ∈ A) (t : S → unitInterval) :
    ContinuousAt (fun w => D.deform (x w, t w)) z := by
  rw [ContinuousAt, D.fixed _ ha]
  apply Filter.tendsto_def.mpr
  intro U hU
  obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
  obtain ⟨V, J, hV, _, hxV, hJ, hVJ⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := x z)) isCompact_univ
      (hWo.preimage D.deform.continuous) (by
        rintro ⟨y,v⟩ ⟨hy,_⟩
        change y ∈ {x z} at hy
        change D.deform (y,v) ∈ W
        rw [mem_singleton_iff.mp hy, D.fixed _ ha]
        exact hxW)
  refine Filter.mem_of_superset (hx (hV.mem_nhds (hxV (mem_singleton _)))) ?_
  intro w hw
  exact hWU (hVJ ⟨hw,hJ (mem_univ (t w))⟩)

/-- The first-coordinate homotopy in the product of neighborhood deformations. -/
private def deformCoordinate {A : Set X} {B : Set Y}
    (D : NeighborhoodDeformation A) (E : NeighborhoodDeformation B) :
    C((X × Y) × unitInterval, X) := by
  let r (z : (X × Y) × unitInterval) :=
    scaledTime z.2 (D.control z.1.1) (E.control z.1.2)
  refine ⟨fun z => D.deform (z.1.1,r z), continuous_iff_continuousAt.mpr ?_⟩
  intro z
  by_cases h : D.control z.1.1 = 0
  · exact continuousAt_deform_fixed D continuous_fst.fst.continuousAt
      ((D.zero_iff _).mp h) r
  · have hd : ((D.control z.1.1 : unitInterval) : ℝ) ≠ 0 := fun e => h (Subtype.ext e)
    have hu : Continuous (fun w : (X × Y) × unitInterval => (D.control w.1.1 : ℝ)) :=
      continuous_subtype_val.comp (D.control.continuous.comp continuous_fst.fst)
    have hv : Continuous (fun w : (X × Y) × unitInterval => (E.control w.1.2 : ℝ)) :=
      continuous_subtype_val.comp (E.control.continuous.comp continuous_fst.snd)
    have hnonzero : ∀ᶠ w in nhds z, (D.control w.1.1 : ℝ) ≠ 0 :=
      hu.continuousAt.eventually_ne hd
    have hr : ContinuousAt r z := by
      apply (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr
      have H : ContinuousAt (fun w : (X × Y) × unitInterval =>
          (w.2 : ℝ) * min 1 ((E.control w.1.2 : ℝ) / (D.control w.1.1 : ℝ))) z :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.mul
          (continuousAt_const.min (hv.continuousAt.div hu.continuousAt hd))
      refine H.congr ?_
      filter_upwards [hnonzero] with w hw
      simp [r, scaledTime, (show D.control w.1.1 ≠ 0 from fun e => hw (congrArg Subtype.val e))]
    exact D.deform.continuous.continuousAt.comp (continuous_fst.fst.continuousAt.prodMk hr)

/-- The two lower faces of a product of neighborhood deformation pairs again
form a neighborhood deformation pair. -/
def NeighborhoodDeformation.prod {A : Set X} {B : Set Y}
    (D : NeighborhoodDeformation A) (E : NeighborhoodDeformation B) :
    NeighborhoodDeformation (A ×ˢ (univ : Set Y) ∪ (univ : Set X) ×ˢ B) where
  control := ⟨fun z => min (D.control z.1) (E.control z.2),
    (D.control.continuous.comp continuous_fst).min (E.control.continuous.comp continuous_snd)⟩
  zero_iff z := by
    change min (D.control z.1) (E.control z.2) = 0 ↔ _
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and,
      ← D.zero_iff, ← E.zero_iff]
    constructor
    · intro h
      rcases le_total (D.control z.1) (E.control z.2) with e | e
      · exact Or.inl (by rwa [min_eq_left e] at h)
      · exact Or.inr (by rwa [min_eq_right e] at h)
    · rintro (h | h)
      · rw [h, min_eq_left (show (0 : unitInterval) ≤ E.control z.2 from (E.control z.2).2.1)]
      · rw [h, min_eq_right (show (0 : unitInterval) ≤ D.control z.1 from (D.control z.1).2.1)]
  deform := (deformCoordinate D E).prodMk
    ((deformCoordinate E D).comp ⟨fun z => ((z.1.2,z.1.1),z.2),
      (continuous_fst.snd.prodMk continuous_fst.fst).prodMk continuous_snd⟩)
  start z := by
    apply Prod.ext
    · exact (congrArg (fun t => D.deform (z.1,t)) (scaledTime_zero _ _)).trans (D.start _)
    · exact (congrArg (fun t => E.deform (z.2,t)) (scaledTime_zero _ _)).trans (E.start _)
  fixed z hz t := by
    change (D.deform (z.1,scaledTime t (D.control z.1) (E.control z.2)),
      E.deform (z.2,scaledTime t (E.control z.2) (D.control z.1))) = z
    rcases hz with h | h
    · refine Prod.ext (D.fixed _ h.1 _) ?_
      by_cases ey : E.control z.2 = 0
      · exact E.fixed _ ((E.zero_iff _).mp ey) _
      · rw [(D.zero_iff _).mpr h.1, scaledTime_of_zero_other ey, E.start]
    · refine Prod.ext ?_ (E.fixed _ h.2 _)
      by_cases ex : D.control z.1 = 0
      · exact D.fixed _ ((D.zero_iff _).mp ex) _
      · rw [(E.zero_iff _).mpr h.2, scaledTime_of_zero_other ex, D.start]
  finish z hz := by
    change min (D.control z.1) (E.control z.2) < 1 at hz
    change (D.deform (z.1,scaledTime 1 (D.control z.1) (E.control z.2)),
      E.deform (z.2,scaledTime 1 (E.control z.2) (D.control z.1))) ∈ _
    rcases le_total (D.control z.1) (E.control z.2) with h | h
    · left
      refine ⟨?_, mem_univ _⟩
      by_cases ex : D.control z.1 = 0
      · rw [D.fixed _ ((D.zero_iff _).mp ex)]
        exact (D.zero_iff _).mp ex
      · rw [scaledTime_full ex h]
        exact D.finish _ (min_eq_left h ▸ hz)
    · right
      refine ⟨mem_univ _, ?_⟩
      by_cases ey : E.control z.2 = 0
      · rw [E.fixed _ ((E.zero_iff _).mp ey)]
        exact (E.zero_iff _).mp ey
      · rw [scaledTime_full ey h]
        exact E.finish _ (min_eq_right h ▸ hz)
  stays z t := min_le_min (D.stays _ _) (E.stays _ _)

/-- Radial neighborhood deformation in a normed closed unit disk. On the
outer half of the disk the endpoint lies on the sphere. -/
def diskNeighborhoodDeformation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NeighborhoodDeformation
      ({x | ‖(x : Metric.closedBall (0 : E) 1).val‖ = 1} :
        Set (Metric.closedBall (0 : E) 1)) := by
  let Disk := Metric.closedBall (0 : E) 1
  have hn (x : Disk) : ‖x.val‖ ≤ 1 := by
    have hx : dist x.val 0 ≤ 1 := x.2
    rwa [dist_zero_right] at hx
  let u (x : Disk) : ℝ := min 1 (2 * (1 - ‖x.val‖))
  let f (x : Disk) : ℝ := max ‖x.val‖ (1/2)
  have hf (x : Disk) : 0 < f x := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let g (z : Disk × unitInterval) : ℝ := (1 - (z.2 : ℝ)) + (z.2 : ℝ) / f z.1
  have hg (z : Disk × unitInterval) : 0 ≤ g z :=
    add_nonneg (sub_nonneg.mpr z.2.2.2) (div_nonneg z.2.2.1 (hf _).le)
  have hbound (z : Disk × unitInterval) : ‖g z • z.1.val‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg z)]
    have h₁ : (1 - (z.2 : ℝ)) * ‖z.1.val‖ ≤ 1 - (z.2 : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left (hn z.1) (sub_nonneg.mpr z.2.2.2)
    have h₂ : ((z.2 : ℝ) / f z.1) * ‖z.1.val‖ ≤ z.2 := by
      calc
        _ ≤ ((z.2 : ℝ) / f z.1) * f z.1 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg z.2.2.1 (hf _).le)
        _ = _ := div_mul_cancel₀ _ (hf _).ne'
    dsimp [g]
    rw [add_mul]
    linarith
  have hc : Continuous f := (continuous_subtype_val.norm).max continuous_const
  have cg : Continuous g :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_snd).div (hc.comp continuous_fst)
        fun z => (hf z.1).ne')
  have hb (z : Disk × unitInterval) : g z • z.1.val ∈ Disk := by
    change dist _ 0 ≤ 1
    rw [dist_zero_right]
    exact hbound z
  refine ⟨⟨fun x => ⟨u x, le_min zero_le_one (by linarith [hn x]), min_le_left _ _⟩, ?_⟩, ?_,
    ⟨fun z => ⟨g z • z.1.val, hb z⟩,
      (cg.smul (continuous_subtype_val.comp continuous_fst)).subtype_mk hb⟩, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.min (continuous_const.mul
      (continuous_const.sub continuous_subtype_val.norm))).subtype_mk _
  · intro x
    rw [← Subtype.coe_inj]
    change u x = 0 ↔ ‖x.val‖ = 1
    dsimp [u]
    constructor
    · intro h
      by_cases hh : 2 * (1 - ‖x.val‖) ≤ 1
      · rw [min_eq_right hh] at h
        linarith
      · rw [min_eq_left (le_of_not_ge hh)] at h
        norm_num at h
    · intro h
      simp [h]
  · intro x
    apply Subtype.ext
    change g (x,0) • x.val = x.val
    simp [g]
  · intro x hx t
    change ‖x.val‖ = 1 at hx
    have he : g (x,t) = 1 := by
      have he : f x = 1 := by dsimp [f]; rw [hx, max_eq_left (by norm_num)]
      simp [g, he]
    apply Subtype.ext
    change g (x,t) • x.val = x.val
    rw [he, one_smul]
  · intro x hx
    change u x < 1 at hx
    have hlt : (1/2 : ℝ) < ‖x.val‖ := by
      by_contra! h
      have hle : 1 ≤ 2 * (1 - ‖x.val‖) := by linarith
      simp [u, min_eq_left hle] at hx
    change ‖g (x,1) • x.val‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg _)]
    have he : f x = ‖x.val‖ := max_eq_left hlt.le
    simpa [g, he] using (inv_mul_cancel₀ (by positivity : ‖x.val‖ ≠ 0))
  · intro x t
    change u ⟨g (x,t) • x.val,hb (x,t)⟩ ≤ u x
    have hf₁ : f x ≤ 1 := max_le (hn x) (by norm_num)
    have hg₁ : 1 ≤ g (x,t) := by
      have he : (t : ℝ) ≤ (t : ℝ) / f x :=
        (le_div_iff₀ (hf x)).mpr
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hf₁ t.2.1)
      dsimp [g]
      linarith
    have hm : ‖x.val‖ ≤ ‖g (x,t) • x.val‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg _)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hg₁ (norm_nonneg x.val)
    dsimp [u]
    exact min_le_min_left _ (by linarith)


open P202.Cellular in
/-- Glue the radial disk deformations along their characteristic maps. -/
def skeletalNeighborhoodDeformation (Z : Type u) [TopologicalSpace Z] [CWStructure Z] (n : ℕ) :
    NeighborhoodDeformation ((Subtype.val : skeletonLT Z (n+1) → Z) ⁻¹' skeletonLT Z n) := by
  let S := skeletonLT Z n ⊕ (Σ _ : P202.Cellular.Cell Z n, P202.Cellular.Disk n)
  let T := skeletonLT Z (n+1)
  let q : S → T := attachmentProjection Z CWStructure.boundary_lands n
  have hq : Topology.IsQuotientMap q := CWStructure.attachment_quotient n
  let cq : C(S,T) := ⟨q,hq.continuous⟩
  let D := diskNeighborhoodDeformation (EuclideanSpace ℝ (Fin n))
  let U : S → unitInterval := Sum.elim (fun _ => 0) (fun a => D.control a.2)
  have hb (z : P202.Cellular.Sphere n) : ‖(boundaryInclusion n z).val‖ = 1 := by
    have h : dist z.val 0 = 1 := z.2
    rwa [dist_zero_right] at h
  have hu : Continuous U := continuous_sum_dom.mpr ⟨continuous_const,
    continuous_sigma fun _ => D.control.continuous⟩
  have hU : Function.FactorsThrough U q :=
    P202.Topology.attachment_factorsThrough n U fun _ z => (D.zero_iff _).mpr (hb z)
  let control : C(T, unitInterval) := Topology.IsQuotientMap.lift (f := cq) hq ⟨U,hu⟩ hU
  have hc (a : S) : control (q a) = U a :=
    DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp (f := cq) hq ⟨U,hu⟩ hU) a
  let G (z : S × unitInterval) : T :=
    match z.1 with
    | .inl a => oldSkeletonInclusion Z n a
    | .inr a => diskToSkeleton Z CWStructure.boundary_lands n a.1 (D.deform (a.2,z.2))
  have hg : Continuous G := by
    let h : (Σ _ : P202.Cellular.Cell Z n, P202.Cellular.Disk n) × unitInterval → T :=
      fun z => diskToSkeleton Z CWStructure.boundary_lands n z.1.1 (D.deform (z.1.2,z.2))
    have hh : Continuous h := by
      let e := Homeomorph.sigmaProdDistrib (X := fun _ : P202.Cellular.Cell Z n =>
        P202.Cellular.Disk n) (Y := unitInterval)
      have c : Continuous (fun z : Σ _ : P202.Cellular.Cell Z n, P202.Cellular.Disk n × unitInterval =>
          diskToSkeleton Z CWStructure.boundary_lands n z.1 (D.deform z.2)) :=
        continuous_sigma fun c =>
          (P202.Topology.continuous_diskToSkeleton n c).comp D.deform.continuous
      exact c.comp e.continuous
    have ho : Continuous (oldSkeletonInclusion Z n) := hq.continuous.comp continuous_inl
    have hg' : Continuous (Sum.elim
        (fun z : skeletonLT Z n × unitInterval => oldSkeletonInclusion Z n z.1) h) :=
      continuous_sum_dom.mpr ⟨ho.comp continuous_fst, hh⟩
    convert hg'.comp Homeomorph.sumProdDistrib.continuous using 1
    funext z
    obtain ⟨a,t⟩ := z
    cases a <;> rfl
  have hqt : Topology.IsQuotientMap (Prod.map q (id : unitInterval → unitInterval)) :=
    P202.Topology.quotientMap_prod_locallyCompact hq
  let cqt : C(S × unitInterval, T × unitInterval) :=
    ⟨Prod.map q id, hqt.continuous⟩
  have hGt : Function.FactorsThrough G cqt := by
    rintro ⟨a,t⟩ ⟨b,s⟩ h
    have e : t = s := congrArg Prod.snd h
    subst s
    apply P202.Topology.attachment_factorsThrough n (fun a => G (a,t)) ?_ (congrArg Prod.fst h)
    intro c z
    change diskToSkeleton Z CWStructure.boundary_lands n c
      (D.deform (boundaryInclusion n z,t)) = oldSkeletonInclusion Z n (attachingMap n c z)
    rw [D.fixed _ (hb z)]
    rfl
  let deform : C(T × unitInterval,T) := Topology.IsQuotientMap.lift (f := cqt) hqt ⟨G,hg⟩ hGt
  have hG (a : S) (t : unitInterval) : deform (q a,t) = G (a,t) :=
    DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp (f := cqt) hqt ⟨G,hg⟩ hGt) (a,t)
  have hmem (c : P202.Cellular.Cell Z n) (x : P202.Cellular.Disk n) :
      (diskToSkeleton Z CWStructure.boundary_lands n c x).val ∈ skeletonLT Z n ↔ ‖x.val‖ = 1 := by
    rcases P202.Topology.disk_interior_or_boundary n x with ⟨y,rfl⟩ | ⟨z,rfl⟩
    · constructor
      · exact fun h => False.elim
          (P202.Topology.openCell_not_mem_skeletonLT (mem_range_self y) h)
      · intro h
        have hy : ‖y.val‖ < 1 := by
          have he : dist y.val 0 < 1 := y.2
          rwa [dist_zero_right] at he
        exact False.elim ((ne_of_lt hy) h)
    · exact iff_of_true (attachingMap n c z).property (hb z)
  refine ⟨control, ?_, deform, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a,rfl⟩ := hq.surjective x
    rw [hc]
    cases a with
    | inl y => exact iff_of_true rfl y.property
    | inr a => exact (D.zero_iff a.2).trans (hmem a.1 a.2).symm
  · intro x
    obtain ⟨a,rfl⟩ := hq.surjective x
    rw [hG]
    cases a with
    | inl y => rfl
    | inr a =>
      change diskToSkeleton Z CWStructure.boundary_lands n a.1 (D.deform (a.2,0)) = _
      rw [D.start]
      rfl
  · intro x hx t
    obtain ⟨a,rfl⟩ := hq.surjective x
    rw [hG]
    cases a with
    | inl y => rfl
    | inr a =>
      change diskToSkeleton Z CWStructure.boundary_lands n a.1 (D.deform (a.2,t)) = _
      rw [D.fixed _ ((hmem a.1 a.2).mp hx)]
      rfl
  · intro x hx
    obtain ⟨a,rfl⟩ := hq.surjective x
    rw [hc] at hx
    rw [hG]
    cases a with
    | inl y => exact y.property
    | inr a => exact (hmem _ _).mpr (D.finish _ hx)
  · intro x t
    obtain ⟨a,rfl⟩ := hq.surjective x
    rw [hG, hc]
    cases a with
    | inl y =>
      change control (q (Sum.inl y)) ≤ 0
      rw [hc]
      exact le_rfl
    | inr a =>
      change control (q (.inr ⟨a.1,D.deform (a.2,t)⟩)) ≤ D.control a.2
      rw [hc]
      exact D.stays _ _


private def glueClosedCover {ι : Type*} [Finite ι] (R : ι → Set X)
    (hc : ∀ i, IsClosed (R i)) (hR : ⋃ i, R i = univ)
    (F : ∀ i, C(R i,Y))
    (agree : ∀ i j x (hi : x ∈ R i) (hj : x ∈ R j), F i ⟨x,hi⟩ = F j ⟨x,hj⟩) :
    C(X,Y) :=
  ⟨Set.liftCover R (fun i => F i) agree hR,
    (locallyFinite_of_finite R).continuous hR hc (fun i => by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : (R i).domRestrict (Set.liftCover R (fun j => F j) agree hR) = F i :=
        funext (fun x => Set.liftCover_coe x)
      rw [e]
      exact (F i).continuous)⟩

private theorem glueClosedCover_apply {ι : Type*} [Finite ι] (R : ι → Set X)
    (hc : ∀ i, IsClosed (R i)) (hR : ⋃ i, R i = univ)
    (F : ∀ i, C(R i,Y))
    (agree : ∀ i j x (hi : x ∈ R i) (hj : x ∈ R j), F i ⟨x,hi⟩ = F j ⟨x,hj⟩)
    (i : ι) (x : R i) : glueClosedCover R hc hR F agree x.val = F i x := by
  change Set.liftCover R (fun j => F j) agree hR x.val = F i x
  exact Set.liftCover_coe x

/-- Neighborhood deformations paste when distinct closed pieces intersect
in the fixed subspace. -/
private def NeighborhoodDeformation.ofClosedCover {ι : Type*} [Finite ι] {A : Set X}
    (R : ι → Set X) (hc : ∀ i, IsClosed (R i)) (hR : ⋃ i, R i = univ)
    (overlap : ∀ i j, i ≠ j → R i ∩ R j ⊆ A)
    (D : ∀ i, NeighborhoodDeformation ((Subtype.val : R i → X) ⁻¹' A)) :
    {d : NeighborhoodDeformation A // ∀ i x t, x ∈ R i → d.deform (x,t) ∈ R i} := by
  classical
  have hc' (i : ι) : IsClosed (R i ×ˢ (univ : Set unitInterval)) :=
    (hc i).prod isClosed_univ
  have hR' : ⋃ i, R i ×ˢ (univ : Set unitInterval) = univ := by
    rw [← iUnion_prod_const, hR, univ_prod_univ]
  have ha (x : X) : ∃ i, x ∈ R i := mem_iUnion.mp (hR.symm ▸ mem_univ x)
  let control := glueClosedCover R hc hR (fun i => (D i).control) (by
    intro i j x hi hj
    by_cases h : i = j
    · subst j; rfl
    · exact ((D i).zero_iff _).mpr (overlap i j h ⟨hi,hj⟩) |>.trans
        (((D j).zero_iff _).mpr (overlap i j h ⟨hi,hj⟩)).symm)
  let deformOn (i : ι) : C(↥(R i ×ˢ (univ : Set unitInterval)),X) :=
    ⟨fun z => ((D i).deform (⟨z.val.1,z.property.1⟩,z.val.2)).val,
      continuous_subtype_val.comp ((D i).deform.continuous.comp
        ((continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd))⟩
  let deform := glueClosedCover _ hc' hR' deformOn (by
    intro i j z hi hj
    by_cases h : i = j
    · subst j; rfl
    · have hz := overlap i j h ⟨hi.1,hj.1⟩
      change ((D i).deform (⟨z.1,hi.1⟩,z.2)).val = ((D j).deform (⟨z.1,hj.1⟩,z.2)).val
      rw [(D i).fixed _ hz, (D j).fixed _ hz])
  have hcontrol (i : ι) (x : R i) : control x = (D i).control x :=
    glueClosedCover_apply _ _ _ _ _ i x
  have hdeform (i : ι) (x : R i) (t : unitInterval) :
      deform (x.val,t) = ((D i).deform (x,t)).val :=
    glueClosedCover_apply (fun i => R i ×ˢ (univ : Set unitInterval)) _ _ _ _ i
      ⟨(x.val,t),x.property,mem_univ _⟩
  refine ⟨⟨control,?_,deform,?_,?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := ha x
    rw [hcontrol i ⟨x,hi⟩]
    exact (D i).zero_iff _
  · intro x
    obtain ⟨i,hi⟩ := ha x
    rw [hdeform i ⟨x,hi⟩ 0, (D i).start]
  · intro x hx t
    obtain ⟨i,hi⟩ := ha x
    rw [hdeform i ⟨x,hi⟩ t, (D i).fixed _ hx]
  · intro x hx
    obtain ⟨i,hi⟩ := ha x
    rw [hdeform i ⟨x,hi⟩ 1]
    exact (D i).finish _ ((hcontrol i ⟨x,hi⟩) ▸ hx)
  · intro x t
    obtain ⟨i,hi⟩ := ha x
    rw [hdeform i ⟨x,hi⟩ t, hcontrol i ((D i).deform (⟨x,hi⟩,t)), hcontrol i ⟨x,hi⟩]
    exact (D i).stays _ _
  · intro i x t hx
    rw [hdeform i ⟨x,hx⟩ t]
    exact ((D i).deform (⟨x,hx⟩,t)).property

private def NeighborhoodDeformation.ofHomeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (he : ∀ x, e x ∈ B ↔ x ∈ A) (D : NeighborhoodDeformation B) :
    NeighborhoodDeformation A where
  control := D.control.comp ⟨e,e.continuous⟩
  zero_iff x := (D.zero_iff (e x)).trans (he x)
  deform := ⟨fun z => e.symm (D.deform (e z.1,z.2)),
    e.symm.continuous.comp (D.deform.continuous.comp
      ((e.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  start x := (congrArg e.symm (D.start (e x))).trans (e.symm_apply_apply x)
  fixed x hx t := (congrArg e.symm (D.fixed (e x) ((he x).mpr hx) t)).trans
    (e.symm_apply_apply x)
  finish x hx := by
    apply (he _).mp
    change e (e.symm (D.deform (e x,1))) ∈ B
    rw [e.apply_symm_apply]
    exact D.finish _ hx
  stays x t := by
    change D.control (e (e.symm (D.deform (e x,t)))) ≤ D.control (e x)
    rw [e.apply_symm_apply]
    exact D.stays _ _

/-- Consecutive product stages admit controlled deformations if the original
consecutive stages do. The argument uses only the ordinary product topology. -/
private def productStageNeighborhoodDeformation {B : BasedCW.{u}} {Z : TopCat.{u}}
    (f : Z ⟶ B.space) (n : ℕ)
    (D : ∀ p : ℕ, NeighborhoodDeformation
      ((Subtype.val : stage f (p+1) → Z) ⁻¹' stageSet f p)) :
    {D : NeighborhoodDeformation
      ((Subtype.val : ↥(productStage f (n+1)) → Z × Z) ⁻¹' productStage f n) //
      ∀ (i : Fin (n+1)) x t, x.val ∈ stageRectangle f i (n-i) →
        (D.deform (x,t)).val ∈ stageRectangle f i (n-i)} := by
  let T := productStage f (n+1)
  let A : Set T := (Subtype.val : T → Z × Z) ⁻¹' productStage f n
  let R (i : Fin (n+1)) : Set T := (Subtype.val : T → Z × Z) ⁻¹' stageRectangle f i (n-i)
  have hc (i : Fin (n+1)) : IsClosed (R i) :=
    ((stageSet_isClosed f _).prod (stageSet_isClosed f _)).preimage continuous_subtype_val
  have hs (i : Fin (n+1)) : (i : ℕ) + (n-i) = n := by have := i.isLt; omega
  have hsub (i : Fin (n+1)) : stageRectangle f i (n-i) ⊆ T :=
    stageRectangle_subset (by rw [hs]; exact Nat.lt_succ_self _)
  have hR : ⋃ i, R i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    have h := x.property
    change x.val ∈ productStage f (n+1) at h
    rw [productStage_succ_eq_iUnion] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨i,hi⟩
  have hover (i j : Fin (n+1)) (h : i ≠ j) : R i ∩ R j ⊆ A := by
    intro x hx
    have he := (hs i).trans (hs j).symm
    change x.val ∈ productStage f n
    rw [← hs i]
    exact stageRectangle_inter_subset he (fun e => h (Fin.ext e)) hx
  change {D : NeighborhoodDeformation A // ∀ i x t, x ∈ R i → D.deform (x,t) ∈ R i}
  apply NeighborhoodDeformation.ofClosedCover R hc hR hover
  intro i
  let e₀ : R i ≃ₜ stageRectangle f i (n-i) := {
    toFun x := ⟨x.val.val,x.property⟩
    invFun x := ⟨⟨x.val,hsub i x.property⟩,x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let e := e₀.trans (Homeomorph.Set.prod _ _)
  refine NeighborhoodDeformation.ofHomeomorph e ?_ ((D i).prod (D (n-i)))
  intro x
  have hx : x.val.val ∈ stageRectangle f i (n-i) := x.property
  have h := Set.ext_iff.mp (stageRectangle_inter_previous f i (n-i)) x.val.val
  rw [hs] at h
  simp only [mem_union, mem_prod, mem_univ, and_true, true_and, mem_preimage]
  change ((x.val.val).1 ∈ stageSet f i ∨ (x.val.val).2 ∈ stageSet f (n-i)) ↔
    x.val.val ∈ productStage f n
  have hx₁ : (x.val.val).1 ∈ stageSet f (i+1) := hx.1
  have hx₂ : (x.val.val).2 ∈ stageSet f (n-i+1) := hx.2
  simpa only [mem_inter_iff, mem_union, mem_prod, hx, hx₁, hx₂, and_true, true_and]
    using h.symm

/-- The successive actual skeleta, using the checked identification of the
two CW models. -/
def baseStageNeighborhoodDeformation (B : BasedCW.{u}) (n : ℕ) :
    NeighborhoodDeformation ((layer (𝟙 B.space) n).subspace) := by
  letI := JointGeometry.SpaceCofibers.cwStructure B
  let e := (JointGeometry.PathLayers.baseLayerIso B n).symm
  let e' : (layer (𝟙 B.space) n).space ≅ P202Specs.CellularChains.skeletalSpace B.toBasedSpace (n+1) :=
    ⟨e.hom.map,e.inv.map,
      congrArg P202Specs.RelativeSingularChains.PairMap.map e.hom_inv_id,
      congrArg P202Specs.RelativeSingularChains.PairMap.map e.inv_hom_id⟩
  refine NeighborhoodDeformation.ofHomeomorph (TopCat.homeoOfIso e') ?_
    (skeletalNeighborhoodDeformation B.toBasedSpace n)
  intro x
  change e.hom.map x ∈ (P202Specs.CellularChains.skeletalPair B.toBasedSpace n).subspace ↔
    x ∈ (layer (𝟙 B.space) n).subspace
  constructor
  · intro hx
    have h := e.inv.mapsTo hx
    rwa [show e.inv.map (e.hom.map x) = x from
      ConcreteCategory.congr_hom (congrArg P202Specs.RelativeSingularChains.PairMap.map e.hom_inv_id) x] at h
  · intro hx
    exact e.hom.mapsTo hx

/-- A collar of the lower stage in the actual sum filtration of the base product. -/
def baseProductNeighborhoodDeformation (B : BasedCW.{u}) (n : ℕ) :
    NeighborhoodDeformation ((Subtype.val : ↥(productStage (𝟙 B.space) (n+1)) →
      B.toBasedSpace × B.toBasedSpace) ⁻¹' productStage (𝟙 B.space) n) :=
  (productStageNeighborhoodDeformation (𝟙 B.space) n (baseStageNeighborhoodDeformation B)).val

theorem baseProductNeighborhoodDeformation_preserves_rectangle (B : BasedCW.{u}) (n : ℕ)
    (i : Fin (n+1)) (x : productStage (𝟙 B.space) (n+1)) (t : unitInterval)
    (hx : x.val ∈ stageRectangle (𝟙 B.space) i (n-i)) :
    ((baseProductNeighborhoodDeformation B n).deform (x,t)).val ∈
      stageRectangle (𝟙 B.space) i (n-i) :=
  (productStageNeighborhoodDeformation (𝟙 B.space) n
    (baseStageNeighborhoodDeformation B)).property i x t hx

end RectangleNeighborhood


section LiftedCollars

open P202Specs.RelativeSingularChains (PairMap)

/-- The open band where the controlling function is strictly below one. -/
def NeighborhoodDeformation.band {X : Type*} [TopologicalSpace X] {A : Set X}
    (D : NeighborhoodDeformation A) : Set X := {x | D.control x < 1}

theorem NeighborhoodDeformation.isOpen_band {X : Type*} [TopologicalSpace X] {A : Set X}
    (D : NeighborhoodDeformation A) : IsOpen D.band :=
  isOpen_lt D.control.continuous continuous_const

theorem NeighborhoodDeformation.subset_band {X : Type*} [TopologicalSpace X] {A : Set X}
    (D : NeighborhoodDeformation A) : A ⊆ D.band := by
  intro x hx
  change D.control x < 1
  rw [(D.zero_iff x).mpr hx]
  exact zero_lt_one

/-- An ordinary homotopy on the endpoint product lifts along both evaluations. -/
private theorem endpointProduct_homotopy_lift (B : BasedCW.{u}) {W : Type*}
    [TopologicalSpace W] (g : C(W, pathSpace B × pathSpace B))
    (H : C(unitInterval × W, B.toBasedSpace × B.toBasedSpace))
    (hzero : ∀ w, H (0,w) = (endpoint B (g w).1, endpoint B (g w).2)) :
    ∃ L : C(unitInterval × W, pathSpace B × pathSpace B),
      (∀ w, L (0,w) = g w) ∧
      ∀ t w, (endpoint B (L (t,w)).1, endpoint B (L (t,w)).2) = H (t,w) := by
  obtain ⟨L₁, h₁, e₁⟩ := JointGeometry.PathLayers.endpoint_homotopy_lift B
    ⟨fun w => (g w).1, g.continuous.fst⟩ ⟨fun w => (H w).1, H.continuous.fst⟩
    (fun w => congrArg Prod.fst (hzero w))
  obtain ⟨L₂, h₂, e₂⟩ := JointGeometry.PathLayers.endpoint_homotopy_lift B
    ⟨fun w => (g w).2, g.continuous.snd⟩ ⟨fun w => (H w).2, H.continuous.snd⟩
    (fun w => congrArg Prod.snd (hzero w))
  exact ⟨⟨fun w => (L₁ w,L₂ w), L₁.continuous.prodMk L₂.continuous⟩,
    fun w => Prod.ext (h₁ w) (h₂ w), fun t w => Prod.ext (e₁ t w) (e₂ t w)⟩

/-- An inclusion of second terms that admits a homotopy retraction induces an
isomorphism on relative homology with the same ambient space. The homotopy
only needs to preserve the smaller term. -/
private theorem enlargement_isIso {X : TopCat.{u}} {A N : Set X} (hAN : A ⊆ N)
    (H : C(unitInterval × N, N)) (hstart : ∀ x, H (0,x) = x)
    (hfinish : ∀ x, (H (1,x)).val ∈ A)
    (hstay : ∀ t (x : N), x.val ∈ A → (H (t,x)).val ∈ A)
    (k : ℤ) :
    IsIso ((relativeHomologyFunctor F₂ k).map
      (⟨𝟙 X, hAN⟩ : (⟨X,A⟩ : Pair) ⟶ ⟨X,N⟩)) := by
  let P : Pair := ⟨X,A⟩
  let Q : Pair := ⟨X,N⟩
  let f : P ⟶ Q := ⟨𝟙 X, hAN⟩
  let r : Q.sub ⟶ P.sub := TopCat.ofHom
    ⟨fun x => ⟨(H (1,x)).val, hfinish x⟩,
      (continuous_subtype_val.comp (H.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hrf : TopCat.Homotopy (𝟙 Q.sub) (r ≫ f.restrict) :=
    ⟨H, hstart, fun _ => rfl⟩
  have hfr : TopCat.Homotopy (𝟙 P.sub) (f.restrict ≫ r) := by
    refine ⟨⟨fun w => ⟨(H (w.1, f.restrict w.2)).val, hstay _ _ w.2.property⟩,
      (continuous_subtype_val.comp (H.continuous.comp
        (continuous_fst.prodMk (f.restrict.hom.continuous.comp continuous_snd)))).subtype_mk _⟩,
      ?_, fun _ => rfl⟩
    intro x
    apply Subtype.ext
    change (H (0, f.restrict x)).val = x.val
    exact congrArg (fun y : N => y.val) (hstart (f.restrict x))
  change IsIso ((relativeHomologyFunctor F₂ k).map f)
  apply P202.Homology.CellLocalization.relativeMap_isIso_of_absolute F₂ F₂ f
  · intro j
    exact (P202.PrismHomotopy.homologyIso F₂ F₂ f.restrict r hfr.symm hrf.symm j).1
  · intro j
    change IsIso ((homologyFunctor F₂ j).map (𝟙 X))
    rw [(homologyFunctor F₂ j).map_id]
    infer_instance

/-- Lift a base-product deformation to the whole inverse image. The endpoint
identity records which closed rectangles the lift preserves. -/
private theorem liftProductCollar (B : BasedCW.{u}) (T : Set (B.toBasedSpace × B.toBasedSpace))
    (A : Set T) (D : NeighborhoodDeformation A) :
    let e : pathSpace B × pathSpace B → B.toBasedSpace × B.toBasedSpace :=
      fun z => (endpoint B z.1, endpoint B z.2)
    let X := e ⁻¹' T
    let b : X → T := fun x => ⟨e x.val,x.property⟩
    ∃ L : C(unitInterval × X,X),
      (∀ x, L (0,x) = x) ∧ ∀ t x, b (L (t,x)) = D.deform (b x,t) := by
  dsimp only
  let e : pathSpace B × pathSpace B → B.toBasedSpace × B.toBasedSpace :=
    fun z => (endpoint B z.1, endpoint B z.2)
  let X := e ⁻¹' T
  let b : X → T := fun x => ⟨e x.val,x.property⟩
  have ce : Continuous e :=
    ((endpoint B).hom.continuous.comp continuous_fst).prodMk
      ((endpoint B).hom.continuous.comp continuous_snd)
  have cb : Continuous b := (ce.comp continuous_subtype_val).subtype_mk _
  let g : C(X, pathSpace B × pathSpace B) := ⟨Subtype.val, continuous_subtype_val⟩
  let H : C(unitInterval × X,T) := ⟨fun w => D.deform (b w.2,w.1),
    D.deform.continuous.comp ((cb.comp continuous_snd).prodMk continuous_fst)⟩
  obtain ⟨L,hL0,hL⟩ := endpointProduct_homotopy_lift B g
    ⟨fun w => (H w).val, continuous_subtype_val.comp H.continuous⟩ (fun x => by
      change (D.deform (b x,0)).val = _
      rw [D.start]
      rfl)
  have hT (w : unitInterval × X) : e (L w) ∈ T := by
    have hw : e (L w) = (H w).val := hL w.1 w.2
    rw [hw]
    exact (H w).property
  exact ⟨⟨fun w => ⟨L w,hT w⟩, L.continuous.subtype_mk _⟩,
    fun x => Subtype.ext (hL0 x), fun t x => Subtype.ext (hL t x)⟩

/-- Apply the enlargement comparison to a homotopy on the ambient space. -/
private theorem enlargement_isIso_of_ambient {X : TopCat.{u}} {A N : Set X} (hAN : A ⊆ N)
    (H : C(unitInterval × X,X)) (hstart : ∀ x, H (0,x) = x)
    (hfinish : ∀ x ∈ N, H (1,x) ∈ A)
    (hN : ∀ t, MapsTo (fun x => H (t,x)) N N)
    (hA : ∀ t, MapsTo (fun x => H (t,x)) A A) (k : ℤ) :
    IsIso ((relativeHomologyFunctor F₂ k).map
      (⟨𝟙 X, hAN⟩ : (⟨X,A⟩ : Pair) ⟶ ⟨X,N⟩)) := by
  let L : C(unitInterval × N,N) := ⟨fun w => ⟨H (w.1,w.2.val), hN w.1 w.2.property⟩,
    (H.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  exact enlargement_isIso hAN L (fun x => Subtype.ext (hstart x.val))
    (fun x => hfinish x.val x.property) (fun t _ hx => hA t hx) k

end LiftedCollars


section ClosedCoverExcision

/-- The disjoint family of closed cover members, with the second term pulled
back to each member. -/
def closedCoverPair {X : TopCat.{u}} {ι : Type} (R : ι → Set X) (A : Set X) : Pair.{u} :=
  ⟨TopCat.of (Σ i, R i), {z | z.2.val ∈ A}⟩

/-- The pair map forgetting the cover index. -/
def closedCoverPairMap {X : TopCat.{u}} {ι : Type} (R : ι → Set X)
    (A : Set X) : closedCoverPair R A ⟶ (⟨X,A⟩ : Pair.{u}) where
  map := TopCat.ofHom ⟨fun z => z.2.val, continuous_sigma fun _ => continuous_subtype_val⟩
  mapsTo := fun _ hx => hx

/-- If overlaps of a finite closed cover lie in the interior of the second
term, relative homology is computed by the disjoint family of cover pairs. -/
theorem closedCoverPairMap_isIso {X : TopCat.{u}} {ι : Type} [Finite ι]
    (R : ι → Set X) (A Z : Set X) (hR : ∀ i, IsClosed (R i)) (hZ : IsClosed Z)
    (hcover : ∀ x : X, ∃ i, x ∈ R i) (hZA : Z ⊆ interior A)
    (hover : ∀ i j, i ≠ j → R i ∩ R j ⊆ Z) (n : ℕ) :
    IsIso ((relativeHomologyFunctor F₂ n).map (closedCoverPairMap R A)) := by
  let f := closedCoverPairMap R A
  let Q : P202Specs.Excision.Data := ⟨⟨X,A⟩, Z, hZA.trans interior_subset, by
    rw [hZ.closure_eq]
    exact hZA⟩
  let P : P202Specs.Excision.Data := ⟨closedCoverPair R A, f.map ⁻¹' Z,
    preimage_mono (hZA.trans interior_subset), by
      change closure (f.map ⁻¹' Z) ⊆ interior (f.map ⁻¹' A)
      rw [(hZ.preimage f.map.hom.continuous).closure_eq]
      exact (preimage_mono hZA).trans
        (preimage_interior_subset_interior_preimage f.map.hom.continuous)⟩
  let m : P202Specs.Excision.Map P Q := ⟨f, fun _ hx => hx⟩
  have hclosed : IsClosedMap f.map := by
    intro S hS
    let pieces (i : ι) : Set X := (Subtype.val : R i → X) '' ((@Sigma.mk ι (fun j => ↥(R j)) i) ⁻¹' S)
    have he : f.map '' S = ⋃ i, pieces i := by
      ext x
      constructor
      · rintro ⟨⟨i,y⟩,hy,rfl⟩
        exact mem_iUnion.mpr ⟨i,y,hy,rfl⟩
      · intro hx
        obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
        exact ⟨⟨i,y⟩,hy,rfl⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun i =>
      (hR i).isClosedMap_subtype_val _ (hS.preimage continuous_sigmaMk)
  let g : P.excised.space → Q.excised.space := m.excised.map
  have hgc : IsClosedMap g := by
    intro S hS
    obtain ⟨U,hU,hSU⟩ := isClosed_induced_iff.mp hS
    have he : g '' S = Subtype.val ⁻¹' (f.map '' U) := by
      ext x
      change x ∈ g '' S ↔ x.val ∈ f.map '' U
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.val, show y ∈ Subtype.val ⁻¹' U from hSU.symm ▸ hy,rfl⟩
      · rintro ⟨y,hy,hyx⟩
        have hz : f.map y ∉ Z := hyx.symm ▸ x.property
        exact ⟨⟨y,hz⟩, hSU ▸ (show (⟨y,hz⟩ : P.excised.space) ∈ Subtype.val ⁻¹' U from hy), Subtype.ext hyx⟩
    rw [he]
    exact (hclosed U hU).preimage continuous_subtype_val
  have hgb : Function.Bijective g := by
    constructor
    · rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ he
      have he' : x.val = y.val := congrArg Subtype.val he
      have hij : i = j := by
        by_contra hc
        apply hx
        apply hover i j hc
        exact ⟨x.property, show x.val ∈ R j from he'.symm ▸ y.property⟩
      subst j
      have hxy : x = y := Subtype.ext he'
      subst y
      rfl
    · intro x
      obtain ⟨i,hi⟩ := hcover x.val
      exact ⟨⟨⟨i,⟨x.val,hi⟩⟩, x.property⟩, Subtype.ext rfl⟩
  let e := (Equiv.ofBijective g hgb).toHomeomorphOfContinuousClosed m.excised.map.hom.continuous hgc
  let E := P202.GoodPairQuotient.pairIsoOfHomeomorph P.excised Q.excised e (fun _ => Iff.rfl)
  have he : E.hom = m.excised := P202Specs.RelativeSingularChains.PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ fun _ => rfl)
  let F := relativeHomologyFunctor F₂ (n : ℤ)
  have hd : IsIso (F.map P.inclusion) := P202.Homology.Coefficients.excision F₂ F₂ P n
  haveI : IsIso (F.map Q.inclusion) := P202.Homology.Coefficients.excision F₂ F₂ Q n
  haveI : IsIso (F.map m.excised) := by rw [← he]; infer_instance
  have hcomp : F.map P.inclusion ≫ F.map f = F.map m.excised ≫ F.map Q.inclusion := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map m.square
  have hdm : IsIso (F.map P.inclusion ≫ F.map f) := by rw [hcomp]; infer_instance
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hd hdm

end ClosedCoverExcision



section SumQuotientHomotopy

open P202Specs.RelativeCupProduct (TwoSubspaces sumInclusion sumProjection sumQuotient sumToUnion)
open P202Specs.RelativeSingularChains (inclusion relativeMap)
open P202Specs.SingularChains (ordinaryFunctor)
open P202.RelativeCupProduct (sumChainMap)
open HomologicalComplex

variable {P Q : TwoSubspaces.{u}}

/-- A prism that preserves both faces descends through their sum of chains. -/
private def sumQuotientPrism {f g : P.Map Q} (H : TopCat.Homotopy f.map g.map)
    (hL : ∀ t, MapsTo (fun x => H (t,x)) P.left Q.left)
    (hR : ∀ t, MapsTo (fun x => H (t,x)) P.right Q.right) :
    Homotopy (sumChainMap F₂ g) (sumChainMap F₂ f) := by
  let K := ordinaryFunctor F₂ F₂
  let h := P202.PrismHomotopy.ordinaryPrism F₂ F₂ H
  let HL : P202Specs.PrismHomotopy.PairHomotopy f.leftMap g.leftMap :=
    ⟨H,fun t x => hL t x.property⟩
  let HR : P202Specs.PrismHomotopy.PairHomotopy f.rightMap g.rightMap :=
    ⟨H,fun t x => hR t x.property⟩
  have hvanish (i j : ℤ) :
      (sumInclusion F₂ P).f i ≫ h.hom i j ≫ (sumProjection F₂ Q).f j = 0 := by
    have hzL : (inclusion K Q.leftPair) ≫ sumProjection F₂ Q = 0 := by
      rw [← biprod.inl_desc (inclusion K Q.leftPair) (inclusion K Q.rightPair)]
      change biprod.inl ≫ sumInclusion F₂ Q ≫ sumProjection F₂ Q = 0
      rw [cokernel.condition, comp_zero]
    have hzR : (inclusion K Q.rightPair) ≫ sumProjection F₂ Q = 0 := by
      rw [← biprod.inr_desc (inclusion K Q.leftPair) (inclusion K Q.rightPair)]
      change biprod.inr ≫ sumInclusion F₂ Q ≫ sumProjection F₂ Q = 0
      rw [cokernel.condition, comp_zero]
    have hL' : (inclusion K P.leftPair).f i ≫ h.hom i j ≫ (sumProjection F₂ Q).f j = 0 := by
      have hp : (inclusion K P.leftPair).f i ≫ h.hom i j =
          (P202.PrismHomotopy.ordinaryPrism F₂ F₂
            (P202.PrismHomotopy.restrictHomotopy HL)).hom i j ≫ (inclusion K Q.leftPair).f j :=
        P202.PrismHomotopy.ordinaryPrism_subspace F₂ F₂ HL i j
      have hz : (inclusion K Q.leftPair).f j ≫ (sumProjection F₂ Q).f j = 0 :=
        HomologicalComplex.congr_hom hzL j
      rw [← Category.assoc, hp, Category.assoc, hz, comp_zero]
    have hR' : (inclusion K P.rightPair).f i ≫ h.hom i j ≫ (sumProjection F₂ Q).f j = 0 := by
      have hp : (inclusion K P.rightPair).f i ≫ h.hom i j =
          (P202.PrismHomotopy.ordinaryPrism F₂ F₂
            (P202.PrismHomotopy.restrictHomotopy HR)).hom i j ≫ (inclusion K Q.rightPair).f j :=
        P202.PrismHomotopy.ordinaryPrism_subspace F₂ F₂ HR i j
      have hz : (inclusion K Q.rightPair).f j ≫ (sumProjection F₂ Q).f j = 0 :=
        HomologicalComplex.congr_hom hzR j
      rw [← Category.assoc, hp, Category.assoc, hz, comp_zero]
    change (biprod.desc (inclusion K P.leftPair) (inclusion K P.rightPair)).f i ≫ _ = _
    rw [biprod.desc_eq]
    simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, Preadditive.add_comp,
      Category.assoc, hL', hR', comp_zero, add_zero]
  let e (i : ℤ) := PreservesCokernel.iso (HomologicalComplex.eval (ModuleCat F₂) (.down ℤ) i)
    (sumInclusion F₂ P)
  let hq (i j : ℤ) : (sumQuotient F₂ P).X i ⟶ (sumQuotient F₂ Q).X j :=
    (e i).hom ≫ cokernel.desc ((sumInclusion F₂ P).f i)
      (h.hom i j ≫ (sumProjection F₂ Q).f j) (hvanish i j)
  have hp (i j : ℤ) :
      (sumProjection F₂ P).f i ≫ hq i j = h.hom i j ≫ (sumProjection F₂ Q).f j := by
    change (HomologicalComplex.eval (ModuleCat F₂) (.down ℤ) i).map
      (cokernel.π (sumInclusion F₂ P)) ≫
        (e i).hom ≫ cokernel.desc _ _ _ = _
    rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]
  refine ⟨hq, ?_, ?_⟩
  · intro i j hij
    apply (cancel_epi ((sumProjection F₂ P).f i)).mp
    rw [hp, h.zero i j hij, zero_comp, comp_zero]
  · intro i
    have wf (m : P.Map Q) : (sumProjection F₂ P).f i ≫ (sumChainMap F₂ m).f i =
        (K.map m.map).f i ≫ (sumProjection F₂ Q).f i := by
      exact HomologicalComplex.congr_hom (cokernel.π_desc _ _ _) i
    apply (cancel_epi ((sumProjection F₂ P).f i)).mp
    rw [wf, Preadditive.comp_add, Preadditive.comp_add, wf]
    rw [← dNext_comp_left, ← prevD_comp_left]
    simp_rw [hp]
    rw [dNext_comp_right, prevD_comp_right,
      ← Preadditive.add_comp, ← Preadditive.add_comp, ← h.comm]


/-- An enlargement of both faces that is homotopy equivalent through maps
preserving the two faces gives the same comparison with the union quotient. -/
private theorem sumToUnion_quasiIso_of_enlargement {X : TopCat.{u}}
    {A B A' B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B')
    (hoA : IsOpen A') (hoB : IsOpen B')
    (H : C(unitInterval × X,X)) (h0 : ∀ x, H (0,x) = x)
    (hHA : ∀ t, MapsTo (fun x => H (t,x)) A A)
    (hHB : ∀ t, MapsTo (fun x => H (t,x)) B B)
    (hHA' : ∀ t, MapsTo (fun x => H (t,x)) A' A')
    (hHB' : ∀ t, MapsTo (fun x => H (t,x)) B' B')
    (h1A : MapsTo (fun x => H (1,x)) A' A)
    (h1B : MapsTo (fun x => H (1,x)) B' B) :
    QuasiIso (sumToUnion F₂ (⟨X,A,B⟩ : TwoSubspaces)) := by
  let P : TwoSubspaces := ⟨X,A,B⟩
  let Q : TwoSubspaces := ⟨X,A',B'⟩
  let i : P.Map Q := ⟨𝟙 X,hA,hB⟩
  let r : Q.Map P :=
    ⟨TopCat.ofHom ⟨fun x => H (1,x),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      h1A,h1B⟩
  let idMap (S : TwoSubspaces.{u}) : S.Map S := ⟨𝟙 S.space,fun _ h => h,fun _ h => h⟩
  let compMap {S T U : TwoSubspaces.{u}} (f : S.Map T) (g : T.Map U) : S.Map U :=
    ⟨f.map ≫ g.map,fun _ h => g.left (f.left h),fun _ h => g.right (f.right h)⟩
  have hsId (S : TwoSubspaces.{u}) : sumChainMap F₂ (idMap S) = 𝟙 _ := by
    apply (cancel_epi (sumProjection F₂ S)).mp
    rw [P202.RelativeCupProduct.sumProjection_map, Category.comp_id]
    change (ordinaryFunctor F₂ F₂).map (𝟙 S.space) ≫ _ = _
    rw [(ordinaryFunctor F₂ F₂).map_id, Category.id_comp]
  have hsComp {S T U : TwoSubspaces.{u}} (f : S.Map T) (g : T.Map U) :
      sumChainMap F₂ (compMap f g) = sumChainMap F₂ f ≫ sumChainMap F₂ g := by
    apply (cancel_epi (sumProjection F₂ S)).mp
    simp only [P202.RelativeCupProduct.sumProjection_map, ← Category.assoc,
      P202.RelativeCupProduct.sumProjection_map_assoc]
    rw [Category.assoc, P202.RelativeCupProduct.sumProjection_map]
    change (ordinaryFunctor F₂ F₂).map (f.map ≫ g.map) ≫ _ =
      (ordinaryFunctor F₂ F₂).map f.map ≫ _
    rw [Functor.map_comp, Category.assoc]
  let HP : TopCat.Homotopy (idMap P).map (compMap i r).map := ⟨H,h0,fun _ => rfl⟩
  let HQ : TopCat.Homotopy (idMap Q).map (compMap r i).map := ⟨H,h0,fun _ => rfl⟩
  have hNS : QuasiIso (sumChainMap F₂ i) := by
    let h := sumQuotientPrism HP hHA hHB
    let h' := sumQuotientPrism HQ hHA' hHB'
    let eqv : HomotopyEquiv (sumQuotient F₂ P) (sumQuotient F₂ Q) :=
      ⟨sumChainMap F₂ i,sumChainMap F₂ r,
        (hsComp i r) ▸ (hsId P) ▸ h, (hsComp r i) ▸ (hsId Q) ▸ h'⟩
    exact eqv.quasiIso_hom
  let ψ := relativeMap (ordinaryFunctor F₂ F₂) i.unionMap
  have hNU : QuasiIso ψ := by
    rw [quasiIso_iff]
    simp only [quasiIsoAt_iff_isIso_homologyMap]
    intro n
    let F := relativeHomologyFunctor F₂ n
    have hp : P202Specs.PrismHomotopy.PairHomotopy (𝟙 P.unionPair)
        (i.unionMap ≫ r.unionMap) :=
      ⟨HP,fun t x => x.property.elim (fun h => Or.inl (hHA t h))
        (fun h => Or.inr (hHB t h))⟩
    have hq : P202Specs.PrismHomotopy.PairHomotopy (𝟙 Q.unionPair)
        (r.unionMap ≫ i.unionMap) :=
      ⟨HQ,fun t x => x.property.elim (fun h => Or.inl (hHA' t h))
        (fun h => Or.inr (hHB' t h))⟩
    change IsIso (F.map i.unionMap)
    refine ⟨⟨F.map r.unionMap,?_,?_⟩⟩
    · rw [← F.map_comp, ← (P202.PrismHomotopy.relativeHomology F₂ F₂ hp n).1, F.map_id]
    · rw [← F.map_comp, ← (P202.PrismHomotopy.relativeHomology F₂ F₂ hq n).1, F.map_id]
  letI := hNS
  letI := hNU
  haveI : QuasiIso (sumToUnion F₂ Q) := P202.RelativeCupProduct.sumToUnion_quasiIso F₂ Q ⟨hoA,hoB⟩
  have hc : QuasiIso (sumToUnion F₂ P ≫ ψ) := by
    rw [← P202.RelativeCupProduct.sumChainMap_union F₂ i]
    infer_instance
  exact (quasiIso_iff_comp_right _ ψ).mp hc

end SumQuotientHomotopy

section EndpointAxisCollars
open P202Specs.RelativeCupProduct (TwoSubspaces)

/-- Endpoint evaluation as a map between the next skeleta. -/
private def stageEndpoint (B : BasedCW.{u}) (p : ℕ) :
    C((endpointLayer B p).space,(layer (𝟙 B.space) p).space) :=
  ⟨fun x => ⟨endpoint B x.val,x.property⟩,
    ((endpoint B).hom.continuous.comp continuous_subtype_val).subtype_mk
      (fun x => x.property)⟩

/-- Lift the collar on a single factor. Its control descends along the lift
and the lift stays over the lower skeleton on its inverse image. -/
private theorem endpointStageCollar (B : BasedCW.{u}) (p : ℕ) :
    let Q := endpointLayer B p
    let d := baseStageNeighborhoodDeformation B p
    let b := stageEndpoint B p
    let N := b ⁻¹' d.band
    IsOpen N ∧ Q.subspace ⊆ N ∧
    ∃ H : C(unitInterval × Q.space,Q.space),
      (∀ x, H (0,x) = x) ∧
      (∀ t, MapsTo (fun x => H (t,x)) Q.subspace Q.subspace) ∧
      (∀ t, MapsTo (fun x => H (t,x)) N N) ∧
      MapsTo (fun x => H (1,x)) N Q.subspace := by
  dsimp only
  let Q := endpointLayer B p
  let T := layer (𝟙 B.space) p
  let d := baseStageNeighborhoodDeformation B p
  let b := stageEndpoint B p
  let N := b ⁻¹' d.band
  let H₀ : C(unitInterval × Q.space,T.space) :=
    ⟨fun w => d.deform (b w.2,w.1), d.deform.continuous.comp
      ((b.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  let g : C(Q.space,pathSpace B) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨L,hL0,hL⟩ := JointGeometry.PathLayers.endpoint_homotopy_lift B g
    ⟨fun w => (H₀ w).val,continuous_subtype_val.comp H₀.continuous⟩ (fun x => by
      change (d.deform (b x,0)).val = endpoint B x.val
      rw [d.start]
      rfl)
  have htop (w : unitInterval × Q.space) : L w ∈ stageSet (endpoint B) (p+1) := by
    change endpoint B (L w) ∈ stageSet (𝟙 B.space) (p+1)
    exact (hL w.1 w.2).symm ▸ (H₀ w).property
  let H : C(unitInterval × Q.space,Q.space) :=
    ⟨fun w => ⟨L w,htop w⟩,L.continuous.subtype_mk _⟩
  have he (t : unitInterval) (x : Q.space) : b (H (t,x)) = d.deform (b x,t) :=
    Subtype.ext (hL t x)
  refine ⟨d.isOpen_band.preimage b.continuous,fun _ hx => d.subset_band hx,H,
    fun x => Subtype.ext (hL0 x), ?_, ?_, ?_⟩
  · intro t x hx
    change b (H (t,x)) ∈ T.subspace
    rw [he,d.fixed _ hx]
    exact hx
  · intro t x hx
    change d.control (b (H (t,x))) < 1
    rw [he]
    exact (d.stays _ _).trans_lt hx
  · intro x hx
    change b (H (1,x)) ∈ T.subspace
    rw [he]
    exact d.finish _ hx

/-- For endpoint rectangles, quotienting by the chains of the two faces
separately computes the relative homology of their union. -/
theorem endpointLayer_sumToUnion_quasiIso (B : BasedCW.{u}) (i j : ℕ) :
    QuasiIso (P202Specs.RelativeCupProduct.sumToUnion F₂
      (Top03.Products.Expected.productSubspaces (endpointLayer B i) (endpointLayer B j))) := by
  let U := endpointLayer B i
  let V := endpointLayer B j
  let X := P202Specs.AlexanderWhitney.productSpace U.space V.space
  let A : Set X := Prod.fst ⁻¹' U.subspace
  let C : Set X := Prod.snd ⁻¹' V.subspace
  let N := stageEndpoint B i ⁻¹' (baseStageNeighborhoodDeformation B i).band
  let M := stageEndpoint B j ⁻¹' (baseStageNeighborhoodDeformation B j).band
  obtain ⟨hN,hUN,H,hH0,hHU,hHN,hH1⟩ := endpointStageCollar B i
  obtain ⟨hM,hVM,L,hL0,hLV,hLM,hL1⟩ := endpointStageCollar B j
  let F : ContinuousMap (unitInterval × X) X :=
    ⟨fun w => (H (w.1,w.2.1),L (w.1,w.2.2)),
      (H.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
        (L.continuous.comp (continuous_fst.prodMk continuous_snd.snd))⟩
  change QuasiIso (P202Specs.RelativeCupProduct.sumToUnion F₂ (⟨X,A,C⟩ : TwoSubspaces))
  exact sumToUnion_quasiIso_of_enlargement (preimage_mono hUN) (preimage_mono hVM)
    (hN.preimage continuous_fst) (hM.preimage continuous_snd) F
    (fun x => Prod.ext (hH0 x.1) (hL0 x.2)) (fun t _ hx => hHU t hx) (fun t _ hx => hLV t hx)
    (fun t _ hx => hHN t hx) (fun t _ hx => hLM t hx) (fun _ hx => hH1 hx) (fun _ hx => hL1 hx)

end EndpointAxisCollars


section ProductLayerExcision

/-- The simultaneous endpoint evaluation for the product fibration. -/
def productEndpoint (B : BasedCW.{u}) :
    C(pathSpace B × pathSpace B, B.toBasedSpace × B.toBasedSpace) :=
  ⟨fun z => (endpoint B z.1, endpoint B z.2),
    ((endpoint B).hom.continuous.comp continuous_fst).prodMk
      ((endpoint B).hom.continuous.comp continuous_snd)⟩

theorem endpointProductStage_eq_preimage (B : BasedCW.{u}) (p : ℕ) :
    endpointProductStage B p = productEndpoint B ⁻¹' productStage (𝟙 B.space) p := by
  ext z
  simp only [endpointProductStage, productStage, mem_iUnion, mem_preimage, mem_prod]
  rfl

/-- A rectangle viewed inside the sum stage. -/
def productLayerRectangle (B : BasedCW.{u}) (p : ℕ) (i : Fin (p+1)) :
    Set (productLayer B p).space :=
  Subtype.val ⁻¹' stageRectangle (endpoint B) i (p-i)

/-- Excision on a product layer, with the relative lower stage in every
rectangle inherited from the same total filtration. -/
theorem productLayerRectangleMap_isIso (B : BasedCW.{u}) (p k : ℕ) :
    IsIso ((relativeHomologyFunctor F₂ k).map
      (closedCoverPairMap (productLayerRectangle B p) (productLayer B p).subspace)) := by
  let Q := productLayer B p
  let T := productStage (𝟙 B.space) (p+1)
  let A : Set T := Subtype.val ⁻¹' productStage (𝟙 B.space) p
  let D : NeighborhoodDeformation A := baseProductNeighborhoodDeformation B p
  let X := productEndpoint B ⁻¹' T
  let e : Q.space ≃ₜ X := Homeomorph.setCongr (endpointProductStage_eq_preimage B (p+1))
  let b' : X → T := fun x => ⟨productEndpoint B x.val,x.property⟩
  let b : C(Q.space,T) := ⟨fun x => b' (e x),
    ((productEndpoint B).continuous.comp
      (continuous_subtype_val.comp e.continuous)).subtype_mk
        (fun x => (e x).property)⟩
  have hb : b ⁻¹' A = Q.subspace := by
    ext x
    change x.val ∈ productEndpoint B ⁻¹' productStage (𝟙 B.space) p ↔
      x.val ∈ endpointProductStage B p
    rw [← endpointProductStage_eq_preimage]
  let N := b ⁻¹' D.band
  have hN : IsOpen N := D.isOpen_band.preimage b.continuous
  have hQN : Q.subspace ⊆ N := by
    rw [← hb]
    exact preimage_mono D.subset_band
  obtain ⟨L,hL0,hL⟩ := liftProductCollar B T A D
  let H : C(unitInterval × Q.space,Q.space) :=
    ⟨fun w => e.symm (L (w.1,e w.2)), e.symm.continuous.comp
      (L.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))⟩
  have hH0 (x : Q.space) : H (0,x) = x := by
    change e.symm (L (0,e x)) = x
    exact (congrArg e.symm (hL0 (e x))).trans (e.symm_apply_apply x)
  have hH (t : unitInterval) (x : Q.space) : b (H (t,x)) = D.deform (b x,t) := by
    change b' (e (e.symm (L (t,e x)))) = D.deform (b' (e x),t)
    exact (congrArg b' (e.apply_symm_apply (L (t,e x)))).trans (hL t (e x))
  have hHA (t : unitInterval) : MapsTo (fun x => H (t,x)) Q.subspace Q.subspace := by
    rw [← hb]
    intro x hx
    change b (H (t,x)) ∈ A
    rw [hH, D.fixed _ hx]
    exact hx
  have hHN (t : unitInterval) : MapsTo (fun x => H (t,x)) N N := by
    intro x hx
    change D.control (b (H (t,x))) < 1
    rw [hH]
    exact (D.stays _ _).trans_lt hx
  have hH1 (x : Q.space) (hx : x ∈ N) : H (1,x) ∈ Q.subspace := by
    rw [← hb]
    change b (H (1,x)) ∈ A
    rw [hH]
    exact D.finish _ hx
  let R := productLayerRectangle B p
  have hHR (i : Fin (p+1)) (t : unitInterval) : MapsTo (fun x => H (t,x)) (R i) (R i) := by
    intro x hx
    have hm (y : Q.space) : y ∈ R i ↔ (b y).val ∈ stageRectangle (𝟙 B.space) i (p-i) :=
      Iff.rfl
    apply (hm _).mpr
    rw [hH]
    exact baseProductNeighborhoodDeformation_preserves_rectangle B p i (b x) t ((hm x).mp hx)
  have hexc : IsIso ((relativeHomologyFunctor F₂ k).map (closedCoverPairMap R N)) := by
    refine closedCoverPairMap_isIso R N Q.subspace ?_ ?_ ?_ ?_ ?_ k
    · intro i
      exact ((stageSet_isClosed (endpoint B) _).prod
        (stageSet_isClosed (endpoint B) _)).preimage continuous_subtype_val
    · exact (productStage_isClosed (endpoint B) p).preimage continuous_subtype_val
    · intro x
      have hx := x.property
      change x.val ∈ productStage (endpoint B) (p+1) at hx
      rw [productStage_succ_eq_iUnion] at hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨i,hi⟩
    · rwa [hN.interior_eq]
    · intro i j hij x hx
      have hi : (i : ℕ) + (p-i) = p := by have := i.isLt; omega
      have hj : (j : ℕ) + (p-j) = p := by have := j.isLt; omega
      have hs := stageRectangle_inter_subset (hi.trans hj.symm) (fun h => hij (Fin.ext h))
        (show x.val ∈ stageRectangle (endpoint B) i (p-i) ∩
          stageRectangle (endpoint B) j (p-j) from hx)
      exact (congrArg (fun r => x.val ∈ productStage (endpoint B) r) hi).mp hs
  let F := relativeHomologyFunctor F₂ (k : ℤ)
  let Q' : Pair := ⟨Q.space,N⟩
  let j : Q ⟶ Q' := ⟨𝟙 Q.space,hQN⟩
  let S := closedCoverPair R Q.subspace
  let S' := closedCoverPair R N
  let i : S ⟶ S' := ⟨𝟙 S.space,fun _ hx => hQN hx⟩
  let U (z : (Σ l, R l) × unitInterval) : (Σ l, R l) :=
    ⟨z.1.1,⟨H (z.2,z.1.2.val),hHR z.1.1 z.2 z.1.2.property⟩⟩
  have hU : Continuous U := by
    let eR := Homeomorph.sigmaProdDistrib (X := fun l => ↥(R l)) (Y := unitInterval)
    have hc : Continuous (U ∘ eR.symm) := by
      apply continuous_sigma
      intro l
      exact continuous_sigmaMk.comp ((H.continuous.comp
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk
          (fun w : R l × unitInterval => hHR l w.2 w.1.property))
    simpa only [Function.comp_def, eR.symm_apply_apply] using hc.comp eR.continuous
  let HS : C(unitInterval × S.space,S.space) :=
    ⟨fun w => U (w.2,w.1), hU.comp (continuous_snd.prodMk continuous_fst)⟩
  haveI : IsIso (F.map i) := by
    refine enlargement_isIso_of_ambient (X := S.space) (A := S.subspace) (N := S'.subspace)
      (fun _ hx => hQN hx) HS ?_ ?_ ?_ ?_ k
    · rintro ⟨l,x⟩
      exact congrArg (Sigma.mk l) (Subtype.ext (hH0 x.val))
    · intro x hx
      exact hH1 x.2.val hx
    · intro t x hx
      exact hHN t hx
    · intro t x hx
      exact hHA t hx
  have hj : IsIso (F.map j) := enlargement_isIso_of_ambient hQN H hH0 hH1 hHN hHA k
  let f := closedCoverPairMap R Q.subspace
  let f' := closedCoverPairMap R N
  have hcomp : F.map f ≫ F.map j = F.map i ≫ F.map f' := by
    rw [← F.map_comp, ← F.map_comp]
    rfl
  haveI : IsIso (F.map f') := hexc
  have hf : IsIso (F.map f ≫ F.map j) := by rw [hcomp]; infer_instance
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (F.map f) (F.map j) hj hf

end ProductLayerExcision


section RectangularLayer
open scoped unitInterval Simplicial
open P202Specs.RelativeCupProduct (TwoSubspaces sumToUnion)
open P202Specs.SingularChains (Simplex simplexEquiv complex chainMap ordinaryFunctor degreeEmbedding)
open P202Specs.RelativeSingularChains (ordinary relativeMap)

private abbrev layerCover (B : BasedCW.{u}) (p : ℕ) :=
  closedCoverPair (productLayerRectangle B p) (productLayer B p).subspace

private def layerRectangleHomeomorph (B : BasedCW.{u}) (p : ℕ) (i : Fin (p+1)) :
    productLayerRectangle B p i ≃ₜ (endpointLayer B i).space × (endpointLayer B (p-i)).space :=
  (show productLayerRectangle B p i ≃ₜ stageRectangle (endpoint B) i (p-i) from
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,stageRectangle_subset (by have := i.isLt; omega) x.property⟩,
        x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        exact (continuous_subtype_val.comp
          (continuous_subtype_val : Continuous
            (Subtype.val : productLayerRectangle B p i → (productLayer B p).space))).subtype_mk _
      continuous_invFun := by
        exact (continuous_subtype_val.subtype_mk
          (fun x : stageRectangle (endpoint B) i (p-i) =>
            stageRectangle_subset (by have := i.isLt; omega) x.property)).subtype_mk _ }).trans
    (Homeomorph.Set.prod _ _)

private def layerFaces (B : BasedCW.{u}) (p : ℕ) : TwoSubspaces.{u} where
  space := (layerCover B p).space
  left := {x | x.2.val.val.1 ∈ stageSet (endpoint B) x.1}
  right := {x | x.2.val.val.2 ∈ stageSet (endpoint B) (p-x.1)}

private theorem layerFaces_union_subspace (B : BasedCW.{u}) (p : ℕ) :
    (layerFaces B p).unionPair.subspace = (layerCover B p).subspace := by
  ext ⟨i,x⟩
  have hi : (i : ℕ)+(p-i) = p := by have := i.isLt; omega
  have hx : x.val.val ∈ stageRectangle (endpoint B) i (p-i) := x.property
  have he := Set.ext_iff.mp (stageRectangle_inter_previous (endpoint B) i (p-i)) x.val.val
  rw [hi] at he
  exact ⟨fun h => (he.mpr (h.elim (fun h => Or.inl ⟨h,hx.2⟩)
    (fun h => Or.inr ⟨hx.1,h⟩))).2, fun h =>
      (he.mp ⟨hx,h⟩).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩

private theorem layerFaces_union (B : BasedCW.{u}) (p : ℕ) :
    (layerFaces B p).unionPair = layerCover B p :=
  congrArg (P202Specs.RelativeSingularChains.Pair.mk (layerCover B p).space)
    (layerFaces_union_subspace B p)

private theorem layerFaces_sumToUnion_quasiIso (B : BasedCW.{u}) (p : ℕ) :
    QuasiIso (sumToUnion F₂ (layerFaces B p)) := by
  classical
  let Q := endpointLayer B
  let N (i : ℕ) := stageEndpoint B i ⁻¹' (baseStageNeighborhoodDeformation B i).band
  have h (i : ℕ) : IsOpen (N i) ∧ (Q i).subspace ⊆ N i ∧
    ∃ H : C(unitInterval × (Q i).space,(Q i).space),
      (∀ x, H (0,x) = x) ∧
      (∀ t, MapsTo (fun x => H (t,x)) (Q i).subspace (Q i).subspace) ∧
      (∀ t, MapsTo (fun x => H (t,x)) (N i) (N i)) ∧
      MapsTo (fun x => H (1,x)) (N i) (Q i).subspace := endpointStageCollar B i
  have hN := fun i => (h i).1
  have hQN := fun i => (h i).2.1
  choose H h0 hQ hNN h1 using fun i => (h i).2.2
  let R := productLayerRectangle B p
  let e := layerRectangleHomeomorph B p
  let L (i : Fin (p+1)) : C(unitInterval × R i,R i) :=
    ⟨fun w => (e i).symm (H i (w.1,(e i w.2).1),H (p-i) (w.1,(e i w.2).2)),
      (e i).symm.continuous.comp (((H i).continuous.comp
        (continuous_fst.prodMk ((e i).continuous.comp continuous_snd).fst)).prodMk
        ((H (p-i)).continuous.comp
          (continuous_fst.prodMk ((e i).continuous.comp continuous_snd).snd)))⟩
  have hL (i : Fin (p+1)) (t : unitInterval) (x : R i) :
      e i (L i (t,x)) = (H i (t,(e i x).1),H (p-i) (t,(e i x).2)) :=
    (e i).apply_symm_apply _
  let X := (layerCover B p).space
  let F : C(unitInterval × X,X) :=
    ⟨fun w => ⟨w.2.1,L w.2.1 (w.1,w.2.2)⟩, by
      let E := Homeomorph.sigmaProdDistrib (X := fun i => ↥(R i)) (Y := unitInterval)
      let W : C((Σ i, R i × unitInterval), X) :=
        ⟨fun w => ⟨w.1,L w.1 (w.2.2,w.2.1)⟩, continuous_sigma fun i =>
          continuous_sigmaMk.comp ((L i).continuous.comp
            (continuous_snd.prodMk continuous_fst))⟩
      exact W.continuous.comp (E.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
  let A : Set X := {x | (e x.1 x.2).1 ∈ N x.1}
  let C' : Set X := {x | (e x.1 x.2).2 ∈ N (p-x.1)}
  change QuasiIso (sumToUnion F₂ (layerFaces B p))
  refine sumToUnion_quasiIso_of_enlargement (A' := A) (B' := C')
    (fun x hx => hQN x.1 hx) (fun x hx => hQN (p-x.1) hx)
    (isOpen_sigma_iff.mpr fun i => (hN i).preimage (e i).continuous.fst)
    (isOpen_sigma_iff.mpr fun i => (hN (p-i)).preimage (e i).continuous.snd)
    F ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,x⟩
    apply congrArg (Sigma.mk i)
    apply (e i).injective
    rw [hL,h0,h0]
  · intro t x hx
    change (e x.1 (L x.1 (t,x.2))).1 ∈ (Q x.1).subspace
    rw [hL]
    exact hQ x.1 t hx
  · intro t x hx
    change (e x.1 (L x.1 (t,x.2))).2 ∈ (Q (p-x.1)).subspace
    rw [hL]
    exact hQ (p-x.1) t hx
  · intro t x hx
    change (e x.1 (L x.1 (t,x.2))).1 ∈ N x.1
    rw [hL]
    exact hNN x.1 t hx
  · intro t x hx
    change (e x.1 (L x.1 (t,x.2))).2 ∈ N (p-x.1)
    rw [hL]
    exact hNN (p-x.1) t hx
  · intro x hx
    change (e x.1 (L x.1 (1,x.2))).1 ∈ (Q x.1).subspace
    rw [hL]
    exact h1 x.1 hx
  · intro x hx
    change (e x.1 (L x.1 (1,x.2))).2 ∈ (Q (p-x.1)).subspace
    rw [hL]
    exact h1 (p-x.1) hx

end RectangularLayer


section StageComparison
open HomologicalComplex
open P202Specs.SingularChains (complex chainMap ordinaryFunctor chainFunctor degreeEmbedding)

private theorem isRectangularSimplex_mono (B : BasedCW.{u}) {p q n : ℕ} (h : p ≤ q)
    {s : P202Specs.SingularChains.Simplex (total B) n} :
    IsRectangularSimplex B p n s → IsRectangularSimplex B q n s := by
  rintro ⟨i,j,hij,hs⟩
  exact ⟨i,j,hij.trans_le h,hs⟩

/-- Inclusion of successive rectangular complexes in the simplex basis. -/
def rectangularStageMap (B : BasedCW.{u}) {p q : ℕ} (h : p ≤ q) :
    rectangularComplex B p ⟶ rectangularComplex B q :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono
      (fun _ hs => isRectangularSimplex_mono B h hs))))
    (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, rectangularComplex, RectangularStageSpecs.rectangularComplex, ChainComplex.of_d]
      rfl)

private theorem rectangularStageMap_comp_inclusion (B : BasedCW.{u}) {p q : ℕ} (h : p ≤ q) :
    rectangularStageMap B h ≫ rectangularInclusion B q = rectangularInclusion B p := by
  ext n : 1
  rfl

private theorem rectangularStageMap_mono (B : BasedCW.{u}) {p q : ℕ} (h : p ≤ q) :
    Mono (rectangularStageMap B h) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  exact Subtype.ext (congrArg (fun z : rectangularChains B q n => z.val) hxy)

/-- The canonical inclusion into a full skeletal stage commutes with the
stage inclusions. -/
theorem rectangularToFullStage_naturality (B : BasedCW.{u}) {p q : ℕ} (h : p ≤ q) :
    rectangularStageMap B h ≫ rectangularToFullStage B q =
      rectangularToFullStage B p ≫ chainMap F₂ F₂ (subspaceInclusion (productStage_mono B h)) := by
  let Q : Pair := ⟨total B, endpointProductStage B q⟩
  letI : Mono (chainMap F₂ F₂ (productStageInclusion B q)) :=
    (inferInstance : Mono (P202Specs.RelativeSingularChains.inclusion (chainFunctor F₂ F₂) Q))
  apply (cancel_mono (chainMap F₂ F₂ (productStageInclusion B q))).mp
  rw [Category.assoc, rectangularToFullStage_comp, rectangularStageMap_comp_inclusion,
    Category.assoc]
  change rectangularInclusion B p = rectangularToFullStage B p ≫
    (chainFunctor F₂ F₂).map (subspaceInclusion (productStage_mono B h)) ≫
    (chainFunctor F₂ F₂).map (productStageInclusion B q)
  rw [← Functor.map_comp]
  exact (rectangularToFullStage_comp B p).symm

open CategoryTheory.Abelian ComposableArrows in
private theorem quasiIso_middle
    {S T : ShortComplex (ChainComplex (ModuleCat.{u} F₂) ℤ)}
    (f : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    [QuasiIso f.τ₁] [QuasiIso f.τ₃] : QuasiIso f.τ₂ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let i := n+1
  let j := n-1
  have hi : (ComplexShape.down ℤ).Rel i n := by change n+1 = i; rfl
  have hj : (ComplexShape.down ℤ).Rel n j := by change j+1 = n; dsimp [j]; omega
  let D (U : ShortComplex (ChainComplex (ModuleCat.{u} F₂) ℤ)) (hU : U.ShortExact) :=
    mk₄ (hU.δ i n hi) (homologyMap U.f n) (homologyMap U.g n) (hU.δ n j hj)
  have hD (U : ShortComplex (ChainComplex (ModuleCat.{u} F₂) ℤ)) (hU : U.ShortExact) :
      (D U hU).Exact :=
    exact_of_δ₀ (hU.homology_exact₁ i n hi).exact_toComposableArrows
      (exact_of_δ₀ (hU.homology_exact₂ n).exact_toComposableArrows
        (hU.homology_exact₃ n j hj).exact_toComposableArrows)
  let m : D S hS ⟶ D T hT :=
    homMk₄ (homologyMap f.τ₃ i) (homologyMap f.τ₁ n) (homologyMap f.τ₂ n)
      (homologyMap f.τ₃ n) (homologyMap f.τ₁ j)
      (HomologicalComplex.HomologySequence.δ_naturality f hS hT i n hi)
      (by
        change homologyMap S.f n ≫ homologyMap f.τ₂ n =
          homologyMap f.τ₁ n ≫ homologyMap T.f n
        rw [← homologyMap_comp, ← homologyMap_comp, f.comm₁₂])
      (by
        change homologyMap S.g n ≫ homologyMap f.τ₃ n =
          homologyMap f.τ₂ n ≫ homologyMap T.g n
        rw [← homologyMap_comp, ← homologyMap_comp, f.comm₂₃])
      (HomologicalComplex.HomologySequence.δ_naturality f hS hT n j hj)
  have h := isIso_of_epi_of_isIso_of_isIso_of_mono (hD S hS) (hD T hT) m
    (show Epi (homologyMap f.τ₃ i) from inferInstance)
    (show IsIso (homologyMap f.τ₁ n) from inferInstance)
    (show IsIso (homologyMap f.τ₃ n) from inferInstance)
    (show Mono (homologyMap f.τ₁ j) from inferInstance)
  exact h

end StageComparison


section RectangleBasis
set_option backward.isDefEq.respectTransparency false
open scoped Simplicial
open P202Specs.SingularChains (Simplex simplexEquiv complex chainMap ordinaryFunctor degreeEmbedding)

private abbrev layerForget (B : BasedCW.{u}) (p : ℕ) :
    (layerCover B p).space ⟶ total B :=
  (closedCoverPairMap (productLayerRectangle B p) (productLayer B p).subspace).map ≫
    productStageInclusion B (p+1)

private abbrev layerSimplex (B : BasedCW.{u}) (p n : ℕ) :
    Simplex (layerCover B p).space n → Simplex (total B) n :=
  (TopCat.toSSet.map (layerForget B p)).app (op ⦋n⦌)

private theorem layerSimplex_apply (B : BasedCW.{u}) (p n : ℕ)
    (s : Simplex (layerCover B p).space n) (x : Convexity.StdSimplex ℝ (Fin (n+1))) :
    simplexEquiv (total B) n (layerSimplex B p n s) x =
      (simplexEquiv (layerCover B p).space n s x).2.val.val := by
  rw [P202.SingularChains.simplexEquiv_postcomp]
  rfl

private theorem layerSimplex_factors (B : BasedCW.{u}) (p n : ℕ)
    (s : Simplex (layerCover B p).space n) :
    ∃ (i : Fin (p+1)) (t : C(Convexity.StdSimplex ℝ (Fin (n+1)), productLayerRectangle B p i)),
      ∀ x, simplexEquiv (layerCover B p).space n s x = ⟨i,t x⟩ :=
  by
    obtain ⟨i,t,h⟩ := (simplexEquiv (layerCover B p).space n s).exists_lift_sigma
    exact ⟨i,t,fun x => congrArg (fun f => f x) h⟩

private theorem layerSimplex_range (B : BasedCW.{u}) (p n : ℕ) :
    range (layerSimplex B p n) = {s | IsRectangularSimplex B (p+1) n s} := by
  ext s
  change _ ↔ RectangularStageSpecs.IsRectangularSimplex B (p+1) n s
  rw [RectangularStageSpecs.isRectangularSimplex_succ_iff]
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨i,v,hv⟩ := layerSimplex_factors B p n t
    refine ⟨i,?_⟩
    rintro _ ⟨x,rfl⟩
    rw [layerSimplex_apply,hv]
    exact (v x).property
  · rintro ⟨i,hi⟩
    let f := simplexEquiv (total B) n s
    have hrect (x) := hi (mem_range_self x)
    let t : C(Convexity.StdSimplex ℝ (Fin (n+1)), productLayerRectangle B p i) :=
      ⟨fun x => ⟨⟨f x, stageRectangle_subset (by have := i.isLt; omega) (hrect x)⟩,hrect x⟩,
        (f.continuous.subtype_mk _).subtype_mk _⟩
    let v := (simplexEquiv (layerCover B p).space n).symm
      ((ContinuousMap.sigmaMk i).comp t)
    refine ⟨v,(simplexEquiv (total B) n).injective ?_⟩
    ext x
    rw [layerSimplex_apply]
    change (simplexEquiv (layerCover B p).space n
      ((simplexEquiv (layerCover B p).space n).symm ((ContinuousMap.sigmaMk i).comp t)) x).2.val.val = _
    exact congrArg (fun g => (g x).2.val.val)
      ((simplexEquiv (layerCover B p).space n).apply_symm_apply ((ContinuousMap.sigmaMk i).comp t))

private theorem layerSimplex_previous (B : BasedCW.{u}) (p n : ℕ)
    (s : Simplex (layerCover B p).space n) :
    IsRectangularSimplex B p n (layerSimplex B p n s) ↔
      (∀ x, simplexEquiv (layerCover B p).space n s x ∈ (layerFaces B p).left) ∨
      (∀ x, simplexEquiv (layerCover B p).space n s x ∈ (layerFaces B p).right) := by
  obtain ⟨i,t,ht⟩ := layerSimplex_factors B p n s
  have hsum : (i : ℕ)+(p-i) = p := by have := i.isLt; omega
  have hrect : range (simplexEquiv (total B) n (layerSimplex B p n s)) ⊆
      stageRectangle (endpoint B) i (p-i) := by
    rintro _ ⟨x,rfl⟩
    rw [layerSimplex_apply,ht]
    exact (t x).property
  have hp :
      IsRectangularSimplex B p n (layerSimplex B p n s) ↔
        range (simplexEquiv (total B) n (layerSimplex B p n s)) ⊆
          stageSet (endpoint B) i ×ˢ stageSet (endpoint B) (p-i+1) ∨
        range (simplexEquiv (total B) n (layerSimplex B p n s)) ⊆
          stageSet (endpoint B) (i+1) ×ˢ stageSet (endpoint B) (p-i) := by
    have h := RectangularStageSpecs.isRectangularSimplex_previous_iff hrect
    rwa [hsum] at h
  rw [hp]
  constructor
  · rintro (h | h)
    · left
      intro x
      have hx := (h (mem_range_self x)).1
      rw [layerSimplex_apply] at hx
      change (simplexEquiv (layerCover B p).space n s x).2.val.val.1 ∈
        stageSet (endpoint B) (simplexEquiv (layerCover B p).space n s x).1
      rw [ht] at hx ⊢
      exact hx
    · right
      intro x
      have hx := (h (mem_range_self x)).2
      rw [layerSimplex_apply] at hx
      rw [ht] at hx ⊢
      exact hx
  · rintro (h | h)
    · left
      rintro _ ⟨x,rfl⟩
      refine ⟨?_, (hrect (mem_range_self x)).2⟩
      have hx := h x
      rw [layerSimplex_apply]
      rw [ht] at hx ⊢
      exact hx
    · right
      rintro _ ⟨x,rfl⟩
      refine ⟨(hrect (mem_range_self x)).1,?_⟩
      have hx := h x
      rw [layerSimplex_apply]
      rw [ht] at hx ⊢
      exact hx

private theorem layerSimplex_injOn (B : BasedCW.{u}) (p n : ℕ) :
    InjOn (layerSimplex B p n) {s | ¬IsRectangularSimplex B p n (layerSimplex B p n s)} := by
  intro s hs t _ he
  obtain ⟨i,a,ha⟩ := layerSimplex_factors B p n s
  obtain ⟨j,b,hb⟩ := layerSimplex_factors B p n t
  have hai : (i : ℕ)+(p-i) = p := by have := i.isLt; omega
  have hbj : (j : ℕ)+(p-j) = p := by have := j.isLt; omega
  have eq (x) : (a x).val.val = (b x).val.val := by
    have hx := congrArg (fun v => simplexEquiv (total B) n v x) he
    rw [layerSimplex_apply,layerSimplex_apply,ha,hb] at hx
    exact hx
  have hij : i = j := by
    by_contra hij
    apply hs
    have e := RectangularStageSpecs.isRectangularSimplex_of_two_rectangles (B := B) (s := layerSimplex B p n s)
      (j := p-i) (b := p-j) (hai.trans hbj.symm) (fun h => hij (Fin.ext h))
      (by rintro _ ⟨x,rfl⟩; rw [layerSimplex_apply,ha]; exact (a x).property)
      (by rintro _ ⟨x,rfl⟩; rw [layerSimplex_apply,ha]; exact (eq x).symm ▸ (b x).property)
    rwa [hai] at e
  subst j
  apply (simplexEquiv _ n).injective
  ext x
  rw [ha,hb]
  exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext (eq x)))

end RectangleBasis


section GradedComparison
open HomologicalComplex
open P202Specs.SingularChains (Simplex simplexEquiv complex chainMap chainFunctor ordinaryFunctor degreeEmbedding)
open P202Specs.RelativeCupProduct (sumInclusion sumQuotient sumProjection sumToUnion)
open P202Specs.RelativeSingularChains (inclusion projection relativeMap)
open scoped Simplicial

private abbrev extendChains := (degreeEmbedding 0).extendFunctor (ModuleCat.{u} F₂)
private abbrev rectInt (B : BasedCW.{u}) (p : ℕ) := extendChains.obj (rectangularComplex B p)
private abbrev rectStep (B : BasedCW.{u}) (p : ℕ) :=
  extendChains.map (rectangularStageMap B (Nat.le_succ p))

private abbrev rectSequence (B : BasedCW.{u}) (p : ℕ) :=
  ShortComplex.cokernelSequence (rectStep B p)

private theorem rectSequence_shortExact (B : BasedCW.{u}) (p : ℕ) :
    (rectSequence B p).ShortExact := by
  letI := rectangularStageMap_mono B (Nat.le_succ p)
  letI : Mono (rectStep B p) := P202.RelativeSingularChains.extend_mono
    (rectangularStageMap B (Nat.le_succ p)) (degreeEmbedding 0)
  exact ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact (rectStep B p))
    (show Mono (rectStep B p) from inferInstance) (show Epi (cokernel.π (rectStep B p)) from inferInstance)

private def layerToRect (B : BasedCW.{u}) (p : ℕ) :
    complex F₂ F₂ (layerCover B p).space ⟶ rectangularComplex B (p+1) := by
  let f := chainMap F₂ F₂ (layerForget B p)
  have hmem (n) (x : (complex F₂ F₂ (layerCover B p).space).X n) :
      f.f n x ∈ rectangularChains B (p+1) n := by
    intro s hs
    have hr : s ∈ range (layerSimplex B p n) :=
      Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    rwa [layerSimplex_range] at hr
  refine ChainComplex.ofHom (fun n => ModuleCat.ofHom ((f.f n).hom.codRestrict _ (hmem n))) ?_
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have e := congrArg (fun z => z x) (f.comm (n+1) n)
  simp only [rectangularComplex, RectangularStageSpecs.rectangularComplex, ChainComplex.of_d]
  exact e

private theorem layerToRect_comp (B : BasedCW.{u}) (p : ℕ) :
    layerToRect B p ≫ rectangularInclusion B (p+1) = chainMap F₂ F₂ (layerForget B p) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [layerToRect, rectangularInclusion, RectangularStageSpecs.rectangularInclusion,
    ChainComplex.ofHom, HomologicalComplex.comp_f]
  rfl

private theorem layerToRect_surjective (B : BasedCW.{u}) (p n : ℕ) :
    Function.Surjective ((layerToRect B p).f n) := by
  intro x
  have h : x.val ∈ (Finsupp.lmapDomain F₂ F₂ (layerSimplex B p n)).range := by
    rw [← Submodule.map_top, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported,
      image_univ, layerSimplex_range]
    exact x.property
  obtain ⟨y,hy⟩ := h
  refine ⟨y,Subtype.ext ?_⟩
  simp only [layerToRect, ChainComplex.ofHom]
  exact hy

private theorem mapDomain_supported_preimage_iff {α β : Type*} (f : α → β) (S : Set β)
    (hf : InjOn f {a | f a ∉ S}) (v : α →₀ F₂) :
    Finsupp.mapDomain f v ∈ Finsupp.supported F₂ F₂ S ↔
      v ∈ Finsupp.supported F₂ F₂ (f ⁻¹' S) := by
  classical
  constructor
  · intro hv a ha
    by_contra h
    have he : Finsupp.mapDomain f v (f a) = v a := by
      rw [Finsupp.mapDomain_apply,Finsupp.sum,Finset.sum_eq_single a]
      · exact Finsupp.single_eq_same
      · intro b _ hba
        apply Finsupp.single_eq_of_ne
        intro e
        exact hba (hf (show f b ∉ S from e ▸ h) h e.symm)
      · exact fun hna => False.elim (hna ha)
    exact h (hv (Finsupp.mem_support_iff.mpr (he.symm ▸ Finsupp.mem_support_iff.mp ha)))
  · exact fun h => Finsupp.supported_comap_lmapDomain F₂ F₂ f S h

end GradedComparison


section GradedQuotient
set_option backward.isDefEq.respectTransparency false
open HomologicalComplex
open P202Specs.SingularChains (Simplex simplexEquiv complex chainMap chainFunctor ordinaryFunctor
  degreeEmbedding ordinaryNonnegativeIso)
open P202Specs.RelativeCupProduct (sumChains sumInclusion sumQuotient sumProjection sumToUnion)
open P202Specs.RelativeSingularChains (inclusion projection relativeMap)
open scoped Simplicial

private theorem chainSubspace_range (Q : Pair.{u}) (n : ℕ) :
    ((chainMap F₂ F₂ Q.inclusion).f n).hom.range = Finsupp.supported F₂ F₂
      {s | ∀ x, simplexEquiv Q.space n s x ∈ Q.subspace} := by
  let f := (TopCat.toSSet.map Q.inclusion).app (op ⦋n⦌)
  change (Finsupp.lmapDomain F₂ F₂ f).range = _
  rw [← Submodule.map_top, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported, image_univ]
  congr 1
  ext s
  exact P202.RelativeSingularChains.simplex_image Q n s

private theorem sumChains_layerFaces (B : BasedCW.{u}) (p n : ℕ) :
    sumChains F₂ (layerFaces B p) n = Finsupp.supported F₂ F₂
      (layerSimplex B p n ⁻¹' {s | IsRectangularSimplex B p n s}) := by
  unfold sumChains
  rw [chainSubspace_range,chainSubspace_range, ← Finsupp.supported_union]
  congr 1
  ext s
  exact (layerSimplex_previous B p n s).symm

private abbrev layerToRectInt (B : BasedCW.{u}) (p : ℕ) :=
  extendChains.map (layerToRect B p)

private theorem layerToRectInt_epi (B : BasedCW.{u}) (p : ℕ) :
    Epi (layerToRectInt B p) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  by_cases hn : 0 ≤ n
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    haveI := (ModuleCat.epi_iff_surjective _).mpr (layerToRect_surjective B p n)
    change Epi ((extendMap (layerToRect B p) (degreeEmbedding 0)).f (n : ℤ))
    rw [extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) by simp [degreeEmbedding])]
    infer_instance
  · exact IsZero.epi (isZero_extend_X (rectangularComplex B (p+1)) (degreeEmbedding 0) n
      (fun k hk => by change 0 + (k : ℤ) = n at hk; omega)) _

private theorem layerGraded_kernel (B : BasedCW.{u}) (p : ℕ) (n : ℤ)
    (x : ((ordinaryFunctor F₂ F₂).obj (layerCover B p).space).X n) :
    ((layerToRectInt B p ≫ (rectSequence B p).g).f n) x = 0 ↔
      x ∈ ((sumInclusion F₂ (layerFaces B p)).f n).hom.range := by
  by_cases hn : 0 ≤ n
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    let e := degreeEmbedding 0
    have he : e.f n = (n : ℤ) := by change 0 + (n : ℤ) = n; omega
    let a := ordinaryNonnegativeIso F₂ F₂ (layerCover B p).space n
    let b := (rectangularComplex B (p+1)).extendXIso e he
    let d := (rectangularComplex B p).extendXIso e he
    have ha : x ∈ ((sumInclusion F₂ (layerFaces B p)).f (n : ℤ)).hom.range ↔
        a.hom x ∈ sumChains F₂ (layerFaces B p) n := by
      rw [← P202.RelativeCupProduct.sumInclusion_post_range]
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y,rfl⟩
      · rintro ⟨y,hy⟩
        exact ⟨y, (ModuleCat.mono_iff_injective a.hom).mp inferInstance hy⟩
    have hr := ((rectSequence_shortExact B p).exact.map
      (HomologicalComplex.eval (ModuleCat.{u} F₂) (ComplexShape.down ℤ) (n : ℤ))).moduleCat_range_eq_ker
    change ((extendMap (rectangularStageMap B (Nat.le_succ p)) e).f (n : ℤ)).hom.range =
      (((rectSequence B p).g).f (n : ℤ)).hom.ker at hr
    have hb (y : (rectInt B (p+1)).X (n : ℤ)) :
        (rectSequence B p).g.f (n : ℤ) y = 0 ↔
          (b.hom y).val ∈ rectangularChains B p n := by
      change y ∈ (((rectSequence B p).g).f (n : ℤ)).hom.ker ↔ _
      rw [← hr, extendMap_f _ _ he]
      constructor
      · rintro ⟨z,rfl⟩
        simp only [ModuleCat.comp_apply, b, Iso.inv_hom_id_apply]
        exact (d.hom z).property
      · intro hy
        refine ⟨d.inv ⟨(b.hom y).val,hy⟩,?_⟩
        have hh : (rectangularStageMap B (Nat.le_succ p)).f n ⟨(b.hom y).val,hy⟩ =
            b.hom y := Subtype.ext rfl
        change (d.hom ≫ (rectangularStageMap B (Nat.le_succ p)).f n ≫ b.inv)
          (d.inv ⟨(b.hom y).val,hy⟩) = y
        simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply, hh, Iso.hom_inv_id_apply]
    change (rectSequence B p).g.f (n : ℤ) ((layerToRectInt B p).f (n : ℤ) x) = 0 ↔ _
    refine (hb _).trans (Iff.trans ?_ ha.symm)
    rw [sumChains_layerFaces]
    have hh : b.hom ((layerToRectInt B p).f (n : ℤ) x) = (layerToRect B p).f n (a.hom x) := by
      change b.hom ((extendMap (layerToRect B p) e).f (n : ℤ) x) = _
      rw [extendMap_f _ _ he]
      change b.hom ((a.hom ≫ (layerToRect B p).f n ≫ b.inv) x) = _
      simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply]
    rw [hh]
    exact mapDomain_supported_preimage_iff (layerSimplex B p n) _
      (layerSimplex_injOn B p n) (a.hom x)
  · have hx : IsZero (((ordinaryFunctor F₂ F₂).obj (layerCover B p).space).X n) :=
      isZero_extend_X (complex F₂ F₂ (layerCover B p).space) (degreeEmbedding 0) n
        (fun i hi => by change 0 + (i : ℤ) = n at hi; omega)
    have : Subsingleton (((ordinaryFunctor F₂ F₂).obj (layerCover B p).space).X n) :=
      ModuleCat.isZero_iff_subsingleton.mp hx
    rw [Subsingleton.elim x 0]
    exact iff_of_true (map_zero _) (Submodule.zero_mem _)

private theorem layerGraded_zero (B : BasedCW.{u}) (p : ℕ) :
    sumInclusion F₂ (layerFaces B p) ≫ (layerToRectInt B p ≫ (rectSequence B p).g) = 0 := by
  ext n x
  exact (layerGraded_kernel B p n ((sumInclusion F₂ (layerFaces B p)).f n x)).mpr ⟨x,rfl⟩

private def layerGradedCokernel (B : BasedCW.{u}) (p : ℕ) :
    IsColimit (CokernelCofork.ofπ _ (layerGraded_zero B p)) := by
  let S := ShortComplex.mk _ _ (layerGraded_zero B p)
  have hS : S.Exact := by
    apply HomologicalComplex.exact_of_degreewise_exact
    intro n
    apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    ext x
    exact (layerGraded_kernel B p n x).symm
  haveI := layerToRectInt_epi B p
  haveI : Epi S.g := by
    change Epi (layerToRectInt B p ≫ cokernel.π (rectStep B p))
    infer_instance
  exact hS.gIsCokernel

private def layerGradedIso (B : BasedCW.{u}) (p : ℕ) :
    sumQuotient F₂ (layerFaces B p) ≅ (rectSequence B p).X₃ :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso (layerGradedCokernel B p)

private theorem layerGradedIso_comp (B : BasedCW.{u}) (p : ℕ) :
    sumProjection F₂ (layerFaces B p) ≫ (layerGradedIso B p).hom =
      layerToRectInt B p ≫ (rectSequence B p).g :=
  (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom
    (layerGradedCokernel B p) WalkingParallelPair.one

end GradedQuotient


section StageInduction
open HomologicalComplex
open P202Specs.SingularChains (Simplex simplexEquiv complex chainMap chainFunctor ordinaryFunctor
  degreeEmbedding)
open P202Specs.RelativeCupProduct (sumProjection sumToUnion)
open P202Specs.RelativeSingularChains (inclusion projection relativeMap sequence)
set_option backward.isDefEq.respectTransparency false

private def lowerStageIso (B : BasedCW.{u}) (p : ℕ) :
    productStageSpace B p ≅ (productLayer B p).sub :=
  TopCat.isoOfHomeo
    { toFun := fun x => ⟨⟨x.val,productStage_mono B (Nat.le_succ p) x.property⟩,x.property⟩
      invFun := fun x => ⟨x.val.val,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

private def layerComparison (B : BasedCW.{u}) (p : ℕ) :
    rectSequence B p ⟶ sequence (ordinaryFunctor F₂ F₂) (productLayer B p) := by
  let K := ordinaryFunctor F₂ F₂
  let a := extendChains.map (rectangularToFullStage B p) ≫ K.map (lowerStageIso B p).hom
  let b := extendChains.map (rectangularToFullStage B (p+1))
  have hw : rectStep B p ≫ b = a ≫ inclusion K (productLayer B p) := by
    have e := congrArg (fun g => extendChains.map g)
      (rectangularToFullStage_naturality B (Nat.le_succ p))
    simp only [Functor.map_comp] at e
    rw [e, Category.assoc]
    congr 1
    rw [← Functor.map_comp]
    rfl
  exact ⟨a,b,cokernel.map _ _ a b hw,hw.symm,(cokernel.π_desc _ _ _).symm⟩

private def layerFaceMap (B : BasedCW.{u}) (p : ℕ) :
    (layerFaces B p).unionPair ⟶ productLayer B p :=
  ⟨(closedCoverPairMap (productLayerRectangle B p) (productLayer B p).subspace).map,
    fun x hx => by
      rw [layerFaces_union_subspace] at hx
      exact hx⟩

private theorem eqToHom_pair_map {P Q : Pair.{u}} (h : P = Q) :
    (eqToHom h : P ⟶ Q).map =
      eqToHom (congrArg P202Specs.RelativeSingularChains.Pair.space h) := by
  subst Q
  rfl

private theorem layerFaceMap_quasiIso (B : BasedCW.{u}) (p : ℕ) :
    QuasiIso (relativeMap (ordinaryFunctor F₂ F₂) (layerFaceMap B p)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso ((relativeHomologyFunctor F₂ n).map (layerFaceMap B p))
  have hmap : layerFaceMap B p = eqToHom (layerFaces_union B p) ≫
      closedCoverPairMap (productLayerRectangle B p) (productLayer B p).subspace := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    change (closedCoverPairMap _ _).map = (eqToHom (layerFaces_union B p)).map ≫ _
    rw [eqToHom_pair_map]
    exact (Category.id_comp _).symm
  rw [hmap, Functor.map_comp]
  have h : IsIso ((relativeHomologyFunctor F₂ n).map
      (closedCoverPairMap (productLayerRectangle B p) (productLayer B p).subspace)) := by
    by_cases hn : 0 ≤ n
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact productLayerRectangleMap_isIso B p n
    · apply IsZero.isIso
      · exact ((P202.RelativeSingularChains.ordinary_negative F₂ F₂ _ n (by omega)).2)
      · exact ((P202.RelativeSingularChains.ordinary_negative F₂ F₂ _ n (by omega)).2)
  infer_instance

private theorem layerComparison_quasiIso (B : BasedCW.{u}) (p : ℕ) :
    QuasiIso (layerComparison B p).τ₃ := by
  let K := ordinaryFunctor F₂ F₂
  let f := layerFaceMap B p
  have h : (layerGradedIso B p).hom ≫ (layerComparison B p).τ₃ =
      sumToUnion F₂ (layerFaces B p) ≫ relativeMap K f := by
    apply (cancel_epi (sumProjection F₂ (layerFaces B p))).mp
    rw [← Category.assoc,layerGradedIso_comp,Category.assoc,
      ← (layerComparison B p).comm₂₃]
    change layerToRectInt B p ≫ extendChains.map (rectangularToFullStage B (p+1)) ≫
      projection K (productLayer B p) =
      (sumProjection F₂ (layerFaces B p) ≫ sumToUnion F₂ (layerFaces B p)) ≫ relativeMap K f
    rw [show sumProjection F₂ (layerFaces B p) ≫ sumToUnion F₂ (layerFaces B p) =
      projection K (layerFaces B p).unionPair from cokernel.π_desc _ _ _]
    rw [P202Specs.RelativeSingularChains.projection_map, ← Category.assoc]
    congr 1
    change extendChains.map (layerToRect B p) ≫ extendChains.map (rectangularToFullStage B (p+1)) =
      extendChains.map (chainMap F₂ F₂ f.map)
    rw [← Functor.map_comp]
    congr 1
    let Q : Pair := ⟨total B,endpointProductStage B (p+1)⟩
    letI : Mono (chainMap F₂ F₂ (productStageInclusion B (p+1))) :=
      inferInstanceAs (Mono (inclusion (chainFunctor F₂ F₂) Q))
    apply (cancel_mono (chainMap F₂ F₂ (productStageInclusion B (p+1)))).mp
    rw [Category.assoc, rectangularToFullStage_comp, layerToRect_comp]
    exact P202.SingularChains.chainMap_comp F₂ F₂ f.map (productStageInclusion B (p+1))
  have := layerFaces_sumToUnion_quasiIso B p
  have := layerFaceMap_quasiIso B p
  have hh : QuasiIso ((layerGradedIso B p).hom ≫ (layerComparison B p).τ₃) := by
    rw [h]
    infer_instance
  exact (quasiIso_iff_comp_left _ _).mp hh

/-- The inclusion of chains supported in single rectangles is a quasi-isomorphism
at every stage of the product filtration. -/
theorem rectangularToFullStage_quasiIso (B : BasedCW.{u}) (p : ℕ) :
    QuasiIso (rectangularToFullStage B p) := by
  induction p with
  | zero =>
    have hS (n : ℕ) : IsZero ((rectangularComplex B 0).X n) := by
      apply ModuleCat.isZero_iff_subsingleton.mpr
      have h : rectangularChains B 0 n = ⊥ := by
        unfold rectangularChains RectangularStageSpecs.rectangularChains
        rw [show {s | IsRectangularSimplex B 0 n s} = ∅ by
          ext s
          simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨i,j,h,_⟩
          omega, Finsupp.supported_empty]
      change Subsingleton (rectangularChains B 0 n)
      rw [h]
      infer_instance
    have hT (n : ℕ) : IsZero ((complex F₂ F₂ (productStageSpace B 0)).X n) := by
      haveI : IsEmpty (productStageSpace B 0) := ⟨fun x => by
        have hx := x.property
        simp [endpointProductStage,productStage] at hx⟩
      exact P202.SingularDegreeZero.emptyComplexX F₂ F₂ (productStageSpace B 0) n
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact IsZero.isIso ((ExactAt.of_isZero (hS n)).isZero_homology)
      ((ExactAt.of_isZero (hT n)).isZero_homology) _
  | succ p ih =>
    have a : QuasiIso (extendChains.map (rectangularToFullStage B p)) :=
      (quasiIso_extendMap_iff _ _).mpr ih
    haveI : QuasiIso (layerComparison B p).τ₁ := by
      change QuasiIso (extendChains.map (rectangularToFullStage B p) ≫
        (ordinaryFunctor F₂ F₂).map (lowerStageIso B p).hom)
      infer_instance
    have := layerComparison_quasiIso B p
    have h := quasiIso_middle (layerComparison B p) (rectSequence_shortExact B p)
      (HomologicalComplex.shortExact_of_degreewise_shortExact _
        (P202.RelativeSingularChains.ordinary_short_exact F₂ F₂ (productLayer B p)))
    exact (quasiIso_extendMap_iff _ _).mp h

end StageInduction

end JointGeometry.PathSerre.ExternalProduct
