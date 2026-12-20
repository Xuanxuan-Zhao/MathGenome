import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.UnitCircle
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCGroup
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace Geo0702.Spin.SpinCGroup

open Geo0702.SpinCSpec (Product spinVal_injective)
open CliffordSpec SpinCoverSpec Set Function Topology Filter
open scoped ContDiff Manifold

abbrev diagonal : SpinCSpec.DiagonalType := SpinCSpec.diagonal
abbrev SpinC : SpinCSpec.SpinCType := SpinCSpec.SpinC
abbrev classOf : SpinCSpec.ClassType := SpinCSpec.classOf
abbrev circle : SpinCSpec.CircleInclusionType := SpinCSpec.circle
abbrev projection : SpinCSpec.ProjectionType := SpinCSpec.projection
abbrev determinant : SpinCSpec.DeterminantType := SpinCSpec.determinant
abbrev joint : SpinCSpec.JointType := SpinCSpec.joint
abbrev matrixJoint : SpinCSpec.MatrixJointType := SpinCSpec.matrixJoint

open private spinTopologicalGroup fiberCoordinates from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover

private theorem continuous_class (n : ℕ) : Continuous (classOf n) :=
  QuotientGroup.continuous_mk

private theorem class_surjective (n : ℕ) : Surjective (classOf n) :=
  QuotientGroup.mk_surjective

theorem representativeFormulas : SpinCSpec.RepresentativeFormulas := by
  classical
  intro n hn s z
  let f := (SpinActionSpec.q n hn).comp (MonoidHom.fst (SpinGroup n) Circle)
  have h : diagonal n ≤ f.ker := by
    intro p hp
    change p = 1 ∨ (spinVal p.1 = -1 ∧ p.2 = -1) at hp
    change SpinActionSpec.q n hn p.1 = 1
    rcases hp with rfl | ⟨hp, _⟩
    · exact map_one _
    · exact (q_kernel n hn _).mpr (.inr hp)
  constructor
  · change (if hk : diagonal n ≤ f.ker then QuotientGroup.lift (diagonal n) f hk else 1)
        (classOf n (s, z)) = _
    rw [dite_eq_left h]
    rfl
  · rfl

private theorem matrixJoint_class {n : ℕ} (hn : 2 ≤ n)
    (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n) (s : SpinGroup n) (z : Circle) :
    matrixJoint hn e (classOf n (s, z)) = (frameCover hn e s, z ^ 2) := by
  exact Prod.ext (congrArg e (representativeFormulas n hn s z).1)
    (representativeFormulas n hn s z).2

private theorem clifford_neg_one_ne_one (n : ℕ) : (-1 : Cl n) ≠ 1 := by
  intro h
  have hh : algebraMap ℝ (Cl n) (-1) = algebraMap ℝ (Cl n) 1 := by
    simpa only [map_one, map_neg] using h
  have := (algebraMap ℝ (Cl n)).injective hh
  norm_num at this

private theorem diagonal_eq_pair {n : ℕ} (hn : 2 ≤ n) :
    ∃ d : SpinGroup n, spinVal d = -1 ∧
      (diagonal n : Set (Product n)) = {1, (d, -1)} := by
  obtain ⟨d, hd⟩ := neg_one_mem_spin n hn
  refine ⟨d, hd, ?_⟩
  ext p
  change (p = 1 ∨ (spinVal p.1 = -1 ∧ p.2 = -1)) ↔ p = 1 ∨ p = (d, -1)
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨a, b⟩
    exact Prod.ext (spinVal_injective n (a.trans hd.symm)) b
  · rintro rfl
    exact ⟨hd, rfl⟩

theorem diagonalPair : SpinCSpec.DiagonalPair := fun _ hn => diagonal_eq_pair hn

private theorem topology_instances {n : ℕ} (hn : 2 ≤ n) :
    T2Space (SpinC n) ∧ SecondCountableTopology (SpinC n) ∧ IsTopologicalGroup (SpinC n) := by
  obtain ⟨e, he⟩ := frameIdentification n
  obtain ⟨A, ⟨S⟩, _, _⟩ := smoothDoubleCover n hn e he
  let : T2Space (SpinGroup n) := S.manifold.topologicalManifold.hausdorff
  let : SecondCountableTopology (SpinGroup n) := S.manifold.topologicalManifold.secondCountable
  let := spinTopologicalGroup hn
  obtain ⟨d, _, hd⟩ := diagonal_eq_pair hn
  let : IsClosed (diagonal n : Set (Product n)) := hd ▸ (show IsClosed ({1, (d, -1)} : Set (Product n)) by
    rw [← singleton_union]
    exact isClosed_singleton.union isClosed_singleton)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem circle_injective (n : ℕ) : Injective (circle n) := by
  intro z w h
  have hm := QuotientGroup.eq_iff_div_mem.mp h
  change ((1 : SpinGroup n), z) / (1, w) = 1 ∨
    (spinVal ((1 : SpinGroup n) / 1) = -1 ∧ z / w = -1) at hm
  rcases hm with hm | ⟨hm, _⟩
  · exact div_eq_one.mp (congrArg Prod.snd hm)
  · rw [div_one] at hm
    exact (clifford_neg_one_ne_one n hm.symm).elim

private theorem other_sign_class {n : ℕ} (s : SpinGroup n) (hs : spinVal s = -1) (z : Circle) :
    classOf n (s, z) = circle n (-z) := by
  change classOf n (s, z) = classOf n (1, -z)
  have h : (s, -1) ∈ diagonal n := Or.inr ⟨hs, rfl⟩
  have hq : classOf n (s, -1) = 1 := (QuotientGroup.eq_one_iff _).mpr h
  have hp : ((1 : SpinGroup n), -z) * (s, -1) = (s, z) := by
    apply Prod.ext
    · exact one_mul _
    · apply Subtype.ext
      change ((-z : Circle) : ℂ) * ((-(1 : Circle) : Circle) : ℂ) = z
      simp
  rw [← hp, map_mul, hq, mul_one]

theorem circleKernel : SpinCSpec.CircleKernel := by
  intro n hn
  let : T2Space (SpinC n) := (topology_instances hn).1
  have hc : Continuous (circle n) :=
    (continuous_class n).comp (continuous_const.prodMk continuous_id)
  refine ⟨?_, circle_injective n, hc, (hc.isClosedEmbedding (circle_injective n)).isEmbedding, ?_, ?_⟩
  · intro g
    obtain ⟨s, rfl⟩ := q_surjective n hn g
    exact ⟨classOf n (s, 1), (representativeFormulas n hn s 1).1⟩
  · intro c
    obtain ⟨⟨s, z⟩, rfl⟩ := class_surjective n c
    rw [(representativeFormulas n hn s z).1]
    constructor
    · intro hs
      rcases (q_kernel n hn s).mp hs with hs | hs
      · have he : s = 1 := spinVal_injective n hs
        exact ⟨z, by rw [he]; rfl⟩
      · exact ⟨-z, (other_sign_class s hs z).symm⟩
    · rintro ⟨w, he⟩
      change classOf n (1, w) = _ at he
      rw [← (representativeFormulas n hn s z).1, ← he,
        (representativeFormulas n hn 1 w).1, map_one]
  · intro z c
    obtain ⟨⟨s, w⟩, rfl⟩ := class_surjective n c
    change classOf n (1, z) * classOf n (s, w) = classOf n (s, w) * classOf n (1, z)
    rw [← map_mul, ← map_mul]
    congr 1
    exact Prod.ext (by change 1 * s = s * 1; simp) (mul_comm z w)

private theorem circle_sq_one {z : Circle} : z ^ 2 = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro hz
    have h : (z : ℂ) ^ 2 = (1 : ℂ) ^ 2 := by
      simpa using congrArg (fun y : Circle => (y : ℂ)) hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)
  · rintro (rfl | rfl)
    · exact one_pow 2
    · apply Subtype.ext
      change ((-(1 : Circle) : Circle) : ℂ) ^ 2 = 1
      simp

theorem jointKernel : SpinCSpec.JointKernel := by
  intro n hn
  constructor
  · rintro ⟨g, w⟩
    obtain ⟨s, hs⟩ := q_surjective n hn g
    obtain ⟨z, hz⟩ := Geo0702.Spin.UnitCircle.smooth_localSquareRoots.1 w
    exact ⟨classOf n (s, z), Prod.ext ((representativeFormulas n hn s z).1.trans hs)
      ((representativeFormulas n hn s z).2.trans hz)⟩
  · intro c
    change (projection n hn c, determinant n c) = (1, 1) ↔ _
    rw [Prod.ext_iff]
    constructor
    · rintro ⟨hp, hd⟩
      obtain ⟨z, rfl⟩ := (circleKernel n hn).2.2.2.2.1 c |>.mp hp
      change determinant n (classOf n (1, z)) = 1 at hd
      rw [(representativeFormulas n hn 1 z).2] at hd
      rcases circle_sq_one.mp hd with rfl | rfl
      · exact .inl (map_one _)
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨map_one _, map_one _⟩
      · exact ⟨(representativeFormulas n hn 1 (-1)).1.trans (map_one _),
          (representativeFormulas n hn 1 (-1)).2.trans (circle_sq_one.mpr (.inr rfl))⟩

private theorem spinCovering {n : ℕ} (hn : 2 ≤ n)
    {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n} (he : IsFrameEquiv e) :
    IsCoveringMap (frameCover hn e) := by
  obtain ⟨_, _, h, _⟩ := smoothDoubleCover n hn e he
  exact fun g => (h g).to_isEvenlyCovered_preimage

theorem productBranches : SpinCSpec.ProductBranches := by
  intro n hn e he s z
  let h := (spinCovering hn he).isLocalHomeomorph
  let a := h.localInverseAt s
  obtain ⟨V, hV, hz, b, hb, hbz, hbr⟩ :=
    Geo0702.Spin.UnitCircle.smooth_localSquareRoots.2 z
  refine ⟨a.source, V, a, b, a.open_source, h.apply_self_mem_localInverseAt_source,
    hV, hz, a.continuousOn, hb, h.localInverseAt_apply_self, hbz,
    (fun _ gx => h.apply_localInverseAt_of_mem gx), hbr, ?_⟩
  intro p hp
  exact (matrixJoint_class hn e _ _).trans
    (Prod.ext (h.apply_localInverseAt_of_mem hp.1) (hbr _ hp.2))

private theorem continuous_matrixJoint {n : ℕ} (hn : 2 ≤ n)
    {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n} (he : IsFrameEquiv e) :
    Continuous (matrixJoint hn e) := by
  apply (QuotientGroup.isQuotientMap_mk (diagonal n)).continuous_iff.mpr
  have eq : matrixJoint hn e ∘ (classOf n) =
      fun p : Product n => (frameCover hn e p.1, p.2 ^ 2) :=
    funext fun p => matrixJoint_class hn e _ _
  change Continuous (matrixJoint hn e ∘ (classOf n))
  rw [eq]
  exact ((spinCovering hn he).continuous.comp continuous_fst).prodMk (continuous_snd.pow _)

private theorem matrixJoint_surjective {n : ℕ} (hn : 2 ≤ n)
    (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n) : Surjective (matrixJoint hn e) := by
  rintro ⟨g, z⟩
  obtain ⟨c, hc⟩ := (jointKernel n hn).1 (e.symm g, z)
  refine ⟨c, ?_⟩
  change (e.toMonoidHom.prodMap (MonoidHom.id Circle)) (joint n hn c) = _
  rw [hc]
  exact Prod.ext (e.apply_symm_apply g) rfl

private theorem matrixJoint_kernel {n : ℕ} (hn : 2 ≤ n)
    (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n) (c : SpinC n) :
    matrixJoint hn e c = 1 ↔ c = 1 ∨ c = circle n (-1) := by
  rw [← (jointKernel n hn).2 c]
  change (e.toMonoidHom.prodMap (MonoidHom.id Circle)) (joint n hn c) = 1 ↔ _
  rw [← map_one (e.toMonoidHom.prodMap (MonoidHom.id Circle))]
  exact ⟨fun h => Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun p : MatrixGroup.SO n × Circle => p.2) h),
    fun h => congrArg (e.toMonoidHom.prodMap (MonoidHom.id Circle)) h⟩

private def kernelHomeomorph {n : ℕ} (hn : 2 ≤ n)
    (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n) [T2Space (SpinC n)] :
    (matrixJoint hn e).ker ≃ₜ Fin 2 := by
  classical
  let d : (matrixJoint hn e).ker :=
    ⟨circle n (-1), (matrixJoint_kernel hn e _).mpr (.inr rfl)⟩
  have hd : d ≠ 1 := by
    intro h
    apply Circle.neg_ne_self 1
    apply circle_injective n
    exact (congrArg Subtype.val h : circle n (-1) = 1).trans (map_one _).symm
  let k : Fin 2 → (matrixJoint hn e).ker := fun i => if i = 0 then 1 else d
  have hk : Bijective k := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [k, Ne.symm hd]
    · intro c
      rcases (matrixJoint_kernel hn e c.val).mp c.property with h | h
      · exact ⟨0, Subtype.ext h.symm⟩
      · exact ⟨1, Subtype.ext h.symm⟩
  let v := Equiv.ofBijective k hk
  let := Finite.of_equiv (Fin 2) v
  exact v.symm.toHomeomorphOfDiscrete

theorem evenlyCovered {n : ℕ} (hn : 2 ≤ n) {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n}
    (he : IsFrameEquiv e) (x : MatrixGroup.SO n × Circle) :
    IsEvenlyCovered (matrixJoint hn e) x (Fin 2) := by
  let := (topology_instances hn).1
  let := (topology_instances hn).2.2
  obtain ⟨c, hc⟩ := matrixJoint_surjective hn e x
  obtain ⟨⟨s, z⟩, rfl⟩ := class_surjective n c
  obtain ⟨U, V, a, b, hU, hUs, hV, hVz, ha, hb, _, _, _, _, hr⟩ :=
    productBranches n hn e he s z
  let σ (p : MatrixGroup.SO n × Circle) := classOf n (a p.1, b p.2)
  have hσ : ContinuousOn σ (U ×ˢ V) :=
    (continuous_class n).continuousOn.comp
      ((ha.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
        (hb.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2)))
      (mapsTo_univ _ _)
  have hopen : IsOpen (U ×ˢ V) := hU.prod hV
  have hx : x ∈ U ×ˢ V := by
    rw [← hc, matrixJoint_class]
    exact ⟨hUs, hVz⟩
  let H := fiberCoordinates (matrixJoint hn e) (continuous_matrixJoint hn he) (U ×ˢ V) σ hσ hr
  exact ⟨inferInstance, U ×ˢ V, hx, hopen, hopen.preimage (continuous_matrixJoint hn he),
    H.trans (Homeomorph.prodCongr (Homeomorph.refl _) (kernelHomeomorph hn e)), fun _ => rfl⟩

section Cayley

open SmoothManifolds.ModelData

private abbrev SOAtlas (n : ℕ) :=
  MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ)

variable {n : ℕ} (A : SOAtlas n)

local notation "E₀" => Euclidean (MatrixGroup.dim n)
local notation "I₀" => 𝓘(ℝ, E₀)

private def cayleyChart (p : MatrixGroup.SO n) : OpenPartialHomeomorph (MatrixGroup.SO n) E₀ :=
  (A.chart p).trans (Homeomorph.Set.univ E₀).toOpenPartialHomeomorph

private theorem cayleyChart_source (p : MatrixGroup.SO n) :
    (cayleyChart A p).source = (A.chart p).source := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

private theorem cayleyManifold :
    letI := SpinCSpec.cayleyCharts A
    IsManifold I₀ ∞ (MatrixGroup.SO n) := by
  let := SpinCSpec.cayleyCharts A
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ x hx
  have hx' : x ∈ ((cayleyChart A p).symm.trans (cayleyChart A q)).source := hx.1
  have ht : (⟨x, mem_univ x⟩ : ModelSpace (MatrixGroup.dim n) .euclidean) ∈
      (A.chart p).target := hx'.1.2
  have hs : (A.chart p).symm ⟨x, mem_univ x⟩ ∈ (A.chart q).source :=
    (cayleyChart_source A q ▸ hx'.2)
  let y := A.chart 1 1
  have hy := (A.chart 1).map_source (A.center 1)
  have h1 : (A.chart 1).symm y = 1 := (A.chart 1).left_inv (A.center 1)
  have hm := A.mul_smooth p 1 q ⟨x, mem_univ x⟩ y ht hy (by simpa only [h1, mul_one] using hs)
  have hmap : ContDiffAt ℝ ∞ (fun z : E₀ => (z, y.val)) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have h := hm.comp x hmap
  convert h.contDiffWithinAt using 1
  funext u
  change (A.chart q ((A.chart p).symm ⟨u, mem_univ u⟩)).val =
    (A.chart q ((A.chart p).symm ⟨u, mem_univ u⟩ * (A.chart 1).symm y)).val
  rw [h1, mul_one]

private theorem cayleyMul :
    letI := SpinCSpec.cayleyCharts A
    ContMDiff ((I₀).prod I₀) I₀ ∞ (fun p : MatrixGroup.SO n × MatrixGroup.SO n => p.1 * p.2) := by
  let := SpinCSpec.cayleyCharts A
  rintro ⟨p, q⟩
  rw [contMDiffAt_iff, extChartAt_prod]
  refine ⟨A.mul_continuous.continuousAt, ?_⟩
  have hx := (A.chart p).map_source (A.center p)
  have hy := (A.chart q).map_source (A.center q)
  exact (A.mul_smooth p q (p * q) _ _ hx hy (by
    rw [(A.chart p).left_inv (A.center p), (A.chart q).left_inv (A.center q)]
    exact A.center (p * q))).contDiffWithinAt

private theorem cayleyInv :
    letI := SpinCSpec.cayleyCharts A
    ContMDiff I₀ I₀ ∞ (fun p : MatrixGroup.SO n => p⁻¹) := by
  let := SpinCSpec.cayleyCharts A
  intro p
  rw [contMDiffAt_iff]
  refine ⟨A.inv_continuous.continuousAt, ?_⟩
  exact (A.inv_smooth p p⁻¹ _ ((A.chart p).map_source (A.center p)) (by
    rw [(A.chart p).left_inv (A.center p)]
    exact A.center p⁻¹)).contDiffWithinAt

private theorem frameCover_smooth {f : SpinGroup n →* MatrixGroup.SO n}
    (B : SpinGroupAtlas n f A) (hf : Continuous f) :
    letI := SpinCSpec.cayleyCharts A
    letI := SpinCSpec.spinCharts B
    ContMDiff I₀ I₀ ∞ f := by
  let := SpinCSpec.cayleyCharts A
  let := SpinCSpec.spinCharts B
  intro s
  rw [contMDiffAt_iff]
  refine ⟨hf.continuousAt, contDiff_id.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_
    (mem_range_self ((chartAt E₀ s) s))⟩
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I₀) s] with u hu
  let t := (extChartAt I₀ s).symm u
  have ht : t ∈ (extChartAt I₀ s).source := (extChartAt I₀ s).map_target hu
  have hBt : t ∈ (B.chart s).source := by
    rw [extChartAt_source] at ht
    exact ht.1
  have eq : extChartAt I₀ (f s) (f t) = extChartAt I₀ s t :=
    (congrArg Subtype.val (B.cover_coord s t hBt)).symm
  exact eq.trans ((extChartAt I₀ s).right_inv hu)

end Cayley

section LiftedAtlas

variable {X Y H E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace H Y]
  {f : X → Y} (hf : IsLocalHomeomorph f)

private def liftChart (x : X) : OpenPartialHomeomorph X H :=
  (hf.localInverseAt x).symm.trans (chartAt H (f x))

@[instance_reducible]
private def liftCharts : ChartedSpace H X where
  atlas := range (liftChart (H := H) hf)
  chartAt := liftChart (H := H) hf
  mem_chart_source x := by
    refine ⟨hf.self_mem_localInverseAt_target, ?_⟩
    change (hf.localInverseAt x).symm x ∈ (chartAt H (f x)).source
    rw [hf.localInverseAt_symm]
    exact mem_chart_source H (f x)
  chart_mem_atlas := mem_range_self

private theorem liftChart_apply (x u : X) : liftChart (H := H) hf x u = chartAt H (f x) (f u) := by
  change chartAt H (f x) ((hf.localInverseAt x).symm u) = _
  rw [hf.localInverseAt_symm]

private theorem liftChart_source {x u : X} (h : u ∈ (liftChart (H := H) hf x).source) :
    f u ∈ (chartAt H (f x)).source := by
  have h' : (hf.localInverseAt x).symm u ∈ (chartAt H (f x)).source := h.2
  rwa [hf.localInverseAt_symm] at h'

private theorem liftChart_target {x : X} {u : H} (h : u ∈ (liftChart (H := H) hf x).target) :
    u ∈ (chartAt H (f x)).target ∧
      f ((liftChart (H := H) hf x).symm u) = (chartAt H (f x)).symm u := by
  exact ⟨h.1, hf.apply_localInverseAt_of_mem h.2⟩

variable (I : ModelWithCorners ℝ E H)

private theorem lift_isManifold [IsManifold I ∞ Y] :
    letI := liftCharts (H := H) hf
    IsManifold I ∞ X := by
  let := liftCharts (H := H) hf
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  have hc := (StructureGroupoid.compatible (G := contDiffGroupoid ∞ I)
    (chart_mem_atlas H (f p)) (chart_mem_atlas H (f q)))
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hc
  apply hc.1.congr_mono
  · intro u hu
    have ht := liftChart_target hf hu.1.1
    change I (liftChart (H := H) hf q ((liftChart (H := H) hf p).symm (I.symm u))) =
      I (chartAt H (f q) ((chartAt H (f p)).symm (I.symm u)))
    rw [liftChart_apply, ht.2]
  · intro u hu
    have ht := liftChart_target hf hu.1.1
    refine ⟨⟨ht.1, ?_⟩, hu.2⟩
    change (chartAt H (f p)).symm (I.symm u) ∈ (chartAt H (f q)).source
    rw [← ht.2]
    exact liftChart_source hf hu.1.2

private theorem lift_ext_apply :
    letI := liftCharts (H := H) hf
    ∀ x u : X, extChartAt I x u = extChartAt I (f x) (f u) := by
  let := liftCharts (H := H) hf
  intro x u
  change I (liftChart (H := H) hf x u) = I (chartAt H (f x) (f u))
  rw [liftChart_apply]

private theorem lift_smooth :
    letI := liftCharts (H := H) hf
    ContMDiff I I ∞ f := by
  let := liftCharts (H := H) hf
  intro x
  rw [contMDiffAt_iff, lift_ext_apply hf I x x]
  refine ⟨hf.continuous.continuousAt,
    contDiff_id.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_
      (mem_range_self (chartAt H (f x) (f x)))⟩
  have h := extChartAt_target_mem_nhdsWithin (I := I) x
  rw [lift_ext_apply hf I x x] at h
  filter_upwards [h] with u hu
  change extChartAt I (f x) (f ((extChartAt I x).symm u)) = u
  rw [← lift_ext_apply hf I]
  exact (extChartAt I x).right_inv hu

private theorem lift_inverse_at_center (x : X) :
    letI := liftCharts (H := H) hf
    ContMDiffAt I I ∞ (hf.localInverseAt x) (f x) := by
  let := liftCharts (H := H) hf
  rw [contMDiffAt_iff, hf.localInverseAt_apply_self]
  refine ⟨(hf.localInverseAt x).continuousAt hf.apply_self_mem_localInverseAt_source,
    contDiff_id.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_
      (mem_range_self (chartAt H (f x) (f x)))⟩
  have h := extChartAt_target_mem_nhdsWithin (I := I) x
  rw [lift_ext_apply hf I x x] at h
  filter_upwards [h] with u hu
  change extChartAt I x ((extChartAt I x).symm u) = u
  exact (extChartAt I x).right_inv hu

private theorem lift_localDiffeomorph :
    letI := liftCharts (H := H) hf
    IsLocalDiffeomorph I I ∞ f := by
  let := liftCharts (H := H) hf
  intro x
  let e := hf.localInverseAt x
  have hInv : ContMDiffOn I I ∞ e e.source := by
    intro y hy
    have hyf : f (e y) = y := hf.apply_localInverseAt_of_mem hy
    let d := hf.localInverseAt (e y)
    have hCenter : ContMDiffAt I I ∞ d y := hyf ▸ lift_inverse_at_center hf I (e y)
    have hd : y ∈ d.source := hyf ▸ hf.apply_self_mem_localInverseAt_source
    have ht : e y ∈ d.target := hf.self_mem_localInverseAt_target
    have hInto : ∀ᶠ v in 𝓝 y, e v ∈ d.target :=
      (e.continuousAt hy).preimage_mem_nhds (d.open_target.mem_nhds ht)
    apply (hCenter.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hInto, e.open_source.mem_nhds hy, d.open_source.mem_nhds hd] with v hv hve hvd
    exact hf.injOn_localInverseAt_target hv (d.map_source hvd)
      ((hf.apply_localInverseAt_of_mem hve).trans (hf.apply_localInverseAt_of_mem hvd).symm)
  refine ⟨{ toPartialEquiv := e.symm.toPartialEquiv
            open_source := e.open_target
            open_target := e.open_source
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := hInv },
    hf.self_mem_localInverseAt_target, ?_⟩
  · change ContMDiffOn I I ∞ e.symm e.target
    rw [hf.localInverseAt_symm]
    exact (lift_smooth hf I).contMDiffOn
  · intro u _
    exact (congrFun (hf.localInverseAt_symm x) u).symm

end LiftedAtlas

section SmoothJoint

open SpinCSpec (Model Coord)

open SmoothManifolds.ModelData SmoothManifolds.AtlasData

private theorem standardManifold {n : ℕ} [ChartedSpace (Coord n) (SpinC n)]
    [IsManifold (Model n) ∞ (SpinC n)] [T2Space (SpinC n)]
    [SecondCountableTopology (SpinC n)] : SpinCSpec.StandardManifold n := by
  let L := SpinCSpec.linearCoordinates n
  let k := (SpinCSpec.standardCoordinates n).toOpenPartialHomeomorph
  have cover : IsAtlas (SpinCSpec.standardAtlas n) := by
    intro x
    exact ⟨(chartAt (Coord n) x).trans k, ⟨_, chart_mem_atlas _ x, rfl⟩,
      ⟨mem_chart_source _ x, mem_univ _⟩⟩
  have transition (c d : OpenPartialHomeomorph (SpinC n) (Coord n))
      (hc : c ∈ atlas (Coord n) (SpinC n)) (hd : d ∈ atlas (Coord n) (SpinC n)) :
      ContDiffOnModel ⊤ ((c.trans k).symm.trans (d.trans k))
        ((c.trans k).symm.trans (d.trans k)).source := by
    intro x hx
    have h := StructureGroupoid.compatible (G := contDiffGroupoid ∞ (Model n)) hc hd
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
    let D := Euclidean (MatrixGroup.dim n) × EuclideanSpace ℝ (Fin 1)
    let t (y : D) : D := (c.symm.trans d) y
    have hsmooth : ContDiffOn ℝ ∞ t (c.symm.trans d).source := by
      have h' := h.1
      change ContDiffOn ℝ ∞ t
        ((Model n).symm ⁻¹' (c.symm.trans d).source ∩ range (Model n)) at h'
      exact h'.mono (fun y hy => ⟨hy, mem_range_self (y : Coord n)⟩)
    let U := L.symm ⁻¹' (c.symm.trans d).source
    have hU : IsOpen U := (c.symm.trans d).open_source.preimage L.symm.continuous
    have hm : MapsTo L.symm U (c.symm.trans d).source := fun _ hy => hy
    have hu : x.val ∈ U := ⟨hx.1.2, hx.2.1⟩
    refine ⟨U, hU, hu, L ∘ t ∘ L.symm, ?_, ?_⟩
    · exact L.contDiff.comp_contDiffOn (hsmooth.comp L.symm.contDiff.contDiffOn hm)
    · intros
      rfl
  have ha : IsContDiffAtlas ⊤ (SpinCSpec.standardAtlas n) := by
    refine ⟨cover, ?_⟩
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
    exact ⟨transition c d hc hd, transition d c hd hc⟩
  exact ⟨⟨⟨inferInstance, inferInstance, _, cover⟩,
    ⟨_, SmoothManifolds.maximalExtension_isMaximal ha⟩⟩, rfl, rfl⟩

private theorem smoothLiftAt {X Y Z H E H' E' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace H] [TopologicalSpace H']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [ChartedSpace H X] [ChartedSpace H Y] [ChartedSpace H' Z]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {f : X → Y} {g : Z → X} (hf : IsLocalDiffeomorph I I ∞ f) {z : Z} (hg : ContinuousAt g z) (hfg : ContMDiffAt J I ∞ (f ∘ g) z) : ContMDiffAt J I ∞ g z := by
  have h := (hf (g z)).contMDiffAt_localInverse.comp z hfg
  exact h.congr_of_eventuallyEq
    ((hf (g z)).localInverse_eventuallyEq_left.comp_tendsto hg).symm

theorem smoothJointCover : SpinCSpec.SmoothJointCover := by
  intro n hn e he A
  let := SpinCSpec.cayleyCharts A
  let := cayleyManifold A
  let I := Model n
  let f := matrixJoint hn e
  have hcov : ∀ x, IsEvenlyCovered f x (Fin 2) := evenlyCovered hn he
  let hf := (show IsCoveringMap f from fun x => (hcov x).to_isEvenlyCovered_preimage).isLocalHomeomorph
  let S := liftCharts (H := Coord n) hf
  let := S
  let := (topology_instances hn).1
  let := (topology_instances hn).2.1
  let := (topology_instances hn).2.2
  let := lift_isManifold hf I
  have hdiff := lift_localDiffeomorph hf I
  have hmul : ContMDiff (I.prod I) I ∞
      (fun p : (MatrixGroup.SO n × Circle) × (MatrixGroup.SO n × Circle) => p.1 * p.2) := by
    apply ContMDiff.prodMk
    · exact (cayleyMul A).comp
        ((contMDiff_fst.comp contMDiff_fst).prodMk (contMDiff_fst.comp contMDiff_snd))
    · exact Geo0702.Spin.UnitCircle.smooth_mul.comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk (contMDiff_snd.comp contMDiff_snd))
  have hSq : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun w : Circle => w ^ 2) := by
    simpa only [pow_two, comp_def, id_eq] using Geo0702.Spin.UnitCircle.smooth_mul.comp
      (contMDiff_id.prodMk contMDiff_id)
  refine ⟨S, (topology_instances hn).1, (topology_instances hn).2.1,
    lift_isManifold hf I, ?_, ?_, hdiff, hcov, standardManifold, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    apply smoothLiftAt hdiff continuous_mul.continuousAt
    have h := hmul.comp (hdiff.contMDiff.prodMap hdiff.contMDiff)
    convert h p using 1
    funext u
    exact map_mul f u.1 u.2
  · intro p
    apply smoothLiftAt hdiff continuous_inv.continuousAt
    have hInv : ContMDiff I I ∞ (fun p : MatrixGroup.SO n × Circle => p⁻¹) :=
      ((cayleyInv A).comp contMDiff_fst).prodMk
        (Geo0702.Spin.UnitCircle.smooth_inv.comp contMDiff_snd)
    have h := hInv.comp hdiff.contMDiff
    convert h p using 1
    funext u
    exact map_inv f u
  · intro z
    apply smoothLiftAt hdiff (circleKernel n hn).2.2.1.continuousAt
    have h : ContMDiff (𝓡 1) I ∞ (fun w : Circle => ((1 : MatrixGroup.SO n), w ^ 2)) :=
      contMDiff_const.prodMk hSq
    convert h z using 1
    funext w
    exact (matrixJoint_class hn e 1 w).trans (Prod.ext (map_one _) rfl)
  · exact contMDiff_snd.comp hdiff.contMDiff
  · exact contMDiff_fst.comp hdiff.contMDiff
  · intro B
    let := SpinCSpec.spinCharts B
    intro p
    apply smoothLiftAt hdiff (continuous_class n).continuousAt
    have h := (frameCover_smooth A B (spinCovering hn he).continuous).prodMap hSq
    convert h p using 1
    funext u
    exact matrixJoint_class hn e u.1 u.2
  · intro s z
    obtain ⟨U, V, a, b, hU, hUs, hV, hVz, ha, hb, has, hbz, har, hbr, hr⟩ :=
      productBranches n hn e he s z
    refine ⟨U, V, a, b, hU, hUs, hV, hVz, has, hbz, har, hbr, ?_⟩
    let σ (p : MatrixGroup.SO n × Circle) := classOf n (a p.1, b p.2)
    have hσ : ContinuousOn σ (U ×ˢ V) :=
      (continuous_class n).continuousOn.comp
        ((ha.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
          (hb.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2)))
        (mapsTo_univ _ _)
    intro p hp
    have hN := (hU.prod hV).mem_nhds hp
    apply (smoothLiftAt hdiff ((hσ p hp).continuousAt hN) ?_).contMDiffWithinAt
    exact contMDiffAt_id.congr_of_eventuallyEq (eventuallyEq_of_mem hN hr)

end SmoothJoint

end Geo0702.Spin.SpinCGroup
