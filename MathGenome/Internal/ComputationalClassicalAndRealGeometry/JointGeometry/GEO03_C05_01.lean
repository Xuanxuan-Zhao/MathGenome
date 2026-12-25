import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C05_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_RoundMinimizers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SignQuotient
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_01
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MetricGeodesicCompleteness
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section

namespace JointGeometry.Elliptic

open Set SpaceFormSpecs RoundModelSpecs SignCoverSpecs EllipticSpecs
open SmoothManifolds.AtlasData
open P202.SpaceFormData (E EuclideanModel SphericalModel)
open P202.ConnectionData P202.GeodesicData P202.CurveData P202.MetricData P202.LeviCivitaData
open scoped RealInnerProductSpace

variable {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}
  {Q : SmoothManifold n .euclidean (SphereSignQuotient n)} {g : RiemannianMetric Q}

local notation "πs" => sphereSignProjection

open private norm_point dist_zero_iff dist_pi_iff dist_le_pi span_unit_pair_finrank from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_RoundMinimizers
open private projectPhase geodesic_project projectPhase_pairing from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SignQuotient

theorem models : Expected.modelsType := by
  intro n hn
  obtain ⟨A, B, Q, g, hB, hg⟩ := SignCover.exists_signCover n hn
  obtain ⟨K, hK, _⟩ := P202.Geometry.LeviCivita.exists_unique g
  exact ⟨A, B, Q, g, K, hB, hg, hK⟩

theorem spherical : Expected.sphericalType :=
  ⟨fun h => h.distance, @RoundMinimizers.geodesicLine_iff_plane,
    @RoundMinimizers.segment_exists, @RoundMinimizers.minor_segments_unique,
    @RoundMinimizers.minimizing_path_arc, @RoundMinimizers.antipodal_plane_directions⟩

private theorem projection_surjective : Function.Surjective (@sphereSignProjection n) :=
  Quotient.mk_surjective

private theorem projectivePoint_projection (p : Sphere n) :
    projectivePoint n (πs p) = Projectivization.mk ℝ p.val (sphere_ne_zero p) := rfl

theorem projectivePoint_bijective : Expected.projectivePoint_bijectiveType := by
  intro n
  constructor
  · intro x y hxy
    obtain ⟨p, rfl⟩ := projection_surjective x
    obtain ⟨q, rfl⟩ := projection_surjective y
    rw [projectivePoint_projection, projectivePoint_projection] at hxy
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp hxy
    have habs : |a| = 1 := by
      have hnorm := congrArg (fun v : E (n + 1) => ‖v‖) ha
      rwa [norm_smul, Real.norm_eq_abs, norm_point, norm_point, mul_one] at hnorm
    apply (SpaceForms.sphereSignProjection_eq_iff p q).mpr
    rcases abs_choice a with h | h
    · left
      have ha1 : a = 1 := h.symm.trans habs
      exact Subtype.ext (by simpa [ha1] using ha.symm)
    · right
      have ha1 : a = -1 := by linarith
      exact Subtype.ext (by simpa [ha1] using ha.symm)
  · apply Projectivization.ind
    intro v hv
    let p : Sphere n := ⟨‖v‖⁻¹ • v, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    refine ⟨πs p, ?_⟩
    rw [projectivePoint_projection]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖v‖⁻¹, rfl⟩

theorem distance : Expected.distanceType := by
  intro n A B Q g hn hB cover p q
  rw [SignQuotient.distance_min hn cover, hB.distance, hB.distance]
  have hneg : sphereDot p.val (-q).val = -sphereDot p.val q.val := inner_neg_right ..
  rw [hneg]
  rcases le_total 0 (sphereDot p.val q.val) with h | h
  · rw [abs_of_nonneg h, min_eq_left (Real.arccos_le_arccos (by linarith))]
  · rw [abs_of_nonpos h, min_eq_right (Real.arccos_le_arccos (by linarith))]

private theorem project_unit (cover : IsSignCover B Q g)
    (K : Connection (tangentBundle Q)) (hK : IsLeviCivita g K) {I : Set ℝ}
    {d : ℝ → Phase B.manifold} (hd : IsUnitSpeedGeodesicOn (sphereMetric B) B.connection I d) :
    IsUnitSpeedGeodesicOn g K I (projectPhase cover ∘ d) := by
  refine ⟨hK, geodesic_project cover K hK hd.2.1, ?_⟩
  intro t ht
  exact (projectPhase_pairing cover (d t)).trans (hd.2.2 t ht)

private theorem line_iff_projected (hB : IsRound B) (cover : IsSignCover B Q g)
    (K : Connection (tangentBundle Q)) (hK : IsLeviCivita g K) (L : Set (SphereSignQuotient n)) :
    IsGeodesicLine g K L ↔ ∃ W : Submodule ℝ (E (n + 1)),
      Module.finrank ℝ W = 2 ∧ L = πs '' {p : Sphere n | p.val ∈ W} := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨p, hp⟩ := projection_surjective (c 0).1
    obtain ⟨d, _, hd, hdc⟩ := SignQuotient.lift_geodesic cover K c p hc hp
    obtain ⟨W, hW, hrange⟩ := (RoundMinimizers.geodesicLine_iff_plane hB _).mp ⟨d, hd, rfl⟩
    refine ⟨W, hW, ?_⟩
    rw [← hrange, ← range_comp]
    exact congrArg range (funext fun t => congrArg Sigma.fst (hdc t).symm)
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨d, hd, hrange⟩ := (RoundMinimizers.geodesicLine_iff_plane hB _).mpr ⟨W, hW, rfl⟩
    exact ⟨projectPhase cover ∘ d, project_unit cover K hK hd, by rw [hrange, ← range_comp]; rfl⟩

private theorem projective_image_plane (W : Submodule ℝ (E (n + 1))) :
    projectivePoint n '' (πs '' {p : Sphere n | p.val ∈ W}) = ProjectiveSpec.pointSet W := by
  have hmem (p : Sphere n) :
      projectivePoint n (πs p) ∈ ProjectiveSpec.pointSet W ↔ p.val ∈ W := by
    rw [projectivePoint_projection]
    exact Projective.mem_pointSet_mk W p.val (sphere_ne_zero p)
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact (hmem p).mpr hp
  · intro hz
    obtain ⟨x, rfl⟩ := (projectivePoint_bijective n).2 z
    obtain ⟨p, rfl⟩ := projection_surjective x
    exact ⟨πs p, ⟨p, (hmem p).mp hz, rfl⟩, rfl⟩

theorem line_iff : Expected.line_iffType := by
  intro n A B Q g hB cover K hK L
  rw [line_iff_projected hB cover K hK]
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact ⟨W, hW, projective_image_plane W⟩
  · rintro ⟨W, hW, hL⟩
    exact ⟨W, hW, (projectivePoint_bijective n).1.image_injective
      (hL.trans (projective_image_plane W).symm)⟩

theorem unique_line : Expected.unique_lineType := by
  intro n A B Q g hB cover K hK x y hxy
  let f := projectivePoint n
  have hf : Function.Injective f := (projectivePoint_bijective n).1
  obtain ⟨_, W, ⟨hW, hx, hy⟩, huniq⟩ :=
    Projective.line_through_points (f x) (f y) (fun h => hxy (hf h))
  have himage : f '' (f ⁻¹' ProjectiveSpec.pointSet W) = ProjectiveSpec.pointSet W :=
    image_preimage_eq _ (projectivePoint_bijective n).2
  have hline := line_iff hB cover K hK
  refine ⟨f ⁻¹' ProjectiveSpec.pointSet W, ⟨(hline _).mpr ⟨W, hW, himage⟩, hx, hy⟩, ?_⟩
  rintro L ⟨hL, hxL, hyL⟩
  obtain ⟨U, hU, himageL⟩ := (hline L).mp hL
  have memU {z : SphereSignQuotient n} (hz : z ∈ L) : f z ∈ Projective.pointSet U := by
    change f z ∈ ProjectiveSpec.pointSet U
    rw [← himageL]
    exact mem_image_of_mem f hz
  have hUeq := huniq U ⟨hU, memU hxL, memU hyL⟩
  exact hf.image_injective (himageL.trans ((congrArg ProjectiveSpec.pointSet hUeq).trans himage.symm))

private theorem quarter_position (hB : IsRound B) (p q : Sphere n)
    {d : ℝ → Phase B.manifold}
    (hd : IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection d)
    (hstart : (d 0).1 = p) (hfinish : (d (Real.pi / 2)).1 = q) (t : ℝ) :
    (d t).1.val = Real.cos t • p.val + Real.sin t • q.val := by
  obtain ⟨_, _, hformula⟩ := hB.geodesic_formula d hd
  have hdir := hformula (Real.pi / 2)
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add, hfinish] at hdir
  rw [hformula, ← hdir, hstart]

private theorem quarter_separation (p q : Sphere n) (hpq : ⟪p.val, q.val⟫ = 0)
    (u v : Sphere n) {s t : ℝ}
    (hu : u.val = Real.cos s • p.val + Real.sin s • q.val)
    (hv : v.val = Real.cos t • p.val + Real.sin t • (-q.val))
    (hs : s ∈ Ioo 0 (Real.pi / 2)) (ht : t ∈ Icc 0 (Real.pi / 2)) :
    πs u ≠ πs v := by
  let F (z : E (n + 1)) := ⟪p.val, z⟫ * ⟪q.val, z⟫
  have hqp : ⟪q.val, p.val⟫ = 0 := (real_inner_comm _ _).trans hpq
  have hFu : F u.val = Real.cos s * Real.sin s := by
    simp [F, hu, inner_add_right, real_inner_smul_right, hpq, hqp]
  have hFv : F v.val = -(Real.cos t * Real.sin t) := by
    simp [F, hv, inner_add_right, real_inner_smul_right, hpq, hqp]
  have hs' : 0 < F u.val := by
    rw [hFu]
    exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩)
      (Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos]))
  have ht' : F v.val ≤ 0 := by
    rw [hFv]
    exact neg_nonpos.mpr (mul_nonneg
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
      (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])))
  intro h
  have he : F u.val = F v.val := by
    rcases (SpaceForms.sphereSignProjection_eq_iff u v).mp h with he | he
    · rw [he]
    · have hvneg : u.val = -v.val := congrArg Subtype.val he
      simp [F, hvneg]
  exact (not_le_of_gt hs') (he ▸ ht')

private theorem minimizingImage_of_complete {m : ℕ} {X : Type} [TopologicalSpace X]
    {M : SmoothManifold m .euclidean X} {g : RiemannianMetric M}
    (K : Connection (tangentBundle M)) {x y : X} {r : ℝ} {c : ℝ → Phase M}
    (hc : IsCompleteUnitSpeedGeodesic g K c)
    (hs : IsUnitSpeedMinimizingSegment g K x y r c) :
    MinimizingImage g x y ((fun t => (c t).1) '' Icc 0 r) := by
  let I := D13Unified.OpenTimeInterval.whole
  obtain ⟨d, hd, hlen⟩ := P202.Geometry.MetricGeodesicCompleteness.geodesic_segment_length
    g K hc.1 I c hc.2.1 hs.1 (mem_univ 0) (mem_univ r)
  refine ⟨0, r, d, (hd 0).trans hs.2.1, (hd r).trans hs.2.2.1, ?_, ?_⟩
  · rw [hlen, sub_zero, tangentNorm, hc.2.2 0 (mem_univ 0), Real.sqrt_one, mul_one]
    exact hs.2.2.2.2
  · rw [show (⇑d) = (fun t => (c t).1) from funext hd]

private theorem spherical_segment_of_path (hn : 2 ≤ n) (hB : IsRound B)
    {a b : ℝ} (c : PiecewiseC1Curve B.manifold a b)
    (hlen : length (sphereMetric B) c = lengthDistance (sphereMetric B) (c a) (c b)) :
    ∃ (r : ℝ) (d : ℝ → Phase B.manifold),
      IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection d ∧
      IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection (c a) (c b) r d ∧
      c '' Icc a b = (fun t => (d t).1) '' Icc 0 r := by
  obtain ⟨_, r, γ, hγ, φ, _, _, hmap, hsurj, heq⟩ :=
    (RoundMinimizers.minimizing_path_arc hn hB c hlen).1
  obtain ⟨d, hd, hdγ⟩ := RoundMinimizers.segment_extends hB (c a) (c b) r γ hγ
  have hproj (t : ℝ) (ht : t ∈ Icc a b) : c t = (d (φ t)).1 :=
    (heq ht).trans (congrArg Sigma.fst (hdγ (hmap ht)))
  refine ⟨r, d, hd, ⟨hγ.1, ?_, ?_, ?_, hγ.2.2.2.2⟩, ?_⟩
  · exact (congrArg Sigma.fst (hdγ (left_mem_Icc.mpr hγ.1))).symm.trans hγ.2.1
  · exact (congrArg Sigma.fst (hdγ (right_mem_Icc.mpr hγ.1))).symm.trans hγ.2.2.1
  · exact ⟨hd.1, fun t _ => hd.2.1 t (mem_univ t), fun t _ => hd.2.2 t (mem_univ t)⟩
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨φ t, hmap ht, (hproj t ht).symm⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hsurj hu
      exact ⟨t, ht, hproj t ht⟩

private theorem spherical_segment_of_image (hn : 2 ≤ n) (hB : IsRound B)
    {p q : Sphere n} {S : Set (Sphere n)}
    (hS : MinimizingImage (sphereMetric B) p q S) :
    ∃ (r : ℝ) (d : ℝ → Phase B.manifold),
      IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection d ∧
      IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p q r d ∧
      S = (fun t => (d t).1) '' Icc 0 r := by
  obtain ⟨a, b, c, rfl, rfl, hlen, rfl⟩ := hS
  exact spherical_segment_of_path hn hB c hlen

private theorem lift_quarter_image (hn : 2 ≤ n) (hB : IsRound B) (cover : IsSignCover B Q g)
    (p q : Sphere n) (hpq : sphereDot p.val q.val = 0) {S : Set (SphereSignQuotient n)}
    (hS : MinimizingImage g (πs p) (πs q) S) :
    ∃ d : ℝ → Phase B.manifold,
      IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection d ∧
      (d 0).1 = p ∧ ((d (Real.pi / 2)).1 = q ∨ (d (Real.pi / 2)).1 = -q) ∧
      S = (fun t => πs (d t).1) '' Icc 0 (Real.pi / 2) := by
  obtain ⟨a, b, c, hca, hcb, hclen, rfl⟩ := hS
  have hbase := distance hn hB cover p q
  rw [hpq, abs_zero, Real.arccos_zero] at hbase
  obtain ⟨l, hla, hlc, hlen⟩ := SignQuotient.lift_piecewise cover c p hca.symm
  have hlb : (l b) = q ∨ (l b) = -q :=
    (SpaceForms.sphereSignProjection_eq_iff (l b) q).mp
      ((hlc (right_mem_Icc.mpr c.ordered)).trans hcb)
  have hr : lengthDistance (sphereMetric B) (l a) (l b) = Real.pi / 2 := by
    rw [hla, hB.distance]
    rcases hlb with h | h
    · rw [h, hpq, Real.arccos_zero]
    · rw [h, show sphereDot p.val (-q).val = -sphereDot p.val q.val from inner_neg_right ..,
        hpq, neg_zero, Real.arccos_zero]
  have hlmin : length (sphereMetric B) l = lengthDistance (sphereMetric B) (l a) (l b) :=
    hlen.trans (hclen.trans (hbase.trans hr.symm))
  obtain ⟨r, d, hd, hs, himage⟩ := spherical_segment_of_path hn hB l hlmin
  have hr' := hs.2.2.2.2.trans hr
  subst r
  refine ⟨d, hd, hs.2.1.trans hla, hlb.imp (hs.2.2.1.trans) (hs.2.2.1.trans), ?_⟩
  calc
    c '' Icc a b = (πs ∘ l) '' Icc a b := hlc.image_eq.symm
    _ = πs '' (l '' Icc a b) := (image_image πs l (Icc a b)).symm
    _ = _ := by rw [himage, image_image]

theorem orthogonal_arcs : Expected.orthogonal_arcsType := by
  intro n A B Q g hn hB cover K hK p q hpq
  let r := Real.pi / 2
  have hr : 0 ≤ r := Real.pi_div_two_pos.le
  have hbase : lengthDistance g (πs p) (πs q) = r := by
    rw [distance hn hB cover, hpq, abs_zero, Real.arccos_zero]
  have hneg : πs (-q) = πs q :=
    (SpaceForms.sphereSignProjection_eq_iff (-q) q).mpr (Or.inr rfl)
  have build (w : Sphere n) (hw : w.val ∈ sphereTangentPlane p) :
      ∃ d : ℝ → Phase B.manifold,
        IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection d ∧
        (d 0).1 = p ∧ (d r).1 = w ∧
        ∀ t, (d t).1.val = Real.cos t • p.val + Real.sin t • w.val := by
    obtain ⟨v, d, _, hzero, hd, hformula⟩ :=
      hB.geodesic_exists p w.val hw (norm_point w)
    refine ⟨d, hd, congrArg Sigma.fst hzero, Subtype.ext ?_, hformula⟩
    rw [hformula, show r = Real.pi / 2 from rfl, Real.cos_pi_div_two,
      Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
  have hq : q.val ∈ sphereTangentPlane p := hpq
  have hnq : (-q).val ∈ sphereTangentPlane p := by
    change ⟪p.val, -q.val⟫ = 0
    rw [inner_neg_right, show ⟪p.val, q.val⟫ = 0 from hpq, neg_zero]
  obtain ⟨d₁, hd₁, hstart₁, hend₁, hform₁⟩ := build q hq
  obtain ⟨d₂, hd₂, hstart₂, hend₂, hform₂⟩ := build (-q) hnq
  let c₁ := projectPhase cover ∘ d₁
  let c₂ := projectPhase cover ∘ d₂
  have hc₁ : IsCompleteUnitSpeedGeodesic g K c₁ := project_unit cover K hK hd₁
  have hc₂ : IsCompleteUnitSpeedGeodesic g K c₂ := project_unit cover K hK hd₂
  have hseg {d : ℝ → Phase B.manifold} {w : Sphere n}
      (hd : IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection d)
      (hstart : (d 0).1 = p) (hend : (d r).1 = w) (hw : πs w = πs q) :
      IsUnitSpeedMinimizingSegment g K (πs p) (πs q) r (projectPhase cover ∘ d) :=
    ⟨hr, congrArg πs hstart, (congrArg πs hend).trans hw,
      ⟨hK, fun t _ => (project_unit cover K hK hd).2.1 t (mem_univ t),
        fun t _ => (project_unit cover K hK hd).2.2 t (mem_univ t)⟩, hbase.symm⟩
  have hs₁ := hseg hd₁ hstart₁ hend₁ rfl
  have hs₂ := hseg hd₂ hstart₂ hend₂ hneg
  let W := Submodule.span ℝ ({p.val, q.val} : Set (E (n + 1)))
  have hW : Module.finrank ℝ W = 2 := span_unit_pair_finrank p hq (norm_point q)
  have hpW : p.val ∈ W := Submodule.subset_span (by simp)
  have hqW : q.val ∈ W := Submodule.subset_span (by simp)
  let L := πs '' {w : Sphere n | w.val ∈ W}
  have hline := (line_iff_projected hB cover K hK L).mpr ⟨W, hW, rfl⟩
  have hmem₁ (t : ℝ) : (d₁ t).1.val ∈ W := by
    rw [hform₁]
    exact W.add_mem (W.smul_mem _ hpW) (W.smul_mem _ hqW)
  have hmem₂ (t : ℝ) : (d₂ t).1.val ∈ W := by
    rw [hform₂]
    exact W.add_mem (W.smul_mem _ hpW) (W.smul_mem _ (W.neg_mem hqW))
  have hsep {s t : ℝ} (hs : s ∈ Ioo 0 r) (ht : t ∈ Icc 0 r) : (c₁ s).1 ≠ (c₂ t).1 :=
    quarter_separation p q hpq _ _ (hform₁ s) (hform₂ t) hs ht
  refine ⟨L, c₁, c₂, hline, mem_image_of_mem _ hpW, mem_image_of_mem _ hqW, hs₁, hs₂,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    exact mem_image_of_mem _ (hmem₁ t)
  · rintro _ ⟨t, _, rfl⟩
    exact mem_image_of_mem _ (hmem₂ t)
  · intro he
    have hrpos : 0 < r := Real.pi_div_two_pos
    have hm : r / 2 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
    have hmem : (c₁ (r / 2)).1 ∈ (fun t => (c₁ t).1) '' Icc 0 r :=
      mem_image_of_mem _ (Ioo_subset_Icc_self hm)
    obtain ⟨t, ht, heq⟩ := he ▸ hmem
    exact (hsep hm ht) heq.symm
  · apply disjoint_left.mpr
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
    exact (hsep hs (Ioo_subset_Icc_self ht)) he.symm
  · intro S
    constructor
    · intro hS
      obtain ⟨d, hd, hstart, hend, hS⟩ := lift_quarter_image hn hB cover p q hpq hS
      rcases hend with h | h
      · left
        rw [hS]
        congr 1
        funext t
        apply congrArg πs
        exact Subtype.ext ((quarter_position hB p q hd hstart h t).trans (hform₁ t).symm)
      · right
        rw [hS]
        congr 1
        funext t
        apply congrArg πs
        exact Subtype.ext ((quarter_position hB p (-q) hd hstart h t).trans (hform₂ t).symm)
    · rintro (rfl | rfl)
      · exact minimizingImage_of_complete K hc₁ hs₁
      · exact minimizingImage_of_complete K hc₂ hs₂

theorem minor_arc : Expected.minor_arcType := by
  intro n A B hn hB p q hpq hqa
  obtain ⟨γ, hγ, hs⟩ := RoundMinimizers.segment_exists hn hB p q
  have hpos := lt_of_le_of_ne hs.1 (Ne.symm (fun hz => hpq ((dist_zero_iff hB p q).mp hz)))
  have hlt := lt_of_le_of_ne (dist_le_pi hB p q) (fun hr => hqa ((dist_pi_iff hB p q).mp hr))
  refine ⟨_, γ, hpos, hlt, hs, fun S => ⟨?_, ?_⟩⟩
  · intro hS
    obtain ⟨r, d, _, hd, rfl⟩ := spherical_segment_of_image hn hB hS
    obtain ⟨hr, heq⟩ := RoundMinimizers.minor_segments_unique hB p q hpq hqa _ _ d γ hd hs
    rw [← hr]
    exact (show EqOn (fun t => (d t).1) (fun t => (γ t).1) (Icc 0 r) from
      fun _ ht => congrArg Sigma.fst (heq ht)).image_eq
  · rintro rfl
    exact minimizingImage_of_complete B.connection hγ hs

theorem antipodal_semicircles : Expected.antipodal_semicirclesType := by
  intro n A B hn hB W p hW hpW
  obtain ⟨e, _, hdir⟩ := RoundMinimizers.antipodal_plane_directions hB W p hW hpW
  obtain ⟨c₁, hc₁, hs₁, hW₁, he₁⟩ := (hdir e).mpr (Or.inl rfl)
  obtain ⟨c₂, hc₂, hs₂, hW₂, he₂⟩ := (hdir (-e)).mpr (Or.inr rfl)
  obtain ⟨he, henorm⟩ := (RoundMinimizers.antipodal_direction hB p e).mp ⟨c₁, hc₁, hs₁, he₁⟩
  have formula {c : ℝ → Phase B.manifold} {v : E (n + 1)}
      (hc : IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection c)
      (hs : IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p (-p) Real.pi c)
      (hv : B.ambientVector (c 0).1 (c 0).2 = v) (t : ℝ) :
      (c t).1.val = Real.cos t • p.val + Real.sin t • v := by
    obtain ⟨_, _, hf⟩ := hB.geodesic_formula c hc
    rw [hf, hv, hs.2.1]
  have hf₁ := formula hc₁ hs₁ he₁
  have hf₂ := formula hc₂ hs₂ he₂
  have hsep {s t : ℝ} (hs : s ∈ Ioo 0 Real.pi) (ht : t ∈ Icc 0 Real.pi) :
      (c₁ s).1 ≠ (c₂ t).1 := by
    have hep : ⟪e, p.val⟫ = 0 := (real_inner_comm _ _).trans he
    have h₁ : ⟪e, (c₁ s).1.val⟫ = Real.sin s := by
      simp [hf₁, inner_add_right, real_inner_smul_right, hep, henorm]
    have h₂ : ⟪e, (c₂ t).1.val⟫ = -Real.sin t := by
      simp [hf₂, inner_add_right, real_inner_smul_right, hep, henorm]
    intro h
    rw [h, h₂] at h₁
    linarith [Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2,
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2]
  refine ⟨e, c₁, c₂, he, henorm, hs₁, hs₂, fun t => ⟨hf₁ t, hf₂ t⟩, ?_, ?_, ?_⟩
  · intro heq
    have hm : Real.pi / 2 ∈ Ioo 0 Real.pi :=
      ⟨Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩
    have hmem : (c₁ (Real.pi / 2)).1 ∈ (fun t => (c₁ t).1) '' Icc 0 Real.pi :=
      mem_image_of_mem _ (Ioo_subset_Icc_self hm)
    obtain ⟨t, ht, heq'⟩ := heq ▸ hmem
    exact (hsep hm ht) heq'.symm
  · apply disjoint_left.mpr
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
    exact (hsep hs (Ioo_subset_Icc_self ht)) heq.symm
  · intro S
    constructor
    · rintro ⟨hS, hSW⟩
      obtain ⟨r, d, hd, hs, himage⟩ := spherical_segment_of_image hn hB hS
      have hr := hs.2.2.2.2.trans ((dist_pi_iff hB p (-p)).mpr rfl)
      subst r
      have hW' (t : ℝ) (ht : t ∈ Icc 0 Real.pi) : (d t).1.val ∈ W :=
        hSW (himage.symm ▸ mem_image_of_mem (fun t => (d t).1) ht)
      rcases (hdir _).mp ⟨d, hd, hs, hW', rfl⟩ with hv | hv
      · left
        rw [himage]
        congr 1
        funext t
        exact Subtype.ext ((formula hd hs hv t).trans (hf₁ t).symm)
      · right
        rw [himage]
        congr 1
        funext t
        exact Subtype.ext ((formula hd hs hv t).trans (hf₂ t).symm)
    · rintro (rfl | rfl)
      · refine ⟨minimizingImage_of_complete B.connection hc₁ hs₁, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        exact hW₁ t ht
      · refine ⟨minimizingImage_of_complete B.connection hc₂ hs₂, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        exact hW₂ t ht

end JointGeometry.Elliptic
