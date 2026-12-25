import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Space
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PerspectiveCases
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A03

namespace JointGeometry
namespace ProjectiveSpace3

universe u v w

variable (S : ProjectiveSpace3.{u, v, w})

private theorem points_eq_on_line_in_plane {π : S.Plane} {l : S.Line} {a b : S.Point}
    (hl : ¬ S.LineInPlane l π) (ha : S.Incident a l) (hb : S.Incident b l)
    (haπ : S.PointInPlane a π) (hbπ : S.PointInPlane b π) : a = b :=
  Classical.byContradiction fun hab => hl (S.join_in_plane hab ha hb haπ hbπ)

/-- The point c projects from t to a along a line through t. -/
private def ProjectsFrom (t a c : S.Point) : Prop :=
  c ≠ t ∧ ∃ l : S.Line, S.Incident t l ∧ S.Incident a l ∧ S.Incident c l

private theorem lift_vertex {π : S.Plane} {s t u a b : S.Point} {centerLine ray : S.Line}
    (hs : S.PointInPlane s π) (ht : ¬ S.PointInPlane t π) (hu : ¬ S.PointInPlane u π)
    (ha : S.PointInPlane a π) (hb : S.PointInPlane b π)
    (hsa : s ≠ a) (hsb : s ≠ b) (hab : a ≠ b) (htu : t ≠ u)
    (hsaAxis : S.Incident s centerLine) (htAxis : S.Incident t centerLine) (huAxis : S.Incident u centerLine)
    (hsRay : S.Incident s ray) (haRay : S.Incident a ray) (hbRay : S.Incident b ray) :
    ∃ c : S.Point, ¬ S.PointInPlane c π ∧ S.ProjectsFrom t a c ∧ S.ProjectsFrom u b c := by
  have hAxis : ¬ S.LineInPlane centerLine π := fun h => ht (S.point_in_plane htAxis h)
  have haOff : ¬ S.Incident a centerLine := fun h =>
    hsa (S.points_eq_on_line_in_plane hAxis hsaAxis h hs ha)
  have hbOff : ¬ S.Incident b centerLine := fun h =>
    hsb (S.points_eq_on_line_in_plane hAxis hsaAxis h hs hb)
  obtain ⟨σ, ⟨hAxisσ, haσ⟩, _⟩ := S.existsUnique_plane_on_line_and_point haOff
  have hRayσ := S.join_in_plane hsa hsRay haRay (S.point_in_plane hsaAxis hAxisσ) haσ
  have hta : t ≠ a := fun e => ht (e ▸ ha)
  have hub : u ≠ b := fun e => hu (e ▸ hb)
  obtain ⟨l, ⟨htl, hal⟩, _⟩ := S.unique_join hta
  obtain ⟨m, ⟨hum, hbm⟩, _⟩ := S.unique_join hub
  have hlσ := S.join_in_plane hta htl hal (S.point_in_plane htAxis hAxisσ) haσ
  have hmσ := S.join_in_plane hub hum hbm (S.point_in_plane huAxis hAxisσ)
    (S.point_in_plane hbRay hRayσ)
  have huNotL : ¬ S.Incident u l := fun hul =>
    haOff ((S.line_eq_of_incident htu htl hul htAxis huAxis) ▸ hal)
  have htNotM : ¬ S.Incident t m := fun htm =>
    hbOff ((S.line_eq_of_incident htu htm hum htAxis huAxis) ▸ hbm)
  have hlm : l ≠ m := fun e => huNotL (e.symm ▸ hum)
  obtain ⟨c, ⟨hcl, hcm⟩, _⟩ := S.existsUnique_coplanar_meet hlm hlσ hmσ
  have hc : ¬ S.PointInPlane c π := by
    intro hcπ
    have hca := S.points_eq_on_line_in_plane (fun h => ht (S.point_in_plane htl h))
      hcl hal hcπ ha
    have hcb := S.points_eq_on_line_in_plane (fun h => hu (S.point_in_plane hum h))
      hcm hbm hcπ hb
    exact hab (hca.symm.trans hcb)
  exact ⟨c, hc, ⟨fun e => htNotM (e ▸ hcm), l, htl, hal, hcl⟩,
    ⟨fun e => huNotL (e ▸ hcl), m, hum, hbm, hcm⟩⟩

private theorem projected_points_distinct {π : S.Plane} {t a b c d : S.Point}
    (ht : ¬ S.PointInPlane t π) (ha : S.PointInPlane a π) (hb : S.PointInPlane b π)
    (hab : a ≠ b) (hc : S.ProjectsFrom t a c) (hd : S.ProjectsFrom t b d) : c ≠ d := by
  rintro rfl
  obtain ⟨hct, l, htl, hal, hcl⟩ := hc
  obtain ⟨_, m, htm, hbm, hcm⟩ := hd
  have hlm := S.line_eq_of_incident hct hcl htl hcm htm
  exact hab (S.points_eq_on_line_in_plane (fun h => ht (S.point_in_plane htm h))
    (hlm ▸ hal) hbm ha hb)

private theorem lifted_triangle {π : S.Plane} {t a b d c₁ c₂ c₃ : S.Point}
    (ht : ¬ S.PointInPlane t π)
    (ha : S.PointInPlane a π) (hb : S.PointInPlane b π) (hd : S.PointInPlane d π)
    (htri : S.toIncidenceStructure.Triangle a b d)
    (h₁ : S.ProjectsFrom t a c₁) (h₂ : S.ProjectsFrom t b c₂)
    (h₃ : S.ProjectsFrom t d c₃) :
    S.toIncidenceStructure.Triangle c₁ c₂ c₃ := by
  refine ⟨S.projected_points_distinct ht ha hb htri.1 h₁ h₂,
    S.projected_points_distinct ht ha hd htri.2.1 h₁ h₃,
    S.projected_points_distinct ht hb hd htri.2.2.1 h₂ h₃, ?_⟩
  rintro ⟨l, h₁l, h₂l, h₃l⟩
  classical
  have htOff : ¬ S.Incident t l := by
    intro htl
    obtain ⟨h₁t, m, htm, ham, h₁m⟩ := h₁
    obtain ⟨h₂t, n, htn, hbn, h₂n⟩ := h₂
    have hml := S.line_eq_of_incident h₁t h₁m htm h₁l htl
    have hnl := S.line_eq_of_incident h₂t h₂n htn h₂l htl
    exact htri.1 (S.points_eq_on_line_in_plane (fun h => ht (S.point_in_plane htl h))
      (hml ▸ ham) (hnl ▸ hbn) ha hb)
  obtain ⟨σ, ⟨hlσ, htσ⟩, _⟩ := S.existsUnique_plane_on_line_and_point htOff
  have project {x y : S.Point} (h : S.ProjectsFrom t x y) (hyl : S.Incident y l) :
      S.PointInPlane x σ := by
    obtain ⟨hyt, m, htm, hxm, hym⟩ := h
    exact S.point_in_plane hxm
      (S.join_in_plane hyt hym htm (S.point_in_plane hyl hlσ) htσ)
  obtain ⟨τ, _, hτ⟩ := S.unique_plane htri
  have hσπ := (hτ σ ⟨project h₁ h₁l, project h₂ h₂l, project h₃ h₃l⟩).trans
    (hτ π ⟨ha, hb, hd⟩).symm
  exact ht (hσπ ▸ htσ)

private theorem lifted_side_meets_original {π : S.Plane} {t a b c d : S.Point}
    {side lifted : S.Line} (ht : ¬ S.PointInPlane t π)
    (hside : S.LineInPlane side π) (ha : S.Incident a side) (hb : S.Incident b side)
    (hc : S.ProjectsFrom t a c) (hd : S.ProjectsFrom t b d)
    (hcd : c ≠ d) (hcOff : ¬ S.PointInPlane c π)
    (hcl : S.Incident c lifted) (hdl : S.Incident d lifted) :
    ∃ p : S.Point, S.Incident p side ∧ S.Incident p lifted := by
  obtain ⟨σ, ⟨hsideσ, htσ⟩, _⟩ :=
    S.existsUnique_plane_on_line_and_point (fun h => ht (S.point_in_plane h hside))
  have lift {x y : S.Point} (h : S.ProjectsFrom t x y) (hx : S.Incident x side) :
      S.PointInPlane y σ := by
    obtain ⟨_, l, htl, hxl, hyl⟩ := h
    have htx : t ≠ x := fun e => ht (e ▸ S.point_in_plane hx hside)
    exact S.point_in_plane hyl
      (S.join_in_plane htx htl hxl htσ (S.point_in_plane hx hsideσ))
  have hlσ := S.join_in_plane hcd hcl hdl (lift hc ha) (lift hd hb)
  have hne : side ≠ lifted := fun e => hcOff (S.point_in_plane (e.symm ▸ hcl) hside)
  obtain ⟨p, hp, _⟩ := S.existsUnique_coplanar_meet hne hsideσ hlσ
  exact ⟨p, hp⟩

private theorem join_incidence (P : ProjectivePlane.{u, v}) {a b : P.Point} (h : a ≠ b) :
    P.Incident a (P.join h) ∧ P.Incident b (P.join h) :=
  (P.toIncidenceStructure.join_eq_iff P.unique_join h _).mp rfl

private theorem side_meet_in_lift {π σ : S.Plane} {t u c d : S.Point}
    {a a' b b' : (S.inducedPlane π).Point} {ha : a ≠ a'} {hb : b ≠ b'}
    (hne : (S.inducedPlane π).join ha ≠ (S.inducedPlane π).join hb)
    (ht : ¬ S.PointInPlane t π) (hu : ¬ S.PointInPlane u π)
    (hc : ¬ S.PointInPlane c π) (hcσ : S.PointInPlane c σ) (hdσ : S.PointInPlane d σ)
    (hcd : c ≠ d) (hac : S.ProjectsFrom t a.val c) (ha'd : S.ProjectsFrom t a'.val d)
    (hbc : S.ProjectsFrom u b.val c) (hb'd : S.ProjectsFrom u b'.val d) :
    S.PointInPlane ((S.inducedPlane π).meet hne).val σ := by
  let P := S.inducedPlane π
  let sideA := P.join ha
  let sideB := P.join hb
  obtain ⟨lifted, ⟨hcl, hdl⟩, _⟩ := S.unique_join hcd
  have hlσ := S.join_in_plane hcd hcl hdl hcσ hdσ
  have hlπ : ¬ S.LineInPlane lifted π := fun h => hc (S.point_in_plane hcl h)
  have hA := join_incidence P ha
  have hB := join_incidence P hb
  obtain ⟨p, hpa, hpl⟩ := S.lifted_side_meets_original ht sideA.property
    hA.1 hA.2 hac ha'd hcd hc hcl hdl
  obtain ⟨q, hqb, hql⟩ := S.lifted_side_meets_original hu sideB.property
    hB.1 hB.2 hbc hb'd hcd hc hcl hdl
  have hpπ := S.point_in_plane hpa sideA.property
  have hqπ := S.point_in_plane hqb sideB.property
  have hpq := S.points_eq_on_line_in_plane hlπ hpl hql hpπ hqπ
  have heq : (⟨p, hpπ⟩ : P.Point) = P.meet hne :=
    (P.meet_eq_iff hne _).mpr ⟨hpa, hpq.symm ▸ hqb⟩
  exact (congrArg Subtype.val heq) ▸ S.point_in_plane hpl hlσ

/-- Desargues' theorem in any plane of abstract projective three-space. -/
theorem inducedPlane_desarguesian (π : S.Plane) : (S.inducedPlane π).Desarguesian := by
  classical
  let P := S.inducedPlane π
  change P.Desarguesian
  intro C hPerspective
  obtain ⟨s, hs⟩ := hPerspective
  by_cases hv : C.IsVertex s
  · exact C.collinearOfCenterIsVertex hs hv
  simp only [DesarguesConfiguration.IsVertex, not_or] at hv
  obtain ⟨hsa₁, hsa₂, hsa₃, hsb₁, hsb₂, hsb₃⟩ := hv
  obtain ⟨t, ht⟩ := S.outside_point π
  have hst : s.val ≠ t := fun e => ht (e ▸ s.property)
  obtain ⟨centerLine, ⟨hsLine, htLine⟩, _⟩ := S.unique_join hst
  obtain ⟨u, huLine, hus, hut⟩ := S.exists_third_point hsLine htLine
  have hu := S.not_point_in_plane_of_two_points hus.symm hsLine huLine
    (fun h => ht (S.point_in_plane htLine h)) s.property
  -- Lift each corresponding pair by intersecting its two projection lines.
  have lift {a b : P.Point} (hab : a ≠ b) (hsa : s ≠ a) (hsb : s ≠ b)
      (hsRay : P.Incident s (P.join hab)) :
      ∃ c : S.Point, ¬ S.PointInPlane c π ∧
        S.ProjectsFrom t a.val c ∧ S.ProjectsFrom u b.val c := by
    have hr := join_incidence P hab
    exact S.lift_vertex s.property ht hu a.property b.property
      (fun e => hsa (Subtype.ext e)) (fun e => hsb (Subtype.ext e))
      (fun e => hab (Subtype.ext e)) hut.symm hsLine htLine huLine hsRay hr.1 hr.2
  obtain ⟨c₁, hc₁, ha₁, hb₁⟩ := lift C.distinct₁ hsa₁ hsb₁ hs.1
  obtain ⟨c₂, hc₂, ha₂, hb₂⟩ := lift C.distinct₂ hsa₂ hsb₂ hs.2.1
  obtain ⟨c₃, _, ha₃, hb₃⟩ := lift C.distinct₃ hsa₃ hsb₃ hs.2.2
  have htriA := (S.triangle_in_plane_iff π C.a₁ C.a₂ C.a₃).mp C.triangleA
  have htriC := S.lifted_triangle ht C.a₁.property C.a₂.property C.a₃.property
    htriA ha₁ ha₂ ha₃
  obtain ⟨σ, ⟨hc₁σ, hc₂σ, hc₃σ⟩, _⟩ := S.unique_plane htriC
  have hπσ : π ≠ σ := fun e => hc₁ (e.symm ▸ hc₁σ)
  -- Each original side meet lies in the lifted plane, hence on the intersection line.
  have h12 := S.side_meet_in_lift C.sides12_ne ht hu hc₁ hc₁σ hc₂σ htriC.1
    ha₁ ha₂ hb₁ hb₂
  have h13 := S.side_meet_in_lift C.sides13_ne ht hu hc₁ hc₁σ hc₃σ htriC.2.1
    ha₁ ha₃ hb₁ hb₃
  have h23 := S.side_meet_in_lift C.sides23_ne ht hu hc₂ hc₂σ hc₃σ htriC.2.2.1
    ha₂ ha₃ hb₂ hb₃
  obtain ⟨axis, ⟨hAxisπ, _, hAxis⟩, _⟩ := S.existsUnique_plane_intersection_line hπσ
  exact ⟨⟨axis, hAxisπ⟩, (hAxis _).mpr ⟨C.sideMeet12.property, h12⟩,
    (hAxis _).mpr ⟨C.sideMeet13.property, h13⟩, (hAxis _).mpr ⟨C.sideMeet23.property, h23⟩⟩

end ProjectiveSpace3
end JointGeometry
