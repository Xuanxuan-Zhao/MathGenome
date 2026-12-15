import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KTriangles
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGeometricComparison
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

open scoped ENNReal
open unitInterval

namespace Geo05.KGeometricComparison

open KPlanes (Flat Spherical Hyperbolic)
open KTriangles.Spec (modelDist HasLengths)
open KModels (D AngleDefined AdmissibleLengths comparisonAngle)
open KGeometricComparisonSpec
open InnerProductGeometry (angle)

universe u
variable {X : Type u} [MetricSpace X]

private theorem perimeter_eq_cycle (T : GeodesicTriangle X) (i : Fin 3) :
    T.perimeter =
      dist (T.v (i + 1)) (T.v i) + dist (T.v (i + 1)) (T.v (i + 1 + 1)) +
        dist (T.v i) (T.v (i + 1 + 1)) := by
  unfold GeodesicTriangle.perimeter SegmentSpec.GeodesicTriangle.perimeter
  rw [Fin.sum_univ_three]
  change dist (T.v 0) (T.v 1) + dist (T.v 1) (T.v 2) + dist (T.v 2) (T.v 0) = _
  fin_cases i
  · change _ = dist (T.v 1) (T.v 0) + dist (T.v 1) (T.v 2) + dist (T.v 0) (T.v 2)
    rw [dist_comm (T.v 1) (T.v 0), dist_comm (T.v 2) (T.v 0)]
  · change _ = dist (T.v 2) (T.v 1) + dist (T.v 2) (T.v 0) + dist (T.v 1) (T.v 0)
    rw [dist_comm (T.v 2) (T.v 1), dist_comm (T.v 1) (T.v 0)]
    ring
  · change _ = dist (T.v 0) (T.v 2) + dist (T.v 0) (T.v 1) + dist (T.v 2) (T.v 1)
    rw [dist_comm (T.v 0) (T.v 2), dist_comm (T.v 2) (T.v 1)]
    ring

private theorem perimeter_eq_lengths (T : GeodesicTriangle X) :
    T.perimeter =
      dist (T.v 0) (T.v 1) + dist (T.v 0) (T.v 2) + dist (T.v 1) (T.v 2) := by
  rw [perimeter_eq_cycle T 0]
  change dist (T.v 1) (T.v 0) + dist (T.v 1) (T.v 2) + dist (T.v 0) (T.v 2) = _
  rw [dist_comm (T.v 1) (T.v 0), add_right_comm]

private theorem matches_dist {Y : Type} [MetricSpace Y]
    {v : Fin 3 → X} {M : GeodesicTriangle Y} (h : Matches v M) (i j : Fin 3) :
    dist (M.v i) (M.v j) = dist (v i) (v j) := by
  rcases h with ⟨h01, h02, h12⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact h01
    | exact h02
    | exact h12
    | exact (dist_comm _ _).trans (h01.trans (dist_comm _ _))
    | exact (dist_comm _ _).trans (h02.trans (dist_comm _ _))
    | exact (dist_comm _ _).trans (h12.trans (dist_comm _ _))
    | simp only [dist_self]

theorem matchingArclength : KGeometricComparisonSpec.matchingArclength.{u} := by
  intro X _ Y _ T M hM i t
  constructor
  · rw [SegmentLaws.dist_source, SegmentLaws.dist_source, matches_dist hM]
  · rw [dist_comm (T.v (i + 1)), dist_comm (M.v (i + 1)),
      SegmentLaws.dist_target, SegmentLaws.dist_target, matches_dist hM]

open private admissible_of_dist from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KTriangles in
/-- The numerical formula is the distance between the corresponding points of
every matching model triangle. -/
theorem modelSideDistance_eq : KGeometricComparisonSpec.modelSideDistance_eq.{u} := by
  intro X _ k m hm T M hT hM i j s t
  have same (i : Fin 3) (s t : I) :
      dist ((M.side i).val s) ((M.side i).val t) = modelSideDistance k T.v i i s t := by
    rw [(M.side i).property s t, matches_dist hM]
    exact ((T.side i).property s t).symm.trans (dist_sameSide k T i s t)
  have next (i : Fin 3) (s t : I) :
      dist ((M.side i).val s) ((M.side (i + 1)).val t) =
        modelSideDistance k T.v i (i + 1) s t := by
    have hA := admissible_of_dist k (T.v (i + 1)) (T.v i) (T.v (i + 1 + 1))
      ((perimeter_eq_cycle T i) ▸ hT)
    have hM' : AdmissibleLengths k (dist (M.v (i + 1)) (M.v i))
        (dist (M.v (i + 1)) (M.v (i + 1 + 1))) (dist (M.v i) (M.v (i + 1 + 1))) := by
      simpa only [matches_dist hM] using hA
    have hh := (KTriangles.sideDistances k m hm).2 (M.side i).reverse (M.side (i + 1))
      (σ s) t hM'
    rw [SegmentLaws.reverse_apply, symm_symm] at hh
    rw [modelSideDistance_next]
    rw [matches_dist hM, matches_dist hM, matches_dist hM] at hh
    exact hh
  rcases (by decide : ∀ i j : Fin 3, i = j ∨ i + 1 = j ∨ j + 1 = i) i j with h | h | h
  · subst j
    exact same i s t
  · subst j
    exact next i s t
  · subst i
    exact (dist_comm _ _).trans ((next j t s).trans (modelSideDistance_comm k T.v j (j + 1) t s))

/-- The angle graph is a singleton for each admissible pointed triangle. -/
private def AngleGraph (k : ℝ) {Y : Type} (d : Y → Y → ℝ)
    (A : Y → Y → Y → ℝ → Prop) : Prop :=
  ∀ p x y θ, AngleDefined k (d p x) (d p y) (d x y) →
    (A p x y θ ↔ θ = comparisonAngle k (d p x) (d p y) (d x y))

private theorem AngleGraph.cast {k : ℝ} {Y Z : Type} (h : Y = Z) {d : Z → Z → ℝ}
    {A : Z → Z → Z → ℝ → Prop} (H : AngleGraph k d A) :
    AngleGraph k (cast (congrArg (fun T => T → T → ℝ) h.symm) d)
      (cast (congrArg (fun T => T → T → T → ℝ → Prop) h.symm) A) := by
  cases h
  exact H

open private polar_coordinates scaledPoleDist from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KRound in
private theorem spherical_angle_graph (k : ℝ) (hk : 0 < k) :
    AngleGraph k (KPlanes.Spec.sphericalDist k)
      (polarAngle (KPlanes.Spec.sphericalDist k) (KPlanes.Spec.sphericalPole k)
        (KPlanes.Spec.sphericalPolar k) (fun r => 0 ≤ r ∧ r < Real.pi)) := by
  intro p x y θ H
  have angle_eq := KTriangles.modelAngles.2.1 k hk p x y H
  constructor
  · rintro ⟨e, r, s, u, v, he, hp, hr, hs, hx, hy, rfl⟩
    exact angle_eq e he hp r s u v hr.1 hr.2 hs.1 hs.2 hx hy
  · intro hθ
    obtain ⟨A, hA⟩ := KRound.moveToPole k p
    let e := KRound.orthogonalEquiv k A
    have he : ∀ a b, KPlanes.Spec.sphericalDist k (e a) (e b) =
        KPlanes.Spec.sphericalDist k a b := KRound.orthogonalEquiv_dist k A
    have hp : e p = KPlanes.Spec.sphericalPole k := Spherical.ext hA
    obtain ⟨ha, hb, _⟩ := KAngles.sidesLtD H.1
    have coords (q : Spherical k) (hq₀ : 0 ≤ KPlanes.Spec.sphericalDist k p q)
        (hq : ENNReal.ofReal (KPlanes.Spec.sphericalDist k p q) < D k) :
        ∃ r u, (0 ≤ r ∧ r < Real.pi) ∧ e q = KPlanes.Spec.sphericalPolar k r u := by
      let r := Real.sqrt k * KPlanes.Spec.sphericalDist k (KPlanes.Spec.sphericalPole k) (e q)
      have hr : r = Real.sqrt k * KPlanes.Spec.sphericalDist k p q := by
        exact congrArg (Real.sqrt k * ·) (hp ▸ he p q)
      obtain ⟨u, hu⟩ := polar_coordinates k (e q)
      rw [← scaledPoleDist k hk (e q)] at hu
      refine ⟨r, u, ⟨?_, ?_⟩, hu⟩
      · rw [hr]
        exact mul_nonneg (Real.sqrt_nonneg _) hq₀
      · rw [hr]
        exact (KRound.lt_cutoff_iff k _ hk).mp hq
    obtain ⟨r, u, hr, hx⟩ := coords x H.2.1.le ha
    obtain ⟨s, v, hs, hy⟩ := coords y H.2.2.le hb
    exact ⟨e, r, s, u, v, he, hp, hr, hs, hx, hy,
      hθ.trans (angle_eq e he hp r s u v hr.1 hr.2 hs.1 hs.2 hx hy).symm⟩

private theorem hyperbolic_angle_graph (k : ℝ) (hk : k < 0) :
    AngleGraph k (KPlanes.Spec.hyperbolicDist k)
      (polarAngle (KPlanes.Spec.hyperbolicDist k) (KPlanes.Spec.hyperbolicPole k)
        (KPlanes.Spec.hyperbolicPolar k) (0 ≤ ·)) := by
  intro p x y θ H
  have angle_eq := KTriangles.modelAngles.2.2 k hk p x y H
  constructor
  · rintro ⟨e, r, s, u, v, he, hp, hr, hs, hx, hy, rfl⟩
    exact angle_eq e he hp r s u v hr hs hx hy
  · intro hθ
    obtain ⟨e, hL, hp⟩ := KLorentz.transitive k p (KPlanes.Spec.hyperbolicPole k)
    have he := KHyperbolic.preserves_dist hL
    obtain ⟨u, hr, hx⟩ := KLorentz.polarRepresentation k (e x)
    obtain ⟨v, hs, hy⟩ := KLorentz.polarRepresentation k (e y)
    exact ⟨e, _, _, u, v, he, hp, hr, hs, hx.symm, hy.symm,
      hθ.trans (angle_eq e he hp _ _ u v hr hs hx.symm hy.symm).symm⟩

theorem modelAngleAt_iff : KGeometricComparisonSpec.modelAngleAt_iff := by
  intro k
  change AngleGraph k (modelDist k) (modelAngleAt k)
  unfold modelDist modelAngleAt
  split
  · rename_i hk
    subst k
    refine AngleGraph.cast (Z := Flat) (by simp [KPlanes.Spec.modelPlane]) ?_
    intro p x y θ H
    dsimp only
    rw [KTriangles.modelAngles.1 p x y H]
  · rename_i hk
    refine AngleGraph.cast (Z := if 0 < k then Spherical k else Hyperbolic k)
      (by simp [KPlanes.Spec.modelPlane, hk]) ?_
    split
    · rename_i hp
      exact AngleGraph.cast (ite_eq_left hp) (spherical_angle_graph k hp)
    · rename_i hp
      exact AngleGraph.cast (ite_eq_right hp)
        (hyperbolic_angle_graph k (lt_of_le_of_ne (le_of_not_gt hp) hk))

/-- Each admissible metric triple realizes a geometric angle, and every model
triangle for that triple gives the numerical comparison angle. -/
theorem comparisonModelAngle_iff : KGeometricComparisonSpec.comparisonModelAngle_iff.{u} := by
  intro X _ k m hm p x y θ
  have at_vertices (M : GeodesicTriangle (KPlanes.modelPlane k))
      (hM : Matches ![p, x, y] M)
      (H : AngleDefined k (dist p x) (dist p y) (dist x y)) :
      modelAngleAt k (M.v 0) (M.v 1) (M.v 2) θ ↔
        θ = comparisonAngle k (dist p x) (dist p y) (dist x y) := by
    obtain ⟨h₁, h₂, h₃⟩ := hM
    change dist (M.v 0) (M.v 1) = dist p x at h₁
    change dist (M.v 0) (M.v 2) = dist p y at h₂
    change dist (M.v 1) (M.v 2) = dist x y at h₃
    have hd a b : modelDist k a b = dist a b := congrFun (congrFun hm a) b |>.symm
    apply (modelAngleAt_iff k (M.v 0) (M.v 1) (M.v 2) θ ?_).trans
    · rw [hd, hd, hd, h₁, h₂, h₃]
    · rwa [hd, hd, hd, h₁, h₂, h₃]
  constructor
  · rintro ⟨H, M, hM, hθ⟩
    exact ⟨H, (at_vertices M hM H).mp hθ⟩
  · rintro ⟨H, hθ⟩
    have hP := ((KModels.admissibleLengths_iff ..).mp H.1).2.2.2.2.2.2
    obtain ⟨M, hM⟩ := (KTriangles.comparisonTriangles.{u} k m hm).2.1 ![p, x, y] hP
    exact ⟨H, M, hM, (at_vertices M hM H).mpr hθ⟩

theorem upperComparison_iff : KGeometricComparisonSpec.upperComparison_iff.{u} := by
  intro X _ k m hm T hT
  constructor
  · intro h M hM i j s t
    rw [modelSideDistance_eq k m hm T M hT hM i j s t]
    exact h i j s t
  · intro h i j s t
    have hP : ENNReal.ofReal (dist (T.v 0) (T.v 1) + dist (T.v 0) (T.v 2) +
        dist (T.v 1) (T.v 2)) < 2 * D k := by
      rw [← perimeter_eq_lengths T]
      exact hT
    obtain ⟨M, hM⟩ := (KTriangles.comparisonTriangles.{u} k m hm).2.1 T.v hP
    rw [← modelSideDistance_eq k m hm T M hT hM i j s t]
    exact h M hM i j s t

theorem cat_iff : KGeometricComparisonSpec.cat_iff.{u} := by
  intro X _ k m hm
  apply (cat_iff_unitSegment k).trans
  exact and_congr_right (fun _ => forall_congr' fun T => forall_congr' fun hT =>
    upperComparison_iff k m hm T hT)

theorem cbbOn_iff : KGeometricComparisonSpec.cbbOn_iff.{u} := by
  intro X _ k m hm U
  constructor
  · intro H p x y z hp hx hy hz α β γ hα hβ hγ
    obtain ⟨hpxy, rfl⟩ := (comparisonModelAngle_iff k m hm p x y α).mp hα
    obtain ⟨hpyz, rfl⟩ := (comparisonModelAngle_iff k m hm p y z β).mp hβ
    obtain ⟨hpzx, rfl⟩ := (comparisonModelAngle_iff k m hm p z x γ).mp hγ
    exact H p x y z hp hx hy hz hpxy hpyz hpzx
  · intro H p x y z hp hx hy hz hpxy hpyz hpzx
    exact H p x y z hp hx hy hz _ _ _
      ((comparisonModelAngle_iff k m hm p x y _).mpr ⟨hpxy, rfl⟩)
      ((comparisonModelAngle_iff k m hm p y z _).mpr ⟨hpyz, rfl⟩)
      ((comparisonModelAngle_iff k m hm p z x _).mpr ⟨hpzx, rfl⟩)

theorem cbb_iff : KGeometricComparisonSpec.cbb_iff.{u} :=
  fun k m hm => cbbOn_iff k m hm Set.univ

theorem locallyCBB_iff : KGeometricComparisonSpec.locallyCBB_iff.{u} := by
  intro X _ k m hm
  exact forall_congr' fun p => exists_congr fun U =>
    and_congr_right fun _ => cbbOn_iff k m hm U

/-- The comparison equivalences for the canonical model metric at every curvature. -/
theorem canonicalComparisons (k : ℝ) :
    (CAT k X ↔ geometricCAT k X) ∧
      (∀ U : Set X, CBBOn k U ↔ geometricCBBOn k U) ∧
      (CBB k X ↔ geometricCBB k X) ∧
      (LocallyCBB k X ↔ geometricLocallyCBB k X) :=
  ⟨cat_iff k _ (KTriangles.modelPlane_dist k),
    cbbOn_iff k _ (KTriangles.modelPlane_dist k),
    cbb_iff k _ (KTriangles.modelPlane_dist k),
    locallyCBB_iff k _ (KTriangles.modelPlane_dist k)⟩

end Geo05.KGeometricComparison
