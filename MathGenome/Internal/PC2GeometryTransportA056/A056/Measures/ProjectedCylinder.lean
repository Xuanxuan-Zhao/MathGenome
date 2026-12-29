import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ProjectedCylinder
import Mathlib.Tactic.Linarith

open MeasureTheory Metric
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace A056
variable {n m : ℕ}

private theorem rectifiable_of_lower {T : Set (E n)} (f : E n → E m)
    {s : ℝ} (hs : 0 < s)
    (hl : ∀ x ∈ T, ∀ y ∈ T, s * dist x y ≤ dist (f x) (f y)) :
    CountablyRectifiable m T := by
  have hi : Set.InjOn f T := by
    intro x hx y hy he
    have h := hl x hx y hy
    rw [he, dist_self] at h
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right h hs)
  let g := Function.invFunOn f T
  have hg : ∀ x ∈ T, g (f x) = x := hi.leftInvOn_invFunOn
  refine ⟨fun _ => f '' T, fun _ => g, fun _ => ⟨⟨s⁻¹, by positivity⟩, ?_⟩, ?_⟩
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    change dist (g (f x)) (g (f y)) ≤ s⁻¹ * dist (f x) (f y)
    rw [hg x hx, hg y hy]
    exact (le_inv_mul_iff₀ hs).mpr (hl x hx y hy)
  · rw [Set.sdiff_eq_empty.mpr, measure_empty]
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, f x, ⟨x,hx,rfl⟩, hg x hx⟩

private theorem rectifiable_exception (V : G n (n-m)) (hm : m < n)
    (B : Set (E n)) {s : ℝ} (hs : 0 < s) :
    CountablyRectifiable m {x ∈ B | ¬ (B ∩ X x V (s/4)).Nonempty} := by
  let U := (planeSubspace V)ᗮ
  have hd : Module.finrank ℝ U = m := by
    have h := (planeSubspace V).finrank_add_finrank_orthogonal
    have hv : Module.finrank ℝ (planeSubspace V) = n-m := V.property.2
    rw [hv, finrank_euclideanSpace_fin] at h
    change n-m + Module.finrank ℝ U = n at h
    omega
  let e := ((stdOrthonormalBasis ℝ U).reindex (finCongr hd)).repr
  apply rectifiable_of_lower (fun x => e (U.orthogonalProjectionOnto x))
    (show 0 < s/4 by positivity)
  intro x hx y hy
  rw [e.isometry.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub]
  change s/4 * ‖x-y‖ ≤ ‖U.starProjection (x-y)‖
  rw [show U.starProjection = perpProj V from (plane_perp_projection V).symm]
  by_cases he : x = y
  · simp [he]
  exact le_of_not_gt fun h => hy.2 ⟨x,hx.1,he,h⟩

private theorem cone_of_lt {k : ℕ} {V : G n k} {x z : E n} {s : ℝ}
    (h : ‖perpProj V (z-x)‖ < s * dist z x) : z ∈ X x V s := by
  refine ⟨?_, by rwa [dist_eq_norm] at h⟩
  rintro rfl
  simp at h

private theorem covering_cone {k : ℕ} (V : G n k) {x y z : E n} {s h : ℝ}
    (hs : 0 < s) (hy : 3*h/4 < dist y x)
    (py : ‖perpProj V (y-x)‖ < s*h/4)
    (pz : ‖perpProj V (z-x)‖ < s*h/4) :
    z ∈ X x V s ∨ z ∈ X y V s := by
  by_cases hzx : h/4 < dist z x
  · left
    apply cone_of_lt
    linarith [mul_lt_mul_of_pos_left hzx hs]
  right
  have hzy : h/2 < dist z y := by linarith [dist_triangle y z x, dist_comm z y]
  apply cone_of_lt
  have hp : ‖perpProj V (z-y)‖ ≤ ‖perpProj V (z-x)‖ + ‖perpProj V (y-x)‖ := by
    simpa only [← map_sub, sub_sub_sub_cancel_right] using
      norm_sub_le (perpProj V (z-x)) (perpProj V (y-x))
  linarith [mul_lt_mul_of_pos_left hzy hs]

private theorem cylinder_cover {k : ℕ} (V : G n k) {x a : E n} {s R : ℝ}
    {B : Set (E n)} (hs : 0 < s) (hb : B ⊆ ball a (R/6)) (hx : x ∈ B)
    (hne : (B ∩ X x V (s/4)).Nonempty) :
    ∃ h : ℝ, 0 < h ∧ h ≤ R/3 ∧ ∃ y ∈ B,
      ∀ z ∈ B, ‖perpProj V (z-x)‖ < s*h/4 →
        (z ∈ ball x (5*h/2) ∧ z ∈ X x V s) ∨
        (z ∈ ball y (5*h/2) ∧ z ∈ X y V s) := by
  let D := (fun z => dist z x) '' (B ∩ X x V (s/4))
  let h := sSup D
  have hd : D.Nonempty := hne.image _
  have hu : R/3 ∈ upperBounds D := by
    rintro _ ⟨z,hz,rfl⟩
    linarith [mem_ball.mp (hb hz.1), mem_ball.mp (hb hx), dist_triangle_right z x a]
  have hmax : ∀ z ∈ B ∩ X x V (s/4), dist z x ≤ h :=
    fun z hz => le_csSup (show BddAbove D from ⟨_,hu⟩) (Set.mem_image_of_mem _ hz)
  have hpos : 0 < h := by
    obtain ⟨w, hw⟩ := hne
    exact (dist_pos.mpr hw.2.1).trans_le (hmax w hw)
  obtain ⟨_, ⟨y,hy,rfl⟩, hfar⟩ := exists_lt_of_lt_csSup hd
    (show 3*h/4 < sSup D from show 3*h/4 < h by linarith)
  refine ⟨h, hpos, csSup_le hd hu, y, hy.1, ?_⟩
  intro z hz pz
  have dy := hmax y hy
  have py := hy.2.2
  rw [← dist_eq_norm] at py
  have py' : ‖perpProj V (y-x)‖ < s*h/4 := by
    linarith [mul_le_mul_of_nonneg_left dy hs.le]
  have dz : dist z x ≤ h := by
    by_contra! hlt
    apply hlt.not_ge
    exact hmax z ⟨hz, cone_of_lt (by linarith [mul_lt_mul_of_pos_left hlt hs])⟩
  rcases covering_cone V hs hfar py' pz with hz' | hz'
  · exact Or.inl ⟨mem_ball.mpr (by linarith), hz'⟩
  · exact Or.inr ⟨mem_ball.mpr (by linarith [dist_triangle_right z y x]), hz'⟩

theorem projectedCylinder {n m : ℕ} {A : Set (E n)} (V : G n (n - m)) {s R ε : ℝ}
    (_hm : 0 < m) (hmn : m < n) (_hA : NullMeasurableSet A (H m))
    (hpure : PurelyUnrectifiable m A) (_hfin : H m A < ⊤)
    (hs : 0 < s) (_hs' : s < 1) (hR : 0 < R) (hε : 0 ≤ ε)
    (hcone : ∀ x ∈ A, ∀ r : ℝ, 0 < r → r < R →
      H m (A ∩ ball x r ∩ X x V s) ≤ ENNReal.ofReal (ε * (r * s)^m))
    (a : E n) : ∃ N : Set (E n), H m N = 0 ∧
      ∀ x ∈ (A ∩ ball a (R / 6)) \ N, ∃ h : ℝ, 0 < h ∧ h ≤ R / 3 ∧
        H m ((A ∩ ball a (R / 6)) ∩ {z | ‖perpProj V (z - x)‖ < s*h/4}) ≤
          ENNReal.ofReal (2 * ε * (5*h*s/2)^m) := by
  let B := A ∩ ball a (R/6)
  let T := {x ∈ B | ¬ (B ∩ X x V (s/4)).Nonempty}
  refine ⟨A ∩ T, hpure T (rectifiable_exception V hmn B hs), ?_⟩
  rintro x ⟨hx, hn⟩
  have hne : (B ∩ X x V (s/4)).Nonempty := by
    by_contra he
    exact hn ⟨hx.1, hx, he⟩
  obtain ⟨h, hh, hr, y, hy, hcov⟩ :=
    cylinder_cover V hs (show B ⊆ ball a (R/6) from Set.inter_subset_right) hx hne
  refine ⟨h, hh, hr, ?_⟩
  let C := fun w => A ∩ ball w (5*h/2) ∩ X w V s
  have hc : B ∩ {z | ‖perpProj V (z-x)‖ < s*h/4} ⊆ C x ∪ C y := by
    rintro z ⟨hz,pz⟩
    rcases hcov z hz pz with ⟨hb, he⟩ | ⟨hb, he⟩
    · exact Or.inl ⟨⟨hz.1, hb⟩, he⟩
    · exact Or.inr ⟨⟨hz.1, hb⟩, he⟩
  have hbound := fun w (hw : w ∈ A) => hcone w hw (5*h/2) (by positivity) (by linarith)
  refine (measure_mono hc).trans ((measure_union_le _ _).trans
    ((add_le_add (hbound x hx.1) (hbound y hy.1)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show 5*h/2*s = 5*h*s/2 by ring, two_mul, add_mul]

end A056
