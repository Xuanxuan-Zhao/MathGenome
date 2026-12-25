import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RoundMinimizers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_RoundModel
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

namespace JointGeometry.RoundMinimizers

open JointGeometry.SpaceFormSpecs JointGeometry.RoundModelSpecs
open P202.SpaceFormData (E EuclideanModel SphericalModel)
open P202.GeodesicData P202.CurveData Set
open scoped RealInnerProductSpace

variable {n : ℕ} {A : EuclideanModel (n + 1)} {B : SphericalModel n 1 A}

private theorem norm_point (p : Sphere n) : ‖p.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using p.property

private theorem dot_self (p : Sphere n) : ⟪p.val, p.val⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_point, one_pow]

private theorem dist_angle (h : IsRound B) (p q : Sphere n) :
    lengthDistance (sphereMetric B) p q = InnerProductGeometry.angle p.val q.val := by
  rw [h.distance, InnerProductGeometry.angle]
  simp [sphereDot]

private theorem dist_cos (h : IsRound B) (p q : Sphere n) :
    Real.cos (lengthDistance (sphereMetric B) p q) = ⟪p.val, q.val⟫ := by
  rw [dist_angle h]
  exact (InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (norm_point p) (norm_point q)).symm

private theorem dist_triangle (h : IsRound B) (p q r : Sphere n) :
    lengthDistance (sphereMetric B) p r ≤
      lengthDistance (sphereMetric B) p q + lengthDistance (sphereMetric B) q r := by
  simp only [dist_angle h]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

private theorem dist_zero_iff (h : IsRound B) (p q : Sphere n) :
    lengthDistance (sphereMetric B) p q = 0 ↔ p = q := by
  constructor
  · intro hd
    apply Subtype.ext
    exact InnerProductGeometry.eq_of_angle_eq_zero_of_norm_eq
      ((dist_angle h p q).symm.trans hd) ((norm_point p).trans (norm_point q).symm)
  · rintro rfl
    rw [h.distance]
    exact (congrArg Real.arccos (dot_self p)).trans Real.arccos_one

private theorem dist_nonneg (h : IsRound B) (p q : Sphere n) :
    0 ≤ lengthDistance (sphereMetric B) p q := by
  rw [h.distance]
  exact Real.arccos_nonneg _

private theorem dist_le_pi (h : IsRound B) (p q : Sphere n) :
    lengthDistance (sphereMetric B) p q ≤ Real.pi := by
  rw [h.distance]
  exact Real.arccos_le_pi _

private theorem dist_comm (h : IsRound B) (p q : Sphere n) :
    lengthDistance (sphereMetric B) p q = lengthDistance (sphereMetric B) q p := by
  simp only [dist_angle h, InnerProductGeometry.angle_comm]

private theorem dist_pi_iff (h : IsRound B) (p q : Sphere n) :
    lengthDistance (sphereMetric B) p q = Real.pi ↔ q = -p := by
  constructor
  · intro hd
    apply Subtype.ext
    change q.val = -p.val
    have hc := dist_cos h p q
    rw [hd, Real.cos_pi] at hc
    have hs : ‖q.val + p.val‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_point, norm_point, real_inner_comm, ← hc]
      norm_num
    have hz : q.val + p.val = 0 := norm_eq_zero.mp (by nlinarith)
    exact eq_neg_of_add_eq_zero_left hz
  · rintro rfl
    rw [h.distance]
    change Real.arccos ⟪p.val, -p.val⟫ = Real.pi
    rw [inner_neg_right, dot_self, Real.arccos_neg_one]

private theorem circle_dot (p : Sphere n) {e : E (n + 1)}
    (he : e ∈ sphereTangentPlane p) (hne : ‖e‖ = 1) (s t : ℝ) :
    ⟪Real.cos s • p.val + Real.sin s • e,
      Real.cos t • p.val + Real.sin t • e⟫ = Real.cos (t - s) := by
  change ⟪p.val, e⟫ = 0 at he
  have he' : ⟪e, p.val⟫ = 0 := (real_inner_comm _ _).trans he
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    he, he', real_inner_self_eq_norm_sq, norm_point, hne, one_pow, mul_one, mul_zero,
    zero_add, add_zero, Real.cos_sub]

theorem segment_distance (h : IsRound B) (γ : ℝ → Phase B.manifold)
    (hγ : IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ)
    (s t : ℝ) (hst : |t - s| ≤ Real.pi) :
    lengthDistance (sphereMetric B) (γ s).1 (γ t).1 = |t - s| := by
  obtain ⟨he, hne, hf⟩ := h.geodesic_formula γ hγ
  rw [h.distance, sphereDot, hf s, hf t, circle_dot (γ 0).1 he hne]
  rw [← Real.cos_abs]
  exact Real.arccos_cos (abs_nonneg _) hst

private theorem radial_direction (h : IsRound B) (p q : Sphere n) {θ : ℝ}
    (hd : lengthDistance (sphereMetric B) p q = θ) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    let e := (Real.sin θ)⁻¹ • (q.val - Real.cos θ • p.val)
    e ∈ sphereTangentPlane p ∧ ‖e‖ = 1 ∧
      q.val = Real.cos θ • p.val + Real.sin θ • e := by
  dsimp only
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hc : ⟪p.val, q.val⟫ = Real.cos θ := by rw [← dist_cos h, hd]
  have hc' : ⟪q.val, p.val⟫ = Real.cos θ := (real_inner_comm _ _).trans hc
  constructor
  · change ⟪p.val, (Real.sin θ)⁻¹ • (q.val - Real.cos θ • p.val)⟫ = 0
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, dot_self,
      hc, mul_one, sub_self, mul_zero]
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    have hsq : ‖q.val - Real.cos θ • p.val‖ ^ 2 = (Real.sin θ) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_point, norm_point,
        mul_one, sq_abs, real_inner_smul_right, hc']
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hnorm : ‖q.val - Real.cos θ • p.val‖ = Real.sin θ := by
      nlinarith [norm_nonneg (q.val - Real.cos θ • p.val)]
    rw [hnorm, inv_mul_cancel₀ hs.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel

private theorem endpoint_direction (p q : Sphere n) {θ : ℝ} {e : E (n + 1)}
    (hs : Real.sin θ ≠ 0)
    (hf : q.val = Real.cos θ • p.val + Real.sin θ • e) :
    e = (Real.sin θ)⁻¹ • (q.val - Real.cos θ • p.val) := by
  have he : q.val - Real.cos θ • p.val = Real.sin θ • e := by rw [hf]; abel
  rw [he, smul_smul, inv_mul_cancel₀ hs, one_smul]

private theorem restrict_geodesic {γ : ℝ → Phase B.manifold}
    (hγ : IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ)
    (I : Set ℝ) : IsUnitSpeedGeodesicOn (sphereMetric B) B.connection I γ :=
  ⟨hγ.1, fun t _ => hγ.2.1 t (mem_univ _), fun t _ => hγ.2.2 t (mem_univ _)⟩

theorem minor_direction (h : IsRound B) (p q : Sphere n) :
    let θ := lengthDistance (sphereMetric B) p q
    0 < θ → θ < Real.pi → ∀ e : E (n + 1),
      (∃ γ : ℝ → Phase B.manifold,
        IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ ∧
        (γ 0).1 = p ∧ (γ θ).1 = q ∧
        B.ambientVector (γ 0).1 (γ 0).2 = e) ↔
      e = (Real.sin θ)⁻¹ • (q.val - Real.cos θ • p.val) := by
  intro θ h0 hπ e
  constructor
  · rintro ⟨γ, hγ, hp, hq, he⟩
    obtain ⟨_, _, hf⟩ := h.geodesic_formula γ hγ
    apply endpoint_direction p q (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
    simpa only [hp, hq, he] using hf θ
  · intro he
    obtain ⟨het, hne, hf⟩ := radial_direction h p q (show _ = θ from rfl) h0 hπ
    rw [← he] at het hne hf
    obtain ⟨v, γ, hv, hi, hγ, hg⟩ := h.geodesic_exists p e het hne
    exact ⟨γ, hγ, congrArg (fun w : Phase B.manifold => w.1) hi,
      Subtype.ext ((hg θ).trans hf.symm), by rw [hi]; exact hv⟩

theorem antipodal_direction (h : IsRound B) (p : Sphere n) (e : E (n + 1)) :
    (∃ γ : ℝ → Phase B.manifold,
      IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ ∧
      IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p (-p) Real.pi γ ∧
      B.ambientVector (γ 0).1 (γ 0).2 = e) ↔
    e ∈ sphereTangentPlane p ∧ ‖e‖ = 1 := by
  constructor
  · rintro ⟨γ, hγ, hs, he⟩
    obtain ⟨het, hne, _⟩ := h.geodesic_formula γ hγ
    rw [he, hs.2.1] at het
    exact ⟨het, he ▸ hne⟩
  · rintro ⟨he, hne⟩
    obtain ⟨v, γ, hv, hi, hγ, hf⟩ := h.geodesic_exists p e he hne
    refine ⟨γ, hγ, ⟨Real.pi_pos.le, congrArg (fun w : Phase B.manifold => w.1) hi,
      Subtype.ext ?_, restrict_geodesic hγ _, ((dist_pi_iff h p (-p)).mpr rfl).symm⟩, ?_⟩
    · change (γ Real.pi).1.val = -p.val
      simpa using hf Real.pi
    · rw [hi]
      exact hv

private theorem exists_unit_tangent (hn : 2 ≤ n) (p : Sphere n) :
    ∃ e : E (n + 1), e ∈ sphereTangentPlane p ∧ ‖e‖ = 1 := by
  have hp : p.val ≠ 0 := by
    intro hz
    have := norm_point p
    rw [hz, norm_zero] at this
    norm_num at this
  let W := (ℝ ∙ p.val)ᗮ
  let : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨by simp [E]⟩
  have hW : Module.finrank ℝ W = n := Submodule.finrank_orthogonal_span_singleton hp
  have : Nontrivial W := (Module.finrank_pos_iff (R := ℝ) (M := W)).mp (by rw [hW]; omega)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hv : (w : E (n + 1)) ≠ 0 := fun h => hw (Subtype.ext h)
  refine ⟨‖(w : E (n + 1))‖⁻¹ • w.val, ?_, ?_⟩
  · change ⟪p.val, ‖(w : E (n + 1))‖⁻¹ • w.val⟫ = 0
    rw [real_inner_smul_right, w.property _ (Submodule.mem_span_singleton_self _), mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem segment_exists (hn : 2 ≤ n) (h : IsRound B) (p q : Sphere n) :
    ∃ γ : ℝ → Phase B.manifold,
      IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ ∧
      IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p q
        (lengthDistance (sphereMetric B) p q) γ := by
  rcases (dist_nonneg h p q).eq_or_lt with hz | h0
  · have hpq := (dist_zero_iff h p q).mp hz.symm
    obtain ⟨e, he, hn⟩ := exists_unit_tangent hn p
    obtain ⟨v, γ, _, hi, hγ, _⟩ := h.geodesic_exists p e he hn
    have hp : (γ 0).1 = p := congrArg (fun w : Phase B.manifold => w.1) hi
    subst q
    rw [← hz]
    exact ⟨γ, hγ, le_rfl, hp, hp, restrict_geodesic hγ _, hz⟩
  · rcases (dist_le_pi h p q).lt_or_eq with hπ | hπ
    · obtain ⟨γ, hγ, hp, hq, _⟩ := (minor_direction h p q h0 hπ _).mpr rfl
      exact ⟨γ, hγ, h0.le, hp, hq, restrict_geodesic hγ _, rfl⟩
    · have hq := (dist_pi_iff h p q).mp hπ
      obtain ⟨e, he, hn⟩ := exists_unit_tangent hn p
      obtain ⟨γ, hγ, hs, _⟩ := (antipodal_direction h p e).mpr ⟨he, hn⟩
      rw [hπ, hq]
      exact ⟨γ, hγ, hs⟩


private theorem unit_pair_range (p : Sphere n) {e : E (n + 1)}
    (he : e ∈ sphereTangentPlane p) (hne : ‖e‖ = 1) (x : Sphere n) :
    x.val ∈ Submodule.span ℝ ({p.val, e} : Set (E (n + 1))) ↔
      ∃ t : ℝ, Real.cos t • p.val + Real.sin t • e = x.val := by
  rw [Submodule.mem_span_pair]
  refine ⟨?_, fun ⟨t, ht⟩ => ⟨Real.cos t, Real.sin t, ht⟩⟩
  rintro ⟨a, b, hx⟩
  change ⟪p.val, e⟫ = 0 at he
  have he' : ⟪e, p.val⟫ = 0 := (real_inner_comm _ _).trans he
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hh := dot_self x
    rw [← hx] at hh
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he, he', dot_self, show ⟪e, e⟫ = 1 by rw [real_inner_self_eq_norm_sq, hne, one_pow],
      mul_one, mul_zero, zero_add, add_zero] at hh
    simpa only [pow_two] using hh
  let z : ℂ := ⟨a, b⟩
  have hzsq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa only [z, pow_two] using hab
  have hz : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hz0 : z ≠ 0 := by
    intro hz0
    rw [hz0, norm_zero] at hz
    norm_num at hz
  refine ⟨z.arg, ?_⟩
  rw [Complex.cos_arg hz0, Complex.sin_arg, hz]
  simpa [z] using hx

private theorem span_unit_pair_finrank (p : Sphere n) {e : E (n + 1)}
    (he : e ∈ sphereTangentPlane p) (hne : ‖e‖ = 1) :
    Module.finrank ℝ (Submodule.span ℝ ({p.val, e} : Set (E (n + 1)))) = 2 := by
  let v : Fin 2 → E (n + 1) := ![p.val, e]
  change ⟪p.val, e⟫ = 0 at he
  have he' : ⟪e, p.val⟫ = 0 := (real_inner_comm _ _).trans he
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, he, he', hne]
  have hr : range v = {p.val, e} := Matrix.range_cons_cons_empty _ _ _
  rw [← hr, finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]

theorem geodesicLine_iff_plane (h : IsRound B) (L : Set (Sphere n)) :
    IsGeodesicLine (sphereMetric B) B.connection L ↔
      ∃ W : Submodule ℝ (E (n + 1)), Module.finrank ℝ W = 2 ∧
        L = {p | p.val ∈ W} := by
  have section_eq (γ : ℝ → Phase B.manifold) (p : Sphere n) (e : E (n + 1))
      (he : e ∈ sphereTangentPlane p) (hne : ‖e‖ = 1)
      (hf : ∀ t : ℝ, (γ t).1.val = Real.cos t • p.val + Real.sin t • e) :
      range (fun t => (γ t).1) = {x | x.val ∈ Submodule.span ℝ ({p.val, e} : Set (E (n + 1)))} := by
    ext x
    simp only [mem_range, mem_ofPred_eq, unit_pair_range p he hne x]
    exact exists_congr (fun t => by rw [← hf]; exact Subtype.ext_iff)
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨he, hne, hf⟩ := h.geodesic_formula γ hγ
    exact ⟨_, span_unit_pair_finrank _ he hne, section_eq γ _ _ he hne hf⟩
  · rintro ⟨W, hW, rfl⟩
    let b : OrthonormalBasis (Fin 2) ℝ W :=
      (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
    let p : Sphere n := ⟨(b 0).val, by
      change dist (b 0).val 0 = 1
      rw [dist_zero_right]
      exact b.orthonormal.1 0⟩
    let e : E (n + 1) := (b 1).val
    have he : e ∈ sphereTangentPlane p := by
      change inner ℝ (b 0) (b 1) = 0
      exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
    have hne : ‖e‖ = 1 := b.orthonormal.1 1
    have hspan : Submodule.span ℝ ({p.val, e} : Set (E (n + 1))) = W := by
      apply le_antisymm
      · rw [Submodule.span_le]
        exact Set.insert_subset_iff.mpr ⟨(b 0).property, Set.singleton_subset_iff.mpr (b 1).property⟩
      · intro x hx
        have hb := b.sum_repr (⟨x, hx⟩ : W)
        rw [Fin.sum_univ_two] at hb
        exact Submodule.mem_span_pair.mpr ⟨_, _,
          congrArg (fun w : W => w.val) hb⟩
    obtain ⟨_, γ, _, _, hγ, hf⟩ := h.geodesic_exists p e he hne
    exact ⟨γ, hγ, by rw [section_eq γ p e he hne hf, hspan]⟩


private theorem path_subarc (h : IsRound B) {a b : ℝ}
    (c : PiecewiseC1Curve B.manifold a b)
    (hc : length (sphereMetric B) c = lengthDistance (sphereMetric B) (c a) (c b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (∫ x in s..t, speed (sphereMetric B) c x) =
      lengthDistance (sphereMetric B) (c s) (c t) := by
  let g := sphereMetric B
  let f := speed g c
  let d := lengthDistance g
  have bound {l r : ℝ} (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b) :
      d (c l) (c r) ≤ ∫ x in l..r, f x :=
    P202.Geometry.CompleteExponentialMinimizers.lengthDistance_le_length g
      (P202.Geometry.PiecewiseCurves.restrict c l r hal hlr hrb)
  have integ {l r : ℝ} (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b) :
      IntervalIntegrable f MeasureTheory.volume l r :=
    P202.Geometry.PiecewiseCurves.speed_integrable g
      (P202.Geometry.PiecewiseCurves.restrict c l r hal hlr hrb)
  have hab := intervalIntegral.integral_add_adjacent_intervals
    (integ le_rfl hs.1 hs.2) (integ hs.1 hst ht.2)
  have hbt := intervalIntegral.integral_add_adjacent_intervals
    ((integ le_rfl hs.1 hs.2).trans (integ hs.1 hst ht.2)) (integ ht.1 ht.2 le_rfl)
  change (∫ x in a..b, f x) = d (c a) (c b) at hc
  change (∫ x in s..t, f x) = d (c s) (c t)
  have H := dist_triangle h (c a) (c s) (c b)
  have H' := dist_triangle h (c s) (c t) (c b)
  linarith [bound le_rfl hs.1 hs.2, bound hs.1 hst ht.2, bound ht.1 ht.2 le_rfl]

private theorem circle_position_of_distances (h : IsRound B)
    (γ : ℝ → Phase B.manifold)
    (hγ : IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ)
    (x : Sphere n) {r u : ℝ} (hu : 0 < u) (huπ : u < Real.pi)
    (hr : lengthDistance (sphereMetric B) (γ 0).1 x = r)
    (hx : lengthDistance (sphereMetric B) x (γ u).1 = |u - r|) :
    x = (γ r).1 := by
  obtain ⟨_, _, hf⟩ := h.geodesic_formula γ hγ
  let p := (γ 0).1
  let e := B.ambientVector p (γ 0).2
  have hp : ⟪x.val, p.val⟫ = Real.cos r := by
    rw [real_inner_comm, ← dist_cos h, hr]
  have hq := (dist_cos h x (γ u).1).symm
  rw [hx, Real.cos_abs, hf u, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hp, Real.cos_sub] at hq
  have hs : Real.sin u ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hu huπ).ne'
  have he : ⟪x.val, e⟫ = Real.sin r := by
    apply mul_left_cancel₀ hs
    change Real.cos u * Real.cos r + Real.sin u * ⟪x.val, e⟫ =
      Real.cos u * Real.cos r + Real.sin u * Real.sin r at hq
    linarith
  have hdot : ⟪x.val, (γ r).1.val⟫ = 1 := by
    rw [hf r, inner_add_right, real_inner_smul_right, real_inner_smul_right, hp, he]
    nlinarith [Real.sin_sq_add_cos_sq r]
  apply Subtype.ext
  have hh : ‖x.val - (γ r).1.val‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_point, norm_point, hdot]
    norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem minimizing_path_arc (hn : 2 ≤ n) (h : IsRound B) {a b : ℝ}
    (c : PiecewiseC1Curve B.manifold a b)
    (hc : length (sphereMetric B) c = lengthDistance (sphereMetric B) (c a) (c b)) :
    IsMinimizingArc (sphereMetric B) B.connection (c a) (c b) a b c ∧
      ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
        (∫ x in s..t, speed (sphereMetric B) c x) =
          lengthDistance (sphereMetric B) (c s) (c t) := by
  let g := sphereMetric B
  let d := lengthDistance g
  let f := speed g c
  let θ := d (c a) (c b)
  let φ : ℝ → ℝ := fun t => ∫ x in a..t, f x
  have ha := left_mem_Icc.mpr c.ordered
  have hb := right_mem_Icc.mpr c.ordered
  have hsub := @path_subarc n A B h a b c hc
  have hmetric {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      d (c s) (c t) = φ t - φ s := by
    change lengthDistance (sphereMetric B) (c s) (c t) = _
    rw [← hsub hs ht hst]
    have integ {l r : ℝ} (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b) :
        IntervalIntegrable f MeasureTheory.volume l r :=
      P202.Geometry.PiecewiseCurves.speed_integrable g
        (P202.Geometry.PiecewiseCurves.restrict c l r hal hlr hrb)
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (integ le_rfl hs.1 hs.2) (integ hs.1 hst ht.2)
    change φ s + (∫ x in s..t, f x) = φ t at hh
    linarith
  have hφa : φ a = 0 := intervalIntegral.integral_same
  have hφb : φ b = θ := hc
  have hcont : ContinuousOn φ (Icc a b) := by
    have hInt := P202.Geometry.PiecewiseCurves.speed_integrable g c
    simpa only [uIcc_of_le c.ordered] using
      (intervalIntegral.continuousOn_primitive_interval' hInt left_mem_uIcc)
  have hmono : MonotoneOn φ (Icc a b) := by
    intro s hs t ht hst
    linarith [dist_nonneg h (c s) (c t), hmetric hs ht hst]
  have hmaps : MapsTo φ (Icc a b) (Icc 0 θ) := by
    intro t ht
    exact ⟨hφa ▸ hmono ha ht ht.1, hφb ▸ hmono ht hb ht.2⟩
  have hsurj : SurjOn φ (Icc a b) (Icc 0 θ) := by
    rw [← hφa, ← hφb]
    exact intermediate_value_Icc c.ordered hcont
  have hθ : θ ≤ Real.pi := dist_le_pi h _ _
  obtain ⟨γ, hγ, hg, hmid⟩ :
      ∃ γ : ℝ → Phase B.manifold,
        IsCompleteUnitSpeedGeodesic g B.connection γ ∧
        IsUnitSpeedMinimizingSegment g B.connection (c a) (c b) θ γ ∧
        (θ = Real.pi → ∃ m ∈ Icc a b, φ m = θ / 2 ∧ c m = (γ (θ / 2)).1) := by
    by_cases hpi : θ = Real.pi
    · have hhalf : θ / 2 ∈ Icc 0 θ := by rw [hpi]; constructor <;> linarith [Real.pi_pos]
      obtain ⟨m, hm, hφm⟩ := hsurj hhalf
      have hdm : d (c a) (c m) = θ / 2 := by
        rw [hmetric ha hm hm.1, hφa, sub_zero, hφm]
      have he : (c m).val ∈ sphereTangentPlane (c a) := by
        change ⟪(c a).val, (c m).val⟫ = 0
        rw [← dist_cos h]
        change Real.cos (d (c a) (c m)) = 0
        rw [hdm, hpi, Real.cos_pi_div_two]
      obtain ⟨γ, hγ, hs, hdir⟩ := (antipodal_direction h (c a) (c m).val).mpr
        ⟨he, norm_point (c m)⟩
      have hq : c b = -(c a) := (dist_pi_iff h _ _).mp hpi
      refine ⟨γ, hγ, ?_, fun _ => ⟨m, hm, hφm, Subtype.ext ?_⟩⟩
      · rw [hpi, hq]
        exact hs
      · obtain ⟨_, _, hf⟩ := h.geodesic_formula γ hγ
        rw [hpi, hf, hdir, Real.cos_pi_div_two, Real.sin_pi_div_two,
          zero_smul, one_smul, zero_add]
    · obtain ⟨γ, hγ, hg⟩ := segment_exists hn h (c a) (c b)
      exact ⟨γ, hγ, hg, fun hc => (hpi hc).elim⟩
  refine ⟨⟨c.ordered, θ, γ, hg, φ, hcont, hmono, hmaps, hsurj, ?_⟩, @hsub⟩
  intro t ht
  change c t = (γ (φ t)).1
  have hr : d (γ 0).1 (c t) = φ t := by
    rw [hg.2.1, hmetric ha ht ht.1, hφa, sub_zero]
  rcases (dist_nonneg h (c a) (c b)).eq_or_lt with hz | hpos
  · have hzero : φ t = 0 := le_antisymm ((hmaps ht).2.trans hz.symm.le) (hmaps ht).1
    rw [hzero] at hr ⊢
    exact ((dist_zero_iff h _ _).mp hr).symm
  rcases hθ.lt_or_eq with hlt | hpi
  · apply circle_position_of_distances h γ hγ (c t) hpos hlt hr
    rw [hg.2.2.1]
    change d (c t) (c b) = |θ - φ t|
    rw [hmetric ht hb ht.2, hφb, abs_of_nonneg (sub_nonneg.mpr (hmaps ht).2)]
  · obtain ⟨m, hm, hφm, hme⟩ := hmid hpi
    apply circle_position_of_distances h γ hγ (c t) (show 0 < θ / 2 by linarith)
      (show θ / 2 < Real.pi by rw [hpi]; linarith [Real.pi_pos]) hr
    rw [← hme, ← hφm]
    change d (c t) (c m) = _
    rcases le_total t m with htm | hmt
    · rw [hmetric ht hm htm, abs_of_nonneg (sub_nonneg.mpr (hmono ht hm htm))]
    · change lengthDistance (sphereMetric B) (c t) (c m) = _
      rw [dist_comm h (c t) (c m)]
      change d (c m) (c t) = _
      rw [hmetric hm ht hmt,
        abs_of_nonpos (sub_nonpos.mpr (hmono hm ht hmt))]
      ring


open SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData
open scoped Topology

private theorem phase_continuous {I : Set ℝ} {γ : ℝ → Phase B.manifold}
    (hγ : IsGeodesicOn B.manifold B.connection I γ) {t : ℝ} (ht : t ∈ I) :
    ContinuousAt γ t := by
  obtain ⟨chart, hc, hp⟩ := B.manifold.smoothStructure.property.1.1 (γ t).1
  let idx : SmoothManifolds.BundleOperationsData.TangentIndex B.manifold := ⟨chart, hc⟩
  have hpB : (γ t).1 ∈ (tangentBundle B.manifold).baseSet idx := by
    rw [(tangentRealization B.manifold).baseSet idx]
    exact hp
  obtain ⟨hx, hv⟩ := P202.Geometry.GeodesicIVP.geodesic_coordinate_equation B.connection hγ ht idx hpB
  exact P202.Geometry.GeodesicIVP.phase_continuousAt idx γ t hp
    (by simpa only [continuousWithinAt_univ] using (hγ t ht).1.1) hx hv

private theorem complete_through (h : IsRound B) (w : Phase B.manifold)
    (hw : pairing (sphereMetric B) w.1 w.2 w.2 = 1) :
    ∃ η : ℝ → Phase B.manifold,
      IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection η ∧ η 0 = w := by
  have hnorm : tangentNorm B.metric w.1 w.2 = 1 := by
    change Real.sqrt (pairing (sphereMetric B) w.1 w.2 w.2) = 1
    rw [hw, Real.sqrt_one]
  rw [P202.Geometry.EuclideanSphericalModels.spherical_model_norm] at hnorm
  have ht : B.ambientVector w.1 w.2 ∈ sphereTangentPlane w.1 :=
    P202.Geometry.EuclideanSphericalModels.spherical_model_tangent B w.1 w.2
  obtain ⟨v, η, hv, hi, hη, _⟩ := h.geodesic_exists w.1 _ ht hnorm
  have hvw : v = w.2 :=
    P202.Geometry.EuclideanSphericalModels.ambientLinear_injective B w.1 hv
  exact ⟨η, hη, by rw [hi, hvw]⟩

private theorem translate_geodesic {η : ℝ → Phase B.manifold}
    (hη : IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection η) (s : ℝ) :
    IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection
      (affineCurve B.manifold η 1 s) := by
  refine ⟨hη.1, ?_, ?_⟩
  · simpa [affineDomain] using
      (P202.Geometry.GeodesicIVP.affine_geodesic B.manifold B.connection univ η 1 s hη.2.1)
  · intro t _
    change pairing (sphereMetric B) (η (1 * t + s)).1
      (1 • (η (1 * t + s)).2) (1 • (η (1 * t + s)).2) = 1
    rw [one_smul]
    exact hη.2.2 _ (mem_univ _)

theorem segment_extends (h : IsRound B) (p q : Sphere n) (L : ℝ)
    (γ : ℝ → Phase B.manifold)
    (hs : IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p q L γ) :
    ∃ η : ℝ → Phase B.manifold,
      IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection η ∧
      EqOn γ η (Icc 0 L) := by
  have hu := hs.2.2.2.1
  rcases hs.1.eq_or_lt with hz | hL
  · subst L
    obtain ⟨η, hη, he⟩ := complete_through h (γ 0) (hu.2.2 0 ⟨le_rfl, le_rfl⟩)
    exact ⟨η, hη, by simpa [Icc_self, eqOn_singleton] using he.symm⟩
  · let m := L / 2
    have hm : m ∈ Ioo 0 L := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    obtain ⟨η, hη, hη0⟩ := complete_through h (γ m) (hu.2.2 m (Ioo_subset_Icc_self hm))
    let ξ : ℝ → Phase B.manifold := affineCurve B.manifold η 1 (-m)
    have hξ := translate_geodesic hη (-m)
    let I : D13Unified.OpenTimeInterval :=
      ⟨⟨Ioo 0 L, ⟨m, hm⟩, ordConnected_Ioo⟩, isOpen_Ioo⟩
    have hstart : γ m = ξ m := by
      dsimp [ξ, affineCurve]
      simpa using hη0.symm
    have heq : EqOn γ ξ (Ioo 0 L) := by
      intro t ht
      exact P202.Geometry.GeodesicIVP.overlap_unique B.manifold B.connection
        I D13Unified.OpenTimeInterval.whole γ ξ
        (fun s hs => hu.2.1 s (Ioo_subset_Icc_self hs)) hξ.2.1
        m ⟨hm, mem_univ _⟩ hstart ⟨ht, mem_univ _⟩
    refine ⟨ξ, hξ, fun t ht => ?_⟩
    let : T2Space (Phase B.manifold) :=
      (phaseManifold B.manifold).topologicalManifold.hausdorff
    have hcl : t ∈ closure (Ioo 0 L) := by rwa [closure_Ioo hL.ne]
    let := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact tendsto_nhds_unique_of_eventuallyEq
      (phase_continuous hu.2.1 ht).continuousWithinAt
      (phase_continuous hξ.2.1 (mem_univ t)).continuousWithinAt
      (eventually_mem_nhdsWithin.mono heq)


theorem minor_segments_unique (h : IsRound B) (p q : Sphere n)
    (hpq : p ≠ q) (hanti : q ≠ -p) (s t : ℝ) (γ η : ℝ → Phase B.manifold)
    (hγ : IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p q s γ)
    (hη : IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p q t η) :
    s = t ∧ EqOn γ η (Icc 0 s) := by
  have hs := hγ.2.2.2.2
  have ht := hη.2.2.2.2
  subst s
  subst t
  obtain ⟨Γ, hΓ, hΓeq⟩ := segment_extends h p q _ γ hγ
  obtain ⟨Η, hΗ, hΗeq⟩ := segment_extends h p q _ η hη
  let θ := lengthDistance (sphereMetric B) p q
  have hnonneg := dist_nonneg h p q
  have hpos : 0 < θ := hnonneg.lt_of_ne (Ne.symm (mt (dist_zero_iff h p q).mp hpq))
  have hlt : θ < Real.pi := (dist_le_pi h p q).lt_of_ne (mt (dist_pi_iff h p q).mp hanti)
  have hinit : 0 ∈ Icc 0 θ := ⟨le_rfl, hnonneg⟩
  have hlast : θ ∈ Icc 0 θ := ⟨hnonneg, le_rfl⟩
  have startΓ : (Γ 0).1 = p := by rw [← hΓeq hinit, hγ.2.1]
  have endΓ : (Γ θ).1 = q := by rw [← hΓeq hlast, hγ.2.2.1]
  have startΗ : (Η 0).1 = p := by rw [← hΗeq hinit, hη.2.1]
  have endΗ : (Η θ).1 = q := by rw [← hΗeq hlast, hη.2.2.1]
  have heΓ := (minor_direction h p q hpos hlt _).mp ⟨Γ, hΓ, startΓ, endΓ, rfl⟩
  have heΗ := (minor_direction h p q hpos hlt _).mp ⟨Η, hΗ, startΗ, endΗ, rfl⟩
  have hstart : Γ 0 = Η 0 :=
    P202.Geometry.EuclideanSphericalModels.ambientPhase_injective B
      (Prod.ext (congrArg Subtype.val (startΓ.trans startΗ.symm)) (heΓ.trans heΗ.symm))
  let I := D13Unified.OpenTimeInterval.whole
  have hEq := P202.Geometry.GeodesicIVP.overlap_unique B.manifold B.connection
    I I Γ Η hΓ.2.1 hΗ.2.1 0 ⟨mem_univ _, mem_univ _⟩ hstart
  exact ⟨rfl, fun u hu => (hΓeq hu).trans
    ((hEq ⟨mem_univ u, mem_univ u⟩).trans (hΗeq hu).symm)⟩

theorem antipodal_plane_directions (h : IsRound B) (W : Submodule ℝ (E (n + 1)))
    (p : Sphere n) (hW : Module.finrank ℝ W = 2) (hp : p.val ∈ W) :
    ∃ e : E (n + 1), e ≠ -e ∧ ∀ v : E (n + 1),
      (∃ γ : ℝ → Phase B.manifold,
        IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ ∧
        IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p (-p) Real.pi γ ∧
        (∀ t ∈ Icc 0 Real.pi, (γ t).1.val ∈ W) ∧
        B.ambientVector (γ 0).1 (γ 0).2 = v) ↔
      v = e ∨ v = -e := by
  obtain ⟨η, hη, hηrange⟩ := (geodesicLine_iff_plane h {x | x.val ∈ W}).mpr ⟨W, hW, rfl⟩
  obtain ⟨s, hs⟩ : p ∈ range (fun t => (η t).1) := hηrange ▸ hp
  let γ := affineCurve B.manifold η 1 s
  have hγ := translate_geodesic hη s
  have hγp : (γ 0).1 = p := by simpa [γ, affineCurve] using hs
  have hγW (t : ℝ) : (γ t).1.val ∈ W := by
    have hh : (η (1 * t + s)).1 ∈ range (fun u => (η u).1) := mem_range_self _
    rw [← hηrange] at hh
    exact hh
  obtain ⟨he, hne, hf⟩ := h.geodesic_formula γ hγ
  let e := B.ambientVector (γ 0).1 (γ 0).2
  have hmid : (γ (Real.pi / 2)).1.val = e := by
    rw [hf, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
  have heW : e ∈ W := hmid ▸ hγW _
  have heT : e ∈ sphereTangentPlane p := by rwa [← hγp]
  have hspan : Submodule.span ℝ ({p.val, e} : Set (E (n + 1))) = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (insert_subset_iff.mpr ⟨hp, singleton_subset_iff.mpr heW⟩)
    · rw [span_unit_pair_finrank p heT hne, hW]
  refine ⟨e, ?_, fun v => ⟨?_, ?_⟩⟩
  · intro heq
    have hinner := congrArg (fun w : E (n + 1) => ⟪e, w⟫) heq
    change ‖e‖ = 1 at hne
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hne] at hinner
    norm_num at hinner
  · rintro ⟨ξ, hξ, hseg, hξW, hv⟩
    have hpξ := hseg.2.1
    obtain ⟨hvt, hvn, hformula⟩ := h.geodesic_formula ξ hξ
    have hvW : v ∈ W := by
      have hmem := hξW (Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rwa [hformula, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul,
        zero_add, hv] at hmem
    rw [← hspan] at hvW
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hvW
    have hvorth : ⟪p.val, v⟫ = 0 := by
      change ⟪(ξ 0).1.val, B.ambientVector (ξ 0).1 (ξ 0).2⟫ = 0 at hvt
      rwa [hv, hpξ] at hvt
    have ha : a = 0 := by
      rw [← hab, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        dot_self, show ⟪p.val, e⟫ = 0 from heT, mul_one, mul_zero, add_zero] at hvorth
      exact hvorth
    simp only [ha, zero_smul, zero_add] at hab
    have hvn' : ‖v‖ = 1 := hv ▸ hvn
    have hb : |b| = 1 := by
      rw [← hab, norm_smul, Real.norm_eq_abs, hne, mul_one] at hvn'
      exact hvn'
    rcases abs_choice b with hb' | hb'
    · left
      rw [hb] at hb'
      rw [← hab, ← hb', one_smul]
    · right
      rw [hb] at hb'
      have : b = -1 := by linarith
      rw [← hab, this, neg_smul, one_smul]
  · intro hv
    have hdata : v ∈ sphereTangentPlane p ∧ ‖v‖ = 1 ∧ v ∈ W := by
      rcases hv with rfl | rfl
      · exact ⟨heT, hne, heW⟩
      · exact ⟨(show ⟪p.val, -e⟫ = 0 by rw [inner_neg_right, show ⟪p.val, e⟫ = 0 from heT, neg_zero]),
          by rwa [norm_neg], W.neg_mem heW⟩
    obtain ⟨ξ, hξ, hseg, hv⟩ := (antipodal_direction h p v).mpr ⟨hdata.1, hdata.2.1⟩
    obtain ⟨_, _, hformula⟩ := h.geodesic_formula ξ hξ
    refine ⟨ξ, hξ, hseg, fun t _ => ?_, hv⟩
    rw [hformula, hv, hseg.2.1]
    exact W.add_mem (W.smul_mem _ hp) (W.smul_mem _ hdata.2.2)

end JointGeometry.RoundMinimizers
