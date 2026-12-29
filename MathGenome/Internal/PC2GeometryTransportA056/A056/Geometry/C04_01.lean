import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBodies
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GNearest
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

open scoped NNReal Pointwise RealInnerProductSpace Topology
open Metric Filter
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem support_max (K : ConvexBody V) (u : V) :
    IsGreatest ((fun x : V => ⟪x, u⟫) '' (K : Set V)) (bodySupport K u) := by
  have hc := K.isCompact.image (show Continuous (fun x : V => ⟪x, u⟫) from
    continuous_id.inner continuous_const)
  exact ⟨hc.sSup_mem (K.nonempty.image _), fun _ h => le_csSup hc.bddAbove h⟩

theorem inner_le_bodySupport {K : ConvexBody V} {x : V} (hx : x ∈ K) (u : V) :
    ⟪x, u⟫ ≤ bodySupport K u :=
  (support_max K u).2 ⟨x, hx, rfl⟩

theorem support_lipschitz (K : ConvexBody V) (R : ℝ) (h : ∀ x ∈ K, ‖x‖ ≤ R)
    (u v : V) : |bodySupport K u - bodySupport K v| ≤ R * ‖u - v‖ := by
  have aux (a b : V) : bodySupport K a - bodySupport K b ≤ R * ‖a - b‖ := by
    obtain ⟨x, hx, he⟩ := (support_max K a).1
    change ⟪x,a⟫ = _ at he
    rw [← he]
    exact (sub_le_sub_left (inner_le_bodySupport hx b) _).trans (by
      rw [← inner_sub_right]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)))
  exact abs_sub_le_iff.mpr ⟨aux u v, by rw [norm_sub_rev]; exact aux v u⟩


theorem body_le_iff_unit_support (K L : ConvexBody V) :
    K ≤ L ↔ ∀ u : V, ‖u‖ = 1 → bodySupport K u ≤ bodySupport L u := by
  constructor
  · intro h u _
    obtain ⟨x, hx, he⟩ := (support_max K u).1
    exact he.ge.trans (inner_le_bodySupport (K := L) (h hx) u)
  intro h z hz
  by_contra hn
  obtain ⟨p, ⟨hp, hm⟩, _⟩ := existsUnique_nearest L.nonempty L.isClosed L.convex z
  obtain ⟨hg, gap, pos⟩ := nearest_gap L.convex hn hp hm
  have hnz : z - p ≠ 0 := sub_ne_zero.mpr (fun e => hn (e.symm ▸ hp))
  let u := ‖z - p‖⁻¹ • (z - p)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnz)]
  obtain ⟨y, hy, he⟩ := (support_max L u).1
  have q := (inner_le_bodySupport (K := K) hz u).trans (h u hu)
  change ⟪y,u⟫ = _ at he
  rw [← he, real_inner_comm u z, real_inner_comm u y] at q
  simp only [u, real_inner_smul_left] at q
  have q' := le_of_mul_le_mul_left q (inv_pos.mpr (norm_pos_iff.mpr hnz))
  rw [hg.csSup_eq] at gap
  exact (not_lt_of_ge (q'.trans (hg.2 ⟨y, hy, rfl⟩))) (sub_pos.mp (gap.symm ▸ pos : 0 < ⟪z-p,z⟫ - ⟪z-p,p⟫))

theorem le_iff_support (K L : ConvexBody V) :
    K ≤ L ↔ ∀ u, bodySupport K u ≤ bodySupport L u := by
  refine ⟨fun h u => ?_, fun h => (body_le_iff_unit_support K L).mpr fun u _ => h u⟩
  obtain ⟨x, hx, he⟩ := (support_max K u).1
  exact he.ge.trans (inner_le_bodySupport (K := L) (h hx) u)

theorem support_add (K L : ConvexBody V) (u : V) :
    bodySupport (K + L) u = bodySupport K u + bodySupport L u := by
  apply le_antisymm
  · obtain ⟨z, hz, he⟩ := (support_max (K + L) u).1
    rw [ConvexBody.coe_add] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    dsimp only at he
    rw [← he, inner_add_left]
    exact add_le_add (inner_le_bodySupport hx u) (inner_le_bodySupport hy u)
  · obtain ⟨x,hx,ex⟩ := (support_max K u).1
    obtain ⟨y,hy,ey⟩ := (support_max L u).1
    rw [← ex, ← ey, ← inner_add_left]
    exact inner_le_bodySupport (K := K + L) (Set.add_mem_add hx hy) u

theorem support_smul (K : ConvexBody V) (a : ℝ) (ha : 0 ≤ a) (u : V) :
    bodySupport (a • K) u = a * bodySupport K u := by
  apply le_antisymm
  · obtain ⟨z,hz,he⟩ := (support_max (a • K) u).1
    rw [ConvexBody.coe_smul] at hz
    obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp hz
    dsimp only at he
    rw [← he, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (inner_le_bodySupport hx u) ha
  · obtain ⟨x,hx,ex⟩ := (support_max K u).1
    rw [← ex, ← real_inner_smul_left]
    exact inner_le_bodySupport (K := a • K) (Set.smul_mem_smul_set hx) u

theorem support_combination (K L : ConvexBody V) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (u : V) :
    bodySupport (a • K + b • L) u = a * bodySupport K u + b * bodySupport L u := by
  rw [support_add, support_smul K a ha, support_smul L b hb]

theorem dist_le_iff_parallel (K L : ConvexBody V) (r : ℝ) (hr : 0 ≤ r) :
    dist K L ≤ r ↔ K ≤ L + r • unitBody V ∧ L ≤ K + r • unitBody V := by
  have aux (A B : ConvexBody V) :
      A ≤ B + r • unitBody V ↔ ∀ x ∈ A, infEDist x (B : Set V) ≤ ENNReal.ofReal r := by
    change (A : Set V) ⊆ ((B + r • unitBody V : ConvexBody V) : Set V) ↔ _
    rw [ConvexBody.coe_add, ConvexBody.coe_smul, show (unitBody V : Set V) = closedBall 0 1 from rfl,
      smul_unitClosedBall, Real.norm_of_nonneg hr, B.isCompact.add_closedBall_zero hr]
    rfl
  rw [aux, aux, ← ENNReal.ofReal_le_ofReal_iff hr, ← edist_dist, ← ConvexBody.hausdorffEDist_coe]
  simp only [hausdorffEDist_def, sup_le_iff, iSup_le_iff]

  rfl

theorem support_unitBody (u : V) (hu : ‖u‖ = 1) : bodySupport (unitBody V) u = 1 := by
  apply le_antisymm
  · obtain ⟨x,hx,he⟩ := (support_max (unitBody V) u).1
    change x ∈ closedBall (0 : V) 1 at hx
    rw [mem_closedBall, dist_zero_right] at hx
    exact he.ge.trans ((real_inner_le_norm x u).trans (by simpa [hu] using hx))
  · have hm : u ∈ unitBody V := by
      change u ∈ closedBall (0 : V) 1
      simp [hu]
    simpa [real_inner_self_eq_norm_sq, hu] using inner_le_bodySupport hm u

theorem dist_le_iff_support (K L : ConvexBody V) (r : ℝ) (hr : 0 ≤ r) :
    dist K L ≤ r ↔ ∀ u : V, ‖u‖ = 1 → |bodySupport K u - bodySupport L u| ≤ r := by
  rw [dist_le_iff_parallel K L r hr, body_le_iff_unit_support, body_le_iff_unit_support]
  have e (A : ConvexBody V) (u : V) (hu : ‖u‖ = 1) :
      bodySupport (A + r • unitBody V) u = bodySupport A u + r := by
    rw [support_add, support_smul _ _ hr, support_unitBody u hu, mul_one]
  constructor
  · rintro ⟨h,g⟩ u hu
    have a := h u hu
    have b := g u hu
    rw [e _ _ hu] at a b
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · intro h
    constructor <;> intro u hu <;> rw [e _ _ hu] <;>
      have hh := abs_sub_le_iff.mp (h u hu) <;> linarith

theorem continuous_bodySupport (K : ConvexBody V) : Continuous (bodySupport K) := by
  obtain ⟨R,hR,h⟩ := K.isBounded.exists_pos_norm_le
  refine (show LipschitzWith ⟨R,hR.le⟩ (bodySupport K) from
    LipschitzWith.of_dist_le_mul fun u v => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact support_lipschitz K R h u v

theorem dist_support_max (K L : ConvexBody V) (hd : 0 < Module.finrank ℝ V) :
    IsGreatest ((fun u => |bodySupport K u - bodySupport L u|) '' {u : V | ‖u‖ = 1}) (dist K L) := by
  letI : Nontrivial V := Module.finrank_pos_iff.mp hd
  have e : {u : V | ‖u‖ = 1} = sphere (0 : V) 1 := by ext; simp
  have hc := ((continuous_bodySupport K).sub (continuous_bodySupport L)).abs
  obtain ⟨u,hu,hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  rw [← e] at hu hmax
  have h := (dist_le_iff_support K L _ dist_nonneg).mp le_rfl
  refine ⟨⟨u, hu, le_antisymm (h u hu) ?_⟩, ?_⟩
  · exact (dist_le_iff_support K L _ (abs_nonneg _)).mpr fun v hv => hmax hv
  · rintro _ ⟨v,hv,rfl⟩
    exact h v hv

theorem dist_dimension_zero (K L : ConvexBody V) (hd : Module.finrank ℝ V = 0) :
    (K : Set V) = {0} ∧ dist K L = 0 := by
  letI : Subsingleton V := Module.finrank_zero_iff.mp hd
  have e (A : ConvexBody V) : (A : Set V) = {0} := by
    obtain ⟨x,hx⟩ := A.nonempty
    ext y
    exact ⟨fun _ => Subsingleton.elim y 0, fun _ => (Subsingleton.elim x y) ▸ hx⟩
  exact ⟨e K, dist_eq_zero.mpr (ConvexBody.ext ((e K).trans (e L).symm))⟩


theorem continuous_body_add :
    Continuous (fun p : ConvexBody V × ConvexBody V => p.1 + p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let g := fun q : ConvexBody V × ConvexBody V => dist q.1 p.1 + dist q.2 p.2
  have hg : Continuous g := (continuous_fst.dist continuous_const).add
    (continuous_snd.dist continuous_const)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (g := g) ?_ ?_
  · intro q
    apply (dist_le_iff_support _ _ _ (add_nonneg dist_nonneg dist_nonneg)).mpr
    intro u hu
    dsimp only [g]
    rw [support_add, support_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add
      ((dist_le_iff_support q.1 p.1 _ dist_nonneg).mp le_rfl u hu)
      ((dist_le_iff_support q.2 p.2 _ dist_nonneg).mp le_rfl u hu))
  · simpa [g] using hg.tendsto p

theorem continuous_body_smul :
    Continuous (fun p : ℝ≥0 × ConvexBody V => (p.1 : ℝ) • p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨R,hR,h⟩ := p.2.isBounded.exists_pos_norm_le
  let g := fun q : ℝ≥0 × ConvexBody V =>
    (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * R
  have hg : Continuous g := by unfold g; fun_prop
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (g := g) ?_ ?_
  · intro q
    apply (dist_le_iff_support _ _ (g q) (by unfold g; positivity)).mpr
    intro u hu
    have hb : |bodySupport p.2 u| ≤ R := by
      obtain ⟨x,hx,he⟩ := (support_max p.2 u).1
      rw [← he]
      exact (abs_real_inner_le_norm x u).trans (by simpa [hu] using h x hx)
    have hd := (dist_le_iff_support q.2 p.2 _ dist_nonneg).mp le_rfl u hu
    dsimp only [g]
    rw [support_smul q.2 (q.1 : ℝ) q.1.coe_nonneg, support_smul p.2 (p.1 : ℝ) p.1.coe_nonneg,
      show (q.1 : ℝ) * bodySupport q.2 u - (p.1 : ℝ) * bodySupport p.2 u =
        (q.1 : ℝ) * (bodySupport q.2 u - bodySupport p.2 u) +
          ((q.1 : ℝ) - p.1) * bodySupport p.2 u by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg q.1.coe_nonneg]
    exact add_le_add (mul_le_mul_of_nonneg_left hd q.1.coe_nonneg)
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  · simpa [g] using hg.tendsto p

end A056.Geometry
