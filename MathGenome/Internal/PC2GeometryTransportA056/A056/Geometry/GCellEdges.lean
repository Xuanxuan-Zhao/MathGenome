import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCellEdges
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GCellTiling
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

open Filter Topology Set
open scoped RealInnerProductSpace
namespace A056.Geometry.GCellEdges
open GLattice GCellTiling
variable (B : E 2 ≃ₗ[ℝ] E 2)

private theorem plane_dim : affineDim (voronoiCell (lattice B)) = 2 := by
  obtain ⟨_, _, hc, hi⟩ := shape B
  have h := affineSpan_eq_top_of_nonempty_interior
    (s := voronoiCell (lattice B)) (by rw [hc.convexHull_eq]; exact ⟨0, hi⟩)
  rw [affineDim, h, AffineSubspace.direction_top, finrank_top]
  simp [E]

variable {B} {F : Set (E 2)} {x v : E 2}

private theorem active_exists (hf : IsEdge (voronoiCell (lattice B)) F) (hx : x ∈ F) :
    ∃ v ∈ lattice B, v ≠ 0 ∧ ⟪v, x⟫ = ‖v‖ ^ 2 / 2 := by
  by_contra! h
  have hV := hf.1.2.subset hx
  let S := Metric.closedBall (0 : E 2) (2 * (‖x‖ + 1)) ∩ (lattice B : Set (E 2))
  have hs : S.Finite := lattice_finite_inter B Metric.isBounded_closedBall
  have he : ∀ᶠ y in 𝓝 x, ∀ w ∈ S, ‖y‖ ≤ ‖y - w‖ := by
    rw [hs.eventually_all]
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    have hl := ((comparison x w).mp (hV w hw.2)).lt_of_ne (h w hw.2 hw0)
    have hc : Continuous (fun y : E 2 => ⟪w, y⟫) := continuous_const.inner continuous_id
    have ht : ∀ᶠ y in 𝓝 x, ⟪w, y⟫ < ‖w‖ ^ 2 / 2 := (isOpen_lt hc continuous_const).mem_nhds hl
    exact ht.mono
      fun y hy => (comparison y w).mpr (le_of_lt hy)
  have hi : x ∈ interior (voronoiCell (lattice B)) := by
    rw [mem_interior_iff_mem_nhds]
    have hr : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖ + 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖x‖ < ‖x‖ + 1 by linarith)
    filter_upwards [he, hr] with y hy hr'
    intro w hw
    by_cases hw' : ‖w‖ ≤ 2 * (‖x‖ + 1)
    · exact hy w ⟨by simpa [Metric.mem_closedBall] using hw', hw⟩
    have ht := norm_sub_norm_le w y
    rw [norm_sub_rev] at ht
    linarith
  have hh : IsFace (voronoiCell (lattice B)) (voronoiCell (lattice B)) :=
    ⟨(shape B).2.2.1, IsExtreme.rfl⟩
  have eq := Subset.antisymm hf.1.2.subset
    (hh.subset_of_intrinsicInterior_mem hf.1 (interior_subset_intrinsicInterior hi) hx)
  have hd := hf.2.2
  rw [eq, plane_dim] at hd
  contradiction

private theorem slice_eq (hf : IsEdge (voronoiCell (lattice B)) F)
    (hx : x ∈ intrinsicInterior ℝ F) (hv : v ∈ lattice B) (hn : v ≠ 0)
    (he : ⟪v, x⟫ = ‖v‖ ^ 2 / 2) :
    F = {y ∈ voronoiCell (lattice B) | ⟪v, y⟫ = ‖v‖ ^ 2 / 2} := by
  let V := voronoiCell (lattice B)
  let G := {y ∈ V | ⟪v, y⟫ = ‖v‖ ^ 2 / 2}
  have hc : Convex ℝ V := (shape B).2.2.1
  have bound (y) (hy : y ∈ V) := (comparison y v).mp (hy v hv)
  have hg : IsFace V G := by
    constructor
    · intro y hy z hz r s hr hs hrs
      refine ⟨hc hy.1 hz.1 hr hs hrs, ?_⟩
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hy.2, hz.2, ← add_mul, hrs, one_mul]
    · refine ⟨fun _ hy => hy.1, ?_⟩
      rintro y hy z hz _ ht ⟨r, s, hr, hs, hrs, rfl⟩
      refine ⟨hy, (bound y hy).eq_or_lt.resolve_right ?_⟩
      intro hl
      have hu := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hl hr)
        (mul_le_mul_of_nonneg_left (bound z hz) hs.le)
      rw [← add_mul, hrs, one_mul, ← real_inner_smul_right, ← real_inner_smul_right,
        ← inner_add_right, ht.2] at hu
      exact lt_irrefl _ hu
  have hxg : x ∈ G := ⟨hf.1.2.subset (intrinsicInterior_subset hx), he⟩
  have sub := hf.1.subset_of_intrinsicInterior_mem hg hx hxg
  have ne : G ≠ V := by
    intro eq
    have hz : (0 : E 2) ∈ G := eq.symm ▸ (show (0 : E 2) ∈ V from
      interior_subset (shape B).2.2.2)
    have h0 := hz.2
    rw [inner_zero_right] at h0
    nlinarith [norm_pos_iff.mpr hn]
  change F = G
  by_contra h
  have h1 := (face_nested hg hf.1 sub).dim_lt hg.1 hf.2.1 h
  have h2 := hg.dim_lt hc ⟨x,hxg⟩ ne
  have h3 : affineDim V = 2 := plane_dim B
  have h4 := hf.2.2
  omega

private theorem reflected (hv : v ∈ lattice B)
    (hx : x ∈ voronoiCell (lattice B)) (he : ⟪v, x⟫ = ‖v‖ ^ 2 / 2) :
    v - x ∈ {y ∈ voronoiCell (lattice B) | ⟪v, y⟫ = ‖v‖ ^ 2 / 2} := by
  constructor
  · intro w hw
    have eq : ‖v - x‖ = ‖x‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sub_sq_real, he]
      ring
    rw [eq, show v - x - w = (v - w) - x by abel, norm_sub_rev]
    exact hx _ ((lattice B).sub_mem hv hw)
  · rw [inner_sub_right, real_inner_self_eq_norm_sq, he]
    ring

private theorem shortest (hv : v ∈ lattice B)
    (he : ⟪v, x⟫ = ‖v‖ ^ 2 / 2)
    (hs : ∀ w ∈ lattice B, w ≠ 0 → w ≠ v → ⟪w, x⟫ < ‖w‖ ^ 2 / 2)
    (w : E 2) (_hw : w ∈ lattice B) (hz : ∃ z ∈ lattice B, v - w = z + z)
    (hp : w ≠ v) (hm : w ≠ -v) : ‖v‖ < ‖w‖ := by
  obtain ⟨z,hz,eq⟩ := hz
  have hn : z ≠ 0 := by
    rintro rfl
    exact hp (sub_eq_zero.mp (by simpa using eq)).symm
  have hne : z ≠ v := by
    rintro rfl
    apply hm
    exact neg_injective (by simpa [sub_eq_add_neg] using eq)
  have h1 := hs z hz hn hne
  have h2 := hs (v-z) ((lattice B).sub_mem hv hz)
    (sub_ne_zero.mpr hne.symm) (by simpa using hn)
  rw [inner_sub_left, norm_sub_sq_real] at h2
  have ew : w = v - z - z := by rw [sub_sub, ← eq]; abel
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ew, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

theorem edge_vector (B : E 2 ≃ₗ[ℝ] E 2) (F : Set (E 2)) :
  IsEdge (voronoiCell (lattice B)) F →
  ∃ v ∈ lattice B, v ≠ 0 ∧
    F = {x ∈ voronoiCell (lattice B) | ⟪v, x⟫ = ‖v‖ ^ 2 / 2} ∧
    (∃ x ∈ intrinsicInterior ℝ F, ⟪v, x⟫ = ‖v‖ ^ 2 / 2 ∧
      ∀ w ∈ lattice B, w ≠ 0 → w ≠ v → ⟪w, x⟫ < ‖w‖ ^ 2 / 2) ∧
    (¬ ∃ z ∈ lattice B, v = z + z) ∧
    ∀ w ∈ lattice B, (∃ z ∈ lattice B, v - w = z + z) →
      w ≠ v → w ≠ -v → ‖v‖ < ‖w‖ := by

  intro hf
  obtain ⟨x,hx⟩ := relativeInterior_nonempty F hf.1.1 hf.2.1
  have hxF := intrinsicInterior_subset hx
  have hxV := hf.1.2.subset hxF
  obtain ⟨v,hv,hn,he⟩ := active_exists hf hxF
  have eq := slice_eq hf hx hv hn he
  have hs : ∀ w ∈ lattice B, w ≠ 0 → w ≠ v → ⟪w, x⟫ < ‖w‖ ^ 2 / 2 := by
    intro w hw hw0 hwv
    apply ((comparison x w).mp (hxV w hw)).lt_of_ne
    intro ew
    have eqw := slice_eq hf hx hw hw0 ew
    have h1 := reflected hv hxV he
    have h2 := reflected hw hxV ew
    rw [← eq, eqw] at h1
    rw [← eqw, eq] at h2
    have ha := h1.2
    have hb := h2.2
    rw [inner_sub_right, ew] at ha
    rw [inner_sub_right, he, real_inner_comm] at hb
    apply hwv
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real]
    linarith
  refine ⟨v,hv,hn,eq,⟨x,hx,he,hs⟩,?_,shortest hv he hs⟩
  intro hz
  have ht := shortest hv he hs 0 (lattice B).zero_mem (by simpa using hz)
    hn.symm (by simpa using hn)
  rw [norm_zero] at ht
  exact (norm_nonneg v).not_gt ht

private def parity (a : Fin 2 → ℤ) : Fin 2 → Fin 2 :=
  fun i => ⟨(a i % 2).toNat, by omega⟩

private theorem same_class (u w : lattice B)
    (e : lattice B ≃ₗ[ℤ] (Fin 2 → ℤ)) (h : parity (e u) = parity (e w)) :
    ∃ z ∈ lattice B, u.val - w.val = z + z := by
  let z := e.symm (fun i => (e u i - e w i) / 2)
  refine ⟨z.val,z.property,?_⟩
  suffices u - w = z + z from congrArg Subtype.val this
  apply e.injective
  rw [map_sub, map_add, show e z = _ from e.apply_symm_apply _]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply]
  have hi := congrArg Fin.val (congrFun h i)
  simp only [parity] at hi
  omega

private theorem opposite_bits {α : Type} [LinearOrder α] {a b : α} (h : a ≠ b) :
    decide (a < b) ≠ decide (b < a) := by
  rcases lt_or_gt_of_ne h with hl | hl <;> simp [hl, hl.not_gt]

private theorem exists_bit (α : Type) : ∃ bit : α → α → Bool,
    ∀ a b, a ≠ b → bit a b ≠ bit b a := by
  classical
  letI : LinearOrder α := linearOrderOfSTO WellOrderingRel
  exact ⟨fun a b => decide (a < b), fun _ _ h => opposite_bits h⟩

theorem six_edges (B : E 2 ≃ₗ[ℝ] E 2) :
    {F | IsEdge (voronoiCell (lattice B)) F}.Finite ∧
    {F | IsEdge (voronoiCell (lattice B)) F}.ncard ≤ 6 := by
  classical
  let D := {F | IsEdge (voronoiCell (lattice B)) F}
  choose v hv hn he _hx hz hs using fun F : D => edge_vector B F.val F.property
  let e : lattice B ≃ₗ[ℤ] (Fin 2 → ℤ) := ((columns B).restrictScalars ℤ).equivFun
  let u : D → lattice B := fun F => ⟨v F, hv F⟩
  let p := fun F : D => parity (e (u F))
  have hp (F : D) : p F ≠ 0 := by
    intro h
    have eq : parity (e (u F)) = parity (e 0) := by rw [map_zero]; exact h
    have hh := same_class (u F) 0 e eq
    apply hz F
    simpa [u] using hh
  have pair (F G : D) (h : p F = p G) : v G = v F ∨ v G = -v F := by
    by_contra! hne
    have h1 := hs F _ (hv G) (same_class (u F) (u G) e h) hne.1 hne.2
    have h2 := hs G _ (hv F) (same_class (u G) (u F) e h.symm) hne.1.symm
      (fun eq => hne.2 (by rw [eq,neg_neg]))
    exact h1.not_ge h2.le
  obtain ⟨bit,hbit⟩ := exists_bit (E 2)
  let code : D → {a : Fin 2 → Fin 2 // a ≠ 0} × Bool :=
    fun F => (⟨p F,hp F⟩, bit (v F) (-v F))
  have inj : Function.Injective code := by
    intro F G h
    have h1 : p F = p G := congrArg (fun c => c.1.val) h
    have h2 : bit (v F) (-v F) = bit (v G) (-v G) := congrArg Prod.snd h
    apply Subtype.ext
    rcases pair F G h1 with eq | eq
    · rw [he F,he G,eq]
    rw [eq,neg_neg] at h2
    have ne : v F ≠ -v F := by
      intro hv'
      apply hn F
      have hi := congrArg (fun y => ⟪v F, y⟫) hv'
      simp only [inner_neg_right, real_inner_self_eq_norm_sq] at hi
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖v F‖ ^ 2 = 0))
    exact (hbit _ _ ne h2).elim
  refine ⟨finite_coe_iff.mp (Finite.of_injective code inj), ?_⟩
  apply (Nat.card_le_card_of_injective code inj).trans
  rw [Nat.card_eq_fintype_card, Fintype.card_prod]
  have hc : Fintype.card {a : Fin 2 → Fin 2 // a ≠ 0} = 3 := by
    rw [Fintype.card_subtype_compl (fun a : Fin 2 → Fin 2 => a = 0)]
    simp
  rw [hc, Fintype.card_bool]

end A056.Geometry.GCellEdges
