import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.MirrorTransitivity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.MirrorChambers
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set GeoEleven.D01.MirrorChambers
open scoped InnerProductSpace

namespace GeoEleven.D01.MirrorTransitivity

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem dist_reflection_lt [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ) (u v : E)
    (huv : f u * f v < 0) : dist (f.ker.reflection u) v < dist u v := by
  have hu : f u ≠ 0 := left_ne_zero_of_mul (ne_of_lt huv)
  let n := u - f.ker.starProjection u
  let c := f v / f u
  have hn : f n = f u := by
    have hp : f (f.ker.starProjection u) = 0 :=
      LinearMap.mem_ker.mp (f.ker.starProjection_apply_mem u)
    simp [n, hp]
  have hn_ne : n ≠ 0 := by
    intro h
    apply hu
    rw [← hn, h, map_zero]
  have hc : c < 0 := by
    change f v / f u < 0
    rw [div_neg_iff, ← mul_neg_iff]
    simpa only [mul_comm] using huv
  have hv : v - c • n ∈ f.ker := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hn]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hu).symm
  have horth : ⟪n, v - c • n⟫_ℝ = 0 :=
    f.ker.inner_left_of_mem_orthogonal hv (f.ker.sub_starProjection_mem_orthogonal u)
  have hinner : ⟪n, v⟫_ℝ < 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sub_eq_zero] at horth
    rw [horth]
    exact mul_neg_of_neg_of_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hn_ne))
  have href : f.ker.reflection u = u - 2 • n := by
    rw [Submodule.reflection_apply]
    dsimp [n]
    abel
  have hinc : ⟪u, v⟫_ℝ < ⟪f.ker.reflection u, v⟫_ℝ := by
    rw [href, inner_sub_left, two_smul ℕ, inner_add_left]
    linarith only [hinner]
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
    LinearIsometryEquiv.norm_map]
  linarith only [hinc]

private theorem image_regularSet (forms : ι → E →ₗ[ℝ] ℝ)
    (W : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hperm : ∀ g ∈ W, ∀ i, ∃ j,
      g '' ((forms i).ker : Set E) = ((forms j).ker : Set E))
    (g : E ≃ₗᵢ[ℝ] E) (hg : g ∈ W) :
    g '' regularSet forms = regularSet forms := by
  have maps (a : E ≃ₗᵢ[ℝ] E) (ha : a ∈ W) : MapsTo a (regularSet forms) (regularSet forms) := by
    intro z hz i hi
    obtain ⟨j, hj⟩ := hperm a⁻¹ (W.inv_mem ha) i
    have hjz : z ∈ (forms j).ker := by
      change z ∈ ((forms j).ker : Set E)
      rw [← hj]
      exact ⟨a z, LinearMap.mem_ker.mpr hi, a.symm_apply_apply z⟩
    exact hz j (LinearMap.mem_ker.mp hjz)
  apply Subset.antisymm (maps g hg |>.image_subset)
  intro z hz
  exact ⟨g⁻¹ z, maps g⁻¹ (W.inv_mem hg) hz, g.apply_symm_apply z⟩

/-- A product of mirror reflections carries one chamber to another while fixing
the intersection of the closed chambers pointwise. -/
theorem exists_reflection_product : Specs.exists_reflection_product := by
  classical
  intro ι E _ _ _ _ forms W _ hforms hperm href x hx y hy
  let R := regularSet forms
  let C := connectedComponentIn R x
  let D := connectedComponentIn R y
  let S := closure C ∩ closure D
  let generators : Set (E ≃ₗᵢ[ℝ] E) :=
    Set.range fun i : {i // S ⊆ ((forms i).ker : Set E)} => (forms i.val).ker.reflection
  let H := Subgroup.closure generators
  have hHW : H ≤ W := (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact href i.val)
  have hHproduct : H ≤ Subgroup.closure (Set.range fun i => (forms i).ker.reflection) :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact Subgroup.subset_closure ⟨i.val, rfl⟩)
  have hfix {a : E ≃ₗᵢ[ℝ] E} (ha : a ∈ H) (z : E) (hz : z ∈ S) : a z = z := by
    induction ha using Subgroup.closure_induction with
    | mem _ hm =>
      obtain ⟨i, rfl⟩ := hm
      exact Submodule.reflection_mem_subspace_eq_self (i.property hz)
    | one => rfl
    | mul a b _ _ ha hb =>
      change a (b z) = z
      rw [hb, ha]
    | inv a _ ha =>
      change a.symm z = z
      exact a.symm_apply_eq.mpr ha.symm
  have hfinite : (H : Set (E ≃ₗᵢ[ℝ] E)).Finite :=
    (Set.finite_coe_iff.mp (inferInstance : Finite W)).subset hHW
  obtain ⟨g, hg, hmin⟩ := Set.exists_min_image (H : Set (E ≃ₗᵢ[ℝ] E))
    (fun a => dist (a x) y) hfinite ⟨1, H.one_mem⟩
  have hgR : g '' R = R := image_regularSet forms W hperm g (hHW hg)
  have hgx : g x ∈ R := by
    rw [← hgR]
    exact mem_image_of_mem _ hx
  have himage : g '' C = connectedComponentIn R (g x) := by
    change g.toHomeomorph '' C = _
    rw [show C = connectedComponentIn R x from rfl,
      g.toHomeomorph.image_connectedComponentIn hx]
    change connectedComponentIn (g '' R) (g x) = _
    rw [hgR]
  refine ⟨g, hHproduct hg, hHW hg, ?_, hfix hg⟩
  suffices h : g x ∈ D by
    rw [himage, ← connectedComponentIn_eq h]
  rw [show D = connectedComponentIn R y from rfl,
    component_eq_strictSignRegion forms hforms y hy]
  intro i
  by_contra! hnonpos
  have hneg : forms i (g x) * forms i y < 0 := by
    rw [mul_comm]
    exact lt_of_le_of_ne hnonpos (mul_ne_zero (hy i) (hgx i))
  -- The two weak sign conditions force every point of S onto the separating mirror.
  have hwall : S ⊆ ((forms i).ker : Set E) := by
    intro z hz
    obtain ⟨hzC, hzD⟩ := hz
    have hzCg : z ∈ closure (connectedComponentIn R (g x)) := by
      rw [← himage]
      change z ∈ closure (g.toHomeomorph '' C)
      rw [← g.toHomeomorph.image_closure C]
      exact ⟨z, hzC, hfix hg z ⟨hzC, hzD⟩⟩
    rw [show D = connectedComponentIn R y from rfl,
      closure_component_eq_weakSignRegion forms hforms y hy] at hzD
    rw [closure_component_eq_weakSignRegion forms hforms (g x) hgx] at hzCg
    change forms i z = 0
    by_contra hzi
    have hsame := mul_nonneg (hzCg i) (hzD i)
    have hopp := mul_neg_of_neg_of_pos hneg (mul_self_pos.mpr hzi)
    nlinarith only [hsame, hopp]
  have hr : (forms i).ker.reflection ∈ H :=
    Subgroup.subset_closure ⟨⟨i, hwall⟩, rfl⟩
  exact (not_lt_of_ge (hmin ((forms i).ker.reflection * g) (H.mul_mem hr hg)))
    (dist_reflection_lt (forms i) (g x) y hneg)

end GeoEleven.D01.MirrorTransitivity
