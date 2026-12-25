import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Projective
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

namespace JointGeometry.Projective

open scoped BigOperators

section Subspaces

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

@[simp]
theorem mem_pointSet_mk (U : Submodule K V) (v : V) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ pointSet U ↔ v ∈ U := by
  change (Projectivization.mk K v hv).submodule ≤ U ↔ _
  rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

@[simp]
theorem pointSet_subset_iff (U W : Submodule K V) :
    pointSet U ⊆ pointSet W ↔ U ≤ W := by
  constructor
  · intro h v hv
    by_cases hzero : v = 0
    · simp [hzero]
    · exact (mem_pointSet_mk W v hzero).mp (h ((mem_pointSet_mk U v hzero).mpr hv))
  · intro h p hp
    exact le_trans (show p.submodule ≤ U from hp) h

@[simp]
theorem pointSet_bot : pointSet (⊥ : Submodule K V) = ∅ := by
  ext p
  induction p using Projectivization.ind with
  | h v hv => simp [hv]

theorem dimension_eq (U : Submodule K V) :
    dimension U = (Module.finrank K U : ℤ) - 1 :=
  rfl

@[simp]
theorem dimension_bot : dimension (⊥ : Submodule K V) = -1 := by
  simp [dimension_eq]

theorem pointSet_sup_isLeast (U W : Submodule K V) :
    IsLeast {S | (∃ T : Submodule K V, pointSet T = S) ∧ pointSet U ∪ pointSet W ⊆ S}
      (pointSet (U ⊔ W)) := by
  refine ⟨⟨⟨U ⊔ W, rfl⟩, Set.union_subset ?_ ?_⟩, ?_⟩
  · exact (pointSet_subset_iff _ _).mpr le_sup_left
  · exact (pointSet_subset_iff _ _).mpr le_sup_right
  · rintro _ ⟨⟨T, rfl⟩, h⟩
    obtain ⟨hU, hW⟩ := Set.union_subset_iff.mp h
    exact (pointSet_subset_iff _ _).mpr
      (sup_le ((pointSet_subset_iff _ _).mp hU) ((pointSet_subset_iff _ _).mp hW))

@[simp]
theorem pointSet_inf (U W : Submodule K V) :
    pointSet (U ⊓ W) = pointSet U ∩ pointSet W := by
  ext p
  change p.submodule ≤ U ⊓ W ↔ p.submodule ≤ U ∧ p.submodule ≤ W
  exact le_inf_iff

variable [FiniteDimensional K V]

theorem dimension_sup_inf (U W : Submodule K V) :
    dimension (U ⊔ W) + dimension (U ⊓ W) = dimension U + dimension W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  simp only [dimension_eq]
  omega

theorem line_through_points (p q : Projectivization K V) (hpq : p ≠ q) :
    IsLine (p.submodule ⊔ q.submodule) ∧
      ∃! L : Submodule K V, IsLine L ∧ p ∈ pointSet L ∧ q ∈ pointSet L := by
  have hnot : ¬ p.submodule ≤ q.submodule := by
    intro h
    apply hpq
    exact Projectivization.submodule_injective
      (Submodule.eq_of_le_of_finrank_le h (by simp [Projectivization.finrank_submodule]))
  have hlt : p.submodule ⊓ q.submodule < p.submodule := by
    refine lt_of_le_of_ne inf_le_left fun he => hnot ?_
    exact he ▸ inf_le_right
  have hrlt := Submodule.finrank_lt_finrank_of_lt hlt
  have hline : IsLine (p.submodule ⊔ q.submodule) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq p.submodule q.submodule
    simp only [Projectivization.finrank_submodule] at h hrlt
    change Module.finrank K ↥(p.submodule ⊔ q.submodule) = 2
    omega
  refine ⟨hline, p.submodule ⊔ q.submodule, ⟨hline, (show p.submodule ≤ p.submodule ⊔ q.submodule from le_sup_left),
    (show q.submodule ≤ p.submodule ⊔ q.submodule from le_sup_right)⟩, ?_⟩
  rintro L ⟨hL, hp, hq⟩
  exact (Submodule.eq_of_le_of_finrank_le (sup_le hp hq) (hL.trans_le hline.ge)).symm

theorem point_of_plane_lines (hV : Module.finrank K V = 3)
    (L M : Submodule K V) (hL : IsLine L) (hM : IsLine M) (hne : L ≠ M) :
    ∃ p : Projectivization K V, pointSet L ∩ pointSet M = {p} := by
  change Module.finrank K L = 2 at hL
  change Module.finrank K M = 2 at hM
  have hlt : L < L ⊔ M := by
    refine lt_of_le_of_ne le_sup_left fun he => hne ?_
    exact (Submodule.eq_of_le_of_finrank_le (he ▸ le_sup_right) (hL.trans_le hM.ge)).symm
  have hmin := Submodule.finrank_lt_finrank_of_lt hlt
  have hmax := Submodule.finrank_le (L ⊔ M)
  have h := Submodule.finrank_sup_add_finrank_inf_eq L M
  have hmeet : Module.finrank K ↥(L ⊓ M) = 1 := by omega
  let p := Projectivization.mk'' (L ⊓ M) hmeet
  have hp : p.submodule = L ⊓ M := Projectivization.submodule_mk'' _ _
  refine ⟨p, ?_⟩
  rw [← pointSet_inf]
  ext q
  change q.submodule ≤ L ⊓ M ↔ q = p
  rw [← hp]
  exact ⟨fun hq => Projectivization.submodule_injective
      (Submodule.eq_of_le_of_finrank_le hq (by simp [Projectivization.finrank_submodule])),
    fun he => he ▸ le_rfl⟩

end Subspaces

section Covectors

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem hyperplane_iff_kernel (H : Submodule F V) :
    IsHyperplane H ↔ ∃ ℓ : V →ₗ[F] F, ℓ ≠ 0 ∧ LinearMap.ker ℓ = H := by
  constructor
  · intro h
    change Module.finrank F (V ⧸ H) = 1 at h
    let : FiniteDimensional F (V ⧸ H) := Module.finite_of_finrank_pos (by omega)
    let e : (V ⧸ H) ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (by simpa using h)
    let ℓ := e.toLinearMap.comp H.mkQ
    have hsurj : Function.Surjective ℓ := e.surjective.comp H.mkQ_surjective
    refine ⟨ℓ, LinearMap.ne_zero_of_surjective hsurj, ?_⟩
    rw [← H.ker_mkQ]
    ext x
    simp [ℓ]
  · rintro ⟨ℓ, hℓ, rfl⟩
    have hsurj := LinearMap.surjective hℓ
    change Module.finrank F (V ⧸ LinearMap.ker ℓ) = 1
    simpa using (ℓ.quotKerEquivOfSurjective hsurj).finrank_eq

theorem kernel_eq_iff (ℓ m : V →ₗ[F] F) (hℓ : ℓ ≠ 0) (hm : m ≠ 0) :
    LinearMap.ker ℓ = LinearMap.ker m ↔ ∃ a : F, a ≠ 0 ∧ m = a • ℓ := by
  constructor
  · intro h
    have hsurj := LinearMap.surjective hℓ
    obtain ⟨u, hu⟩ := hsurj 1
    have he : m = m u • ℓ := by
      ext x
      have hx : x - ℓ x • u ∈ LinearMap.ker ℓ := by
        simp [LinearMap.mem_ker, hu]
      rw [h, LinearMap.mem_ker] at hx
      simpa [mul_comm (m u) (ℓ x)] using sub_eq_zero.mp (by simpa using hx)
    exact ⟨m u, fun hzero => hm (by simpa [hzero] using he), he⟩
  · rintro ⟨a, ha, rfl⟩
    ext x
    simp [LinearMap.mem_ker, ha]

theorem incidence_iff (ℓ : V →ₗ[F] F) (v : V) (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ pointSet (LinearMap.ker ℓ) ↔ ℓ v = 0 :=
  (mem_pointSet_mk _ _ _).trans LinearMap.mem_ker

theorem incidence_in_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι F V)
    (ℓ : V →ₗ[F] F) (v : V) (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ pointSet (LinearMap.ker ℓ) ↔
      ∑ i, b.repr v i * ℓ (b i) = 0 := by
  rw [incidence_iff]
  have h := congrArg ℓ (b.sum_repr v)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  rw [h]

theorem incidence_rep_independent (ℓ m : V →ₗ[F] F) (v w : V)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hp : Projectivization.mk F v hv = Projectivization.mk F w hw)
    (hker : LinearMap.ker ℓ = LinearMap.ker m) :
    ℓ v = 0 ↔ m w = 0 := by
  rw [← incidence_iff ℓ v hv, hp, hker, incidence_iff]

end Covectors

end JointGeometry.Projective
