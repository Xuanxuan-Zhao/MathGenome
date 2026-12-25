import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Affine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_02
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! Intersections and parallelism of affine flats (GEO03-C01-02). -/

namespace JointGeometry.GEO03

variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- Displacements from the first flat to the second fill the translate of the sum of directions. -/
theorem translatedFlat_displacements (a b : P) (U W : Submodule K V) (v : V) :
    (∃ x ∈ translatedFlat K a U, ∃ y ∈ translatedFlat K b W, y -ᵥ x = v) ↔
      v - (b -ᵥ a) ∈ U ⊔ W := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have h : y -ᵥ x = (y -ᵥ b) + (b -ᵥ a) - (x -ᵥ a) := by
      rw [vsub_add_vsub_cancel, vsub_sub_vsub_cancel_right]
    rw [h, show (y -ᵥ b) + (b -ᵥ a) - (x -ᵥ a) - (b -ᵥ a) =
      -(x -ᵥ a) + (y -ᵥ b) by abel]
    exact Submodule.add_mem_sup (U.neg_mem ((mem_translatedFlat a x U).mp hx))
      ((mem_translatedFlat b y W).mp hy)
  · intro hv
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hv
    refine ⟨(-u) +ᵥ a, (mem_translatedFlat _ _ _).mpr (by simpa using U.neg_mem hu),
      w +ᵥ b, (mem_translatedFlat _ _ _).mpr (by simpa using hw), ?_⟩
    rw [vsub_vadd_eq_vsub_sub, vadd_vsub_assoc]
    calc
      w + (b -ᵥ a) - -u = (u + w) + (b -ᵥ a) := by abel
      _ = v := by rw [huw, sub_add_cancel]

theorem translatedFlats_meet_iff (a b : P) (U W : Submodule K V) :
    ((translatedFlat K a U : Set P) ∩ translatedFlat K b W).Nonempty ↔ b -ᵥ a ∈ U ⊔ W := by
  have h := translatedFlat_displacements a b U W 0
  rw [zero_sub, neg_mem_iff] at h
  constructor
  · rintro ⟨p, hp, hq⟩
    exact h.mp ⟨p, hp, p, hq, vsub_self p⟩
  · intro hd
    obtain ⟨x, hx, y, hy, hxy⟩ := h.mpr hd
    rw [vsub_eq_zero_iff_eq] at hxy
    exact ⟨x, hx, hxy ▸ hy⟩

theorem translatedFlat_inf (a b p : P) (U W : Submodule K V)
    (hp : p ∈ translatedFlat K a U) (hq : p ∈ translatedFlat K b W) :
    translatedFlat K a U ⊓ translatedFlat K b W = translatedFlat K p (U ⊓ W) := by
  apply AffineSubspace.ext_of_direction_eq
  · rw [AffineSubspace.direction_inf_of_mem hp hq, direction_translatedFlat,
      direction_translatedFlat, direction_translatedFlat]
  · exact ⟨p, ⟨hp, hq⟩, AffineSubspace.self_mem_mk' p _⟩

theorem translatedFlat_inf_rank (a b p : P) (U W : Submodule K V)
    (hp : p ∈ translatedFlat K a U) (hq : p ∈ translatedFlat K b W) :
    Module.rank K (U ⊔ W : Submodule K V) +
      Module.rank K (translatedFlat K a U ⊓ translatedFlat K b W).direction =
        Module.rank K U + Module.rank K W := by
  rw [translatedFlat_inf a b p U W hp hq, direction_translatedFlat]
  exact Submodule.rank_sup_add_rank_inf_eq U W

theorem translatedFlat_inf_finrank (a b p : P) (U W : Submodule K V)
    [FiniteDimensional K U] [FiniteDimensional K W]
    (hp : p ∈ translatedFlat K a U) (hq : p ∈ translatedFlat K b W) :
    Module.finrank K (translatedFlat K a U ⊓ translatedFlat K b W).direction =
      Module.finrank K U + Module.finrank K W - Module.finrank K (U ⊔ W : Submodule K V) := by
  rw [translatedFlat_inf a b p U W hp hq, direction_translatedFlat,
    ← Submodule.finrank_sup_add_finrank_inf_eq U W, Nat.add_sub_cancel_left]

theorem parallelLines_eq_or_disjoint (a b : P) (u w : V) (hu : u ≠ 0) (hw : w ≠ 0)
    (h : Parallel (line K a u hu) (line K b w hw)) :
    line K a u hu = line K b w hw ∨ Disjoint (line K a u hu : Set P) (line K b w hw : Set P) := by
  by_cases hd : Disjoint (line K a u hu : Set P) (line K b w hw : Set P)
  · exact Or.inr hd
  · exact Or.inl (AffineSubspace.ext_of_direction_eq h (Set.not_disjoint_iff.mp hd))

/-- The affine hyperplane with equation `f (x -ᵥ o) = c` when `f` is nonzero. -/
def hyperplane (o : P) (f : V →ₗ[K] K) (c : K) : AffineSubspace K P :=
  ({c} : AffineSubspace K K).comap
    (f.toAffineMap.comp (AffineEquiv.vaddConst K o).symm.toAffineMap)

@[simp]
theorem mem_hyperplane (o x : P) (f : V →ₗ[K] K) (c : K) :
    x ∈ hyperplane o f c ↔ f (x -ᵥ o) = c :=
  AffineSubspace.mem_singleton_iff (k := K) _ _

theorem direction_hyperplane (o : P) (f : V →ₗ[K] K) (c : K) (hf : f ≠ 0) :
    (hyperplane o f c).direction = LinearMap.ker f := by
  obtain ⟨z, hz⟩ := f.surjective hf c
  have hp : z +ᵥ o ∈ hyperplane o f c := by simpa using hz
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hp, mem_hyperplane, LinearMap.mem_ker]
  simp [vadd_vsub_assoc, map_add, hz]

theorem hyperplane_inf_equations (o x : P) (f g : V →ₗ[K] K) (c d : K)
    (_hf : f ≠ 0) (_hg : g ≠ 0) :
    x ∈ hyperplane o f c ⊓ hyperplane o g d ↔ f (x -ᵥ o) = c ∧ g (x -ᵥ o) = d := by
  rw [AffineSubspace.mem_inf_iff, mem_hyperplane, mem_hyperplane]

theorem distinct_parallel_hyperplanes (o : P) (f g : V →ₗ[K] K) (c d : K)
    (hf : f ≠ 0) (hg : g ≠ 0) (h : Parallel (hyperplane o f c) (hyperplane o g d))
    (hd : hyperplane o f c ≠ hyperplane o g d) :
    ∃ k : K, k ≠ 0 ∧ g = k • f ∧ d ≠ k * c := by
  have hk : LinearMap.ker f = LinearMap.ker g :=
    (direction_hyperplane o f c hf).symm.trans (h.trans (direction_hyperplane o g d hg))
  obtain ⟨z, hz⟩ := f.surjective hf 1
  have hs : g = g z • f := by
    ext v
    have hv : v - f v • z ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hz, smul_eq_mul, mul_one, sub_self]
    rw [hk, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at hv
    simpa [smul_eq_mul, mul_comm] using hv
  have hn : g z ≠ 0 := by
    intro he
    exact hg (by simpa [he] using hs)
  refine ⟨g z, hn, hs, ?_⟩
  intro he
  apply hd
  ext x
  have hvalue : g (x -ᵥ o) = g z * f (x -ᵥ o) := DFunLike.congr_fun hs (x -ᵥ o)
  rw [mem_hyperplane, mem_hyperplane, hvalue, he]
  exact ⟨congrArg (g z * ·), mul_left_cancel₀ hn⟩

end JointGeometry.GEO03
