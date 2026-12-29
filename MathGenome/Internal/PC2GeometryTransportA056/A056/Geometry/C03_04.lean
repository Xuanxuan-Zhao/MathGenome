import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C03_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSimplexSharp
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C03_03

namespace A056.Geometry
universe u
open Finset

private theorem common_label {m k : ℕ} [NeZero m]
    (s : Finset {a : Finset (Fin m) // a.card * k < m}) (hs : s.card ≤ k) :
    ∃ i : Fin m, ∀ a ∈ s, i ∉ a.val := by
  classical
  obtain he | hn := s.eq_empty_or_nonempty
  · exact ⟨0, by simp [he]⟩
  let U := s.biUnion Subtype.val
  have h : U.card * k < m * k := calc
    _ ≤ (∑ a ∈ s, a.val.card) * k := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ a ∈ s, a.val.card * k := by rw [sum_mul]
    _ < ∑ _a ∈ s, m := sum_lt_sum_of_nonempty hn fun a _ => a.property
    _ = m * s.card := by simp [Nat.mul_comm]
    _ ≤ m * k := Nat.mul_le_mul_left _ hs
  by_contra! hbad
  have hall : univ ⊆ U := by
    intro i _
    obtain ⟨a, ha, hi⟩ := hbad i
    exact mem_biUnion.mpr ⟨a, ha, hi⟩
  have hl : m ≤ U.card := by simpa using card_le_card hall
  exact h.not_ge (Nat.mul_le_mul_right k hl)

private theorem vector_centerpoint {V : Type u} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} [NeZero m] (x : Fin m → V) :
    ∃ c ∈ convexHull ℝ (Set.range x), ∀ (f : V →ᵃ[ℝ] ℝ) (t : ℝ), t ≤ f c →
      m ≤ (univ.filter fun i => t ≤ f (x i)).card * (Module.finrank ℝ V + 1) := by
  classical
  let k := Module.finrank ℝ V + 1
  let I := {a : Finset (Fin m) // a.card * k < m}
  let F : I → Set V := fun a => convexHull ℝ (x '' {i | i ∉ a.val})
  have hsmall (s : Finset I) (_ : s ⊆ univ) (hs : s.card ≤ k) :
      (⋂ a ∈ s, F a).Nonempty := by
    obtain ⟨i, hi⟩ := common_label s hs
    refine ⟨x i, Set.mem_iInter₂.mpr fun a ha => ?_⟩
    exact subset_convexHull ℝ _ ⟨i, hi a ha, rfl⟩
  obtain ⟨c, hc⟩ := Convex.helly_theorem' (F := F) (s := univ) (𝕜 := ℝ)
    (fun _ _ => convex_convexHull _ _) hsmall
  have hc' (a : I) : c ∈ F a := Set.mem_iInter₂.mp hc a (mem_univ _)
  refine ⟨c, ?_, ?_⟩
  · simpa [F] using hc' ⟨∅, by simp [NeZero.pos m]⟩
  intro f t ht
  by_contra! h
  let a : I := ⟨univ.filter fun i => t ≤ f (x i), h⟩
  have hsub : x '' {i | i ∉ a.val} ⊆ f ⁻¹' Set.Iio t := by
    rintro _ ⟨i, hi, rfl⟩
    exact lt_of_not_ge fun hle => hi (mem_filter.mpr ⟨mem_univ _, hle⟩)
  exact ht.not_gt (convexHull_min hsub ((convex_Iio t).affine_preimage f) (hc' a))

theorem centerpoint :
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} [NeZero m] (x : Fin m → V),
    let A := affineSpan ℝ (Set.range x)
    let y : Fin m → A := fun i => ⟨x i, subset_affineSpan ℝ _ (Set.mem_range_self i)⟩
    ∃ c : A, c.val ∈ convexHull ℝ (Set.range x) ∧
      ∀ (f : A →ᵃ[ℝ] ℝ) (t : ℝ), t ≤ f c →
        m ≤ (univ.filter fun i => t ≤ f (y i)).card * (affineDim (Set.range x) + 1) := by
  intro V _ _ _ m _ x A y
  let e : A.direction ≃ᵃ[ℝ] A := AffineEquiv.vaddConst ℝ (y 0)
  let z := fun i => e.symm (y i)
  obtain ⟨v, hv, h⟩ := vector_centerpoint z
  refine ⟨e v, ?_, ?_⟩
  · let g := A.subtype.comp e.toAffineMap
    have hg : Set.range z ⊆ g ⁻¹' convexHull ℝ (Set.range x) := by
      rintro _ ⟨i, rfl⟩
      change (e (e.symm (y i))).val ∈ convexHull ℝ (Set.range x)
      rw [e.apply_symm_apply]
      exact subset_convexHull ℝ _ (Set.mem_range_self i)
    exact convexHull_min hg ((convex_convexHull ℝ _).affine_preimage g) hv
  intro f t ht
  simpa only [affineDim, A, AffineMap.comp_apply, AffineEquiv.coe_toAffineMap, z, e.apply_symm_apply]
    using h (f.comp e.toAffineMap) t ht

theorem centerpoint_sharp :
  ∀ d : ℕ, ∃ x : Fin (d + 1) → E d, affineDim (Set.range x) = d ∧
    ∀ c : E d, ∃ (f : E d →ᵃ[ℝ] ℝ) (t : ℝ), t ≤ f c ∧
      (d = 0 ∨ ∃ i j, f (x i) ≠ f (x j)) ∧
      (univ.filter fun i => t ≤ f (x i)).card ≤ 1 := by
  intro d
  obtain ⟨b, hd, _⟩ := simplexSharp d
  refine ⟨b, hd, fun c => ?_⟩
  have hp : ∃ i, 0 < b.coord i c := by
    by_contra! hn
    have h := sum_nonpos (s := univ) fun i _ => hn i
    rw [b.sum_coord_apply_eq_one] at h
    exact one_pos.not_ge h
  obtain ⟨i, hi⟩ := hp
  refine ⟨b.coord i, b.coord i c, le_rfl, ?_, ?_⟩
  · by_cases h : d = 0
    · exact Or.inl h
    have : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    exact Or.inr ⟨i, j, by simp [b.coord_apply, Ne.symm hj]⟩
  · apply le_trans (b := ({i} : Finset _).card) _ (by simp)
    apply card_le_card
    intro j hj
    rw [mem_singleton]
    by_contra hne
    have h := (mem_filter.mp hj).2
    rw [b.coord_apply_ne (Ne.symm hne)] at h
    exact hi.not_ge h

end A056.Geometry
