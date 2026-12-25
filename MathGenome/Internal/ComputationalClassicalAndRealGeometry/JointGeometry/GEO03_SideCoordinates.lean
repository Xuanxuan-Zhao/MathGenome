import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_DirectedSides
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SideCoordinates

/-! The barycentric plane and the three cyclic side rows. -/

open scoped BigOperators

namespace JointGeometry.GEO03

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

theorem exists_frameCoordinates (p : Fin 3 → P) (hp : IsAffineFrame ℝ p) :
    ∃ c : P →ᵃ[ℝ] (Fin 3 → ℝ),
      (∀ i j, c (p i) j = if j = i then 1 else 0) ∧
      Function.Injective c ∧
      (∀ w, (∃ x, c x = w) ↔ ∑ i, w i = 1) ∧
      Function.Injective c.linear ∧
      (∀ w, (∃ v, c.linear v = w) ↔ ∑ i, w i = 0) := by
  obtain ⟨b, rfl⟩ := (isAffineFrame_iff_exists_affineBasis p).mp hp
  have hinj : Function.Injective b.coords := fun _ _ h =>
    b.ext_elem (congrFun h)
  have hsum (x : P) : ∑ i, b.coords x i = 1 := b.sum_coord_apply_eq_one x
  have hpoint (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) : ∃ x, b.coords x = w := by
    refine ⟨Finset.univ.affineCombination ℝ b w, funext fun i => ?_⟩
    exact b.coord_apply_combination_of_mem (Finset.mem_univ i) hw
  have hlinear (x y : P) : b.coords.linear (x -ᵥ y) = b.coords x - b.coords y :=
    b.coords.linear_apply_vsub x y
  refine ⟨b.coords, fun i j => b.coord_apply j i, hinj, ?_, ?_, ?_⟩
  · intro w
    exact ⟨by rintro ⟨x, rfl⟩; exact hsum x, hpoint w⟩
  · intro u v huv
    have h : u +ᵥ b 0 = v +ᵥ b 0 := hinj (by rw [b.coords.map_vadd, b.coords.map_vadd, huv])
    simpa only [vadd_vsub] using congrArg (fun x : P => x -ᵥ b 0) h
  · intro w
    constructor
    · rintro ⟨v, rfl⟩
      rw [← vadd_vsub v (b 0), hlinear]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum, sub_self]
    · intro hw
      obtain ⟨x, hx⟩ := hpoint (w + b.coords (b 0)) (by
        simp only [Pi.add_apply, Finset.sum_add_distrib, hw, hsum, zero_add])
      exact ⟨x -ᵥ b 0, by rw [hlinear, hx, add_sub_cancel_right]⟩

private theorem map_sidePoint (c : P →ᵃ[ℝ] (Fin 3 → ℝ))
    {a b x : P} (h : IsDirectedSide a b x) :
    c x = (1 - sideParameter h) • c a + sideParameter h • c b := by
  calc
    c x = c (AffineMap.lineMap a b (sideParameter h)) :=
      congrArg c (sideParameter_spec h).1.symm
    _ = (1 - sideParameter h) • c a + sideParameter h • c b := by
      rw [c.apply_lineMap, AffineMap.lineMap_apply_module]

theorem cyclic_side_coordinates {A B C D E F : P} (h : IsDirectedTriangle A B C D E F)
    (c : P →ᵃ[ℝ] (Fin 3 → ℝ))
    (hc : ∀ i j, c ((![A, B, C] : Fin 3 → P) i) j = if j = i then 1 else 0) :
    let tD := sideParameter h.2.1
    let tE := sideParameter h.2.2.1
    let tF := sideParameter h.2.2.2
    (c D = ![0, 1 - tD, tD] ∧ tD ≠ 0 ∧ 1 - tD ≠ 0 ∧
      directedRatio h.2.1 = c D 2 / c D 1) ∧
    (c E = ![tE, 0, 1 - tE] ∧ tE ≠ 0 ∧ 1 - tE ≠ 0 ∧
      directedRatio h.2.2.1 = c E 0 / c E 2) ∧
    (c F = ![1 - tF, tF, 0] ∧ tF ≠ 0 ∧ 1 - tF ≠ 0 ∧
      directedRatio h.2.2.2 = c F 1 / c F 0) := by
  dsimp only
  have hA (j : Fin 3) : c A j = if j = 0 then 1 else 0 := hc 0 j
  have hB (j : Fin 3) : c B j = if j = 1 then 1 else 0 := hc 1 j
  have hC (j : Fin 3) : c C j = if j = 2 then 1 else 0 := hc 2 j
  have hD : c D = ![0, 1 - sideParameter h.2.1, sideParameter h.2.1] := by
    rw [map_sidePoint c h.2.1]
    funext i
    fin_cases i <;> simp [hB, hC]
  have hE : c E = ![sideParameter h.2.2.1, 0, 1 - sideParameter h.2.2.1] := by
    rw [map_sidePoint c h.2.2.1]
    funext i
    fin_cases i <;> simp [hA, hC]
  have hF : c F = ![1 - sideParameter h.2.2.2, sideParameter h.2.2.2, 0] := by
    rw [map_sidePoint c h.2.2.2]
    funext i
    fin_cases i <;> simp [hA, hB]
  obtain ⟨_, hD₀, hD₁⟩ := sideParameter_spec h.2.1
  obtain ⟨_, hE₀, hE₁⟩ := sideParameter_spec h.2.2.1
  obtain ⟨_, hF₀, hF₁⟩ := sideParameter_spec h.2.2.2
  exact ⟨⟨hD, hD₀, hD₁, by simp [hD, directedRatio]⟩,
    ⟨hE, hE₀, hE₁, by simp [hE, directedRatio]⟩,
    ⟨hF, hF₀, hF₁, by simp [hF, directedRatio]⟩⟩

theorem directedRatio_eq_signedLengths {a b x : P} (h : IsDirectedSide a b x)
    (u : V) (hu : u ≠ 0) (hdir : b -ᵥ a ∈ Submodule.span ℝ ({u} : Set V)) :
    ∃! l : ℝ × ℝ,
      x -ᵥ a = l.1 • u ∧ b -ᵥ x = l.2 • u ∧
      l.1 ≠ 0 ∧ l.2 ≠ 0 ∧ directedRatio h = l.1 / l.2 := by
  let t := sideParameter h
  obtain ⟨hx, ht, ht'⟩ := sideParameter_spec h
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hdir
  have hs₀ : s ≠ 0 := by
    intro heq
    have hab : b = a := vsub_eq_zero_iff_eq.mp (by rw [← hs, heq, zero_smul])
    exact h.2.1 (by simpa [hab] using hx.symm)
  have hleft : x -ᵥ a = (t * s) • u := by
    rw [← hx, AffineMap.lineMap_vsub_left, ← hs, mul_smul]
  have hright : b -ᵥ x = ((1 - t) * s) • u := by
    rw [← hx, AffineMap.right_vsub_lineMap, ← hs, mul_smul]
  refine ⟨(t * s, (1 - t) * s), ⟨hleft, hright, mul_ne_zero ht hs₀, mul_ne_zero ht' hs₀, ?_⟩, ?_⟩
  · exact (mul_div_mul_right t (1 - t) hs₀).symm
  · rintro ⟨l, m⟩ ⟨hl, hm, _, _, _⟩
    exact Prod.ext (smul_left_injective ℝ hu (hl.symm.trans hleft))
      (smul_left_injective ℝ hu (hm.symm.trans hright))

end JointGeometry.GEO03
