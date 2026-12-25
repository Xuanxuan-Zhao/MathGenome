import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SideCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_04

/-! Directed Ceva in affine point and displacement coordinates. -/

open scoped BigOperators
open AffineSubspace

namespace JointGeometry.GEO03

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

private theorem eq_of_sum_eq_of_two_coords {u w : Fin 3 → ℝ} {i j : Fin 3}
    (hij : i ≠ j) (hs : ∑ k, u k = ∑ k, w k)
    (hi : u i = w i) (hj : u j = w j) : u = w := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private theorem direction_iff_coord (c : P →ᵃ[ℝ] (Fin 3 → ℝ))
    (cinj : Function.Injective c.linear) (csum : ∀ v, ∑ i, c.linear v i = 0)
    {a b : P} {i j : Fin 3} (hij : i ≠ j)
    (hai : c a i = 0) (haj : c a j = 0) (hbi : c b i ≠ 0)
    {r : ℝ} (hr : c b j = r * c b i) (v : V) :
    v ∈ (affineSpan ℝ ({a, b} : Set P)).direction ↔
      c.linear v j = r * c.linear v i := by
  rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton]
  have hi : c.linear (b -ᵥ a) i = c b i := by
    rw [c.linear_apply_vsub]; simp [hai]
  have hj : c.linear (b -ᵥ a) j = r * c b i := by
    rw [c.linear_apply_vsub]; simpa [haj] using hr
  constructor
  · rintro ⟨s, rfl⟩
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hi, hj]
    ring
  · intro hv
    let s := c.linear v i / c b i
    have hsi : s * c b i = c.linear v i := div_mul_cancel₀ _ hbi
    refine ⟨s, cinj (eq_of_sum_eq_of_two_coords hij ((csum _).trans (csum _).symm) ?_ ?_)⟩
    · simpa only [map_smul, Pi.smul_apply, smul_eq_mul, hi] using hsi
    · simp only [map_smul, Pi.smul_apply, smul_eq_mul, hj, hv]
      rw [mul_left_comm, hsi]

private theorem mem_line_iff_coord (c : P →ᵃ[ℝ] (Fin 3 → ℝ))
    {a b : P} {i j : Fin 3} {r : ℝ} (hai : c a i = 0) (haj : c a j = 0)
    (hdir : ∀ v, v ∈ (affineSpan ℝ ({a, b} : Set P)).direction ↔
      c.linear v j = r * c.linear v i) (X : P) :
    X ∈ affineSpan ℝ ({a, b} : Set P) ↔ c X j = r * c X i := by
  rw [← vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ a b), hdir,
    c.linear_apply_vsub]
  simp [hai, haj]

private theorem direction_eq_span_of_mem {a b : P} {v : V} (hv : v ≠ 0)
    (hm : v ∈ (affineSpan ℝ ({a, b} : Set P)).direction) :
    (affineSpan ℝ ({a, b} : Set P)).direction = Submodule.span ℝ ({v} : Set V) := by
  rw [direction_affineSpan, vectorSpan_pair_rev] at hm ⊢
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hm
  have hs : s ≠ 0 := by
    intro h
    exact hv (by simp [h])
  exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hs) _).symm

private theorem ceva_coords_product {rD rE rF : ℝ} {w : Fin 3 → ℝ}
    (hw : w ≠ 0) (hd : w 2 = rD * w 1) (he : w 0 = rE * w 2)
    (hf : w 1 = rF * w 0) : rD * rE * rF = 1 := by
  have hy : w 1 ≠ 0 := by
    intro h
    apply hw
    have hz : w 2 = 0 := by simp [hd, h]
    have hx : w 0 = 0 := by simp [he, hz]
    funext i
    fin_cases i
    · exact hx
    · exact h
    · exact hz
  apply mul_right_cancel₀ hy
  calc
    rD * rE * rF * w 1 = rF * (rE * (rD * w 1)) := by ring
    _ = 1 * w 1 := by rw [← hd, ← he, ← hf, one_mul]

theorem directedCeva : Specs.GEO03.DirectedCeva := by
  intro V P _ _ _ A B C D E F h
  let AD := affineSpan ℝ ({A, D} : Set P)
  let BE := affineSpan ℝ ({B, E} : Set P)
  let CF := affineSpan ℝ ({C, F} : Set P)
  let rD := directedRatio h.2.1
  let rE := directedRatio h.2.2.1
  let rF := directedRatio h.2.2.2
  let s := rE * rD + 1 + rD
  let commonPoint := fun X : P => X ∈ AD ∧ X ∈ BE ∧ X ∈ CF
  let allParallel := Parallel AD BE ∧ Parallel AD CF
  change (rD * rE * rF = 1 ↔ (∃ X, commonPoint X) ∨ allParallel) ∧
    (rD * rE * rF = 1 → ((∃ X, commonPoint X) ↔ s ≠ 0)) ∧
    ((∃ X, commonPoint X) → ∃! X, commonPoint X) ∧ AD ≠ BE ∧ BE ≠ CF ∧ CF ≠ AD
  obtain ⟨c, hc, cinj, hpoint, clinj, hvector⟩ :=
    exists_frameCoordinates (![A, B, C] : Fin 3 → P) h.1
  have csum (X : P) : ∑ i, c X i = 1 := (hpoint _).mp ⟨X, rfl⟩
  have lsum (v : V) : ∑ i, c.linear v i = 0 := (hvector _).mp ⟨v, rfl⟩
  have hA (i : Fin 3) : c A i = if i = 0 then 1 else 0 := hc 0 i
  have hB (i : Fin 3) : c B i = if i = 1 then 1 else 0 := hc 1 i
  have hC (i : Fin 3) : c C i = if i = 2 then 1 else 0 := hc 2 i
  obtain ⟨⟨hD, _, hD₁, hrD⟩, ⟨hE, _, hE₁, hrE⟩, ⟨hF, _, hF₁, hrF⟩⟩ :=
    cyclic_side_coordinates h c hc
  have hd₀ : c D 1 ≠ 0 := by simpa [hD] using hD₁
  have he₀ : c E 2 ≠ 0 := by simpa [hE] using hE₁
  have hf₀ : c F 0 ≠ 0 := by simpa [hF] using hF₁
  have hd : c D 2 = rD * c D 1 := ((eq_div_iff hd₀).mp hrD).symm
  have he : c E 0 = rE * c E 2 := ((eq_div_iff he₀).mp hrE).symm
  have hf : c F 1 = rF * c F 0 := ((eq_div_iff hf₀).mp hrF).symm
  have hAD := direction_iff_coord c clinj lsum (a := A) (b := D)
    (by decide : (1 : Fin 3) ≠ 2)
    (by simp [hA]) (by simp [hA]) hd₀ hd
  have hBE := direction_iff_coord c clinj lsum (a := B) (b := E)
    (by decide : (2 : Fin 3) ≠ 0)
    (by simp [hB]) (by simp [hB]) he₀ he
  have hCF := direction_iff_coord c clinj lsum (a := C) (b := F)
    (by decide : (0 : Fin 3) ≠ 1)
    (by simp [hC]) (by simp [hC]) hf₀ hf
  have pAD := mem_line_iff_coord c (by simp [hA]) (by simp [hA]) hAD
  have pBE := mem_line_iff_coord c (by simp [hB]) (by simp [hB]) hBE
  have pCF := mem_line_iff_coord c (by simp [hC]) (by simp [hC]) hCF
  have hcoords (X : P) (hX : commonPoint X) :
      c X 2 = rD * c X 1 ∧ c X 0 = rE * c X 2 ∧ c X 1 = rF * c X 0 :=
    ⟨(pAD X).mp hX.1, (pBE X).mp hX.2.1, (pCF X).mp hX.2.2⟩
  have hprodPoint (X : P) (hX : commonPoint X) : rD * rE * rF = 1 := by
    have hn : c X ≠ 0 := by
      intro hz
      simpa [hz] using csum X
    obtain ⟨hxd, hxe, hxf⟩ := hcoords X hX
    exact ceva_coords_product hn hxd hxe hxf
  have hprodParallel (hp : allParallel) : rD * rE * rF = 1 := by
    let v := D -ᵥ A
    have hvd : v ∈ AD.direction :=
      vsub_mem_direction (right_mem_affineSpan_pair ℝ A D) (left_mem_affineSpan_pair ℝ A D)
    have hve : v ∈ BE.direction := hp.1 ▸ hvd
    have hvf : v ∈ CF.direction := hp.2 ▸ hvd
    have hn : c.linear v ≠ 0 := by
      intro hz
      have hv : v = 0 := clinj (by simpa using hz)
      have hDA : D = A := vsub_eq_zero_iff_eq.mp hv
      exact hd₀ (by simp [hDA, hA])
    exact ceva_coords_product hn ((hAD v).mp hvd) ((hBE v).mp hve) ((hCF v).mp hvf)
  have hsumPoint (X : P) (hX : commonPoint X) : s * c X 1 = 1 := by
    obtain ⟨hxd, hxe, _⟩ := hcoords X hX
    have hs := csum X
    rw [Fin.sum_univ_three, hxe, hxd] at hs
    calc
      s * c X 1 = rE * (rD * c X 1) + c X 1 + rD * c X 1 := by dsimp [s]; ring
      _ = 1 := hs
  let w : Fin 3 → ℝ := ![rE * rD, 1, rD]
  have hw : ∑ i, w i = s := by simp [w, s, Fin.sum_univ_three]
  have wf (hp : rD * rE * rF = 1) : rF * (rE * rD) = 1 := by
    calc
      rF * (rE * rD) = rD * rE * rF := by ring
      _ = 1 := hp
  have hfinite (hp : rD * rE * rF = 1) (hs : s ≠ 0) : ∃ X, commonPoint X := by
    obtain ⟨X, hX⟩ := (hpoint (s⁻¹ • w)).mpr (by
      simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw, hs])
    have hx₀ : c X 0 = s⁻¹ * (rE * rD) := by simp [hX, w]
    have hx₁ : c X 1 = s⁻¹ := by simp [hX, w]
    have hx₂ : c X 2 = s⁻¹ * rD := by simp [hX, w]
    refine ⟨X, (pAD X).mpr ?_, (pBE X).mpr ?_, (pCF X).mpr ?_⟩
    · rw [hx₂, hx₁, mul_comm]
    · rw [hx₀, hx₂, mul_left_comm]
    · rw [hx₁, hx₀, mul_left_comm, wf hp, mul_one]
  have hparallel (hp : rD * rE * rF = 1) (hs : s = 0) : allParallel := by
    obtain ⟨v, hv⟩ := (hvector w).mpr (hw.trans hs)
    have hn : v ≠ 0 := by
      intro hz
      have h1 := congrFun hv (1 : Fin 3)
      simp [hz, w] at h1
    have vd : v ∈ AD.direction := (hAD v).mpr (by simp [hv, w])
    have ve : v ∈ BE.direction := (hBE v).mpr (by simp [hv, w])
    have vf : v ∈ CF.direction := (hCF v).mpr (by simp [hv, w, wf hp])
    have hdSpan := direction_eq_span_of_mem hn vd
    exact ⟨hdSpan.trans (direction_eq_span_of_mem hn ve).symm,
      hdSpan.trans (direction_eq_span_of_mem hn vf).symm⟩
  have hsumNe (X : P) (hX : commonPoint X) : s ≠ 0 := by
    intro hs
    simpa [hs] using hsumPoint X hX
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    by_cases hs : s = 0
    · exact Or.inr (hparallel hp hs)
    · exact Or.inl (hfinite hp hs)
  · rintro (⟨X, hX⟩ | hp)
    · exact hprodPoint X hX
    · exact hprodParallel hp
  · intro hp
    exact ⟨fun ⟨X, hX⟩ => hsumNe X hX, hfinite hp⟩
  · rintro ⟨X, hX⟩
    refine ⟨X, hX, fun Y hY => cinj ?_⟩
    have hy : c Y 1 = c X 1 :=
      mul_left_cancel₀ (hsumNe X hX) ((hsumPoint Y hY).trans (hsumPoint X hX).symm)
    have hz : c Y 2 = c X 2 := by rw [(hcoords Y hY).1, (hcoords X hX).1, hy]
    exact eq_of_sum_eq_of_two_coords (by decide) ((csum Y).trans (csum X).symm) hy hz
  · intro heq
    have hm : A ∈ BE := heq ▸ left_mem_affineSpan_pair ℝ A D
    simpa [hA] using (pBE A).mp hm
  · intro heq
    have hm : B ∈ CF := heq ▸ left_mem_affineSpan_pair ℝ B E
    simpa [hB] using (pCF B).mp hm
  · intro heq
    have hm : C ∈ AD := heq ▸ left_mem_affineSpan_pair ℝ C F
    simpa [hC] using (pAD C).mp hm

end JointGeometry.GEO03
