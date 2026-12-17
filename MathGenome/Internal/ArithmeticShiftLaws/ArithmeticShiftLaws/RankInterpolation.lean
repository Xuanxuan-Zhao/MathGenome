import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RankBound
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RankInterpolation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace ArithmeticShiftLaws

open Matrix

noncomputable section

abbrev listPrimeSupport := @RankInterpolationSpec.listPrimeSupport
abbrev shiftedRectangle := @RankInterpolationSpec.shiftedRectangle
abbrev interpolationTransition := @RankInterpolationSpec.interpolationTransition

private theorem mem_listPrimeSupport {n : ℕ} (a : Fin n → ℕ+) (p : ℕ) :
    p ∈ listPrimeSupport a ↔ ∃ i, p.Prime ∧ p ∣ (a i : ℕ) := by
  simp [RankInterpolationSpec.listPrimeSupport, Nat.mem_primeFactors, (a _).pos.ne']

theorem listPrimeSupport_spec {n : ℕ} (a : Fin n → ℕ+) :
    IsPrimeSet (listPrimeSupport a) ∧
      ∀ x : ℕ, Avoids x (listPrimeSupport a) ↔ ∀ i, x.Coprime (a i : ℕ) := by
  refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
  · intro p hp
    obtain ⟨_, hprime, _⟩ := (mem_listPrimeSupport a p).mp hp
    exact hprime
  · intro h i
    by_contra hcop
    obtain ⟨p, hp, hpx, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    exact h p ((mem_listPrimeSupport a p).mpr ⟨i, hp, hpa⟩) hpx
  · intro h p hp hpx
    obtain ⟨i, hprime, hpa⟩ := (mem_listPrimeSupport a p).mp hp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hprime, hpx, hpa⟩) (h i)

theorem disjoint_listPrimeSupports {m n : ℕ} {a : Fin m → ℕ+} {b : Fin n → ℕ+}
    (hab : Admissible a b) : Disjoint (listPrimeSupport a) (listPrimeSupport b) := by
  refine Finset.disjoint_left.mpr ?_
  intro p ha hb
  obtain ⟨i, hp, hpa⟩ := (mem_listPrimeSupport a p).mp ha
  obtain ⟨j, _, hpb⟩ := (mem_listPrimeSupport b p).mp hb
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpa, hpb⟩) (hab i j)

theorem exists_maximal_coprime_minor {F : ℕ → ℂ} {r : ℕ}
    (hF : ∃ n : ℕ, 0 < n ∧ F n ≠ 0) (hr : coprimeRank F = (r : ℕ∞)) :
    0 < r ∧ ∃ a b : Fin r → ℕ+, Admissible a b ∧ (rectangleMatrix F a b).det ≠ 0 ∧
      Disjoint (listPrimeSupport a) (listPrimeSupport b) := by
  have hpos : 1 ≤ coprimeRank F :=
    one_le_restrictedCoprimeRank hF (Q := ∅) (by simp [IsPrimeSet, CoreSpec.IsPrimeSet])
  have hrpos : 1 ≤ r := by rw [hr] at hpos; exact_mod_cast hpos
  obtain ⟨a, b, hab, _, hdet⟩ := exists_restrictedCoprimeRank_minor F ∅ r hr
  exact ⟨hrpos, a, b, hab, hdet, disjoint_listPrimeSupports hab⟩

/-- Interpolate an entry by bordering the maximal admissible minor. -/
theorem coprimeRank_interpolation {F : ℕ → ℂ} {r : ℕ} {a b : Fin r → ℕ+}
    (hr : coprimeRank F = (r : ℕ∞)) (hab : Admissible a b)
    (hdet : (rectangleMatrix F a b).det ≠ 0)
    (x y : ℕ+) (hx : Avoids (x : ℕ) (listPrimeSupport b))
    (hy : Avoids (y : ℕ) (listPrimeSupport a)) (hxy : (x : ℕ).Coprime (y : ℕ)) :
    F ((x : ℕ) * (y : ℕ)) =
      ((fun j => F ((x : ℕ) * (b j : ℕ))) ᵥ* (rectangleMatrix F a b)⁻¹) ⬝ᵥ
        (fun i => F ((a i : ℕ) * (y : ℕ))) := by
  let K := rectangleMatrix F a b
  let B : Matrix (Fin r) (Fin 1) ℂ := fun i _ => F ((a i : ℕ) * (y : ℕ))
  let C : Matrix (Fin 1) (Fin r) ℂ := fun _ j => F ((x : ℕ) * (b j : ℕ))
  let D : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => F ((x : ℕ) * (y : ℕ))
  let rows : Fin r ⊕ Fin 1 → ℕ+ := Sum.elim a fun _ => x
  let cols : Fin r ⊕ Fin 1 → ℕ+ := Sum.elim b fun _ => y
  have hborder : ∀ i j, (rows i : ℕ).Coprime (cols j : ℕ) := by
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hab i j
      | inr _ => exact (((listPrimeSupport_spec a).2 _).mp hy i).symm
    | inr _ =>
      cases j with
      | inl j => exact ((listPrimeSupport_spec b).2 _).mp hx j
      | inr _ => exact hxy
  let e : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
  let A := rectangleMatrix F (rows ∘ e.symm) (cols ∘ e.symm)
  have hA : (A.rank : ℕ∞) ≤ (r : ℕ∞) :=
    (rectangle_rank_le_restrictedCoprimeRank F ∅ _ _
      (fun i j => hborder (e.symm i) (e.symm j))
      (by simp [Avoids, CoreSpec.Avoids])).trans_eq hr
  have hblocks : A.submatrix e e = fromBlocks K B C D := by
    ext i j
    change F ((rows (e.symm (e i)) : ℕ) * (cols (e.symm (e j)) : ℕ)) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
    cases i <;> cases j <;> rfl
  have hzero : (fromBlocks K B C D).det = 0 := by
    by_contra h
    have hfull : A.rank = r + 1 := by
      rw [← rank_submatrix A e e, hblocks, rank_of_det_ne_zero h]
      simp
    rw [hfull] at hA
    have : r + 1 ≤ r := by exact_mod_cast hA
    omega
  let := K.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv] at hzero
  have hschur : (D - C * K⁻¹ * B).det = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hdet
  rw [det_unique] at hschur
  exact sub_eq_zero.mp hschur

theorem interpolationTransition_one {F : ℕ → ℂ} {r : ℕ} {a b : Fin r → ℕ+}
    (hdet : (rectangleMatrix F a b).det ≠ 0) : interpolationTransition F a b 1 = 1 := by
  have hshift : shiftedRectangle F a b 1 = rectangleMatrix F a b := by
    ext i j
    change F ((a i : ℕ) * 1 * (b j : ℕ)) = F ((a i : ℕ) * (b j : ℕ))
    rw [Nat.mul_one]
  change (rectangleMatrix F a b)⁻¹ * shiftedRectangle F a b 1 = 1
  rw [hshift]
  exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)

theorem interpolationTransition_mul {F : ℕ → ℂ} {r : ℕ} {a b : Fin r → ℕ+}
    (hr : coprimeRank F = (r : ℕ∞)) (hab : Admissible a b)
    (hdet : (rectangleMatrix F a b).det ≠ 0) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (huQ : Avoids u (listPrimeSupport a ∪ listPrimeSupport b))
    (hvQ : Avoids v (listPrimeSupport a ∪ listPrimeSupport b)) (huv : u.Coprime v) :
    interpolationTransition F a b (u * v) =
      interpolationTransition F a b u * interpolationTransition F a b v := by
  have hua : ∀ i, u.Coprime (a i : ℕ) := ((listPrimeSupport_spec a).2 _).mp
    (fun p hp => huQ p (Finset.mem_union_left _ hp))
  have hub : ∀ j, u.Coprime (b j : ℕ) := ((listPrimeSupport_spec b).2 _).mp
    (fun p hp => huQ p (Finset.mem_union_right _ hp))
  have hva : ∀ i, v.Coprime (a i : ℕ) := ((listPrimeSupport_spec a).2 _).mp
    (fun p hp => hvQ p (Finset.mem_union_left _ hp))
  let K := rectangleMatrix F a b
  have hshift : shiftedRectangle F a b (u * v) =
      shiftedRectangle F a b u * K⁻¹ * shiftedRectangle F a b v := by
    ext i j
    let x : ℕ+ := ⟨(a i : ℕ) * u, Nat.mul_pos (a i).pos hu⟩
    let y : ℕ+ := ⟨v * (b j : ℕ), Nat.mul_pos hv (b j).pos⟩
    have hx : Avoids (x : ℕ) (listPrimeSupport b) :=
      ((listPrimeSupport_spec b).2 _).mpr fun k => (hab i k).mul_left (hub k)
    have hy : Avoids (y : ℕ) (listPrimeSupport a) :=
      ((listPrimeSupport_spec a).2 _).mpr fun k => (hva k).mul_left (hab k j).symm
    have hxy : (x : ℕ).Coprime (y : ℕ) :=
      ((hva i).symm.mul_right (hab i j)).mul_left (huv.mul_right (hub j))
    have hentry := coprimeRank_interpolation hr hab hdet x y hx hy hxy
    change F (((a i : ℕ) * u) * (v * (b j : ℕ))) = _ at hentry
    have hprod : (a i : ℕ) * (u * v) * (b j : ℕ) =
        ((a i : ℕ) * u) * (v * (b j : ℕ)) := by ac_rfl
    change F ((a i : ℕ) * (u * v) * (b j : ℕ)) = _
    rw [hprod, hentry]
    simp only [Matrix.mul_apply, vecMul_apply_eq_sum, dotProduct,
      shiftedRectangle, RankInterpolationSpec.shiftedRectangle, x, y, K, PNat.mk_coe,
      Nat.mul_assoc]
  change K⁻¹ * shiftedRectangle F a b (u * v) =
    (K⁻¹ * shiftedRectangle F a b u) * (K⁻¹ * shiftedRectangle F a b v)
  rw [hshift]
  simp only [K, Matrix.mul_assoc]

end

end ArithmeticShiftLaws
