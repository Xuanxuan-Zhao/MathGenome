import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Core
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EvaluationBasis
import Mathlib.Data.ENat.Lattice

open scoped BigOperators

namespace ArithmeticShiftLaws

/-- Use the distinct entries as indices before taking a basis of the column space. -/
theorem rectangle_rank_isLeast (F : ℕ → ℂ) {m n : ℕ}
    (a : Fin m → ℕ+) (b : Fin n → ℕ+) :
    IsLeast {k : ℕ | ∃ g h : Fin k → ℕ+ → ℂ, ∀ i j,
      F ((a i : ℕ) * (b j : ℕ)) = ∑ t, g t (a i) * h t (b j)}
      (rectangleMatrix F a b).rank := by
  classical
  let M := rectangleMatrix F a b
  constructor
  · let I := Set.range a
    let J := Set.range b
    let : Fintype I := (Set.finite_range a).fintype
    let : Fintype J := (Set.finite_range b).fintype
    let C : Matrix I J ℂ := fun i j => F ((i.val : ℕ) * (j.val : ℕ))
    let a' (i : Fin m) : I := ⟨a i, Set.mem_range_self i⟩
    let b' (j : Fin n) : J := ⟨b j, Set.mem_range_self j⟩
    let i₀ (i : I) : Fin m := Classical.choose i.property
    let j₀ (j : J) : Fin n := Classical.choose j.property
    have hC : C = M.submatrix i₀ j₀ := by
      ext i j
      change F ((i.val : ℕ) * (j.val : ℕ)) = F ((a (i₀ i) : ℕ) * (b (j₀ j) : ℕ))
      rw [Classical.choose_spec i.property, Classical.choose_spec j.property]
    have hM : M = C.submatrix a' b' := rfl
    have hr : C.rank = M.rank := le_antisymm
      (hC ▸ Matrix.rank_submatrix_le M i₀ j₀)
      (hM ▸ Matrix.rank_submatrix_le C a' b')
    let S := Submodule.span ℂ (Set.range C.col)
    let B : Module.Basis (Fin M.rank) ℂ S :=
      Module.finBasisOfFinrankEq ℂ S (C.rank_eq_finrank_span_cols.symm.trans hr)
    let col (j : J) : S := ⟨C.col j, Submodule.subset_span (Set.mem_range_self j)⟩
    refine ⟨fun t z => if hz : z ∈ I then (B t).val ⟨z, hz⟩ else 0,
      fun t z => if hz : z ∈ J then B.repr (col ⟨z, hz⟩) t else 0, ?_⟩
    intro i j
    rw [show F ((a i : ℕ) * (b j : ℕ)) = (col (b' j)).val (a' i) from rfl]
    have h := congrArg (fun v : S => v.val (a' i)) (B.sum_repr (col (b' j)))
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    change _ = (if hz : a i ∈ I then (B t).val ⟨a i, hz⟩ else 0) *
      (if hz : b j ∈ J then B.repr (col ⟨b j, hz⟩) t else 0)
    rw [dite_eq_left (a' i).property, dite_eq_left (b' j).property]
    exact mul_comm _ _
  · rintro k ⟨g, h, hsep⟩
    let G : Matrix (Fin m) (Fin k) ℂ := fun i t => g t (a i)
    let H : Matrix (Fin k) (Fin n) ℂ := fun t j => h t (b j)
    have hM : M = G * H := by
      ext i j
      exact hsep i j
    change M.rank ≤ k
    rw [hM]
    exact (Matrix.rank_mul_le_left G H).trans G.rank_le_width

/-- Arbitrary lists of algebra elements can be used in the pairing. -/
theorem pairing_rank_le {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {I J : Type*} [Fintype I] [Fintype J] (L : A →ₗ[ℂ] ℂ) (x : I → A) (y : J → A) :
    (Matrix.of fun i j => L (x i * y j)).rank ≤ Module.finrank ℂ A := by
  let B := Module.finBasis ℂ A
  let G : Matrix I (Fin (Module.finrank ℂ A)) ℂ := fun i t => L (x i * B t)
  let H : Matrix (Fin (Module.finrank ℂ A)) J ℂ := fun t j => B.repr (y j) t
  have h : (Matrix.of fun i j => L (x i * y j)) = G * H := by
    ext i j
    change L (x i * y j) = ∑ t, L (x i * B t) * B.repr (y j) t
    conv_lhs => rw [← B.sum_repr (y j)]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [h]
  exact (Matrix.rank_mul_le_left G H).trans (by simpa using G.rank_le_card_width)

theorem rectangle_rank_le_restrictedCoprimeRank (F : ℕ → ℂ) (Q : Finset ℕ) {m n : ℕ}
    (a : Fin m → ℕ+) (b : Fin n → ℕ+) (hadm : Admissible a b)
    (havoid : ∀ j, Avoids (b j : ℕ) Q) :
    ((rectangleMatrix F a b).rank : ℕ∞) ≤ restrictedCoprimeRank F Q := by
  unfold restrictedCoprimeRank CoreSpec.restrictedCoprimeRank
  exact le_iSup_of_le m (le_iSup_of_le n (le_iSup_of_le a
    (le_iSup_of_le b (le_iSup
      (fun _ : Admissible a b ∧ ∀ j, Avoids (b j : ℕ) Q =>
        ((rectangleMatrix F a b).rank : ℕ∞)) ⟨hadm, havoid⟩))))

theorem coprimeRank_le_of_representation {A : Type} [CommRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] {F : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ}
    (h : IsRepresentation F V L) : coprimeRank F ≤ (Module.finrank ℂ A : ℕ∞) := by
  unfold coprimeRank CoreSpec.coprimeRank CoreSpec.restrictedCoprimeRank
  refine iSup_le fun m => iSup_le fun n => iSup_le fun a => iSup_le fun b =>
    iSup_le fun hab => ?_
  have hmat : rectangleMatrix F a b = Matrix.of (fun i j => L (V (a i) * V (b j))) := by
    ext i j
    change F ((a i : ℕ) * (b j : ℕ)) = L (V (a i) * V (b j))
    exact (h.2 _ (Nat.mul_pos (a i).property (b j).property)).trans
      (congrArg L (h.1.2 _ _ (a i).property (b j).property (hab.1 i j)))
  change ((rectangleMatrix F a b).rank : ℕ∞) ≤ _
  rw [hmat]
  exact_mod_cast pairing_rank_le L (fun i => V (a i)) (fun j => V (b j))

theorem coprimeRank_le_minimumDimension (F : ℕ → ℂ) : coprimeRank F ≤ minimumDimension F := by
  unfold minimumDimension CoreSpec.minimumDimension
  refine le_iInf fun k => le_iInf fun hk => ?_
  obtain ⟨A, _, _, _, hdim, V, L, hrep⟩ := hk.2
  rw [← hdim]
  exact coprimeRank_le_of_representation hrep

theorem tailRank_le_coprimeRank (F : ℕ → ℂ) : tailRank F ≤ coprimeRank F := by
  unfold tailRank CoreSpec.tailRank
  exact iInf_le_of_le ∅ (iInf_le _ (by simp [CoreSpec.IsPrimeSet]))

theorem one_le_restrictedCoprimeRank {F : ℕ → ℂ} (hF : ∃ n : ℕ, 0 < n ∧ F n ≠ 0)
    {Q : Finset ℕ} (hQ : IsPrimeSet Q) : 1 ≤ restrictedCoprimeRank F Q := by
  obtain ⟨n, hn, hF⟩ := hF
  let a : Fin 1 → ℕ+ := fun _ => ⟨n, hn⟩
  let b : Fin 1 → ℕ+ := fun _ => 1
  have hdet : (rectangleMatrix F a b).det ≠ 0 := by
    simpa [Matrix.det_fin_one, rectangleMatrix, CoreSpec.rectangleMatrix, a, b] using hF
  have hr : (rectangleMatrix F a b).rank = 1 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hbound := rectangle_rank_le_restrictedCoprimeRank F Q a b (fun _ _ => Nat.coprime_one_right _)
    (fun _ p hp => (hQ p hp).not_dvd_one)
  simpa [hr] using hbound

theorem one_le_tailRank {F : ℕ → ℂ} (hF : ∃ n : ℕ, 0 < n ∧ F n ≠ 0) :
    1 ≤ tailRank F := by
  unfold tailRank CoreSpec.tailRank
  exact le_iInf fun _ => le_iInf (one_le_restrictedCoprimeRank hF)

theorem coprimeRank_eq_zero_of_eqOnPositive {F : ℕ → ℂ} (hF : EqOnPositive F 0) :
    coprimeRank F = 0 := by
  apply le_antisymm _ zero_le
  unfold coprimeRank CoreSpec.coprimeRank CoreSpec.restrictedCoprimeRank
  refine iSup_le fun m => iSup_le fun n => iSup_le fun a => iSup_le fun b => iSup_le fun _ => ?_
  have hm : rectangleMatrix F a b = 0 := by
    ext i j
    exact hF _ (Nat.mul_pos (a i).property (b j).property)
  simp [hm]

theorem minimumDimension_eq_one_of_eqOnPositive {F : ℕ → ℂ} (hF : EqOnPositive F 0) :
    minimumDimension F = 1 := by
  unfold minimumDimension CoreSpec.minimumDimension
  apply le_antisymm
  · exact iInf_le_of_le 1 (iInf_le _ ⟨Nat.one_pos, ℂ, inferInstance, inferInstance,
      inferInstance, Module.finrank_self ℂ, fun _ => 1, 0,
      ⟨rfl, fun _ _ _ _ _ => by simp⟩, hF⟩)
  · exact le_iInf fun k => le_iInf fun hk => by exact_mod_cast hk.1

theorem restrictedCoprimeRank_attained (F : ℕ → ℂ) (Q : Finset ℕ)
    (hfinite : restrictedCoprimeRank F Q < ⊤) :
    ∃ (m n : ℕ) (a : Fin m → ℕ+) (b : Fin n → ℕ+),
      Admissible a b ∧ (∀ j, Avoids (b j : ℕ) Q) ∧
      ((rectangleMatrix F a b).rank : ℕ∞) = restrictedCoprimeRank F Q := by
  let Rect := Σ (m n : ℕ) (a : Fin m → ℕ+),
    {b : Fin n → ℕ+ // Admissible a b ∧ ∀ j, Avoids (b j : ℕ) Q}
  let : Nonempty Rect :=
    ⟨⟨0, 0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩⟩
  let rank (p : Rect) : ℕ∞ := (rectangleMatrix F p.2.2.1 p.2.2.2.1).rank
  have hs : (⨆ p, rank p) = restrictedCoprimeRank F Q := by
    simp only [Rect, rank, iSup_sigma, iSup_subtype, CoreSpec.restrictedCoprimeRank]
  obtain ⟨⟨m, n, a, b, hb⟩, hr⟩ := ENat.exists_eq_iSup_of_lt_top (hs ▸ hfinite)
  exact ⟨m, n, a, b, hb.1, hb.2, hr.trans hs⟩

theorem exists_restrictedCoprimeRank_minor (F : ℕ → ℂ) (Q : Finset ℕ) (k : ℕ)
    (hk : restrictedCoprimeRank F Q = (k : ℕ∞)) :
    ∃ (a b : Fin k → ℕ+), Admissible a b ∧ (∀ j, Avoids (b j : ℕ) Q) ∧
      (rectangleMatrix F a b).det ≠ 0 := by
  obtain ⟨m, n, a, b, hab, hQ, hr⟩ := restrictedCoprimeRank_attained F Q
    (by rw [hk]; exact ENat.natCast_lt_top k)
  have heq : (rectangleMatrix F a b).rank = k := by exact_mod_cast hr.trans hk
  subst k
  obtain ⟨i, j, hd⟩ := exists_rank_minor (rectangleMatrix F a b)
  exact ⟨a ∘ i, b ∘ j, fun u v => hab (i u) (j v), fun v => hQ (j v), hd⟩

theorem tailRank_attained (F : ℕ → ℂ) :
    ∃ Q : Finset ℕ, IsPrimeSet Q ∧ restrictedCoprimeRank F Q = tailRank F := by
  let P := {Q : Finset ℕ // IsPrimeSet Q}
  let : Nonempty P := ⟨⟨∅, by simp [CoreSpec.IsPrimeSet]⟩⟩
  obtain ⟨Q, hQ⟩ := ENat.exists_eq_iInf (fun Q : P => restrictedCoprimeRank F Q)
  exact ⟨Q, Q.property, hQ.trans (by simp only [P, iInf_subtype, CoreSpec.tailRank])⟩

theorem minimumDimension_attained (F : ℕ → ℂ) (hfinite : minimumDimension F < ⊤) :
    ∃ k : ℕ, 0 < k ∧ HasRepresentationOfDimension F k ∧ (k : ℕ∞) = minimumDimension F := by
  let D := {k : ℕ // 0 < k ∧ HasRepresentationOfDimension F k}
  have hs : (⨅ k : D, (k.val : ℕ∞)) = minimumDimension F := by
    simp only [D, iInf_subtype, CoreSpec.minimumDimension]
  have : Nonempty D := ENat.iInf_natCast_lt_top.mp (hs ▸ hfinite)
  obtain ⟨k, hk⟩ := ENat.exists_eq_iInf (fun k : D => (k.val : ℕ∞))
  exact ⟨k, k.property.1, k.property.2, hk.trans hs⟩

end ArithmeticShiftLaws
