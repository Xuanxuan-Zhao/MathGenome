import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Lattice
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeBases
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Projection

namespace ComplexShiftLimits

open Module

theorem finiteLatticeBasis (L : Submodule ℤ (ExponentVector s)) :
    ∃ m : ℕ, Nonempty (Basis (Fin m) ℤ L) :=
  L.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin s))

private theorem positiveDiagonalOfLE {s : ℕ} {K L : Submodule ℤ (ExponentVector s)}
    (hKL : K ≤ L) :
    ∃ (m n : ℕ) (hmn : m ≤ n) (c : Basis (Fin n) ℤ L) (b : Basis (Fin m) ℤ K)
      (d : Fin m → ℤ), (∀ i, 0 < d i) ∧
      ∀ i, (b i : ExponentVector s) = d i • (c (Fin.castLE hmn i) : ExponentVector s) := by
  obtain ⟨m, n, hmn, c, b, a, ha⟩ :=
    K.exists_smith_normal_form_of_le (Pi.basisFun ℤ (Fin s)) L hKL
  have hne (i : Fin m) : a i ≠ 0 := by
    intro hi
    apply b.ne_zero i
    apply Subtype.ext
    simpa [hi] using ha i
  let sign (i : Fin m) : ℤ := if a i < 0 then -1 else 1
  have hunit (i : Fin m) : IsUnit (sign i) := by
    dsimp [sign]
    split <;> simp
  refine ⟨m, n, hmn, c, b.isUnitSMul hunit, fun i => sign i * a i, ?_, ?_⟩
  · intro i
    dsimp [sign]
    split
    · simpa using neg_pos.mpr (show a i < 0 by assumption)
    · simpa using lt_of_le_of_ne (le_of_not_gt (show ¬ a i < 0 by assumption)) (hne i).symm
  · intro i
    rw [Basis.isUnitSMul_apply, Submodule.coe_smul_of_tower, ha, mul_smul]

theorem latticeDiagonalReduction {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) :
    ∃ (hms : m ≤ s) (c : Basis (Fin s) ℤ (ExponentVector s))
      (A : ExponentVector m ≃ₗ[ℤ] ExponentVector m) (d : Fin m → ℤ),
      (∀ i, 0 < d i) ∧
      ∀ u, latticeRowMap b u = ∑ i, (d i * A u i) • c (Fin.castLE hms i) := by
  classical
  obtain ⟨m', n, hmn, c₀, b₀, d, hd, heq⟩ := positiveDiagonalOfLE (L := ⊤) (K := L) le_top
  let c := c₀.map (LinearEquiv.ofTop _ rfl)
  obtain rfl : m' = m := by
    simpa using Fintype.card_eq.mpr ⟨b₀.indexEquiv b⟩
  obtain rfl : n = s := by
    simpa using Fintype.card_eq.mpr ⟨c.indexEquiv (Pi.basisFun ℤ (Fin s))⟩
  let A := b.equivFun.symm.trans b₀.equivFun
  refine ⟨hmn, c, A, d, hd, fun u => ?_⟩
  rw [latticeRowMap_eq_subtype_comp]
  have h := congrArg L.subtype (b₀.sum_equivFun (b.equivFun.symm u))
  simpa only [map_sum, map_smul, Submodule.subtype_apply, heq, smul_smul,
    LinearMap.comp_apply, LinearEquiv.coe_coe, A, LinearEquiv.trans_apply, c,
    Basis.map_apply, LinearEquiv.ofTop_apply, mul_comm] using h.symm

theorem pureLatticeDiagonal {s m n : ℕ} {K L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ K) (c : Basis (Fin n) ℤ L)
    (e : Fin m ↪ Fin n) (d : Fin m → ℤ)
    (hp : IsPureIn K L) (hd : ∀ i, 0 < d i)
    (he : ∀ i, (b i : ExponentVector s) = d i • (c (e i) : ExponentVector s)) :
    ∀ i, d i = 1 := by
  classical
  intro i
  have hb (j : Fin m) : Submodule.inclusion hp.1 (b j) = d j • c (e j) :=
    Subtype.ext (he j)
  have hi : (c (e i) : ExponentVector s) ∈ K :=
    hp.2 _ (c (e i)).property _ (ne_of_gt (hd i)) (he i ▸ (b i).property)
  -- The coordinate of this ambient basis vector must be divisible by its pivot.
  let x : K := ⟨c (e i), hi⟩
  let coord := (c.coord (e i)).comp (Submodule.inclusion hp.1)
  have h := congrArg coord (b.sum_repr x)
  have hx : coord x = 1 := by
    change c.coord (e i) (c (e i)) = 1
    simp
  have hcoord (j : Fin m) : coord (b j) = if j = i then d i else 0 := by
    change c.coord (e i) (Submodule.inclusion hp.1 (b j)) = _
    rw [hb, map_smul]
    by_cases hj : j = i
    · subst j
      simp
    · simp [Basis.coord_apply, hj, e.injective.ne hj]
  simp only [map_sum, map_smul, hcoord, hx] at h
  have hmul : b.repr x i * d i = 1 := by
    simpa [Finset.sum_ite_eq', zsmul_eq_mul, mul_ite] using h
  exact Int.eq_one_of_mul_eq_one_right (hd i).le
    ((mul_comm (d i) (b.repr x i)).trans hmul)

private theorem span_latticeBasis {s m : ℕ} {K : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ K) :
    Submodule.span ℤ (Set.range fun i => (b i : ExponentVector s)) = K := by
  rw [show (fun i => (b i : ExponentVector s)) = K.subtype ∘ b from rfl,
    Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem extendPureLatticeBasis {s m : ℕ} {K L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ K) (hp : IsPureIn K L) :
    ∃ (n : ℕ) (hmn : m ≤ n) (c : Basis (Fin n) ℤ L),
      ∀ i, (c (Fin.castLE hmn i) : ExponentVector s) = b i := by
  classical
  obtain ⟨m₀, n₀, hmn, c₀, b₀, d, hd, heq⟩ := positiveDiagonalOfLE hp.1
  have hunit := pureLatticeDiagonal b₀ c₀ (Fin.castLEEmb hmn) d hp hd heq
  have he (i : Fin m₀) : (b₀ i : ExponentVector s) = c₀ (Fin.castLE hmn i) := by
    simpa [hunit] using heq i
  -- The unit pivots identify the included lattice with the span of the prefix.
  let P := K.comap L.subtype
  let I : Set (Fin n₀) := Set.range (Fin.castLE hmn)
  let Q := Submodule.span ℤ (c₀ '' Iᶜ)
  let iso : K ≃ₗ[ℤ] P := (Submodule.comapSubtypeEquivOfLe hp.1).symm
  have hP : Submodule.span ℤ (c₀ '' I) = P := by
    change Submodule.span ℤ (c₀ '' Set.range (Fin.castLE hmn)) = P
    rw [← Set.range_comp]
    have hcomp : (c₀ ∘ Fin.castLE hmn) = P.subtype ∘ (b₀.map iso) := by
      funext i
      apply Subtype.ext
      exact (he i).symm
    rw [hcomp, Set.range_comp, ← Submodule.map_span, (b₀.map iso).span_eq,
      Submodule.map_top, Submodule.range_subtype]
  have hPQ : IsCompl P Q := by
    rw [← hP]
    exact c₀.linearIndependent.isCompl_span_image c₀.span_eq isCompl_compl
  obtain ⟨r, q⟩ := Q.basisOfPid c₀
  let c := (((b.map iso).prod q).map (Submodule.prodEquivOfIsCompl P Q hPQ)).reindex
    finSumFinEquiv
  refine ⟨m + r, Nat.le_add_right m r, c, ?_⟩
  intro i
  change (c (Fin.castAdd r i) : ExponentVector s) = _
  simp [c, iso]
  rfl

theorem adaptedLatticeBasis {s k : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (K : Fin k → Submodule ℤ (ExponentVector s))
    (hmono : Monotone K) (hp : ∀ j, IsPureIn (K j) L) :
    ∃ (n : ℕ) (c : Basis (Fin n) ℤ L), ∀ j, ∃ (m : ℕ) (hmn : m ≤ n),
      K j = Submodule.span ℤ
        (Set.range fun i : Fin m => (c (Fin.castLE hmn i) : ExponentVector s)) := by
  induction k generalizing L with
  | zero =>
    obtain ⟨n, ⟨c⟩⟩ := finiteLatticeBasis L
    exact ⟨n, c, fun j => j.elim0⟩
  | succ k ih =>
    let K' := K ∘ Fin.castSucc
    have hle (j : Fin k) : K' j ≤ K (Fin.last k) :=
      hmono (Fin.le_last _)
    have hp' (j : Fin k) : IsPureIn (K' j) (K (Fin.last k)) :=
      ⟨hle j, fun v hv a ha hav => (hp j.castSucc).2 v ((hp (Fin.last k)).1 hv) a ha hav⟩
    obtain ⟨r, b, hb⟩ := ih K' (fun _ _ hj => hmono hj) hp'
    obtain ⟨n, hrn, c, hc⟩ := extendPureLatticeBasis b (hp (Fin.last k))
    refine ⟨n, c, fun j => Fin.lastCases ?_ (fun l => ?_) j⟩
    · exact ⟨r, hrn, by simp_rw [hc, span_latticeBasis b]⟩
    · obtain ⟨m, hmr, hm⟩ := hb l
      refine ⟨m, hmr.trans hrn, ?_⟩
      change K' l = _
      have hprefix :
          (fun i : Fin m => (c (Fin.castLE (hmr.trans hrn) i) : ExponentVector s)) =
            (fun i : Fin m => (b (Fin.castLE hmr i) : ExponentVector s)) :=
        funext fun i => hc (Fin.castLE hmr i)
      rw [hprefix]
      exact hm

end ComplexShiftLimits
