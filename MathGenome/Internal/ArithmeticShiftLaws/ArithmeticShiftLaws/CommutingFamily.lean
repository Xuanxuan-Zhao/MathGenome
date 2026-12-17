import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RankInterpolation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CommutingFamily
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace ArithmeticShiftLaws

open Matrix

noncomputable section

private theorem coprime_of_supported_of_avoids {Q : Finset ℕ} {s v : ℕ}
    (hs : SupportedOnPrimes s Q) (hv : Avoids v Q) : s.Coprime v := by
  by_contra h
  obtain ⟨p, hp, hps, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hv p (hs p hp hps) hpv

private theorem avoids_mul {Q : Finset ℕ} (hQ : IsPrimeSet Q) {u v : ℕ}
    (hu : Avoids u Q) (hv : Avoids v Q) : Avoids (u * v) Q :=
  fun p hp hd => ((hQ p hp).dvd_mul.mp hd).elim (hu p hp) (hv p hp)

/-- Exclude the primes of finitely many indices whose transitions span all transitions. -/
private theorem commuting_transitions_off_primes
    {F : ℕ → ℂ} {r : ℕ} {a b : Fin r → ℕ+}
    (hr : coprimeRank F = (r : ℕ∞)) (hab : Admissible a b)
    (hdet : (rectangleMatrix F a b).det ≠ 0) :
    ∃ Q : Finset ℕ, IsPrimeSet Q ∧ listPrimeSupport a ∪ listPrimeSupport b ⊆ Q ∧
      ∀ u v : ℕ, 0 < u → 0 < v → Avoids u Q → Avoids v Q →
        Commute (interpolationTransition F a b u) (interpolationTransition F a b v) := by
  classical
  let P := listPrimeSupport a ∪ listPrimeSupport b
  let A := Matrix (Fin r) (Fin r) ℂ
  let U := {n : ℕ // 0 < n ∧ Avoids n P}
  let M : U → A := fun n => interpolationTransition F a b n.val
  obtain ⟨basis, hbasis, _, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range M)
  have hchoose : ∀ m : basis, ∃ n : U, M n = m.val := fun m => hbasis m.property
  choose index hindex using hchoose
  let S : Finset ℕ := Finset.univ.biUnion fun m : basis => (index m).val.primeFactors
  let Q := P ∪ S
  have hPQ : P ⊆ Q := Finset.subset_union_left
  have hQ : IsPrimeSet Q := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact (listPrimeSupport_spec a).1 p hp
      · exact (listPrimeSupport_spec b).1 p hp
    · obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp hp
      exact Nat.prime_of_mem_primeFactors hm
  refine ⟨Q, hQ, hPQ, ?_⟩
  intro u v hu hv huQ hvQ
  have huP : Avoids u P := fun p hp => huQ p (hPQ hp)
  have hvP : Avoids v P := fun p hp => hvQ p (hPQ hp)
  let C := Subalgebra.centralizer ℂ ({interpolationTransition F a b u} : Set A)
  have hle : Submodule.span ℂ (basis : Set A) ≤ C.toSubmodule := by
    apply Submodule.span_le.mpr
    intro m hm
    let j : basis := ⟨m, hm⟩
    let n := index j
    have hnQ : SupportedOnPrimes n.val Q := by
      intro p hp hpn
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Nat.mem_primeFactors.mpr
        ⟨hp, hpn, n.property.1.ne'⟩⟩
    have hcop := (coprime_of_supported_of_avoids hnQ huQ).symm
    have hcomm : Commute (interpolationTransition F a b u) (M n) := by
      change interpolationTransition F a b u * interpolationTransition F a b n.val =
        interpolationTransition F a b n.val * interpolationTransition F a b u
      rw [← interpolationTransition_mul hr hab hdet u n.val hu n.property.1 huP
          n.property.2 hcop,
        ← interpolationTransition_mul hr hab hdet n.val u n.property.1 hu n.property.2
          huP hcop.symm, Nat.mul_comm]
    change m ∈ C
    apply (Subalgebra.mem_centralizer_iff ℂ).mpr
    intro k hk
    have hn : M n = m := hindex j
    rw [Set.mem_singleton_iff.mp hk, ← hn]
    exact hcomm.eq
  have hmem : interpolationTransition F a b v ∈ Submodule.span ℂ (basis : Set A) := by
    rw [hspan]
    exact Submodule.subset_span ⟨⟨v, hv, hvP⟩, rfl⟩
  exact (Subalgebra.mem_centralizer_iff ℂ).mp (hle hmem) _ (Set.mem_singleton _)

private def matrixObservation {r : ℕ} (row col : Fin r → ℂ) :
    Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] ℂ :=
  (dotProductBilin ℂ ℂ col).comp (Matrix.vecMulBilin ℂ ℂ row)

private theorem interpolate_split {F : ℕ → ℂ} {r : ℕ} {a b : Fin r → ℕ+}
    (hr : coprimeRank F = (r : ℕ∞)) (hab : Admissible a b)
    (hdet : (rectangleMatrix F a b).det ≠ 0)
    {sA sB v : ℕ} (hsA : 0 < sA) (hsB : 0 < sB) (hv : 0 < v)
    (hsAB : Avoids sA (listPrimeSupport b)) (hsBA : Avoids sB (listPrimeSupport a))
    (hvA : Avoids v (listPrimeSupport a)) (hvB : Avoids v (listPrimeSupport b))
    (hAB : sA.Coprime sB) (hAv : sA.Coprime v) (hvBcop : v.Coprime sB) :
    F ((sA * sB) * v) =
      matrixObservation (fun j => F (sA * (b j : ℕ)))
        ((rectangleMatrix F a b)⁻¹ *ᵥ fun i => F ((a i : ℕ) * sB))
        (interpolationTransition F a b v) := by
  let K := rectangleMatrix F a b
  let R (x : ℕ) : Fin r → ℂ := fun j => F (x * (b j : ℕ))
  let C (y : ℕ) : Fin r → ℂ := fun i => F ((a i : ℕ) * y)
  have hrow : R (sA * v) = (R sA ᵥ* K⁻¹) ᵥ* shiftedRectangle F a b v := by
    funext j
    have hbA : Avoids (b j : ℕ) (listPrimeSupport a) :=
      ((listPrimeSupport_spec a).2 _).mpr fun i => (hab i j).symm
    have hAb : sA.Coprime (b j : ℕ) := ((listPrimeSupport_spec b).2 _).mp hsAB j
    have h := coprimeRank_interpolation hr hab hdet ⟨sA, hsA⟩
      ⟨v * (b j : ℕ), Nat.mul_pos hv (b j).pos⟩ hsAB
      (avoids_mul (listPrimeSupport_spec a).1 hvA hbA) (hAv.mul_right hAb)
    change F (sA * (v * (b j : ℕ))) = (R sA ᵥ* K⁻¹) ⬝ᵥ C (v * (b j : ℕ)) at h
    change F ((sA * v) * (b j : ℕ)) = _
    rw [Nat.mul_assoc, h]
    simp only [vecMul, dotProduct, C, shiftedRectangle, RankInterpolationSpec.shiftedRectangle,
      Nat.mul_assoc]
  have h := coprimeRank_interpolation hr hab hdet ⟨sA * v, Nat.mul_pos hsA hv⟩
    ⟨sB, hsB⟩ (avoids_mul (listPrimeSupport_spec b).1 hsAB hvB) hsBA
    (hAB.mul_left hvBcop)
  change F ((sA * v) * sB) = (R (sA * v) ᵥ* K⁻¹) ⬝ᵥ C sB at h
  have harg : (sA * sB) * v = (sA * v) * sB := by ac_rfl
  rw [harg, h, hrow]
  change (((R sA ᵥ* K⁻¹) ᵥ* shiftedRectangle F a b v) ᵥ* K⁻¹) ⬝ᵥ C sB =
    (K⁻¹ *ᵥ C sB) ⬝ᵥ (R sA ᵥ* (K⁻¹ * shiftedRectangle F a b v))
  simp only [dotProduct_comm (K⁻¹ *ᵥ C sB), dotProduct_mulVec, vecMul_vecMul, mul_assoc]

/-- The commuting matrix family away from finitely many primes. -/
theorem exists_commuting_family : CommutingFamilySpec.commutingFamilyStatement := by
  classical
  intro F r hF hr
  obtain ⟨_, a, b, hab, hdet, hdisj⟩ := exists_maximal_coprime_minor hF hr
  obtain ⟨Q, hQ, hPQ, hcomm⟩ := commuting_transitions_off_primes hr hab hdet
  have haQ : listPrimeSupport a ⊆ Q := fun _ hp => hPQ (Finset.mem_union_left _ hp)
  have hbQ : listPrimeSupport b ⊆ Q := fun _ hp => hPQ (Finset.mem_union_right _ hp)
  let S := {M | ∃ v : ℕ, 0 < v ∧ Avoids v Q ∧ interpolationTransition F a b v = M}
  let W := Algebra.adjoin ℂ S
  have hW : IsMulCommutative W := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨u, hu, huQ, rfl⟩ _ ⟨v, hv, hvQ, rfl⟩ _
    exact hcomm u v hu hv huQ hvQ
  let T (v : ℕ) : W :=
    if hv : 0 < v ∧ Avoids v Q then
      ⟨interpolationTransition F a b v, Algebra.subset_adjoin ⟨v, hv.1, hv.2, rfl⟩⟩
    else 1
  have hT (v : ℕ) (hv : 0 < v) (hvQ : Avoids v Q) :
      (T v : Matrix (Fin r) (Fin r) ℂ) = interpolationTransition F a b v := by
    simp only [T, dite_eq_left (show 0 < v ∧ Avoids v Q from ⟨hv, hvQ⟩)]
  let forms (s : ℕ) : W →ₗ[ℂ] ℂ :=
    (matrixObservation
      (fun j => F (primeFreePart (listPrimeSupport b) s * (b j : ℕ)))
      ((rectangleMatrix F a b)⁻¹ *ᵥ
        fun i => F ((a i : ℕ) * primePart (listPrimeSupport b) s))).comp
      W.val.toLinearMap
  refine ⟨Q, W, hQ, fun x y => hW.is_comm.comm x y, T, forms, ?_, ?_, ?_⟩
  · apply Subtype.ext
    rw [hT 1 Nat.one_pos (fun p hp => (hQ p hp).not_dvd_one)]
    exact interpolationTransition_one hdet
  · intro u v hu hv huQ hvQ huv
    apply Subtype.ext
    change (T (u * v) : Matrix (Fin r) (Fin r) ℂ) =
      (T u : Matrix (Fin r) (Fin r) ℂ) * (T v : Matrix (Fin r) (Fin r) ℂ)
    rw [hT _ (Nat.mul_pos hu hv) (avoids_mul hQ huQ hvQ), hT u hu huQ, hT v hv hvQ]
    exact interpolationTransition_mul hr hab hdet u v hu hv
      (fun p hp => huQ p (hPQ hp)) (fun p hp => hvQ p (hPQ hp)) huv
  · intro s v hs hv hsQ hvQ
    let sB := primePart (listPrimeSupport b) s
    let sA := primeFreePart (listPrimeSupport b) s
    obtain ⟨hsB, hsA, hsBsupport, hsAB, hBA, hsplit⟩ :=
      primeParts_spec (listPrimeSupport b) s (listPrimeSupport_spec b).1 hs
    have hsBA : Avoids sB (listPrimeSupport a) := fun p hp hpd =>
      Finset.disjoint_left.mp hdisj hp (hsBsupport p ((listPrimeSupport_spec a).1 p hp) hpd)
    have hAs : sA ∣ s := ⟨sB, by simpa [Nat.mul_comm] using hsplit.symm⟩
    have hAv : sA.Coprime v := coprime_of_supported_of_avoids
      (fun p hp hd => hsQ p hp (hd.trans hAs)) hvQ
    have hvBcop : v.Coprime sB := (coprime_of_supported_of_avoids hsBsupport
      (fun p hp => hvQ p (hbQ hp))).symm
    change F (s * v) =
      matrixObservation (fun j => F (sA * (b j : ℕ)))
        ((rectangleMatrix F a b)⁻¹ *ᵥ fun i => F ((a i : ℕ) * sB)) ↑(T v)
    rw [hT v hv hvQ, ← hsplit, Nat.mul_comm sB sA]
    exact interpolate_split hr hab hdet hsA hsB hv hsAB hsBA
      (fun p hp => hvQ p (haQ hp)) (fun p hp => hvQ p (hbQ hp)) hBA.symm hAv hvBcop

end

end ArithmeticShiftLaws
