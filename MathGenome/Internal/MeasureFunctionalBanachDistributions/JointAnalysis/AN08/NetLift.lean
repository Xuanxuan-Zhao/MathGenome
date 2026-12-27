import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NetLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_CONSTRAINT_LIFT
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace JointAnalysis.AN08
universe u v

variable {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem liftTests {N m : ℕ} {K : Type} [Fintype K]
    (ξ : Fin N → (X →L[𝕜] 𝕜) →L[𝕜] 𝕜) (hξ : ∀ j, ‖ξ j‖ = 1)
    (A : Fin m → Fin N → 𝕜) (y : Fin m → X)
    (hy : ∀ i, ∑ j, A i j • ξ j = NormedSpace.inclusionInDoubleDual 𝕜 X (y i))
    (g : K → X →L[𝕜] 𝕜) (δ : ℝ) (hd : 0 < δ) :
    ∃ x : Fin N → X, (∀ j, ‖x j‖ ≤ 1 + δ) ∧
      (∀ i, ∑ j, A i j • x j = y i) ∧ ∀ j k, g k (x j) = ξ j (g k) := by
  let e := Fintype.equivFin (Fin N × K)
  let f := fun (l : Fin (Fintype.card (Fin N × K))) (j : Fin N) =>
    if j = (e.symm l).1 then g (e.symm l).2 else 0
  obtain ⟨x, hx, ha, hf⟩ := constraintLift 𝕜 X N m _ A f y
    (fun l => ∑ j, ξ j (f l j)) 1 ξ (fun j => (hξ j).le) hy (fun _ => rfl) δ hd
  refine ⟨x, hx, ha, fun j k => ?_⟩
  have h := hf (e (j,k))
  rw [Finset.sum_eq_single j, Finset.sum_eq_single j] at h <;> simp_all [f]

private theorem testVector (z : (X →L[𝕜] 𝕜) →L[𝕜] 𝕜) (hz : ‖z‖ = 1)
    (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ f : X →L[𝕜] 𝕜, ∀ x : X, f x = z f → 1 - δ ≤ ‖x‖ := by
  have h : ¬ ∀ f, ‖z f‖ ≤ (1 - δ) * ‖f‖ := by
    intro he
    exact (sub_lt_self (1 : ℝ) hd).not_ge (hz.ge.trans (z.opNorm_le_bound (sub_nonneg.mpr hd'.le) he))
  obtain ⟨f, hf⟩ := not_forall.mp h
  refine ⟨f, fun x hx => le_of_not_gt fun hlt => hf ?_⟩
  rw [← hx, mul_comm]
  exact (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _))


private theorem descend {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (J : X →ₗ[𝕜] V) (hj : Function.Injective J)
    (E : Submodule 𝕜 V) {N : ℕ} (ξ : Fin N → E)
    (hs : Submodule.span 𝕜 (Set.range ξ) = ⊤)
    (R : (Fin N → X) → Prop)
    (lift : ∀ (m : ℕ) (A : Fin m → Fin N → 𝕜) (y : Fin m → X),
      (∀ i, ∑ j, A i j • (ξ j).val = J (y i)) →
      ∃ x : Fin N → X, (∀ i, ∑ j, A i j • x j = y i) ∧ R x) :
    ∃ T : E →ₗ[𝕜] X, (∀ z : E, ∀ t : X, z.val = J t → T z = t) ∧
      R (fun j => T (ξ j)) := by
  classical
  let P := Fintype.linearCombination 𝕜 ξ
  have hp : Function.Surjective P := LinearMap.range_eq_top.mp
    ((Fintype.range_linearCombination 𝕜 ξ).trans hs)
  let D := E.subtype.comp P
  let W := J.range.comap D
  let a := Module.finBasis 𝕜 W
  have ha (i) : ∃ y, J y = D (a i).val := (a i).property
  choose y hy using ha
  let A := fun i => (a i).val
  have he (i) : ∑ j, A i j • (ξ j).val = J (y i) := by
    rw [hy]
    change _ = E.subtype (Fintype.linearCombination 𝕜 ξ (A i))
    rw [Fintype.linearCombination_apply, map_sum]
    simp only [map_smul, Submodule.subtype_apply]
  obtain ⟨x, hA, hr⟩ := lift _ A y he
  let Q := Fintype.linearCombination 𝕜 x
  have hw : (J.comp Q).comp W.subtype = D.comp W.subtype := by
    apply a.ext
    intro i
    change J (∑ j, A i j • x j) = D (a i).val
    rw [hA, hy]
  have fix (c : Fin N → 𝕜) (t : X) (ht : D c = J t) : Q c = t := by
    apply hj
    exact (LinearMap.congr_fun hw (⟨c, t, ht.symm⟩ : W)).trans ht
  have hk : P.ker ≤ Q.ker := by
    intro c hc
    apply LinearMap.mem_ker.mpr
    apply fix
    change E.subtype (P c) = J 0
    rw [LinearMap.mem_ker.mp hc, map_zero, map_zero]
  let T := P.liftOfSurjective hp ⟨Q, hk⟩
  have ht (c) : T (P c) = Q c := LinearMap.equivOfSurjective_apply hp hk
  have htj (j) : T (ξ j) = x j := by
    simpa [P, Q] using ht (Pi.single j 1)
  refine ⟨T, ?_, (funext htj).symm ▸ hr⟩
  · intro z t hz
    obtain ⟨c, rfl⟩ := hp z
    rw [ht]
    exact fix c t hz

set_option maxHeartbeats 400000 in
theorem netLift : Spec.netLift.{u,v} := by
  intro 𝕜 X _ _ _ _ E F _ _ N ξ hξ hs δ hd hd'
  classical
  let J : X →ₗ[𝕜] ((X →L[𝕜] 𝕜) →L[𝕜] 𝕜) :=
    (NormedSpace.inclusionInDoubleDual 𝕜 X).toLinearMap
  have hj : Function.Injective J := (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).injective
  choose f hf using fun j => testVector (ξ j).val (hξ j) δ hd hd'
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := 𝕜) (M := F)
  let g := Sum.elim f (fun i => (b i).val)

  let R := fun x : Fin N → X => (∀ j, ‖x j‖ ≤ 1 + δ) ∧
    ∀ j k, g k (x j) = (ξ j).val (g k)
  obtain ⟨T, hfix, hx, hg⟩ := descend (𝕜 := 𝕜) (X := X) (V := ((X →L[𝕜] 𝕜) →L[𝕜] 𝕜)) (N := N) J hj E ξ hs R (by
    intro m A y he
    obtain ⟨x, hx, ha, hg⟩ := liftTests (fun j => (ξ j).val) hξ A y he g δ hd
    exact ⟨x, ha, hx, hg⟩)
  refine ⟨T, hfix, ?_, ?_⟩
  · intro z l
    have hpair (j) : (J (T (ξ j))).toLinearMap.comp F.subtype =
        (ξ j).val.toLinearMap.comp F.subtype := by
      apply LinearMap.ext_on hb
      rintro _ ⟨i, rfl⟩
      exact hg j (.inr i)
    have hlin : (l.val.toLinearMap.comp T) =
        (NormedSpace.inclusionInDoubleDual 𝕜 (X →L[𝕜] 𝕜) l.val).toLinearMap.comp E.subtype := by
      apply LinearMap.ext_on hs
      rintro _ ⟨j, rfl⟩
      change l.val (T (ξ j)) = (ξ j).val l.val
      exact LinearMap.congr_fun (hpair j) l
    exact LinearMap.congr_fun hlin z
  · intro j
    exact ⟨hf j (T (ξ j)) (hg j (.inl j)), hx j⟩

end JointAnalysis.AN08
