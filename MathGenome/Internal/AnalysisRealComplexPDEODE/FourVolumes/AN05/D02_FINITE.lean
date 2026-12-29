import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PrimitiveCoordinate
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_FINITE
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Polynomial Filter Topology
namespace FourVolumes.AN05
namespace FiniteProjection

variable {A R K L : Type} [CommRing A] [CommRing R] [Field K] [Field L]

/-- Reverse a monic equation of the inverse and translate back by a. -/
lemma unitPolynomial (f : A →+* R) (hf : f.Finite) (x : R) (a : A)
    (h : IsUnit (x - f a)) :
    ∃ H : A[X], H.eval₂ f x = 0 ∧ H.eval a = 1 := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨p,hp,he⟩ := hf.to_isIntegral (↑(u⁻¹) : R)
  refine ⟨p.reverse.comp (X - C a), ?_, ?_⟩
  · rw [eval₂_comp, eval₂_sub, eval₂_X, eval₂_C, ← hu]
    exact (eval₂_reverse_eq_zero_iff f (↑(u⁻¹) : R) p).mpr he
  · rw [eval_comp, eval_sub, eval_X, eval_C, sub_self, ← coeff_zero_eq_eval_zero, coeff_zero_reverse,
      hp.leadingCoeff]

/-- Every nonzero residue value is excluded by a polynomial in the kernel
whose value at a lift is one. -/
lemma special (f : A →+* R) (hf : f.Finite) (e : A →+* ℂ) (x : R)
    (hu : ∀ c : ℂ, c ≠ 0 → ∃ a, e a = c ∧ IsUnit (x - f a))
    (W : A[X]) (hm : W.Monic)
    (hd : ∀ H : A[X], H.eval₂ f x = 0 → W ∣ H) :
    W.map e = X ^ W.natDegree := by
  classical
  have hs := IsAlgClosed.splits (W.map e)
  have hroots : ((W.map e).roots.map (X - C ·)) =
      (W.map e).roots.map (fun _ => (X : ℂ[X])) := by
    refine Multiset.map_congr rfl fun c hc => ?_
    by_cases hz : c = 0
    · simp [hz]
    obtain ⟨a,ha,h⟩ := hu c hz
    obtain ⟨H,hH,h1⟩ := unitPolynomial f hf x a h
    have hw : (W.map e).eval c = 0 := (mem_roots (hm.map e).ne_zero).mp hc
    have h0 : (H.map e).eval c = 0 := by
      obtain ⟨p,rfl⟩ := hd H hH
      rw [Polynomial.map_mul, eval_mul, hw, zero_mul]
    rw [← ha, eval_map, eval₂_hom, h1, map_one] at h0
    exact (one_ne_zero h0).elim
  conv_lhs => rw [hs.eq_prod_roots_of_monic (hm.map e), hroots]
  simp [← hs.natDegree_eq_card_roots, hm.natDegree_map]

variable {n d : ℕ} {P : Ideal (Rn n)} (b : ProjectionBase P d)
    (ι : ProjectionK d →+* ProjectionL P)
    (he : ∀ a, ι (algebraMap (ProjectionA d) (ProjectionK d) a) =
      algebraMap (ProjectionR P) (ProjectionL P) (projectionInclusion b a))

include he in
lemma specialize (t : Rn n) (ht : germValue 0 t = 0)
    (W : (ProjectionA d)[X]) (hw : ProjectionMinimal ι (Ideal.Quotient.mk P t) W) :
    W.map (germValue 0) = X ^ W.natDegree := by
  apply special (projectionInclusion b) b.finite _ (Ideal.Quotient.mk P t) _ W hw.1
  · intro H hH
    let j := algebraMap (ProjectionA d) (ProjectionK d)
    let r := algebraMap (ProjectionR P) (ProjectionL P)
    apply (Polynomial.map_dvd_map j (IsFractionRing.injective _ _) hw.1).mp
    apply hw.2.2
    rw [eval₂_map, show ι.comp j = r.comp (projectionInclusion b) from RingHom.ext he,
      ← hom_eval₂, hH, map_zero]
  · intro c hc
    let a : Rn d := ⟨_, fun _ => c, ⟨Set.univ, isOpen_univ, Set.mem_univ _,
      (holomorphicIff isOpen_univ).2 (differentiableOn_const _)⟩, rfl⟩
    refine ⟨a,rfl,?_⟩
    have ha : germValue 0 (b.pull a) = c := by
      change Germ.valueRingHom (b.pull a).val = c
      rw [b.pull_eq a (fun _ => c) rfl]
      rfl
    have h : IsUnit (t - b.pull a) := by
      rw [germUnit, map_sub, ht, ha, zero_sub]
      exact neg_ne_zero.mpr hc
    have h' := h.map (Ideal.Quotient.mk P)
    rw [map_sub] at h'
    exact h'

lemma recover [Nontrivial A] (f : A →+* R) (j : A →+* K) (r : R →+* L) (i : K →+* L)
    (hr : Function.Injective r) (e : ∀ a, i (j a) = r (f a))
    (δ : A) (x t : R) (q : ℕ) (hq : 0 < q) (v : Fin q → K)
    (hv : r x = ∑ k, i (v k) * r t ^ k.val)
    (ha : ∀ k, ∃ a, j a = j δ * v k) :
    ∃ B : A[X], B.natDegree < q ∧ f δ * x = B.eval₂ f t := by
  choose a ha using ha
  refine ⟨∑ k : Fin q, C (a k) * X ^ k.val, ?_, ?_⟩
  · apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hq Nat.one_pos)
    apply natDegree_sum_le_of_forall_le
    intro k _
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    omega
  · apply hr
    change r (f δ * x) = r (eval₂RingHom f t _)
    rw [map_mul, hv, Finset.mul_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change _ = r (eval₂ f t (C (a k) * X ^ k.val))
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow, ← e, ← e,
      ha, map_mul, mul_assoc]


lemma minimal (x : ProjectionR P) (W : (ProjectionA d)[X]) (hm : W.Monic)
    (h : letI := ι.toAlgebra
         W.map (algebraMap (ProjectionA d) (ProjectionK d)) =
           minpoly (ProjectionK d) (algebraMap (ProjectionR P) (ProjectionL P) x)) :
    ProjectionMinimal ι x W := by
  let := ι.toAlgebra
  let y := algebraMap (ProjectionR P) (ProjectionL P) x
  refine ⟨hm, ?_, ?_⟩
  · rw [h]
    exact minpoly.aeval (ProjectionK d) y
  · intro G hG
    rw [h]
    exact minpoly.dvd (ProjectionK d) y hG

end FiniteProjection

open FiniteProjection

attribute [-instance] OreLocalization.instSMulOfIsScalarTower in
set_option maxHeartbeats 1200000 in
theorem finiteProjectionAlgebra : Expected.finiteProjectionAlgebra := by
  intro n P hp
  obtain ⟨d,b,_,_,_,ι,hi,he,hgen⟩ := finiteBase P
  obtain ⟨models,θ,Q,q,form,triv,_,hm,hQ,deg,hq,hδ,h1,power,clear⟩ :=
    primitiveCoordinate b ι he hgen
  let j := algebraMap (ProjectionA d) (ProjectionK d)
  let r := algebraMap (ProjectionR P) (ProjectionL P)
  have hint (x : ProjectionR P) : (ι.comp j).IsIntegralElem (r x) := by
    obtain ⟨H,hH,e⟩ := b.finite.to_isIntegral x
    change H.eval₂ (projectionInclusion b) x = 0 at e
    refine ⟨H,hH,?_⟩
    rw [show ι.comp j = r.comp (projectionInclusion b) from RingHom.ext he,
      ← hom_eval₂, e, map_zero]
  have hB (i : {i : Fin n // d ≤ i.val}) :
      ∃ B : (ProjectionA d)[X], B.natDegree < q ∧
        projectionInclusion b (projectionDelta Q) * projectionCoordinate b i.val =
          B.eval₂ (projectionInclusion b) θ := by
    let x := projectionCoordinate b i.val
    obtain ⟨v,hv,_⟩ := power (r x)
    exact recover (projectionInclusion b) j r ι (IsFractionRing.injective _ _) he
      (projectionDelta Q) x θ q hq v hv (clear _ v (hint x) hv)
  choose B degB rel using hB
  have hW (i : Fin n) : ∃ W, ProjectionMinimal ι (projectionCoordinate b i) W := by
    obtain ⟨W,hW,e⟩ := models _ (hint (projectionCoordinate b i))
    exact ⟨W, minimal ι _ W hW e⟩
  choose W minW using hW
  have minQ := minimal ι θ Q hm hQ
  refine ⟨d,b,⟨⟨ι,hi,he,q,hq,θ,form,triv,power,Q,minQ,deg,?_,hδ,h1,
    B,degB,rel,W,minW,?_⟩⟩⟩
  · obtain ⟨c,t,rfl,ht⟩ := form
    rw [← deg]
    apply specialize b ι he t _ Q minQ
    change Germ.valueRingHom t.val = 0
    rw [ht]
    change (∑ i : Fin n, if d ≤ i.val then c i * b.coords 0 i else 0) = 0
    simp
  · intro i
    apply specialize b ι he (b.z i) _ _ (minW i)
    change Germ.valueRingHom (b.z i).val = 0
    rw [b.z_eq]
    change b.coords 0 i = 0
    simp

end FourVolumes.AN05
