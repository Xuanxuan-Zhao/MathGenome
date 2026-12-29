import Mathlib.GroupTheory.Perm.Finite
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ExteriorBounds
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.JacobianData
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.Normed.Operator.NNNorm

noncomputable section
namespace A056
variable {N M k : ℕ} {m : ℤ}

theorem orthonormal_unit {v : Fin k → E N} (h : Orthonormal ℝ v) :
    IsUnitSimple (m := k) (frameVector v) := by
  refine ⟨⟨by omega, Or.inr ⟨v, rfl⟩⟩, ?_⟩
  rw [exteriorLength_frame, frameLength, Matrix.gram_eq_one_iff_orthonormal.mpr h,
    Matrix.det_one, Real.sqrt_one]

theorem length_smul (s : ℝ) (ξ : ExteriorVector N m) :
    exteriorLength (m := m) (s • ξ) = |s| * exteriorLength ξ := by
  unfold exteriorLength asExteriorPower
  rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_comp, map_smul, norm_smul, Real.norm_eq_abs]

theorem frame_isometry {v : Fin k → E N} (h : Orthonormal ℝ v) :
    ∃ i : E k →ₗᵢ[ℝ] E N, v = fun j => i (EuclideanSpace.basisFun (Fin k) ℝ j) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let f := b.toBasis.constr ℝ v
  have e : f ∘ b.toBasis = v := funext fun i => Module.Basis.constr_basis _ _ _ _
  exact ⟨f.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (e.symm ▸ h), e.symm⟩

theorem image_length (A : E N →L[ℝ] E M) (i : E k →ₗᵢ[ℝ] E N) (s : ℝ) (hs : |s| = 1) :
    exteriorLength (m := k) (exteriorAction (m := k) A
      (s • frameVector (fun j => i (EuclideanSpace.basisFun (Fin k) ℝ j)))) =
      columnJacobian (A.comp i.toContinuousLinearMap) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let B := A.comp i.toContinuousLinearMap
  change exteriorLength (m := k) (s • frameVector (B ∘ b)) = columnJacobian B
  rw [length_smul, hs, one_mul, exteriorLength_frame, frameLength, columnJacobian,
    ← LinearMap.det_toMatrix b.toBasis]
  congr 2
  ext p q
  rw [Matrix.gram_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
    b.repr_apply_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rfl

theorem image_rank_loss (A : E N →L[ℝ] E M) (v : Fin k → E N)
    (h : ¬ LinearIndependent ℝ (A ∘ v)) : exteriorAction (m := k) A (frameVector v) = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  exact a.toAlternatingMap.map_linearDependent (A ∘ v) h

theorem frame_decomp (v : Fin k → E N) (h : LinearIndependent ℝ v) :
    ∃ (w : Fin k → E N) (s : ℝ), Orthonormal ℝ w ∧
      frameVector v = s • frameVector w ∧ |s| ≤ ∏ j, ‖v j‖ := by
  let P := Submodule.span ℝ (Set.range v)
  have hd : Module.finrank ℝ P = k := by simpa [P] using finrank_span_eq_card h
  letI : Fact (Module.finrank ℝ P = k) := ⟨hd⟩
  let b := (stdOrthonormalBasis ℝ P).reindex (finCongr hd)
  let u : Fin k → P := fun j => ⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩
  refine ⟨P.subtypeₗᵢ ∘ b, b.toBasis.det u, b.orthonormal.comp_linearIsometry _, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro a
    let g := a.toAlternatingMap.compLinearMap P.subtype
    have e := DFunLike.congr_fun (g.eq_smul_basis_det b.toBasis) u
    rw [AlternatingMap.smul_apply, smul_eq_mul, mul_comm] at e
    exact e
  · rw [← b.toBasis.orientation.volumeForm_robust' b]
    exact b.toBasis.orientation.abs_volumeForm_apply_le u

theorem unit_frame {ξ : ExteriorVector N k} (h : IsUnitSimple (m := k) ξ) :
    ∃ (v : Fin k → E N) (s : ℝ), Orthonormal ℝ v ∧ |s| = 1 ∧ ξ = s • frameVector v := by
  obtain ⟨⟨_, hz | ⟨v, rfl⟩⟩, he⟩ := h
  · have : k = 0 := by omega
    subst k
    let v : Fin 0 → E N := Fin.elim0
    have hv : Orthonormal ℝ v := ⟨fun i => i.elim0, fun i => i.elim0⟩
    let s := ξ (scalarCovector N 1)
    have eq : ξ = s • frameVector v := by
      apply ContinuousLinearMap.ext
      intro a
      obtain ⟨x, rfl⟩ := (scalarCovector N).surjective a
      rw [show x = x • (1 : ℝ) by simp, map_smul, map_smul, map_smul]
      change x • s = x • (s * 1)
      rw [mul_one]
    rw [eq, length_smul, (orthonormal_unit hv).2, mul_one] at he
    exact ⟨v, s, hv, he, eq⟩
  · change Fin k → E N at v
    change exteriorLength (m := k) (frameVector v) = 1 at he
    have hi : LinearIndependent ℝ v := by
      apply Matrix.linearIndependent_of_det_gram_ne_zero
      intro e
      rw [exteriorLength_frame, frameLength, e, Real.sqrt_zero] at he
      exact zero_ne_one he
    obtain ⟨w,s,hw,eq,_⟩ := frame_decomp v hi
    rw [eq, length_smul, (orthonormal_unit hw).2, mul_one] at he
    exact ⟨w,s,hw,he,eq⟩

theorem eval_unit_le {ξ : ExteriorVector N m} (h : IsUnitSimple ξ) (a : Covector N m) :
    |ξ a| ≤ ‖a‖ := by
  cases m with
  | negSucc n => exact False.elim ((by omega : ¬ 0 ≤ Int.negSucc n) h.1.1)
  | ofNat k =>
    obtain ⟨v,s,hv,hs,rfl⟩ := unit_frame (k := k) h
    change |s * a v| ≤ ‖a‖
    rw [abs_mul, hs, one_mul]
    change E N [⋀^Fin k]→L[ℝ] ℝ at a
    have e := a.le_opNorm v
    simpa only [Real.norm_eq_abs, hv.1, Finset.prod_const_one, mul_one] using! e

theorem comass_eq_norm (a : Covector N m) : comass a = ‖a‖ := by
  let S := {t : ℝ | ∃ ξ : ExteriorVector N m, IsUnitSimple ξ ∧ t = |ξ a|}
  have hb : ∀ t ∈ S, t ≤ ‖a‖ := by
    rintro _ ⟨ξ,h,rfl⟩
    exact eval_unit_le h a
  have hn : 0 ≤ comass a := by
    by_cases h : S.Nonempty
    · obtain ⟨_, ξ, hu, rfl⟩ := h
      exact (abs_nonneg _).trans (le_csSup (s := S) ⟨_,hb⟩ ⟨ξ,hu,rfl⟩)
    · change 0 ≤ sSup S
      rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
  apply le_antisymm
  · by_cases h : S.Nonempty
    · exact csSup_le h hb
    · change sSup S ≤ _
      rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
      exact norm_nonneg _
  cases m with
  | negSucc n =>
    letI := covector_outside (N := N) (m := Int.negSucc n) (Or.inl (by omega))
    simpa only [Subsingleton.elim a 0, norm_zero] using hn
  | ofNat k =>
    change E N [⋀^Fin k]→L[ℝ] ℝ at a
    apply a.opNorm_le_bound hn
    intro v
    change Fin k → E N at v
    by_cases hi : LinearIndependent ℝ v
    · obtain ⟨w,s,hw,e,hs⟩ := frame_decomp v hi
      have hu : |frameVector w a| ≤ sSup S :=
        le_csSup (s := S) ⟨_,hb⟩ ⟨_,orthonormal_unit hw,rfl⟩
      change ‖frameVector v a‖ ≤ _
      rw [Real.norm_eq_abs, e]
      change |s * frameVector w a| ≤ _
      rw [abs_mul, mul_comm]
      exact mul_le_mul hu hs (abs_nonneg _) hn
    · change ‖a.toAlternatingMap v‖ ≤ _
      rw [AlternatingMap.map_linearDependent _ _ hi, norm_zero]
      exact mul_nonneg hn (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem massNorm_eq_norm (ξ : ExteriorVector N m) : massNorm ξ = ‖ξ‖ := by
  rw [massNorm, ← ξ.sSup_unitClosedBall_eq_norm]
  congr 1
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right,
    Real.norm_eq_abs, comass_eq_norm]
  exact exists_congr fun a => and_congr_right fun _ => eq_comm

theorem pullback_bound (A : E N →L[ℝ] E M) (a : Covector M m) :
    comass (m := m) (exteriorPullback A m a) ≤ ‖A‖ ^ m.toNat * comass a := by
  rw [comass_eq_norm, comass_eq_norm, mul_comm]
  cases m with
  | negSucc n => simp [exteriorPullback]
  | ofNat k =>
    change E M [⋀^Fin k]→L[ℝ] ℝ at a
    have e := a.norm_compContinuousLinearMap_le A
    rw [Fintype.card_fin] at e
    exact e

theorem unit_norm_le {ξ : ExteriorVector N m} (h : IsUnitSimple ξ) : ‖ξ‖ ≤ 1 := by
  apply ξ.opNorm_le_bound zero_le_one
  intro a
  rw [one_mul, Real.norm_eq_abs]
  exact eval_unit_le h a

theorem frame_norm {v : Fin k → E N} (hv : Orthonormal ℝ v) : ‖frameVector v‖ = 1 := by
  apply le_antisymm (unit_norm_le (orthonormal_unit hv))
  let x := exteriorPower.ιMulti ℝ k v
  have hx : ‖x‖ = 1 := by
    have e := (orthonormal_unit hv).2
    rwa [exteriorLength, asExteriorPower_frame] at e
  let f := (innerSL ℝ x).toLinearMap
  let a := (exteriorDualEquiv N k).symm f
  have ev (w : Fin k → E N) : a w = inner ℝ x (exteriorPower.ιMulti ℝ k w) := by
    have e := (exteriorDualEquiv N k).apply_symm_apply f
    have d := DFunLike.congr_fun e (exteriorPower.ιMulti ℝ k w)
    change exteriorPower.alternatingMapLinearEquiv (forgetContinuityEquiv N k a)
      (exteriorPower.ιMulti ℝ k w) = _ at d
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at d
    exact d
  have ha : ‖a‖ ≤ 1 := by
    apply a.opNorm_le_bound zero_le_one
    intro w
    by_cases hi : LinearIndependent ℝ w
    · obtain ⟨u,s,hu,e,hs⟩ := frame_decomp w hi
      rw [ev, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hx, ← asExteriorPower_frame]
      change 1 * exteriorLength (m := k) (frameVector w) ≤ _
      rw [e, length_smul, (orthonormal_unit hu).2, mul_one]
      exact mul_le_mul_of_nonneg_left hs zero_le_one
    · change ‖a.toAlternatingMap w‖ ≤ _
      rw [a.toAlternatingMap.map_linearDependent w hi, norm_zero]
      positivity
  have e := (frameVector v).le_opNorm a
  change ‖a v‖ ≤ _ at e
  rw [ev, show exteriorPower.ιMulti ℝ k v = x from rfl, real_inner_self_eq_norm_sq, hx,
    one_pow, norm_one] at e
  exact e.trans (mul_le_of_le_one_right (norm_nonneg _) ha)

theorem unit_mass {ξ : ExteriorVector N m} (h : IsUnitSimple ξ) : massNorm ξ = 1 := by
  rw [massNorm_eq_norm]
  cases m with
  | negSucc n => exact False.elim ((by omega : ¬ 0 ≤ Int.negSucc n) h.1.1)
  | ofNat k =>
    obtain ⟨v,s,hv,hs,rfl⟩ := unit_frame (k := k) h
    change ‖s • frameVector v‖ = 1
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl | rfl
    · exact (congrArg Norm.norm (one_smul ℝ (frameVector v))).trans (frame_norm hv)
    · exact (congrArg Norm.norm (neg_one_smul ℝ (frameVector v))).trans ((norm_neg (frameVector v)).trans (frame_norm hv))

theorem comass_duality (a : Covector N m) :
    comass a = sSup {t : ℝ | ∃ ξ : ExteriorVector N m, massNorm ξ ≤ 1 ∧ t = |ξ a|} := by
  let S := {t : ℝ | ∃ ξ : ExteriorVector N m, massNorm ξ ≤ 1 ∧ t = |ξ a|}
  have hn : 0 ∈ S := ⟨0, by rw [massNorm_eq_norm]; exact le_trans (norm_zero (E := ExteriorVector N m)).le zero_le_one, by simp⟩
  have hb : ∀ t ∈ S, t ≤ ‖a‖ := by
    rintro _ ⟨ξ,h,rfl⟩
    rw [massNorm_eq_norm] at h
    rw [← Real.norm_eq_abs]
    exact (ξ.le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  apply le_antisymm
  · unfold comass
    by_cases h : {t : ℝ | ∃ ξ : ExteriorVector N m, IsUnitSimple ξ ∧ t = |ξ a|}.Nonempty
    · apply csSup_le h
      rintro _ ⟨ξ,hu,rfl⟩
      exact le_csSup (s := S) ⟨_,hb⟩ ⟨ξ,(unit_mass hu).le,rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
      exact le_csSup ⟨_,hb⟩ hn
  · rw [comass_eq_norm]
    exact csSup_le ⟨_,hn⟩ hb

open Equiv
open scoped TensorProduct
theorem wedgeNat_eval (l : E N →L[ℝ] ℝ) (b : Covector N k)
    (u : Fin (1+k) → E N)
    (h : ∀ j : Fin k, l (u (finSumFinEquiv (Sum.inr j))) = 0) :
    wedgeNat (i := 1) (j := k) (oneCovector l) b u =
      l (u (finSumFinEquiv (Sum.inl 0))) * b (fun j => u (finSumFinEquiv (Sum.inr j))) := by
  classical
  let a : E N [⋀^Fin 1]→ₗ[ℝ] ℝ := (oneCovector l).toAlternatingMap
  let c : E N [⋀^Fin k]→ₗ[ℝ] ℝ := b.toAlternatingMap
  let v : Fin 1 ⊕ Fin k → E N := u ∘ finSumFinEquiv
  have e : wedgeNat (i := 1) (j := k) (oneCovector l) b u =
      TensorProduct.lid ℝ ℝ ((a.domCoprod c) v) := by
    unfold wedgeNat
    generalize_proofs
    let d := ((TensorProduct.lid ℝ ℝ).toLinearMap.compAlternatingMap
      (a.domCoprod c)).domDomCongr (finSumFinEquiv (m := 1) (n := k))
    change (forgetContinuityEquiv N (1+k)) ((forgetContinuityEquiv N (1+k)).symm d) u = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [e, AlternatingMap.domCoprod_apply, MultilinearMap.sum_apply]
  let idq : Perm.ModSumCongr (Fin 1) (Fin k) := Quotient.mk'' 1
  erw [Finset.sum_eq_single idq]
  · unfold idq
    rw [AlternatingMap.domCoprod.summand_mk'', map_one, one_smul]
    rfl
  · intro q _ hq
    induction q using Quotient.inductionOn' with
    | _ σ =>
      rw [AlternatingMap.domCoprod.summand_mk'', smul_apply,
        MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
      have hz : l (v (σ (Sum.inl 0))) = 0 := by
        cases he : σ (Sum.inl 0) with
        | inr j => exact h j
        | inl j =>
          exfalso
          apply hq
          symm
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply, inv_one, one_mul]
          apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
          rintro _ ⟨i,rfl⟩
          exact ⟨j, by rw [Subsingleton.elim i 0, he]⟩
      change _ • (l (v (σ (Sum.inl 0))) ⊗ₜ[ℝ] _) = _
      rw [hz, TensorProduct.zero_tmul, smul_zero]
  · simp

private theorem adapted_basis {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V = 1+k) (f : V →L[ℝ] ℝ) :
    ∃ b : OrthonormalBasis (Fin (1+k)) ℝ V,
      ∀ x, f x = ‖f‖ * inner ℝ (b (finSumFinEquiv (Sum.inl (0 : Fin 1)))) x := by
  by_cases h : f = 0
  · exact ⟨(stdOrthonormalBasis ℝ V).reindex (finCongr hd), by simp [h]⟩
  let y := (InnerProductSpace.toDual ℝ V).symm f
  have hy : ‖y‖ = ‖f‖ := (InnerProductSpace.toDual ℝ V).symm.norm_map _
  have hn := norm_ne_zero_iff.mpr h
  let z := ‖f‖⁻¹ • y
  have hz : ‖z‖ = 1 := by
    rw [show z = _ from rfl, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hy, inv_mul_cancel₀ hn]
  let i : Fin (1+k) := finSumFinEquiv (Sum.inl (0 : Fin 1))
  have hu : Orthonormal ℝ (({i} : Set (Fin (1+k))).domRestrict (fun _ => z)) :=
    ⟨fun _ => hz, fun _ _ hne => False.elim (hne (Subsingleton.elim _ _))⟩
  obtain ⟨b,hb⟩ := hu.exists_orthonormalBasis_extension_of_card_eq (by simpa using hd)
  refine ⟨b, fun x => ?_⟩
  change f x = ‖f‖ * inner ℝ (b i) x
  rw [hb i rfl]
  change f x = ‖f‖ * inner ℝ (‖f‖⁻¹ • y) x
  rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  exact InnerProductSpace.toDual_symm_apply.symm

private theorem adapted_frame (l : E N →L[ℝ] ℝ) (v : Fin (1+k) → E N)
    (hv : Orthonormal ℝ v) :
    let P := Submodule.span ℝ (Set.range v)
    let r := ‖l.comp P.subtypeL‖
    ∃ (w : Fin k → E N) (t : ℝ), Orthonormal ℝ w ∧ |t| = 1 ∧
      (r = 1 → Submodule.span ℝ (Set.range w) = P ⊓ l.ker) ∧
      ∀ b : Covector N k, wedgeNat (i := 1) (j := k) (oneCovector l) b v =
        t * (r * b w) := by
  intro P r
  have hd : Module.finrank ℝ P = 1+k := by simpa [P] using finrank_span_eq_card hv.linearIndependent
  obtain ⟨B,hB⟩ := adapted_basis hd (l.comp P.subtypeL)
  let i : Fin (1+k) := finSumFinEquiv (Sum.inl (0 : Fin 1))
  let j : Fin k → Fin (1+k) := fun n => finSumFinEquiv (Sum.inr n : Fin 1 ⊕ Fin k)
  let u := P.subtypeₗᵢ ∘ B
  have hu : Orthonormal ℝ u := B.orthonormal.comp_linearIsometry _
  let w := u ∘ j
  have hw : Orthonormal ℝ w := hu.comp j (finSumFinEquiv.injective.comp Sum.inr_injective)
  have hz (n : Fin k) : l (w n) = 0 := by
    change (l.comp P.subtypeL) (B (j n)) = _
    rw [hB, B.orthonormal.2 (show i ≠ j n from fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)), mul_zero]
  let x : Fin (1+k) → P := fun n => ⟨v n, Submodule.subset_span (Set.mem_range_self n)⟩
  let t := B.toBasis.det x
  have e : frameVector v = t • frameVector u := by
    apply ContinuousLinearMap.ext
    intro a
    let g := a.toAlternatingMap.compLinearMap P.subtype
    have d := DFunLike.congr_fun (g.eq_smul_basis_det B.toBasis) x
    rw [smul_apply, smul_eq_mul, mul_comm] at d
    exact d
  have ht := (orthonormal_unit hv).2
  rw [e, length_smul, (orthonormal_unit hu).2, mul_one] at ht
  refine ⟨w,t,hw,ht,?_,?_⟩
  · intro hr
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨n,rfl⟩
      exact ⟨(B (j n)).property,hz n⟩
    · intro y hy
      let z : P := ⟨y,hy.1⟩
      have h0 : inner ℝ (B i) z = 0 := by
        have hh : (l.comp P.subtypeL) z = 0 := hy.2
        unfold r at hr
        rw [hB, hr, one_mul] at hh
        exact hh
      change P.subtype z ∈ _
      rw [← B.sum_repr' z, map_sum]
      apply Submodule.sum_mem
      intro a _
      obtain ⟨p,rfl⟩ := (finSumFinEquiv (m := 1) (n := k)).surjective a
      rw [map_smul]
      cases p with
      | inl n =>
        rw [Subsingleton.elim n 0, h0, zero_smul]
        exact Submodule.zero_mem _
      | inr n => exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))
  · intro b
    change frameVector v (wedgeNat (i := 1) (j := k) (oneCovector l) b) = _
    rw [e]
    change t * wedgeNat (i := 1) (j := k) (oneCovector l) b u = _
    rw [wedgeNat_eval l b u hz]
    have hi : l (u i) = r := by
      change (l.comp P.subtypeL) (B i) = _
      rw [hB, real_inner_self_eq_norm_sq, B.orthonormal.1, one_pow, mul_one]
    rw [hi]
    rfl

theorem signed_unit {v : Fin k → E N} (hv : Orthonormal ℝ v) {s : ℝ} (hs : |s| = 1) :
    IsUnitSimple (m := k) (s • frameVector v) := by
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · by_cases hk : k = 0
    · exact Or.inl (by simp [hk])
    let i : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    refine Or.inr ⟨Function.update v i (s • v i), ?_⟩
    apply ContinuousLinearMap.ext
    intro a
    change E N [⋀^Fin k]→L[ℝ] ℝ at a
    change s • a.toAlternatingMap v = a.toAlternatingMap (Function.update v i (s • v i))
    rw [AlternatingMap.map_update_smul, Function.update_eq_self]
  · rw [length_smul, hs, (orthonormal_unit hv).2, one_mul]

private def castWedge (m n : ℤ) (h : 1+n=m) (l : E N →L[ℝ] ℝ) :
    Covector N n →L[ℝ] Covector N m :=
  Eq.mp (congrArg (fun r : ℤ => Covector N n →L[ℝ] Covector N r) h)
    (wedge (p := 1) (q := n) (oneCovector l))

private theorem wedge_pos (l : E N →L[ℝ] ℝ) (b : Covector N k) :
    comass (m := ↑(1+k : ℕ)) (wedgeNat (i := 1) (j := k) (oneCovector l) b) ≤
      ‖l‖ * comass (m := k) b := by
  let a := wedgeNat (i := 1) (j := k) (oneCovector l) b
  rw [comass_eq_norm b]
  let S := {t : ℝ | ∃ ξ : ExteriorVector N (↑(1+k : ℕ)), IsUnitSimple (m := ↑(1+k : ℕ)) ξ ∧ t = |ξ a|}
  change sSup S ≤ _
  by_cases h : S.Nonempty
  · apply csSup_le h
    rintro _ ⟨ξ,hξ,rfl⟩
    obtain ⟨v,s,hv,hs,rfl⟩ := unit_frame hξ
    obtain ⟨w,t,hw,ht,_,he⟩ := adapted_frame l v hv
    change |s * wedgeNat (i := 1) (j := k) (oneCovector l) b v| ≤ _
    rw [he, abs_mul, hs, one_mul, abs_mul, ht, one_mul, abs_mul]
    rw [abs_of_nonneg (norm_nonneg (l.comp (Submodule.span ℝ (Set.range v)).subtypeL))]
    apply mul_le_mul _ (eval_unit_le (orthonormal_unit hw) b) (abs_nonneg _) (norm_nonneg _)
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact l.le_opNorm x.val
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    positivity

private theorem cast_bound (m n : ℤ) (h : 1+n=m) (l : E N →L[ℝ] ℝ) (b : Covector N n) :
    comass (m := m) (castWedge m n h l b) ≤ ‖l‖ * comass b := by
  subst m
  cases n with
  | ofNat k => exact wedge_pos (k := k) l b
  | negSucc k =>
    rw [comass_eq_norm, comass_eq_norm]
    change ‖(0 : Covector N (.negSucc k) →L[ℝ] Covector N (1+Int.negSucc k)) b‖ ≤ _
    simp
    <;> positivity

theorem wedge_bound (m : ℤ) (l : E N →L[ℝ] ℝ) (b : Covector N (m-1)) :
    comass (m := m) (wedgeOne m l b) ≤ ‖l‖ * comass (m := m-1) b :=
  cast_bound m (m-1) (by omega) l b

private theorem cast_kernel (d : ℕ) (n : ℤ) (h : 1+n=↑d) (hn : n = ↑k)
    (l : E N →L[ℝ] ℝ) (v : Fin d → E N) (s : ℝ)
    (hv : Orthonormal ℝ v) (hs : |s| = 1)
    (hr : ‖l.comp (Submodule.span ℝ (Set.range v)).subtypeL‖ = 1) :
    let η : ExteriorVector N n := (s • frameVector v).comp (castWedge d n h l)
    IsUnitSimple (m := n) η ∧ massNorm (m := n) η = 1 ∧
    ∃ (w : Fin k → E N) (t : ℝ), Orthonormal ℝ w ∧ |t| = 1 ∧
      Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range v) ⊓ l.ker ∧
      ∀ b : Covector N n, η b = t * b (fun j => w (Fin.cast (by rw [hn]; rfl) j)) := by
  subst n
  have hd : d = 1+k := by omega
  subst d
  intro η
  obtain ⟨w,t,hw,ht,hker,he⟩ := adapted_frame l v hv
  have hst : |s*t| = 1 := by rw [abs_mul, hs, ht, one_mul]
  have hy : η = (s*t) • frameVector w := by
    apply ContinuousLinearMap.ext
    intro b
    change s * wedgeNat (i := 1) (j := k) (oneCovector l) b v = s*t * b w
    rw [he, hr, one_mul, mul_assoc]
  rw [hy]
  exact ⟨signed_unit hw hst, unit_mass (signed_unit hw hst),w,s*t,hw,hst,hker hr,fun b => rfl⟩

theorem contract_kernel (l : E N →L[ℝ] ℝ) (v : Fin (k+1) → E N) (s : ℝ)
    (hv : Orthonormal ℝ v) (hs : |s| = 1)
    (hr : ‖l.comp (Submodule.span ℝ (Set.range v)).subtypeL‖ = 1) :
    let η := contract (m := ↑(k+1)) l (s • frameVector v)
    IsUnitSimple (m := ↑(k+1 : ℕ) - 1) η ∧ massNorm (m := ↑(k+1 : ℕ) - 1) η = 1 ∧
    ∃ (w : Fin k → E N) (t : ℝ), Orthonormal ℝ w ∧ |t| = 1 ∧
      Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range v) ⊓ l.ker ∧
      ∀ b : Covector N (↑(k+1 : ℕ) - 1), η b =
        t * b (fun j => w (Fin.cast (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; rfl) j)) :=
  cast_kernel (k := k) (k+1) (((k+1 : ℕ) : ℤ) - 1) (by omega) (by omega) l v s hv hs hr

end A056
