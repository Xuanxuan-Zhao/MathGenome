import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FiniteBase
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_FINITE_QUOTIENT
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PrimitiveCoordinate
import Mathlib.RingTheory.Discriminant
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Perfect

noncomputable section
open Polynomial Filter Topology
namespace FourVolumes.AN05
namespace Primitive
variable {A K L : Type} [CommRing A] [Field K] [Field L] [Algebra K L]

section
variable [FiniteDimensional K L] [Algebra.IsSeparable K L] (B : PowerBasis K L)

lemma resultantNorm :
    let p := minpoly K B.gen
    resultant p p.derivative p.natDegree (p.natDegree - 1) =
      Algebra.norm K (aeval B.gen p.derivative) := by
  classical
  intro p
  let E := AlgebraicClosure K
  let f := algebraMap K E
  have hm : p.Monic := minpoly.monic (IsIntegral.of_finite K _)
  apply f.injective
  rw [← resultant_map_map, ← derivative_map, ← hm.natDegree_map f,
    resultant_eq_prod_eval _ _ _ (natDegree_derivative_le _) (IsAlgClosed.splits _),
    (hm.map f).leadingCoeff, one_pow, one_mul]
  unfold f
  rw [Algebra.norm_eq_prod_embeddings K E,
    Fintype.prod_equiv B.liftEquiv' (fun σ : L →ₐ[K] E => σ (aeval B.gen p.derivative))
      (fun x => (p.map (algebraMap K E)).derivative.eval x.val) ?_,
    Finset.prod_mem_multiset _ _ (p.map (algebraMap K E)).derivative.eval (fun _ => rfl),
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots (.map (Algebra.IsSeparable.isSeparable K B.gen)))]
  intro σ
  rw [PowerBasis.liftEquiv'_apply_coe, derivative_map, eval_map, ← aeval_algHom_apply, aeval_def]

variable [Algebra A K]

lemma discrMap {Q : A[X]} (hm : Q.Monic)
    (he : Q.map (algebraMap A K) = minpoly K B.gen) :
    algebraMap A K Q.discr = Algebra.discr K B.basis := by
  have hd : Q.natDegree = Module.finrank K L := by
    rw [← hm.natDegree_map (algebraMap A K), he, B.natDegree_minpoly, B.finrank]
  have h := congrArg (algebraMap A K) (resultant_deriv
    (natDegree_pos_iff_degree_pos.mp (hd.symm ▸ Module.finrank_pos : 0 < Q.natDegree)))
  rw [← resultant_map_map, ← derivative_map, ← hm.natDegree_map (algebraMap A K), he,
    resultantNorm B, hm.leadingCoeff, mul_one, map_mul, map_pow, map_neg, map_one,
    B.natDegree_minpoly, ← B.finrank] at h
  rw [Algebra.discr_powerBasis_eq_norm, h, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
    one_pow, one_mul]

variable [Algebra A L] [IsScalarTower A K L] [IsFractionRing A K] [IsIntegrallyClosed A]

omit [Algebra.IsSeparable K L] in
open Matrix Algebra in
lemma clearCoordinates (ht : IsIntegral A B.gen) {g : L} (hg : IsIntegral A g)
    (i : Fin B.dim) :
    ∃ a : A, algebraMap A K a = Algebra.discr K B.basis * B.basis.equivFun g i := by
  let T := traceMatrix K B.basis
  have h : T.cramer (fun j => Algebra.trace K L (g * B.basis j)) =
      T.det • B.basis.equivFun g := by
    rw [← traceMatrix_of_basis_mulVec, cramer_eq_adjugate_mulVec, mulVec_mulVec]
    change (T.adjugate * T) *ᵥ _ = _
    rw [adjugate_mul, smul_mulVec, one_mulVec]
  change (T.det • B.basis.equivFun g) i ∈ (⊥ : Subalgebra A K)
  rw [← h, cramer_apply, det_apply]
  refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.zsmul_mem _
    (Subalgebra.prod_mem _ fun j _ => ?_) _
  by_cases e : j = i
  · simp only [updateCol_apply, e, T, PowerBasis.coe_basis]
    exact mem_bot.2 (IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_trace (hg.mul (ht.pow _))))
  · simp only [updateCol_apply, e, T, PowerBasis.coe_basis]
    exact mem_bot.2 (IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_trace ((ht.pow _).mul (ht.pow _))))
end

/-- Inductively avoid a finite family of hyperplanes by translating along
one coordinate direction. Each earlier constraint forbids at most one step. -/
lemma avoid {I J E : Type} [Fintype I] [Field E] [CharZero E]
    (f : J → I → E) (hf : ∀ j, ∃ i, f j i ≠ 0) (s : Finset J) :
    ∃ c : I → ℕ, ∀ j ∈ s, ∑ i, (c i : E) * f j i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨i,hi⟩ := hf j
    let a := fun k => ∑ l, (c l : E) * f k l
    let bad := fun k => {m : ℕ | a k + (m : E) * f k i = 0}
    have fin (k) (hk : k ∈ insert j s) : (bad k).Finite := by
      apply Set.Subsingleton.finite
      intro m hm n hn
      change a k + (m : E) * f k i = 0 at hm
      change a k + (n : E) * f k i = 0 at hn
      by_cases e : f k i = 0
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · exact (hi e).elim
        · rw [e, mul_zero, add_zero] at hm
          exact (hc k hk hm).elim
      exact Nat.cast_injective (R := E) (mul_right_cancel₀ e (add_left_cancel (hm.trans hn.symm)))
    obtain ⟨m,hm⟩ := (Set.finite_iUnion (fun k : ↥(insert j s) => fin k k.property)).exists_notMem
    refine ⟨fun l => c l + if l = i then m else 0, fun k hk => ?_⟩
    have h : m ∉ bad k := fun h => hm (Set.mem_iUnion.mpr ⟨⟨k,hk⟩,h⟩)
    simpa [Nat.cast_add, add_mul, Finset.sum_add_distrib, ite_mul, a, bad] using h

variable {I : Type} [Fintype I] (K) (z : I → L)
def Generates : Prop :=
  ∀ F : Subfield L, (∀ x, algebraMap K L x ∈ F) → (∀ i, z i ∈ F) → F = ⊤

lemma finite (h : Generates K z) (hz : ∀ i, IsIntegral K (z i)) :
    FiniteDimensional K L := by
  let S := IntermediateField.adjoin K (Set.range z)
  have e : S = ⊤ := IntermediateField.toSubfield_injective
    (h S.toSubfield S.algebraMap_mem fun i =>
      IntermediateField.subset_adjoin K _ (Set.mem_range_self i))
  have hS : FiniteDimensional K S :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i,rfl⟩; exact hz i)
  rw [e] at hS
  let u : (⊤ : IntermediateField K L) ≃ₐ[K] L := IntermediateField.topEquiv
  exact Module.Finite.of_surjective u.toLinearMap u.surjective

lemma separate [FiniteDimensional K L] [CharZero K] (h : Generates K z) :
    ∃ c : I → ℕ, (Function.Surjective (algebraMap K L) → c = 0) ∧
      Function.Injective (fun σ : L →ₐ[K] AlgebraicClosure K => σ (∑ i, (c i : L) * z i)) := by
  classical
  by_cases hs : Function.Surjective (algebraMap K L)
  · refine ⟨0,fun _ => rfl,fun σ τ _ => ?_⟩
    ext x
    obtain ⟨y,rfl⟩ := hs x
    rw [σ.commutes, τ.commutes]
  let H := L →ₐ[K] AlgebraicClosure K
  let J := {p : H × H // p.1 ≠ p.2}
  let f : J → I → AlgebraicClosure K := fun p i => p.val.1 (z i) - p.val.2 (z i)
  have hf : ∀ j, ∃ i, f j i ≠ 0 := by
    rintro ⟨⟨σ,τ⟩,hne⟩
    by_contra! e
    have eq := h (RingHom.eqLocusField σ.toRingHom τ.toRingHom)
      (fun x => (σ.commutes x).trans (τ.commutes x).symm) (fun i => sub_eq_zero.mp (e i))
    apply hne
    ext x
    exact show x ∈ RingHom.eqLocusField σ.toRingHom τ.toRingHom from eq.symm ▸ Subfield.mem_top x
  obtain ⟨c,hc⟩ := avoid f hf Finset.univ
  refine ⟨c,fun h => (hs h).elim,fun σ τ e => ?_⟩
  by_contra ne
  apply hc ⟨(σ,τ),ne⟩ (Finset.mem_univ _)
  simp only [map_sum, map_mul, map_natCast] at e
  simp only [f, mul_sub, Finset.sum_sub_distrib, sub_eq_zero, e]

lemma power [FiniteDimensional K L] [CharZero K] (x : L)
    (h : Function.Injective (fun σ : L →ₐ[K] AlgebraicClosure K => σ x)) :
    ∃ B : PowerBasis K L, B.gen = x := by
  have e := (Field.primitive_element_iff_algHom_eq_of_eval' K (AlgebraicClosure K)
    (fun _ => IsAlgClosed.splits _) x).mpr h
  let D := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite K x)
  exact ⟨D.map ((IntermediateField.equivOfEq e).trans IntermediateField.topEquiv), rfl⟩

lemma coordinates (B : PowerBasis K L) (g : L) (v : Fin B.dim → K) :
    (g = ∑ i, algebraMap K L (v i) * B.gen ^ i.val) ↔ v = B.basis.equivFun g := by
  rw [← B.basis.equivFun.symm_apply_eq, Module.Basis.equivFun_symm_apply]
  simp only [B.basis_eq_pow, Algebra.smul_def, eq_comm]

variable {n d : ℕ} {P : Ideal (Rn n)}

lemma form (b : ProjectionBase P d) (c : Fin n → ℕ) :
    ∃ t : Rn n, Ideal.Quotient.mk P t =
      ∑ i, (c i : ProjectionR P) * (if d ≤ i.val then projectionCoordinate b i else 0) ∧
      t.val = ((fun x => ∑ i : Fin n, if d ≤ i.val then (c i : ℂ) * b.coords x i else 0) :
          Germ (𝓝 (0 : Cn n)) ℂ) := by
  refine ⟨∑ i, (c i : Rn n) * (if d ≤ i.val then b.z i else 0), ?_, ?_⟩
  · simp [map_sum, apply_ite, projectionCoordinate]
  let u := (germRing (0 : Cn n)).subtype
  let v : (Cn n → ℂ) →+* Germ (𝓝 (0 : Cn n)) ℂ := Germ.coeRingHom _
  change u _ = v _
  have h : (fun x => ∑ i : Fin n, if d ≤ i.val then (c i : ℂ) * b.coords x i else 0) =
      ∑ i : Fin n, (fun x => if d ≤ i.val then (c i : ℂ) * b.coords x i else 0) := by
    ext x
    rw [Finset.sum_apply]
  rw [h, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_natCast]
  by_cases e : d ≤ i.val
  · simp only [ite_eq_left e]
    change _ * (b.z i).val = _
    rw [b.z_eq]
    rfl
  · simp only [ite_eq_right e, map_zero, mul_zero]
    rfl

lemma mapForm {R S : Type} [CommRing R] [CommRing S] (r : R →+* S)
    (c : Fin n → ℕ) (w : Fin n → R) :
    r (∑ i, (c i : R) * w i) = ∑ i, (c i : S) * (r ∘ w) i := by
  simp [map_sum]

end Primitive
open Primitive

attribute [-instance] OreLocalization.instSMulOfIsScalarTower in
set_option maxHeartbeats 1200000 in
theorem primitiveCoordinate : Expected.primitiveCoordinate := by
  intro n d P hp hd b ι he gen
  let A := ProjectionA d
  let K := ProjectionK d
  let L := ProjectionL P
  let R := ProjectionR P
  let j := algebraMap A K
  let r := algebraMap R L
  let : Algebra K L := ι.toAlgebra
  let : Algebra A R := (projectionInclusion b).toAlgebra
  let : Algebra A L := (r.comp (projectionInclusion b)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun x => (he x).symm
  have : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsIntegrallyClosed A := germIntegrallyClosed d
  have : CharZero A := (germValue (0 : Cn d)).charZero
  have : CharZero K := IsFractionRing.charZero A
  have liftInt {g : L} (hg : (ι.comp j).IsIntegralElem g) : IsIntegral A g := by
    change RingHom.IsIntegralElem (r.comp (projectionInclusion b)) g
    rw [show r.comp (projectionInclusion b) = ι.comp j from RingHom.ext fun x => (he x).symm]
    exact hg
  have hint (x : R) : IsIntegral A (r x) :=
    (show IsIntegral A x from b.finite.to_isIntegral x).algebraMap
  let z : Fin n → R := fun i => if d ≤ i.val then projectionCoordinate b i else 0
  have hgen : Generates K (r ∘ z) := by
    intro F hF hz
    refine gen F hF fun i hi => ?_
    simpa only [Function.comp_apply, z, ite_eq_left hi] using hz i
  have : FiniteDimensional K L := Primitive.finite K _ hgen fun i => (hint (z i)).tower_top
  obtain ⟨c,hc,sep⟩ := separate K _ hgen
  let θ := ∑ i, (c i : R) * z i
  have hs : Function.Injective (fun σ : L →ₐ[K] AlgebraicClosure K => σ (r θ)) := by
    unfold θ
    rw [mapForm]
    exact sep
  obtain ⟨B,hB⟩ := power K _ hs
  let Q := minpoly A (r θ)
  have hm : Q.Monic := minpoly.monic (hint θ)
  have hq : Q.map j = minpoly K (r θ) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' K (hint θ)).symm
  have hb : Q.map j = minpoly K B.gen := hq.trans (by rw [hB])
  have deg : Q.natDegree = B.dim := by rw [← hm.natDegree_map j, hb, B.natDegree_minpoly]
  have disc : j (projectionDelta Q) = Algebra.discr K B.basis := discrMap B hm hb
  refine ⟨?_, θ, Q, B.dim, ?_, ?_, hs, hm, hq, deg, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    have h : IsIntegral A g := liftInt hg
    exact ⟨minpoly A g, minpoly.monic h,
      (minpoly.isIntegrallyClosed_eq_field_fractions' K h).symm⟩
  · exact ⟨fun i => (c i : ℂ), form b c⟩
  · intro h
    simp [θ, hc h]
  · rw [← B.finrank]
    exact Module.finrank_pos
  · intro e
    rw [e, map_zero] at disc
    exact Algebra.discr_not_zero_of_basis K B.basis disc.symm
  · intro h
    exact discr_of_degree_eq_one (by rw [degree_eq_natDegree hm.ne_zero, deg, h]; rfl)
  · intro g
    refine ⟨B.basis.equivFun g, ?_, fun v hv => ?_⟩
    · rw [← hB]
      exact (coordinates K B g _).mpr rfl
    · rw [← hB] at hv
      exact (coordinates K B g v).mp hv
  · intro g v hg hv i
    rw [← hB] at hv
    have ht : IsIntegral A B.gen := hB.symm ▸ hint θ
    change ∃ a, j a = j (projectionDelta Q) * v i
    rw [disc, (coordinates K B g v).mp hv]
    exact clearCoordinates B ht (liftInt hg) i

end FourVolumes.AN05
