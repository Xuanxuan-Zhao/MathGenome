import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Whitehead

noncomputable section
namespace IndexGeometry.TOP08.MatrixCriterion
open KTheoryFoundations StableGL WhiteheadGroup
open scoped MonoidAlgebra
universe u

theorem stableProof : stable.{u} := by
  intro R _
  refine ⟨inferInstance, elementarySubgroup_eq_commutator R, ?_⟩
  intro x y
  rw [map_mul, map_mul, mul_comm]

theorem blockProof : block.{u} := by
  intro R _ n m A B
  exact KOne.addClass_blockDiagonal A B

theorem trivialProof : trivial.{u} := by
  intro G _ _
  exact WhiteheadGroup.trivial G

private theorem stabilize {R : Type u} [Ring R] {n : ℕ} (A : FiniteGL R n) (a : Rˣ)
    (ha : KOne.of (ofFinite n A) = KOne.of (ofUnit R a)) :
    ∃ (m : ℕ) (h : n ≤ m) (p : 1 ≤ m),
      blockGL h A * (FiniteGL.unitDiagonal p a)⁻¹ ∈ FiniteElementarySubgroup R m := by
  have he : ofFinite n A * (ofUnit R a)⁻¹ ∈ ElementarySubgroup R := by
    rw [← QuotientGroup.eq_one_iff, ← KOne.equivElementaryQuotient_of]
    rw [map_mul, map_inv, ha, mul_inv_cancel, map_one]
  obtain ⟨k, B, hb, eq⟩ := mem_elementarySubgroup.mp he
  let m := n + k + 1
  have hn : n ≤ m := by omega
  have hk : k ≤ m := by omega
  have p : 1 ≤ m := by omega
  refine ⟨m, hn, p, ?_⟩
  have e : blockGL hk B = blockGL hn A * (FiniteGL.unitDiagonal p a)⁻¹ := by
    apply ofFinite_injective m
    rw [ofFinite_blockGL, eq, map_mul, map_inv, ofFinite_blockGL, ofFinite_unitDiagonal]
  rw [← e]
  exact blockGL_finiteElementary hk ⟨B, hb, rfl⟩

theorem integerReductionProof : integerReduction := by
  intro n A
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, KOne.of (ofFinite n A) = KOne.of (ofUnit ℤ s) := by
    rcases DeterminantCalculations.intCalculation.2.1 (KOne.of (ofFinite n A)) with h|h
    · exact ⟨1, by rw [map_one, map_one, h]⟩
    · exact ⟨-1, h⟩
  obtain ⟨m,h,p,e⟩ := stabilize A s hs
  exact ⟨m,h,p,s,e⟩

variable {G : Type u} [Group G] {n : ℕ}

private theorem integral (A : FiniteGL ℤ n) :
    Wh.ofStable (ofFinite n (FiniteGL.map (Int.castRingHom ℤ[G]) n A)) = 0 := by
  let f : Unit →* G := 1
  let e := Int.castRingHom ℤ[Unit]
  have eq : Int.castRingHom ℤ[G] = (MonoidAlgebra.mapDomainRingHom ℤ f).comp e :=
    Subsingleton.elim _ _
  have : Subsingleton (Wh Unit) := trivialProof Unit
  rw [eq, ← StableGL.map_ofFinite, StableGL.map_comp, MonoidHom.comp_apply, ← Wh.map_ofStable]
  rw [Subsingleton.elim (Wh.ofStable (StableGL.map e (ofFinite n A))) 0, map_zero]

private theorem killed {A : FiniteGL ℤ[G] n} (ha : A ∈ operations G n) :
    mk G (KOne.of (ofFinite n A)) = 1 := by
  let f := (mk G).comp (KOne.of.comp (ofFinite n))
  suffices operations G n ≤ f.ker from this ha
  apply sup_le
  · intro B hb
    exact congrArg Additive.toMul (Wh.ofStable_elementary
      (mem_elementarySubgroup.mpr ⟨n,B,hb,rfl⟩) : Wh.ofStable (ofFinite n B) = 0)
  · apply (Subgroup.closure_le _).mpr
    rintro _ (⟨i,a,rfl⟩ | ⟨σ,rfl⟩)
    · change mk G (KOne.of (ofFinite n (signedBasisChange G i a))) = 1
      rw [signedBasisChange_class, mk_signedClass]
    · exact congrArg Additive.toMul (integral (G := G) (perm σ))

theorem criterionProof : criterion.{u} := by
  intro G _ n A
  change mk G (KOne.of (ofFinite n A)) = 1 ↔ _
  constructor
  · intro ha
    obtain ⟨s,g,e⟩ := (mk_eq_one_iff G _).mp ha
    obtain ⟨m,h,p,hb⟩ := stabilize A (signedUnit G (s,g)) e.symm
    let D := FiniteGL.unitDiagonal p (signedUnit G (s,g))
    have hd : D ∈ operations G m := by
      apply le_sup_right (a := FiniteElementarySubgroup ℤ[G] m)
      apply Subgroup.subset_closure
      refine Or.inl ⟨⟨0,p⟩,(s,g),?_⟩
      apply Units.ext
      rw [signedBasisChange_val, FiniteGL.unitDiagonal_val]
      congr 1
      funext i
      simp [Fin.ext_iff]
    have he : blockGL h A * D⁻¹ ∈ operations G m := by
      exact (show FiniteElementarySubgroup ℤ[G] m ≤ operations G m from le_sup_left) hb
    exact ⟨m,h,_,_,(operations G m).inv_mem he,(operations G m).inv_mem hd,
      by rw [mul_assoc, inv_mul_cancel]⟩
  · rintro ⟨m,h,L,R,hl,hr,eq⟩
    have he := congrArg (fun X => mk G (KOne.of (ofFinite m X))) eq
    simpa only [map_mul, map_one, ofFinite_blockGL, killed hl, killed hr, one_mul, mul_one] using he

private theorem intertwine (g : G) (x : ℤ[G]) :
    MonoidAlgebra.mapDomainRingHom ℤ (MulAut.conj g).toMonoidHom x *
      MonoidAlgebra.single g 1 = MonoidAlgebra.single g 1 * x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_mul, hx, hy, mul_add]
  | single a b =>
    change MonoidAlgebra.mapDomain (MulAut.conj g).toMonoidHom
      (MonoidAlgebra.single a b) * _ = _
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_one, one_mul]
    change MonoidAlgebra.single (g * a * g⁻¹ * g) b = _
    rw [inv_mul_cancel_right]

private theorem innerFinite (g : G) (A : FiniteGL ℤ[G] n) :
    KOne.of (ofFinite n (FiniteGL.map
      (MonoidAlgebra.mapDomainRingHom ℤ (MulAut.conj g).toMonoidHom) n A)) =
    KOne.of (ofFinite n A) := by
  let D : FiniteGL ℤ[G] n :=
    Units.map (Matrix.scalar (Fin n)).toMonoidHom (signedUnit G (1,g))
  let f := MonoidAlgebra.mapDomainRingHom ℤ (MulAut.conj g).toMonoidHom
  have eq : FiniteGL.map f n A * D = D * A := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change ((FiniteGL.map f n A).val * Matrix.diagonal
      (fun _ : Fin n => (signedUnit G (1,g)).val)) i j =
      (Matrix.diagonal (fun _ : Fin n => (signedUnit G (1,g)).val) * A.val) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact intertwine g _
  apply mul_right_cancel (b := KOne.of (ofFinite n D))
  rw [mul_comm (KOne.of (ofFinite n A)), ← map_mul, ← map_mul, ← map_mul, ← map_mul, eq]

theorem innerProof : inner.{u} := by
  intro G _ g
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective x.toMul
  change Wh.map _ (Additive.ofMul x.toMul) = Additive.ofMul x.toMul
  rw [← ha]
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (commutator (StableGL ℤ[G])) a
  change KOne.of b = a at hb
  rw [← hb]
  obtain ⟨n,A,rfl⟩ := exists_ofFinite b
  change Wh.map _ (Wh.ofStable (ofFinite n A)) = Wh.ofStable (ofFinite n A)
  rw [Wh.map_ofStable, StableGL.map_ofFinite]
  unfold Wh.ofStable
  rw [innerFinite]

end IndexGeometry.TOP08.MatrixCriterion
