import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReducedAffineProducts
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalAffineEquivalence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalAffineSets
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.FiniteType

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalAffineEquivalence
open scoped TensorProduct
open MvPolynomial
open Algebra.TensorProduct (includeLeft includeRight)
open Specs.SchemeFoundations.ClassicalAffineSets AlgebraicSet
open Specs.SchemeFoundations.ReducedAffineProducts

noncomputable section

namespace SchemeFoundations.ReducedAffineProducts

universe u v w

private theorem eq_zero_of_all_points {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type v} [CommRing A] [Algebra k A] [IsReduced A] [Algebra.FiniteType k A]
    {a : A} (ha : ∀ x : A →ₐ[k] k, x a = 0) : a = 0 := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  obtain ⟨p, rfl⟩ := hf a
  let I := RingHom.ker f
  have hI : I.IsRadical := (RingHom.ker_isRadical_iff_reduced_of_surjective hf).mpr inferInstance
  apply RingHom.mem_ker.mp
  change p ∈ I
  rw [← hI.radical, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k)]
  intro x hx
  let g : A →ₐ[k] k := f.liftOfSurjective hf (aeval x) fun q hq => hx q hq
  have hg : g (f p) = aeval x p := AlgHom.liftOfSurjective_apply f hf _ _ p
  exact hg.symm.trans (ha g)

private theorem tensorEvaluation_injective (k : Type u) [Field k] [IsAlgClosed k]
    (A : Type v) (B : Type w) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [IsReduced A] [IsReduced B] [Algebra.FiniteType k A] [Algebra.FiniteType k B] :
    Function.Injective (tensorEvaluation (k := k) (A := A) (B := B)) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  let b := Module.Free.chooseBasis k B
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b t
  have hsum (x : A →ₐ[k] k) : ∑ i ∈ c.support, x (c i) • b i = 0 := by
    apply eq_zero_of_all_points (k := k)
    intro y
    have hxy := congrFun ht (x, y)
    simp only [Finsupp.sum, map_sum, AlgHom.pi_apply, Algebra.TensorProduct.lift_tmul,
      Pi.zero_apply, tensorEvaluation] at hxy
    simpa only [map_sum, map_smul, smul_eq_mul] using hxy
  have hc : c = 0 := by
    ext i
    by_cases hi : i ∈ c.support
    · exact eq_zero_of_all_points (k := k) fun x =>
        (linearIndependent_iff'.mp b.linearIndependent) c.support (fun j => x (c j)) (hsum x) i hi
    · exact Finsupp.notMem_support_iff.mp hi
  simp [hc]

/-- Pairwise evaluation detects every element of the tensor algebra. -/
theorem tensor_reduced_conditional : ReducedTensor.{u, v, w} := by
  intro k _ _ A B _ _ _ _ _ _ _ _
  let E := tensorEvaluation (k := k) (A := A) (B := B)
  have hE : Function.Injective E := tensorEvaluation_injective k A B
  refine ⟨hE, ?_, ?_⟩
  · constructor
    intro t ht
    obtain ⟨d, hd⟩ := ht
    apply hE
    rw [map_zero]
    funext x
    change E t x = 0
    apply eq_zero_of_pow_eq_zero (n := d)
    have hp := congrFun (map_pow E t d) x
    change E (t ^ d) x = (E t x) ^ d at hp
    rw [← hp, hd, map_zero]
    rfl
  · rintro (hA | hB)
    · apply subsingleton_of_zero_eq_one
      simpa only [map_zero, map_one] using
        congrArg (includeLeft : A →ₐ[k] A ⊗[k] B) (Subsingleton.elim (0 : A) 1)
    · apply subsingleton_of_zero_eq_one
      simpa only [map_zero, map_one] using
        congrArg (includeRight : B →ₐ[k] A ⊗[k] B) (Subsingleton.elim (0 : B) 1)

private theorem mem_zeroLocus_joined {k : Type u} [Field k] {m n : ℕ}
    (I : Ideal (MvPolynomial (Fin m) k)) (J : Ideal (MvPolynomial (Fin n) k))
    (z : Point k (m + n)) :
    z ∈ zeroLocus k (joinedIdeal I J) ↔
      (z ∘ Fin.castAdd n) ∈ zeroLocus k I ∧ (z ∘ Fin.natAdd m) ∈ zeroLocus k J := by
  change joinedIdeal I J ≤ RingHom.ker (aeval z) ↔ _
  simp only [joinedIdeal, sup_le_iff, Ideal.map_le_iff_le_comap]
  exact and_congr (forall₂_congr fun p _ => aeval_rename (Fin.castAdd n) z p ▸ Iff.rfl)
    (forall₂_congr fun q _ => aeval_rename (Fin.natAdd m) z q ▸ Iff.rfl)

/-- The quotient by the equations in the two disjoint blocks gives the tensor
coproduct, with the expected maps on both blocks of polynomials. -/
theorem product_presentation_conditional : ProductPresentation.{u, v, w} := by
  intro k _ _ A B _ _ _ _ _ _ m n φ ψ hφ hψ
  let I := RingHom.ker φ
  let J := RingHom.ker ψ
  let L := joinedIdeal I J
  let Q := MvPolynomial (Fin (m + n)) k ⧸ L
  let mk : MvPolynomial (Fin (m + n)) k →ₐ[k] Q := Ideal.Quotient.mkₐ k L
  let l : A →ₐ[k] A ⊗[k] B := includeLeft
  let r : B →ₐ[k] A ⊗[k] B := includeRight
  let f : MvPolynomial (Fin (m + n)) k →ₐ[k] A ⊗[k] B :=
    aeval (Fin.append (fun i => l (φ (X i))) (fun j => r (ψ (X j))))
  have hl : f.comp (rename (Fin.castAdd n)) = l.comp φ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f]
  have hr : f.comp (rename (Fin.natAdd m)) = r.comp ψ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [f]
  have hfl (p : MvPolynomial (Fin m) k) : f (rename (Fin.castAdd n) p) = l (φ p) :=
    DFunLike.congr_fun hl p
  have hfr (q : MvPolynomial (Fin n) k) : f (rename (Fin.natAdd m) q) = r (ψ q) :=
    DFunLike.congr_fun hr q
  have hf : L ≤ RingHom.ker f := by
    apply sup_le
    · apply Ideal.map_le_iff_le_comap.mpr
      intro p hp
      change f (rename (Fin.castAdd n) p) = 0
      rw [hfl, RingHom.mem_ker.mp hp, map_zero]
    · apply Ideal.map_le_iff_le_comap.mpr
      intro q hq
      change f (rename (Fin.natAdd m) q) = 0
      rw [hfr, RingHom.mem_ker.mp hq, map_zero]
  let F : Q →ₐ[k] A ⊗[k] B := Ideal.Quotient.liftₐ L f hf
  have hI : I ≤ RingHom.ker (mk.comp (rename (Fin.castAdd n))) := by
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show I.map (rename (Fin.castAdd n)) ≤ L from le_sup_left)
    exact Ideal.mem_map_of_mem _ hp
  have hJ : J ≤ RingHom.ker (mk.comp (rename (Fin.natAdd m))) := by
    intro q hq
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show J.map (rename (Fin.natAdd m)) ≤ L from le_sup_right)
    exact Ideal.mem_map_of_mem _ hq
  let gL := φ.liftOfSurjective hφ (mk.comp (rename (Fin.castAdd n))) hI
  let gR := ψ.liftOfSurjective hψ (mk.comp (rename (Fin.natAdd m))) hJ
  let G : A ⊗[k] B →ₐ[k] Q := Algebra.TensorProduct.lift gL gR fun _ _ => Commute.all _ _
  have hG (p : MvPolynomial (Fin m) k) (q : MvPolynomial (Fin n) k) :
      G (φ p ⊗ₜ[k] ψ q) = mk (rename (Fin.castAdd n) p * rename (Fin.natAdd m) q) := by
    have hgL : gL (φ p) = mk (rename (Fin.castAdd n) p) :=
      AlgHom.liftOfSurjective_apply φ hφ _ _ p
    have hgR : gR (ψ q) = mk (rename (Fin.natAdd m) q) :=
      AlgHom.liftOfSurjective_apply ψ hψ _ _ q
    simp only [G, Algebra.TensorProduct.lift_tmul, hgL, hgR, map_mul]
  have hF (p : MvPolynomial (Fin m) k) (q : MvPolynomial (Fin n) k) :
      F (mk (rename (Fin.castAdd n) p * rename (Fin.natAdd m) q)) = φ p ⊗ₜ[k] ψ q := by
    change f (rename (Fin.castAdd n) p * rename (Fin.natAdd m) q) = _
    rw [map_mul, hfl, hfr]
    simp [l, r]
  have hFG : F.comp G = AlgHom.id k _ := by
    apply Algebra.TensorProduct.ext'
    intro a b
    obtain ⟨p, rfl⟩ := hφ a
    obtain ⟨q, rfl⟩ := hψ b
    change F (G (φ p ⊗ₜ[k] ψ q)) = φ p ⊗ₜ[k] ψ q
    rw [hG, hF]
  have hGF : G.comp F = AlgHom.id k _ := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change G (f (X i)) = mk (X i)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa [f, l] using hG (X i) 1
    · simpa [f, r] using hG 1 (X j)
  let e := AlgEquiv.ofAlgHom F G hFG hGF
  let : Algebra.FiniteType k A := Algebra.FiniteType.iff_quotient_mvPolynomial''.mpr ⟨m, φ, hφ⟩
  let : Algebra.FiniteType k B := Algebra.FiniteType.iff_quotient_mvPolynomial''.mpr ⟨n, ψ, hψ⟩
  have : IsReduced (A ⊗[k] B) := (tensor_reduced_conditional k A B).2.1
  have hL : L.IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced L).mpr (isReduced_of_injective e e.injective)
  exact ⟨hL, mem_zeroLocus_joined I J, (vanishingIdeal_zeroLocus_eq_radical L).trans hL.radical,
    e, hF⟩

private theorem zeroLocus_coordinateIdeal {k : Type u} [Field k] {m : ℕ}
    (Z : AlgebraicSet k m) : zeroLocus k (vanishingIdeal k Z.carrier) = Z.carrier := by
  refine le_antisymm ?_ (zeroLocus_vanishingIdeal_le _)
  obtain ⟨I, hI⟩ := Z.isZeroLocus
  rw [← hI]
  exact zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus I)

private theorem coordinateRing_reduced {k : Type u} [Field k] [IsAlgClosed k] {m : ℕ}
    (Z : AlgebraicSet k m) : IsReduced Z.CoordinateRing := by
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  obtain ⟨I, hI⟩ := Z.isZeroLocus
  rw [← hI, vanishingIdeal_zeroLocus_eq_radical]
  exact Ideal.radical_isRadical _

private theorem regular_coordinate {k : Type u} [Field k] {m : ℕ}
    (Z : AlgebraicSet k m) (i : Fin m) :
    IsRegular (⊤ : TopologicalSpace.Opens Z.Points) (fun x => x.val.val i) := by
  let a : Z.CoordinateRing := Ideal.Quotient.mk _ (X i)
  have ha (x : Z.Points) : AlgebraicSet.eval x a = x.val i := by
    change aeval x.val (X i) = _
    rw [aeval_X]
  simpa only [map_one, div_one, ha] using
    (SchemeFoundations.ClassicalAffineSets.AlgebraicSet.regular_fraction
      (U := ⊤) a 1 (by intro x; simp))

/-- The product points are paired by concatenation, and both the coordinate
algebra identification and the regular projections use the two variable blocks. -/
theorem classical_product_conditional
    (hRegular : Specs.SchemeFoundations.ClassicalAffineEquivalence.RegularIffCoordinates.{u}) :
    ClassicalProduct.{u} := by
  intro k _ _ m n Z W
  let P := affineProduct Z W
  let I := vanishingIdeal k Z.carrier
  let J := vanishingIdeal k W.carrier
  let L := joinedIdeal I J
  have hmem (z : Point k (m + n)) : z ∈ P.carrier ↔
      (z ∘ Fin.castAdd n) ∈ Z.carrier ∧ (z ∘ Fin.natAdd m) ∈ W.carrier := by
    change z ∈ zeroLocus k L ↔ _
    rw [mem_zeroLocus_joined, zeroLocus_coordinateIdeal, zeroLocus_coordinateIdeal]
  let left (z : P.Points) : Z.Points := ⟨z.val ∘ Fin.castAdd n, ((hmem z.val).mp z.property).1⟩
  let right (z : P.Points) : W.Points := ⟨z.val ∘ Fin.natAdd m, ((hmem z.val).mp z.property).2⟩
  let pair : Z.Points × W.Points ≃ P.Points :=
    { toFun := fun (x, y) => ⟨Fin.append x.val y.val, (hmem _).mpr <| by
        simpa only [Function.comp_def, Fin.append_left, Fin.append_right] using
          And.intro x.property y.property⟩
      invFun := fun z => (left z, right z)
      left_inv := by
        rintro ⟨x, y⟩
        apply Prod.ext <;> apply Subtype.ext <;> funext i
        · exact Fin.append_left _ _ _
        · exact Fin.append_right _ _ _
      right_inv := fun z => Subtype.ext Fin.append_castAdd_natAdd }
  let πZ : RegularMap P Z := ⟨left, (hRegular left).mpr fun i =>
    regular_coordinate P (Fin.castAdd n i)⟩
  let πW : RegularMap P W := ⟨right, (hRegular right).mpr fun j =>
    regular_coordinate P (Fin.natAdd m j)⟩
  have : IsReduced Z.CoordinateRing := coordinateRing_reduced Z
  have : IsReduced W.CoordinateRing := coordinateRing_reduced W
  let φ : MvPolynomial (Fin m) k →ₐ[k] Z.CoordinateRing := Ideal.Quotient.mkₐ k I
  let ψ : MvPolynomial (Fin n) k →ₐ[k] W.CoordinateRing := Ideal.Quotient.mkₐ k J
  have hI : RingHom.ker φ = I := Ideal.mk_ker
  have hJ : RingHom.ker ψ = J := Ideal.mk_ker
  have h := product_presentation_conditional φ ψ Ideal.Quotient.mk_surjective
    Ideal.Quotient.mk_surjective
  obtain ⟨_, _, hL, f, hf⟩ := h
  have hKL : joinedIdeal (RingHom.ker φ) (RingHom.ker ψ) = L := congrArg₂ joinedIdeal hI hJ
  have hIdeal : vanishingIdeal k P.carrier = joinedIdeal (RingHom.ker φ) (RingHom.ker ψ) := by
    change vanishingIdeal k (zeroLocus k L) = _
    rw [← hKL]
    exact hL
  let c := Ideal.quotientEquivAlgOfEq k hIdeal.symm
  let e := f.symm.trans c
  have he (p : MvPolynomial (Fin m) k) (q : MvPolynomial (Fin n) k) :
      e (φ p ⊗ₜ[k] ψ q) =
        Ideal.Quotient.mk _ (rename (Fin.castAdd n) p * rename (Fin.natAdd m) q) := by
    change c (f.symm (φ p ⊗ₜ[k] ψ q)) = _
    rw [← hf, AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨pair, πZ, πW, e, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro z a b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    change AlgebraicSet.eval z (e (φ p ⊗ₜ[k] ψ q)) = _
    rw [he]
    change aeval z.val (rename (Fin.castAdd n) p * rename (Fin.natAdd m) q) =
      aeval (z.val ∘ Fin.castAdd n) p * aeval (z.val ∘ Fin.natAdd m) q
    rw [map_mul, aeval_rename, aeval_rename]
  · intro p
    change e (φ p ⊗ₜ[k] (1 : W.CoordinateRing)) = _
    simpa only [map_one, mul_one] using he p 1
  · intro q
    change e ((1 : Z.CoordinateRing) ⊗ₜ[k] ψ q) = _
    simpa only [map_one, one_mul] using he 1 q

end SchemeFoundations.ReducedAffineProducts

universe v8_closure_e899b55bcadef8df_u0 v8_closure_e899b55bcadef8df_u1 v8_closure_e899b55bcadef8df_u2
theorem _root_.«SchemeFoundations».«ReducedAffineProducts».«classical_product» : _root_.«Specs».«SchemeFoundations».«ReducedAffineProducts».«ClassicalProduct».{v8_closure_e899b55bcadef8df_u0} :=
  @_root_.«SchemeFoundations».«ReducedAffineProducts».«classical_product_conditional».{v8_closure_e899b55bcadef8df_u0} (@_root_.«SchemeFoundations».«ClassicalAffineEquivalence».«isRegularMap_iff_coordinates».{v8_closure_e899b55bcadef8df_u0})
theorem _root_.«SchemeFoundations».«ReducedAffineProducts».«product_presentation» : _root_.«Specs».«SchemeFoundations».«ReducedAffineProducts».«ProductPresentation».{v8_closure_e899b55bcadef8df_u0, v8_closure_e899b55bcadef8df_u1, v8_closure_e899b55bcadef8df_u2} :=
  @_root_.«SchemeFoundations».«ReducedAffineProducts».«product_presentation_conditional».{v8_closure_e899b55bcadef8df_u0, v8_closure_e899b55bcadef8df_u1, v8_closure_e899b55bcadef8df_u2}
theorem _root_.«SchemeFoundations».«ReducedAffineProducts».«tensor_reduced» : _root_.«Specs».«SchemeFoundations».«ReducedAffineProducts».«ReducedTensor».{v8_closure_e899b55bcadef8df_u0, v8_closure_e899b55bcadef8df_u1, v8_closure_e899b55bcadef8df_u2} :=
  @_root_.«SchemeFoundations».«ReducedAffineProducts».«tensor_reduced_conditional».{v8_closure_e899b55bcadef8df_u0, v8_closure_e899b55bcadef8df_u1, v8_closure_e899b55bcadef8df_u2}
