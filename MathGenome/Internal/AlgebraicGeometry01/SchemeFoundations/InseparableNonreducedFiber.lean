import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.InseparableNonreducedFiber
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineFiberProducts
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.TensorProduct.Maps

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped TensorProduct

namespace SchemeFoundations.InseparableNonreducedFiber

open Specs.SchemeFoundations.InseparableNonreducedFiber

private lemma global_germ_injective {Y : Scheme} (hY : Subsingleton Y) (x : Y) :
    Function.Injective (Y.presheaf.germ ⊤ x trivial) := by
  intro s t heq
  obtain ⟨W, hx, i, j, h⟩ := Y.presheaf.germ_eq (U := ⊤) (V := ⊤) x trivial trivial s t heq
  have hW : W = ⊤ := top_unique (fun y _ => by simpa only [hY.elim y x] using hx)
  subst W
  have hi : i = 𝟙 _ := Subsingleton.elim _ _
  have hj : j = 𝟙 _ := Subsingleton.elim _ _
  have hid : Y.presheaf.map (𝟙 (Opposite.op (⊤ : Y.Opens))) = 𝟙 _ := Y.presheaf.map_id _
  simpa only [hi, hj, op_id, hid, CommRingCat.id_apply] using h

variable (p : ℕ) [Fact p.Prime]

private lemma definingPolynomial_monic : (definingPolynomial p).Monic :=
  monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero

private lemma definingPolynomial_irreducible : Irreducible (definingPolynomial p) := by
  have hp : p.Prime := Fact.out
  apply X_pow_sub_C_irreducible_of_prime hp
  intro b h
  have hb : b ≠ 0 := by
    intro hb
    subst b
    exact RatFunc.X_ne_zero (h.symm.trans (zero_pow hp.ne_zero))
  have degree_pow (n : ℕ) : (b ^ n).intDegree = n * b.intDegree := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hb) hb, ih, Nat.cast_succ, add_mul,
        one_mul]
  have hd : (p : ℤ) * b.intDegree = 1 :=
    (degree_pow p).symm.trans (h ▸ RatFunc.intDegree_X)
  have hm := congrArg Int.natAbs hd
  have hdiv : p ∣ 1 := ⟨b.intDegree.natAbs, by simpa [Int.natAbs_mul] using hm.symm⟩
  exact hp.ne_one (Nat.eq_one_of_dvd_one hdiv)

private lemma root_pow :
    AdjoinRoot.root (definingPolynomial p) ^ p =
      algebraMap (BaseField p) (Extension p) RatFunc.X := by
  apply sub_eq_zero.mp
  have h : AdjoinRoot.mk (definingPolynomial p) (definingPolynomial p) = 0 := AdjoinRoot.mk_self
  conv at h => lhs; arg 2; unfold definingPolynomial
  simpa only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq] using h

private lemma extension_pure [Fact (Irreducible (definingPolynomial p))] :
    IsPurelyInseparable (BaseField p) (Extension p) := by
  have : CharP (Extension p) p := charP_of_injective_algebraMap' (BaseField p) p
  apply (isPurelyInseparable_iff_pow_mem (BaseField p) p).2
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one]
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, add_pow_char]
    exact (algebraMap (BaseField p) (Extension p)).range.add_mem hf hg
  | monomial n c =>
    refine ⟨c ^ p * RatFunc.X ^ n, ?_⟩
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, mul_pow]
    rw [pow_right_comm _ n p, root_pow p]
    rfl

/-- The specified quotient is an integral finite purely inseparable extension of degree `p`. -/
theorem extension : extensionType := by
  intro p hp
  have hi := definingPolynomial_irreducible p
  have : Fact (Irreducible (definingPolynomial p)) := ⟨hi⟩
  have hm := definingPolynomial_monic p
  have hfinite := hm.finite_adjoinRoot
  refine ⟨hi, Field.toIsField _, hfinite, ?_, extension_pure p, ?_, inferInstance⟩
  · change Module.finrank (BaseField p) ((BaseField p)[X] ⧸ Ideal.span {definingPolynomial p}) = p
    rw [finrank_quotient_span_eq_natDegree, definingPolynomial, natDegree_X_pow_sub_C]
  · exact (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr hfinite)

variable {L : Type} [Field L] [Algebra (BaseField p) L]

private noncomputable def splitEquiv (a : L)
    (ha : a ^ p = algebraMap (BaseField p) L RatFunc.X) :
    L ⊗[BaseField p] Extension p ≃ₐ[L] SplitAlgebra p a := by
  have : CharP L p := charP_of_injective_algebraMap' (BaseField p) p
  let e := Algebra.TensorProduct.rid (BaseField p) L L
  have hinv : ((splitPolynomial p a).map e.symm.toRingHom).map e.toRingHom =
      splitPolynomial p a := by
    rw [Polynomial.map_map]
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id L := by
      ext x
      exact e.apply_symm_apply x
    rw [hcomp, Polynomial.map_id]
  have hmap :
      (definingPolynomial p).map
          (Algebra.TensorProduct.includeRight : BaseField p →ₐ[BaseField p]
            L ⊗[BaseField p] BaseField p).toRingHom = (splitPolynomial p a).map e.symm.toRingHom := by
    apply (Polynomial.map_injective e.toRingHom e.injective)
    rw [hinv]
    simp only [definingPolynomial, splitPolynomial, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    rw [sub_pow_char (p := p), ← C_pow, ha]
    congr 2
    change (RatFunc.X : BaseField p) • (1 : L) = _
    rw [Algebra.smul_def, mul_one]
  refine (AdjoinRoot.tensorAlgEquiv _ _ hmap).trans (AdjoinRoot.mapAlgEquiv e _ _ ?_)
  change Associated (((splitPolynomial p a).map e.symm.toRingHom).map e.toRingHom)
    (splitPolynomial p a)
  rw [hinv]

omit [Algebra (BaseField p) L] in
private lemma shiftedRoot_nonzero (a : L) : shiftedRoot p a ≠ 0 := by
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt ((monic_X_sub_C a).pow p) (X_sub_C_ne_zero a)
  simpa only [splitPolynomial, natDegree_pow, natDegree_X_sub_C, mul_one] using
    (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [Algebra (BaseField p) L] in
private lemma shiftedRoot_pow (a : L) : shiftedRoot p a ^ p = 0 := by
  rw [shiftedRoot, ← map_pow]
  exact AdjoinRoot.mk_self

omit [Fact p.Prime] [Algebra (BaseField p) L] in
private lemma splitSpectrum_subsingleton (a : L) :
    Subsingleton (PrimeSpectrum (SplitAlgebra p a)) := by
  let q := splitPolynomial p a
  have hmax : (Ideal.span {X - C a}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C a)
  have hcomap (x : PrimeSpectrum (SplitAlgebra p a)) :
      Ideal.span {X - C a} = x.asIdeal.comap (AdjoinRoot.mk q) := by
    have := x.isPrime
    have hx : (x.asIdeal.comap (AdjoinRoot.mk q)).IsPrime := Ideal.comap_isPrime _ _
    apply hmax.eq_of_le hx.ne_top
    rw [Ideal.span_singleton_le_iff_mem]
    apply hx.mem_of_pow_mem p
    change AdjoinRoot.mk q q ∈ x.asIdeal
    rw [AdjoinRoot.mk_self]
    exact x.asIdeal.zero_mem
  refine ⟨fun x y => PrimeSpectrum.ext ?_⟩
  exact Ideal.comap_injective_of_surjective _ AdjoinRoot.mk_surjective
    ((hcomap x).symm.trans (hcomap y))

private lemma tensorSpectrum_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : Extension p →ₐ[BaseField p]
          L ⊗[BaseField p] Extension p).toRingHom))
      (Spec.algebraMap L (L ⊗[BaseField p] Extension p))
      (structureMap p) (scalarMap p L) := by
  let f := CommRingCat.ofHom (algebraMap (BaseField p) L)
  let g := CommRingCat.ofHom (algebraMap (BaseField p) (Extension p))
  have hf : f.hom.toAlgebra = (inferInstance : Algebra (BaseField p) L) :=
    toAlgebra_algebraMap
  have hg : g.hom.toAlgebra = (inferInstance : Algebra (BaseField p) (Extension p)) :=
    toAlgebra_algebraMap
  let square (algL : Algebra (BaseField p) L)
      (algB : Algebra (BaseField p) (Extension p)) : Prop :=
    letI := algL
    letI := algB
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : Extension p →ₐ[BaseField p]
          L ⊗[BaseField p] Extension p).toRingHom))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := BaseField p) (A := L) (B := Extension p))))
      (Spec.map g) (Spec.map f)
  have pb : square f.hom.toAlgebra g.hom.toAlgebra :=
    (SchemeFoundations.AffineFiberProducts.affine_fiber_product f g).flip
  rw [hf, hg] at pb
  exact pb

/-- Over any field containing a `p`th root of `t`, the pullback has one point and
its coordinate ring contains the nonzero nilpotent `u - a`. -/
theorem split_fiber : splitFiberType := by
  intro p hp L hL hAlg a ha
  let e := splitEquiv p a ha
  let pb := tensorSpectrum_isPullback p (L := L)
  let j : Spec (CommRingCat.of (L ⊗[BaseField p] Extension p)) ≅ fiber p L := pb.isoPullback
  let i : fiber p L ≅ Spec (CommRingCat.of (SplitAlgebra p a)) :=
    j.symm ≪≫ Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op
  have hn := shiftedRoot_nonzero p a
  have hz := shiftedRoot_pow p a
  have he : e (1 ⊗ₜ[BaseField p] AdjoinRoot.root (definingPolynomial p)) =
      AdjoinRoot.root (splitPolynomial p a) := by
    simp only [e, splitEquiv, AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root,
      AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]
  have hproj : i.hom ≫ Spec.algebraMap L (SplitAlgebra p a) = pullback.snd _ _ := by
    rw [show i.hom = j.inv ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) from rfl,
      Category.assoc, ← Spec.map_comp]
    rw [show CommRingCat.ofHom (algebraMap L (SplitAlgebra p a)) ≫
        CommRingCat.ofHom e.symm.toRingHom =
        CommRingCat.ofHom (algebraMap L (L ⊗[BaseField p] Extension p)) from
      CommRingCat.hom_ext (RingHom.ext e.symm.commutes)]
    exact pb.isoPullback_inv_snd
  have : Nontrivial (SplitAlgebra p a) := ⟨⟨_, _, hn⟩⟩
  have : Subsingleton (Spec (CommRingCat.of (SplitAlgebra p a))) :=
    splitSpectrum_subsingleton p a
  have hnonempty : Nonempty (fiber p L) := Nonempty.map i.inv (inferInstanceAs
    (Nonempty (PrimeSpectrum (SplitAlgebra p a))))
  have hsub : Subsingleton (fiber p L) := i.hom.homeomorph.injective.subsingleton
  have hgerm (x : fiber p L) : shiftedRootGerm i x ≠ 0 ∧ shiftedRootGerm i x ^ p = 0 := by
    let f := (Scheme.ΓSpecIso (CommRingCat.of (SplitAlgebra p a))).inv ≫ i.hom.appTop ≫
      (fiber p L).presheaf.germ ⊤ x trivial
    change f (shiftedRoot p a) ≠ 0 ∧ f (shiftedRoot p a) ^ p = 0
    have hf : Function.Injective f := (global_germ_injective hsub x).comp <|
      (Scheme.Γ.mapIso i.op).commRingCatIsoToRingEquiv.injective.comp
        (Scheme.ΓSpecIso (CommRingCat.of (SplitAlgebra p a))).symm.commRingCatIsoToRingEquiv.injective
    refine ⟨fun h => hn (hf (h.trans (map_zero f.hom).symm)), ?_⟩
    rw [← map_pow f.hom, hz, map_zero]
  have hred : ¬ AlgebraicGeometry.IsReduced (fiber p L) := by
    intro h
    obtain ⟨x⟩ := hnonempty
    exact (hgerm x).1 (IsNilpotent.mk _ _ (hgerm x).2).eq_zero
  exact ⟨⟨e, he⟩, hn, hz, ⟨i, hproj, hgerm⟩, hnonempty, hsub, hred⟩

/-- Specialization to the geometric fibre over the algebraic closure of `k`. -/
theorem geometric_fiber : geometricFiberType := by
  intro p hp
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (BaseField p) (AlgebraicClosure (BaseField p)) RatFunc.X) hp.out.pos
  exact ⟨a, ha, split_fiber p (AlgebraicClosure (BaseField p)) a ha⟩

end SchemeFoundations.InseparableNonreducedFiber
