import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.PolynomialOverCompleteGRing
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaArithmeticNormal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FiniteComplete
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.CoefficientRings.FiniteRegularNormalization
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.ExcellentBasicRings
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.ExcellentFiniteAlgebrasAndLocalizations
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.NormalReducedCompletions
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.AdicCompletion.LocalRing

open IsLocalRing AdvCommAlg.Normality CommutativeAlgebraNotes.CoefficientRings
open CommutativeAlgebraNotes.Excellence
open scoped nonZeroDivisors TensorProduct
namespace GeoVolumeTwo.EtaArithmeticNormal
open FiniteComplete
universe u

open private isAdicComplete_of_surjective_local from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.PolynomialOverCompleteGRing

/-- Localizing the flat algebra at the old denominators embeds it in its total ring of fractions. -/
theorem tensorEmbedding (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] :
    ∃ i : S ⊗[R] FractionRing R →ₐ[S] FractionRing S, Function.Injective i := by
  let M := Algebra.algebraMapSubmonoid S R⁰
  have hM : M ≤ S⁰ := by
    rintro _ ⟨x,hx,rfl⟩
    apply isRegular_iff_mem_nonZeroDivisors.mp
    apply (Commute.isRegular_iff (fun b => mul_comm _ b)).mpr
    intro a b h
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) hx
    simpa only [Algebra.smul_def] using h
  have hu (m : M) : IsUnit (Algebra.ofId S (FractionRing S) m.val) :=
    IsLocalization.map_units (FractionRing S) (⟨m.val, hM m.property⟩ : S⁰)
  let i : S ⊗[R] FractionRing R →ₐ[S] FractionRing S := IsLocalization.liftAlgHom hu
  refine ⟨i, (IsLocalization.injective_iff_map_algebraMap_eq M i.toRingHom).mpr ?_⟩
  intro x y
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
    (IsLocalization.injective (S ⊗[R] FractionRing R) hM).eq_iff,
    (IsLocalization.injective (FractionRing S) (le_refl S⁰)).eq_iff]

theorem descend (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [IsNoetherianRing S]
    [Module.Finite S (integralClosure S (FractionRing S))] :
    Module.Finite R (integralClosure R (FractionRing R)) := by
  let C := integralClosure R (FractionRing R)
  obtain ⟨i,hi⟩ := tensorEmbedding R S
  let j : S ⊗[R] C →ₐ[S] S ⊗[R] FractionRing R :=
    Algebra.TensorProduct.map (AlgHom.id S S) C.val
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := S) C.val.toLinearMap
      Subtype.val_injective
  let f := (i.comp j).codRestrict (integralClosure S (FractionRing S))
    (fun x => (Algebra.IsIntegral.isIntegral (R := S) x).map (i.comp j))
  have : Module.Finite S (S ⊗[R] C) := by
    exact Module.Finite.of_injective f.toLinearMap fun _ _ h =>
      hj (hi (congrArg Subtype.val h))
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S

/-- Express denominators using inverse p-th powers, so the original finite set
of algebra generators still generates over the Frobenius image. -/
theorem residueFrobenius (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (P : Ideal R) [P.IsPrime] (p : ℕ) [hp : Fact p.Prime]
    [CharP (ResidueField (Localization.AtPrime P)) p] :
    (frobenius (ResidueField (Localization.AtPrime P)) p).Finite := by
  classical
  let B := Localization.AtPrime P
  let k := ResidueField B
  let f := (residue B).comp (algebraMap R B)
  let F := frobenius k p
  let : Algebra k k := F.toAlgebra
  have hi : Algebra.IsIntegral k k := by
    constructor
    intro x
    apply IsIntegral.of_pow hp.out.pos
    exact isIntegral_algebraMap (R := k) (A := k) (x := x)
  suffices Algebra.FiniteType k k from Algebra.IsIntegral.finite
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  let T := Algebra.adjoin k (↑(s.image f) : Set k)
  have hf (a : R) : f a ∈ T := by
    have ha : a ∈ Algebra.adjoin ℤ (s : Set R) := hs.symm ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_image_of_mem f hx)
    | algebraMap z =>
      change f (z : R) ∈ T
      rw [map_intCast]
      exact T.intCast_mem _
    | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact T.mul_mem hx hy
  refine ⟨s.image f, top_unique ?_⟩
  intro x _
  obtain ⟨y,rfl⟩ := residue_surjective x
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj P.primeCompl y
  have he : residue B y * f b.val = f a := by
    simpa only [f, RingHom.comp_apply, map_mul] using congrArg (residue B) h
  have hb : f b.val ≠ 0 := ((IsLocalization.map_units B b).map (residue B)).ne_zero
  have hx : residue B y = f a * f b.val ^ (p - 1) * (f b.val)⁻¹ ^ p := by
    rw [← he, mul_assoc (residue B y) (f b.val), ← pow_succ',
      Nat.sub_add_cancel hp.out.pos, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero p hb), mul_one]
  rw [hx]
  exact T.mul_mem (T.mul_mem (hf a) (T.pow_mem (hf b.val) _)) (T.algebraMap_mem (f b.val)⁻¹)

/-- A complete domain of characteristic zero admits a regular parameter
subring even when its residue field has positive characteristic. -/
theorem completeCharZero (A : Type*) [CommRing A] [IsLocalRing A] [IsDomain A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [CharZero A] :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  obtain ⟨_,_,D,hl,_,hd,hr,_,_,hi,_,hf,_⟩ := finiteRegularNormalization A
  have : IsIntegrallyClosed D := (RegDepth.normal_iff_integrallyClosed D).mp
    (RegDepth.normal_of_regular D fun q =>
      AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime D q.asIdeal)
  let : Algebra D A := D.subtype.toAlgebra
  have : Module.Finite D A := hf
  have : FaithfulSMul D A := (faithfulSMul_iff_algebraMap_injective D A).mpr hi
  apply finite_over_parameters D A (FractionRing A) (FractionRing A) 1
  rw [show frobenius D 1 = RingHom.id D from RingHom.ext fun x => pow_one x]
  exact RingHom.Finite.id _

theorem pullChar {k l : Type*} [Field k] [Field l] (g : k →+* l) (q : ℕ) [CharP l q] :
    CharP k q where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff l q n, ← map_natCast g n, map_eq_zero_iff g g.injective]

theorem completeComponent (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A]
    (hf : ∀ (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p],
      (frobenius (ResidueField A) p).Finite)
    (P : Ideal A) [P.IsPrime] :
    Module.Finite (A ⧸ P) (integralClosure (A ⧸ P) (FractionRing (A ⧸ P))) := by
  let B := A ⧸ P
  let f := Ideal.Quotient.mk P
  have : IsLocalRing B := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
  have : IsLocalHom f := IsLocalHom.of_surjective f Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal B) B :=
    isAdicComplete_of_surjective_local (A := A) (B := B) Ideal.Quotient.mk_surjective
  obtain ⟨p,hp⟩ := ExpChar.exists B
  cases hp with
  | zero => exact completeCharZero B
  | prime h =>
    have : CharP (ResidueField B) p := CharP.of_ringHom_of_ne_zero (residue B) p h.ne_zero
    apply FiniteComplete.domain B ((ringChar.eq _ p).trans (ringChar.eq _ p).symm) _
      (FractionRing B) (FractionRing B)
    intro q _ _
    let g := ResidueField.map f
    have hg : Function.Surjective g := by
      intro x
      obtain ⟨b,rfl⟩ := residue_surjective x
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨residue A a, ResidueField.map_residue f a⟩
    have : CharP (ResidueField A) q := pullChar g q
    exact finite_frobenius_surjective g hg q (hf q)

theorem finiteReduced (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsReduced A] [IsAdicComplete (maximalIdeal A) A]
    (hf : ∀ (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p],
      (frobenius (ResidueField A) p).Finite) :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  obtain ⟨e, he, _⟩ := existsUnique_totalQuotientEquiv A
  have : Finite (MinimalPrime A) := finite_minimalPrime_family A
  exact (finite_product A (FractionRing A)
    (fun p : MinimalPrime A => A ⧸ p.val) (MinimalFraction A)
    (fun p => completeComponent A hf p.val) e he).1

theorem finiteNormalization : _root_.Specs.GeoVolumeTwo.EtaArithmeticNormal.finiteNormalization.{u} := by
  intro R _ _ _ P _
  let B := Localization.AtPrime P
  obtain ⟨hn,hg,_⟩ := Excellent.of_isLocalization (B := B) P.primeCompl
    (finiteTypeInt_excellent R)
  let A := AdicCompletion (maximalIdeal B) B
  have : IsNoetherianRing A := P103.Ch07.CompletedNoetherian.completed_noetherian B (maximalIdeal B)
  have : IsReduced A := reducedCompletion B hg inferInstance
  have : Module.FaithfullyFlat B A := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Module.Finite A (integralClosure A (FractionRing A)) := by
    apply finiteReduced
    intro p _ _
    let g := ResidueField.map (algebraMap B A)
    have : CharP (ResidueField B) p := pullChar g p
    exact finite_frobenius_surjective g (AdicCompletion.residueField_map_bijective B).2 p
      (residueFrobenius R P p)
  exact descend B A

end GeoVolumeTwo.EtaArithmeticNormal
