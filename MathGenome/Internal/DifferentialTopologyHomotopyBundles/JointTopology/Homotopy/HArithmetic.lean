import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPadic
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HArithmetic
import Mathlib.RingTheory.Localization.BaseChange
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped TensorProduct nonZeroDivisors
namespace JointTopology.Homotopy.HArithmetic
open HLocalData.Spec
open private finitePart unitDenom quotientCriterion from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPadic
universe u
variable {A : Type u} [AddCommGroup A]

private instance ratLoc : IsLocalizedModule ℤ⁰ (tensorMap ℚ A) := by
  let : IsLocalization ℤ⁰ ℚ := Rat.isFractionRing
  exact IsLocalizedModule.of_linearEquiv ℤ⁰ (TensorProduct.mk ℤ ℚ A 1)
    (TensorProduct.comm ℤ ℚ A)

private theorem torsion_tensor (h : ∀ a : A, ∃ n : ℕ, n ≠ 0 ∧ n • a = 0) :
    Subsingleton (scalarExtension ℚ A) := by
  suffices ∀ x : scalarExtension ℚ A, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalizedModule.surj ℤ⁰ (tensorMap ℚ A) x
  obtain ⟨n,hn,ha⟩ := h a
  apply IsLocalizedModule.smul_injective (tensorMap ℚ A) s
  change s • x = s • (0 : scalarExtension ℚ A)
  rw [smul_zero, hs, ← map_zero (tensorMap ℚ A), IsLocalizedModule.eq_iff_exists ℤ⁰]
  refine ⟨⟨n,mem_nonZeroDivisors_iff_ne_zero.mpr (Int.natCast_ne_zero.mpr hn)⟩, ?_⟩
  change (n : ℤ) • a = (n : ℤ) • (0 : A)
  rw [natCast_zsmul, ha, smul_zero]

theorem finite : Spec.finiteType := by
  intro p T _ _ h
  obtain ⟨sur,ker,_⟩ := finitePart p T
  have ht (a : T) : ∃ n : ℕ, n ≠ 0 ∧ n • a = 0 := by
    obtain ⟨j,hj⟩ := h a
    exact ⟨_,pow_ne_zero j p.property.ne_zero,hj⟩
  refine ⟨⟨(injective_iff_map_eq_zero _).mpr ?_,sur⟩, torsion_tensor ht, torsion_tensor ?_⟩
  · intro a ha
    obtain ⟨m,hm,hma⟩ := ker a ha
    obtain ⟨j,hj⟩ := h a
    obtain ⟨u,v,hb⟩ := Int.isCoprime_iff_nat_coprime.mpr
      (show ((p.val ^ j : ℕ) : ℤ).natAbs.Coprime (m : ℤ).natAbs by simpa using hm.pow_left j)
    simpa only [add_smul, mul_smul, natCast_zsmul,hj,hma,smul_zero,add_zero,one_smul]
      using (congrArg (fun k : ℤ => k • a) hb).symm
  · intro x
    obtain ⟨a,rfl⟩ := sur x
    obtain ⟨n,hn,ha⟩ := ht a
    exact ⟨n,hn,by rw [← map_nsmul,ha,map_zero]⟩

private theorem denom_mem (p : Nat.Primes) {n : ℕ} (hn : p.val.Coprime n) :
    (n : ℤ) ∈ denominators {r | r ≠ p} := by
  have h0 : n ≠ 0 := fun he => p.property.coprime_iff_not_dvd.mp hn (he ▸ dvd_zero _)
  rw [← Nat.prod_primeFactorsList h0,Nat.cast_list_prod]
  apply Submonoid.list_prod_mem
  intro a ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
  refine Submonoid.subset_closure ⟨⟨q,Nat.prime_of_mem_primeFactorsList hq⟩,?_,rfl⟩
  intro he
  exact p.property.coprime_iff_not_dvd.mp hn
    ((congrArg Subtype.val he : q = p.val) ▸ Nat.dvd_of_mem_primeFactorsList hq)

theorem free : Spec.freeType := by
  intro p
  let : Fact p.val.Prime := ⟨p.property⟩
  constructor
  · intro q
    constructor
    · rintro ⟨z,hz⟩
      have hu := PadicInt.isUnit_den (p := p.val) q (by rw [← hz]; exact z.property)
      rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,
        RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at hu
      refine ⟨q.num,⟨q.den,denom_mem p (p.property.coprime_iff_not_dvd.mpr hu)⟩,?_⟩
      change q * ((q.den : ℤ) : ℚ) = _
      rw [Int.cast_natCast,Rat.mul_den_eq_num]
    · rintro ⟨a,s,hs⟩
      obtain ⟨u,hu⟩ := (unitDenom p s).exists_right_inv
      refine ⟨(a : ℤ_[p.val]) * u,?_⟩
      change ((s.val : ℤ_[p.val]) * u : ℤ_[p.val]) = 1 at hu
      have he' : (s.val : ℚ_[p.val]) * u = 1 := by
        rw [← PadicInt.coe_intCast, ← PadicInt.coe_mul, hu]; rfl
      have h : (q : ℚ_[p.val]) * s.val = a := by exact_mod_cast hs
      rw [PadicInt.coe_mul,PadicInt.coe_intCast,← h,mul_assoc,he',mul_one]
  · intro x
    obtain ⟨j,hj⟩ : ∃ j : ℕ, ‖(p.val : ℚ_[p.val]) ^ j * x‖ ≤ 1 := by
      by_cases hx : x = 0
      · exact ⟨0,by simp [hx]⟩
      obtain ⟨j,hj⟩ := PadicInt.exists_pow_neg_lt p.val (inv_pos.mpr (norm_pos_iff.mpr hx))
      refine ⟨j,?_⟩
      rw [norm_mul,Padic.norm_p_pow]
      rw [← one_div] at hj
      exact ((lt_div_iff₀ (norm_pos_iff.mpr hx)).mp hj).le
    let b : ℤ_[p.val] := ⟨_,hj⟩
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec j b)
    let m : ℤ := b.appr j
    have hm : b - m = (p.val : ℤ_[p.val]) ^ j * z := by
      rw [show m = (b.appr j : ℤ) from rfl,Int.cast_natCast]; exact hz
    refine ⟨j,b,m,z,(m : ℚ) / p.val ^ j,rfl,hm,rfl,?_⟩
    have he := congrArg (fun y : ℤ_[p.val] => (y : ℚ_[p.val])) hm
    simp only [PadicInt.coe_sub,PadicInt.coe_intCast,PadicInt.coe_mul,PadicInt.coe_pow,
      PadicInt.coe_natCast] at he
    have hn : (p.val : ℚ_[p.val]) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
    apply mul_left_cancel₀ hn
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_natCast,mul_add,
      mul_div_cancel₀ _ hn]
    exact sub_eq_iff_eq_add.mp he

private theorem inverse (p : Nat.Primes) [Module (atPrime p) A] {n : ℕ}
    (hn : p.val.Coprime n) : ∃ g : A →ₗ[ℤ] A, n • g = LinearMap.id := by
  have hu : IsUnit (n : atPrime p) := by
    have h := IsLocalization.map_units (atPrime p)
      (⟨(n : ℤ),denom_mem p hn⟩ : denominators {r | r ≠ p})
    change IsUnit (algebraMap ℤ (atPrime p) (n : ℤ)) at h
    rwa [map_natCast] at h
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  refine ⟨(LinearMap.lsmul (atPrime p) A v).restrictScalars ℤ,?_⟩
  ext x
  change n • (v • x) = x
  rw [← Nat.cast_smul_eq_nsmul (atPrime p), ← mul_smul, hv, one_smul]

private theorem away (p q : Nat.Primes) [Module (atPrime p) A] (hq : q ≠ p) :
    Function.Bijective (fun x : completion p A ⧸ LinearMap.range (completionMap p A) =>
      q.val • x) := by
  obtain ⟨g,hg⟩ := inverse (A := A) p ((Nat.coprime_primes p.property q.property).mpr
    (fun e => hq (Subtype.ext e.symm)))
  let I := Ideal.span {(p.val : ℤ)}
  let G := AdicCompletion.map I g
  have H (x : completion p A) : q.val • G x = x := by
    have h := congrArg (AdicCompletion.map I) hg
    rw [map_nsmul,AdicCompletion.map_id] at h
    exact DFunLike.congr_fun h x
  apply quotientCriterion q
  · rintro x ⟨a,ha⟩
    refine ⟨g a,?_⟩
    have e := congrArg G ha
    rw [map_nsmul,H] at e
    exact (AdicCompletion.map_of I g a).symm.trans e
  · intro x
    exact ⟨G x,by rw [H,sub_self]; exact Submodule.zero_mem _⟩

private theorem allScalars (B : Type u) [AddCommGroup B]
    (hp : ∀ q : Nat.Primes, Function.Bijective fun x : B => q.val • x)
    (s : ℤ⁰) : Function.Bijective fun x : B => s.val • x := by
  have h (n : ℕ) (hn : n ≠ 0) : Function.Bijective fun x : B => n • x := by
    induction n using Nat.recOnMul with
    | zero => contradiction
    | one => simp only [one_smul]; exact Function.bijective_id
    | prime q hq => exact hp ⟨q,hq⟩
    | mul a b ha hb =>
      simp only [mul_smul]
      exact (ha (left_ne_zero_of_mul hn)).comp (hb (right_ne_zero_of_mul hn))
  have hs := mem_nonZeroDivisors_iff_ne_zero.mp s.property
  have e := h _ (Int.natAbs_ne_zero.mpr hs)
  by_cases h0 : 0 ≤ s.val
  · simpa only [← natCast_zsmul, Int.natCast_natAbs,abs_of_nonneg h0] using e
  · have he : Function.Bijective fun x : B => (-s.val) • x := by
      simpa only [← natCast_zsmul,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h0)] using e
    have hh : Function.Bijective fun x : B => -((-s.val) • x) := (Equiv.neg B).bijective.comp he
    simpa only [neg_smul,neg_neg] using hh

private theorem cancelRat (s : ℤ⁰) :
    Function.Injective fun x : scalarExtension ℚ A => s.val • x :=
  IsLocalizedModule.smul_injective (tensorMap ℚ A) s

private theorem clearRat (x : scalarExtension ℚ A) :
    ∃ (a : A) (s : ℤ⁰), s.val • x = tensorMap ℚ A a := by
  obtain ⟨⟨a,s⟩,h⟩ := IsLocalizedModule.surj ℤ⁰ (tensorMap ℚ A) x
  exact ⟨a,s,h⟩

variable {B : Type u} [AddCommGroup B]

private theorem kernel (c : A →ₗ[ℤ] B) (hc : Function.Injective c)
    (div : ∀ s : ℤ⁰, Function.Bijective fun x : B ⧸ LinearMap.range c => s.val • x)
    (b : B) (x : scalarExtension ℚ A)
    (h : tensorMap ℚ B b = c.rTensor ℚ x) :
    ∃ a : A, c a = b ∧ tensorMap ℚ A a = x := by
  obtain ⟨a,s,hs⟩ := clearRat x
  have e : tensorMap ℚ B (s.val • b) = tensorMap ℚ B (c a) := by
    rw [map_smul,h,← map_smul,hs]
    rfl
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists ℤ⁰ (tensorMap ℚ B)).mp e
  change t.val • (s.val • b) = t.val • c a at ht
  let N := LinearMap.range c
  have hb : b ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero N]
    apply (div s).injective
    apply (div t).injective
    change t.val • (s.val • N.mkQ b) = t.val • (s.val • (0 : B ⧸ N))
    rw [← map_smul,← map_smul,ht,smul_zero,smul_zero]
    exact (Submodule.Quotient.mk_eq_zero N).mpr ⟨t.val • a,map_smul c _ _⟩
  obtain ⟨y,hy⟩ := hb
  have hy' : t.val • (s.val • y) = t.val • a := by
    apply hc
    rw [map_smul,map_smul,map_smul,hy,ht]
  refine ⟨y,hy,cancelRat s (cancelRat t ?_)⟩
  change t.val • (s.val • tensorMap ℚ A y) = t.val • (s.val • x)
  rw [hs,← map_smul,← map_smul,hy',map_smul]

private theorem onto (c : A →ₗ[ℤ] B)
    (div : ∀ s : ℤ⁰, Function.Bijective fun x : B ⧸ LinearMap.range c => s.val • x)
    (x : scalarExtension ℚ B) :
    ∃ y : B × scalarExtension ℚ A, tensorMap ℚ B y.1 - c.rTensor ℚ y.2 = x := by
  obtain ⟨b,s,hs⟩ := clearRat x
  let N := LinearMap.range c
  obtain ⟨w,hw⟩ := (div s).surjective (N.mkQ b)
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective N w
  obtain ⟨a,ha⟩ := (Submodule.Quotient.eq N (x := s.val • y) (y := b)).mp hw
  have sur : Function.Surjective fun z : scalarExtension ℚ A => s.val • z :=
    ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (tensorMap ℚ A) s)).surjective
  obtain ⟨z,hz⟩ := sur (tensorMap ℚ A a)
  change s.val • z = tensorMap ℚ A a at hz
  refine ⟨(y,z),cancelRat s ?_⟩
  change s.val • (tensorMap ℚ B y - c.rTensor ℚ z) = s.val • x
  rw [hs,smul_sub,← map_smul,← map_smul,hz]
  change tensorMap ℚ B (s.val • y) - tensorMap ℚ B (c a) = _
  rw [ha,map_sub,sub_sub_cancel]

/-- The cokernel of completion is uniquely divisible. At p this follows from
the completion structure theorem, and every other prime already acts by a unit
before completion. Clearing denominators then gives the arithmetic square. -/
theorem arithmetic : Spec.arithmeticType := by
  intro p A _ modA fg
  obtain ⟨_,_,ker,hp⟩ := HPadic.completionStructure p A (Or.inr ⟨modA,fg⟩)
  let c := completionMap p A
  have hc : Function.Injective c := by
    apply (injective_iff_map_eq_zero c).mpr
    intro a ha
    obtain ⟨n,hn,hna⟩ := (ker a).mp ha
    obtain ⟨g,hg⟩ := inverse (A := A) p hn
    have h : n • g a = a := DFunLike.congr_fun hg a
    rw [← map_nsmul,hna,map_zero] at h
    exact h.symm
  have div : ∀ s : ℤ⁰, Function.Bijective fun x : completion p A ⧸ LinearMap.range c =>
      s.val • x := by
    apply allScalars
    intro q
    by_cases he : q = p
    · subst q
      exact hp
    · exact away p q he
  refine ⟨fun _ _ h => hc (congrArg Prod.fst h),?_,onto c div⟩
  rintro ⟨b,x⟩
  change tensorMap ℚ (completion p A) b - c.rTensor ℚ x = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    obtain ⟨a,ha,hx⟩ := kernel c hc div b x h
    exact ⟨a,Prod.ext ha hx⟩
  · rintro ⟨a,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl

end JointTopology.Homotopy.HArithmetic
