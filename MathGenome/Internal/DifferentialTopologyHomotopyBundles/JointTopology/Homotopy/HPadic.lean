import Mathlib.RingTheory.AdicCompletion.Functoriality
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPadic
import Mathlib.Algebra.Module.PID
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic.Abel

noncomputable section
open JointTopology.Homotopy.HLocalData.Spec
open AdicCompletion Submodule
namespace JointTopology.Homotopy.HPadic
universe u v
variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
private abbrev I (p : Nat.Primes) := Ideal.span {(p.val : ℤ)}
private theorem mod_iff (p : Nat.Primes) (n : ℕ) (x y : A) :
    x ≡ y [SMOD (I p ^ n • ⊤ : Submodule ℤ A)] ↔ ∃ a, p.val ^ n • a = x - y := by
  rw [SModEq.def, Submodule.Quotient.eq, I, Ideal.span_singleton_pow,
    ideal_span_singleton_smul, mem_smul_pointwise_iff_exists]
  rw [← Nat.cast_pow]
  simp only [mem_top, true_and, natCast_zsmul]

/-- A map into a complete group which induces isomorphisms modulo every power of p
extends to an additive equivalence on the inverse limit. -/
private theorem comparison (p : Nat.Primes) (f : A →ₗ[ℤ] B)
    [IsAdicComplete (I p) B]
    (strict : ∀ n a b, p.val ^ n • b = f a → ∃ x, p.val ^ n • x = a)
    (dense : ∀ n b, ∃ a x, p.val ^ n • x = f a - b) :
    ∃ e : completion p A ≃+ B, ∀ a, e (completionMap p A a) = f a := by
  let g := AdicCompletion.map (I p) f
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x
    induction x using AdicCompletion.induction_on (I p) A with
    | _ s =>
      intro h
      apply AdicCompletion.ext
      intro n
      have he : f (s n) ≡ 0 [SMOD (I p ^ n • ⊤ : Submodule ℤ B)] :=
        congrArg (eval (I p) B n) h
      rw [mod_iff, sub_zero] at he
      change s n ≡ 0 [SMOD (I p ^ n • ⊤ : Submodule ℤ A)]
      rw [mod_iff, sub_zero]
      exact he.elim (strict n (s n))
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨b,rfl⟩ := of_surjective (I p) B y
    choose a ha using fun n => dense n b
    have h (m n : ℕ) (hmn : m ≤ n) :
        f (a m) ≡ f (a n) [SMOD (I p ^ m • ⊤ : Submodule ℤ B)] := by
      refine ((mod_iff p m _ _).mpr (ha m)).trans ((mod_iff p m _ _).mpr ?_).symm
      obtain ⟨z,hz⟩ := ha n
      exact ⟨p.val ^ (n-m) • z, by rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hmn, hz]⟩
    have hc : IsAdicCauchy (I p) A a := by
      intro m n hmn
      obtain ⟨z,hz⟩ := (mod_iff p m _ _).mp (h m n hmn)
      exact (mod_iff p m _ _).mpr (strict m _ z (by rw [map_sub, hz]))
    refine ⟨AdicCompletion.mk _ _ ⟨a,hc⟩, AdicCompletion.ext fun n => ?_⟩
    exact (mod_iff p n _ _).mpr (ha n)
  refine ⟨(AddEquiv.ofBijective g ⟨inj,sur⟩).trans (ofLinearEquiv (I p) B).symm.toAddEquiv, fun a => ?_⟩
  change (ofLinearEquiv (I p) B).symm (AdicCompletion.map _ f (of _ _ a)) = _
  rw [map_of, ofLinearEquiv_symm_of]

private theorem residues (p : Nat.Primes) [Fact p.val.Prime]
    (R : Type) [CommRing R] (f : R →+* ℤ_[p.val])
    (frac : ∀ a : R, ∃ s z : ℤ, IsUnit (s : R) ∧ a * s = z) :
    (∀ (n : ℕ) (a : R) (b : ℤ_[p.val]), p.val ^ n • b = f a → ∃ x, p.val ^ n • x = a) ∧
    (∀ (n : ℕ) (b : ℤ_[p.val]), ∃ a x, p.val ^ n • x = f a - b) := by
  constructor
  · intro n a b h
    change _ = f a at h
    obtain ⟨s,z,hs,ha⟩ := frac a
    have hz : (z : ZMod (p.val ^ n)) = 0 := by
      have hh := congrArg (PadicInt.toZModPow n) (congrArg f ha)
      rw [map_intCast, map_mul, ← h, nsmul_eq_mul, map_mul, map_mul, map_natCast,
        ZMod.natCast_self, zero_mul, zero_mul] at hh
      simpa using hh.symm
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    obtain ⟨u,hu⟩ := hs.exists_right_inv
    refine ⟨(k : R) * u, ?_⟩
    rw [nsmul_eq_mul, ← mul_assoc, ← Int.cast_natCast, ← Int.cast_mul, ← hk, ← ha,
      mul_assoc, hu, mul_one]
  · intro n b
    obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n b)
    refine ⟨(b.appr n : R), -x, ?_⟩
    rw [map_natCast, nsmul_eq_mul, Nat.cast_pow, mul_neg, ← hx, neg_sub]

private theorem padicModel (p : Nat.Primes) [Fact p.val.Prime]
    (R : Type) [CommRing R] (f : R →+* ℤ_[p.val])
    (frac : ∀ a : R, ∃ s z : ℤ, IsUnit (s : R) ∧ a * s = z) :
    ∃ e : completion p R ≃+ ℤ_[p.val], ∀ a, e (completionMap p R a) = f a := by
  have : IsAdicComplete (I p) ℤ_[p.val] := by
    apply (IsAdicComplete.map_algebraMap_iff (I p) ℤ_[p.val] (S := ℤ_[p.val])).mp
    rw [I, Ideal.map_span, Set.image_singleton, map_natCast, ← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  exact comparison p f.toAddMonoidHom.toIntLinearMap (residues p R f frac).1
    (residues p R f frac).2

/-- The inverse additive map preserves products by integer approximation modulo p^n. -/
theorem ringEquivExists : Spec.ringType := by
  intro p
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e,he⟩ := padicModel p ℤ (Int.castRingHom _) (fun a => ⟨1,a,by simp,by simp⟩)
  have ec (k : ℕ) : e.symm k = k := by
    apply e.injective
    rw [e.apply_symm_apply]
    have h := he (k : ℤ)
    change e (algebraMap ℤ (padicIntegers p) (k : ℤ)) = _ at h
    simpa using h.symm
  have mul (x y : ℤ_[p.val]) : e.symm (x*y) = e.symm x * e.symm y := by
    apply e.injective
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
    rw [show x = ↑(x.appr n) + p.val ^ n • z by rw [nsmul_eq_mul, Nat.cast_pow, ← hz]; abel,
      add_mul, smul_mul_assoc, ← nsmul_eq_mul]
    simp only [map_add, map_nsmul, ec, add_mul, smul_mul_assoc, ← nsmul_eq_mul]
    simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact ⟨(show ℤ_[p.val] ≃+* padicIntegers p from { e.symm with map_mul' := mul }).symm⟩

private theorem coprime_div (p : Nat.Primes) {m : ℕ} (hm : p.val.Coprime m)
    (x : A) (hx : m • x = 0) (n : ℕ) : ∃ z, p.val ^ n • z = x := by
  have h : IsCoprime ((p.val ^ n : ℕ) : ℤ) (m : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hm.pow_left n)
  obtain ⟨a,b,h⟩ := h
  refine ⟨a • x, ?_⟩
  have e := congrArg (fun k : ℤ => k • x) h
  simpa only [add_smul, mul_smul, natCast_zsmul, hx, smul_zero, add_zero, one_smul,
    smul_comm a (p.val ^ n)] using e

private theorem killed (p : Nat.Primes) (x : A)
    (h : ∃ m : ℕ, p.val.Coprime m ∧ m • x = 0) : completionMap p A x = 0 := by
  obtain ⟨m,hm,hx⟩ := h
  apply AdicCompletion.ext
  intro n
  change x ≡ 0 [SMOD (I p ^ n • ⊤ : Submodule ℤ A)]
  rw [mod_iff, sub_zero]
  exact coprime_div p hm x hx n

/-- Write the group order as p^k m. Multiplication by m kills every difference
between representatives past stage k. Bézout then identifies the limit with the
p-primary subgroup by restriction of the canonical map. -/
private theorem finitePart (p : Nat.Primes) (T : Type u) [AddCommGroup T] [Finite T] :
    Function.Surjective (completionMap p T) ∧
    (∀ x, completionMap p T x = 0 → ∃ m : ℕ, p.val.Coprime m ∧ m • x = 0) ∧
    Nonempty (completion p T ≃+ AddCommGroup.primaryComponent T p.val) := by
  obtain ⟨k,m,hm,hcard⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := T)).ne' p.val p.property.ne_one
  have hc := p.property.coprime_iff_not_dvd.mpr hm
  have kill (x : T) : m • p.val ^ k • x = 0 := by
    rw [← mul_smul, Nat.mul_comm, ← hcard, card_nsmul_eq_zero']
  have ker (x : T) (h : completionMap p T x = 0) : m • x = 0 := by
    have hx : x ≡ 0 [SMOD (I p ^ k • ⊤ : Submodule ℤ T)] :=
      congrArg (eval (I p) T k) h
    rw [mod_iff, sub_zero] at hx
    obtain ⟨z,rfl⟩ := hx
    exact kill z
  have sur : Function.Surjective (completionMap p T) := by
    intro y
    obtain ⟨s,rfl⟩ := mk_surjective (I p) T y
    refine ⟨s k, AdicCompletion.ext fun n => ?_⟩
    change s k ≡ s n [SMOD (I p ^ n • ⊤ : Submodule ℤ T)]
    rcases le_total n k with h|h
    · exact (s.property h).symm
    obtain ⟨z,hz⟩ := (mod_iff p k _ _).mp (s.property h)
    exact (mod_iff p n _ _).mpr (coprime_div p hc _ (hz ▸ kill z) n)
  refine ⟨sur, fun x h => ⟨m,hc,ker x h⟩, ?_⟩
  let f := (completionMap p T).toAddMonoidHom.comp
    (AddCommGroup.primaryComponent T p.val).subtype
  suffices Function.Bijective f from ⟨(AddEquiv.ofBijective f this).symm⟩
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨j,hj⟩ := AddCommGroup.mem_primaryComponent.mp x.property
    have ht : IsCoprime ((p.val ^ j : ℕ) : ℤ) (m : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.pow_left j)
    obtain ⟨a,b,hab⟩ := ht
    apply Subtype.ext
    change x.val = 0
    have he := congrArg (fun l : ℤ => l • x.val) hab
    simpa only [add_smul, mul_smul, natCast_zsmul, hj, ker x.val hx, smul_zero, add_zero,
      one_smul] using he.symm
  · intro y
    obtain ⟨x,rfl⟩ := sur y
    have ht : IsCoprime ((p.val ^ k : ℕ) : ℤ) (m : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.pow_left k)
    obtain ⟨a,b,hab⟩ := ht
    have he := congrArg (fun l : ℤ => l • x) hab
    simp only [add_smul, mul_smul, natCast_zsmul, one_smul] at he
    refine ⟨⟨b • m • x, AddCommGroup.mem_primaryComponent.mpr ⟨k, ?_⟩⟩, ?_⟩
    · rw [smul_comm, smul_comm _ m, kill, smul_zero]
    · change completionMap p T (b • m • x) = _
      have h := congrArg (completionMap p T) he
      rw [map_add, killed p _ ⟨m,hc,by rw [smul_comm, kill, smul_zero]⟩, zero_add] at h
      exact h

private theorem prodModel (p : Nat.Primes) (A : Type u) (B : Type v)
    [AddCommGroup A] [AddCommGroup B] :
    ∃ e : completion p (A × B) ≃+ completion p A × completion p B,
      ∀ x, e (completionMap p _ x) = (completionMap p A x.1, completionMap p B x.2) := by
  let l := LinearMap.inl ℤ A B
  let r := LinearMap.inr ℤ A B
  let a := LinearMap.fst ℤ A B
  let b := LinearMap.snd ℤ A B
  let g := (AdicCompletion.map (I p) a).prod (AdicCompletion.map (I p) b)
  let h := (AdicCompletion.map (I p) l).coprod (AdicCompletion.map (I p) r)
  have left : Function.LeftInverse h g := by
    intro x
    change AdicCompletion.map (I p) l (AdicCompletion.map (I p) a x) +
      AdicCompletion.map (I p) r (AdicCompletion.map (I p) b x) = x
    rw [map_comp_apply, map_comp_apply, ← LinearMap.add_apply, ← map_add,
      show l ∘ₗ a + r ∘ₗ b = LinearMap.id by ext <;> simp [l,r,a,b], AdicCompletion.map_id]
    rfl
  have right : Function.RightInverse h g := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> simp [g,h,map_comp_apply,l,r,a,b]
  exact ⟨AddEquiv.ofBijective g ⟨left.injective,right.surjective⟩, fun x =>
    Prod.ext (map_of (I p) a x) (map_of (I p) b x)⟩

open scoped nonZeroDivisors

/-- The integer span of the chosen generators is finite. Each denominator acts
injectively on this span, hence surjectively, so it already contains the entire R-span. -/
private theorem finiteTorsion (R : Type) [CommRing R] [IsDomain R]
    (frac : ∀ a : R, ∃ s z : ℤ, IsUnit (s : R) ∧ a * s = z)
    (T : Type u) [AddCommGroup T] [Module R T] [Module.Finite R T]
    (ht : Module.IsTorsion R T) : Finite T := by
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := R) (M := T)
  let N := span ℤ (s : Set T)
  have : Module.Finite ℤ N := Module.Finite.iff_fg.mpr ⟨s,rfl⟩
  have : Finite N := by
    apply Module.finite_of_fg_torsion
    intro x
    obtain ⟨a,ha⟩ := ht (x := x.val)
    obtain ⟨d,z,hd,hz⟩ := frac a.val
    have nz : z ≠ 0 := by
      intro he
      rw [he,Int.cast_zero] at hz
      exact mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp a.property) hd.ne_zero hz
    refine ⟨⟨z,mem_nonZeroDivisors_iff_ne_zero.mpr nz⟩, Subtype.ext ?_⟩
    change z • x.val = 0
    change a.val • x.val = 0 at ha
    rw [← Int.cast_smul_eq_zsmul R, ← hz, mul_comm, mul_smul, ha, smul_zero]
  apply Finite.of_surjective N.subtype
  intro x
  suffices x ∈ N from ⟨⟨x,this⟩,rfl⟩
  have hx : x ∈ span R (s : Set T) := hs.symm ▸ mem_top
  induction hx using span_induction with
  | mem y hy => exact subset_span hy
  | zero => exact N.zero_mem
  | add _ _ _ _ hy hz => exact N.add_mem hy hz
  | smul a y _ hy =>
    obtain ⟨d,z,hd,hz⟩ := frac a
    have hi : Function.Injective (fun x : N => d • x) := by
      intro x y h
      apply Subtype.ext
      apply hd.smul_left_cancel.mp
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      exact congrArg Subtype.val h
    obtain ⟨w,hw⟩ := Finite.surjective_of_injective hi (z • (⟨y,hy⟩ : N))
    have he : w.val = a • y := by
      apply hd.smul_left_cancel.mp
      rw [← mul_smul, mul_comm, hz, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      exact congrArg Subtype.val hw
    exact he ▸ w.property

private theorem split (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Module R A] [Module.Finite R A] :
    ∃ r : ℕ, Nonempty (A ≃+ (Fin r → R) × torsion R A) := by
  obtain ⟨n,g⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := A ⧸ torsion R A)
  obtain ⟨f,hf⟩ := Module.projective_lifting_property _ LinearMap.id (torsion R A).mkQ_surjective
  refine ⟨n, ⟨((lequivProdOfRightSplitExact (torsion R A).injective_subtype ?_ hf).symm.trans
    ((LinearEquiv.prodComm R _ _).trans
      (g.equivFun.prodCongr (LinearEquiv.refl R _)))).toAddEquiv⟩⟩
  rw [range_subtype, ker_mkQ]

private theorem quotientCriterion (p : Nat.Primes) (N : Submodule ℤ A)
    (sat : ∀ x : A, p.val • x ∈ N → x ∈ N)
    (dense : ∀ x : A, ∃ y, p.val • y - x ∈ N) :
    Function.Bijective (fun x : A ⧸ N => p.val • x) := by
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective N x
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective N y
    intro h
    apply (Submodule.Quotient.eq N).mpr
    apply sat
    rw [smul_sub]
    exact (Submodule.Quotient.eq N).mp h
  · intro x
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective N x
    obtain ⟨b,hb⟩ := dense a
    exact ⟨Submodule.Quotient.mk b,(Submodule.Quotient.eq N).mpr hb⟩

private theorem primary (p : Nat.Primes) (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    (T : Type u) [AddCommGroup T] (r : ℕ) (e : A ≃+ (Fin r → R) × T) :
    Nonempty (AddCommGroup.primaryComponent T p.val ≃+
      AddCommGroup.primaryComponent A p.val) := by
  let f := e.symm.toAddMonoidHom.comp
    ((AddMonoidHom.inr (Fin r → R) T).comp (AddCommGroup.primaryComponent T p.val).subtype)
  have h (t : AddCommGroup.primaryComponent T p.val) :
      f t ∈ AddCommGroup.primaryComponent A p.val := by
    obtain ⟨k,hk⟩ := AddCommGroup.mem_primaryComponent.mp t.property
    refine AddCommGroup.mem_primaryComponent.mpr ⟨k, ?_⟩
    rw [← map_nsmul, show p.val ^ k • t = 0 from Subtype.ext hk, _root_.map_zero]
  let g := f.codRestrict (AddCommGroup.primaryComponent A p.val) h
  refine ⟨AddEquiv.ofBijective g ⟨?_,?_⟩⟩
  · intro t u he
    have eq : e.symm (0,t.val) = e.symm (0,u.val) := congrArg Subtype.val he
    exact Subtype.ext (congrArg Prod.snd (e.symm.injective eq))
  · intro x
    obtain ⟨k,hk⟩ := AddCommGroup.mem_primaryComponent.mp x.property
    have he := congrArg e hk
    rw [map_nsmul,_root_.map_zero] at he
    have hz : (e x.val).1 = 0 := by
      funext i
      have hi : p.val ^ k • (e x.val).1 i = 0 :=
        congrArg (fun y : (Fin r → R) × T => y.1 i) he
      rw [nsmul_eq_mul] at hi
      exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero _ p.property.ne_zero))
    refine ⟨⟨(e x.val).2,AddCommGroup.mem_primaryComponent.mpr ⟨k,congrArg Prod.snd he⟩⟩,
      Subtype.ext ?_⟩
    change e.symm (0,(e x.val).2) = x.val
    rw [← hz, Prod.mk.eta, e.symm_apply_apply]

/-- Record the effect of the equivalence on the original group before computing
the kernel and cokernel. -/
private theorem coordinates (p : Nat.Primes) [Fact p.val.Prime]
    (R : Type) [CommRing R] (f : R →+* ℤ_[p.val])
    (frac : ∀ a : R, ∃ s z : ℤ, IsUnit (s : R) ∧ a * s = z)
    (T : Type u) [AddCommGroup T] (r : ℕ) (e : A ≃+ (Fin r → R) × T) :
    ∃ E : completion p A ≃+ (Fin r → ℤ_[p.val]) × completion p T,
      ∀ a, E (completionMap p A a) = (fun i => f ((e a).1 i),completionMap p T (e a).2) := by
  obtain ⟨g,hg⟩ := padicModel p R f frac
  obtain ⟨h,hh⟩ := prodModel p (Fin r → R) T
  let l := (piEquivOfFintype (I p) (fun _ : Fin r => R)).toAddEquiv.trans
    (AddEquiv.piCongrRight fun _ => g)
  refine ⟨(AdicCompletion.congr (I p) e.toIntLinearEquiv).toAddEquiv.trans
    (h.trans (l.prodCongr (AddEquiv.refl _))), fun a => ?_⟩
  have eq : AdicCompletion.congr (I p) e.toIntLinearEquiv (completionMap p A a) =
      completionMap p _ (e a) := map_of (I p) e.toIntLinearEquiv.toLinearMap a
  change (l.prodCongr (AddEquiv.refl _)) (h (AdicCompletion.congr (I p) e.toIntLinearEquiv (completionMap p A a))) = _
  rw [eq, hh]
  refine Prod.ext ?_ rfl
  change l (completionMap p _ (e a).1) = _
  funext i
  change g (piEquivOfFintype (I p) (fun _ : Fin r => R) (of _ _ (e a).1) i) = _
  rw [piEquivOfFintype_apply]
  change g (AdicCompletion.map (I p) (LinearMap.proj i) (of _ _ (e a).1)) = _
  rw [map_of]
  exact hg _

private theorem general (p : Nat.Primes) [Fact p.val.Prime]
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    (f : R →+* ℤ_[p.val])
    (frac : ∀ a : R, ∃ s z : ℤ, IsUnit (s : R) ∧ a * s = z)
    (A : Type u) [AddCommGroup A] [Module R A] [Module.Finite R A] :
    Finite (AddCommGroup.primaryComponent A p.val) ∧
    (∃ r : ℕ, Nonempty (completion p A ≃+
      (Fin r → padicIntegers p) × AddCommGroup.primaryComponent A p.val)) ∧
    (∀ a : A, completionMap p A a = 0 ↔ ∃ n : ℕ, p.val.Coprime n ∧ n • a = 0) ∧
    Function.Bijective (fun x : completion p A ⧸ LinearMap.range (completionMap p A) =>
      p.val • x) := by
  let T := ↥(torsion R A)
  have : Finite T := finiteTorsion R frac T torsion_isTorsion
  obtain ⟨r,⟨e⟩⟩ := split (A := A) R
  obtain ⟨u⟩ := primary p R T r e
  obtain ⟨sur,ker,⟨v⟩⟩ := finitePart p T
  obtain ⟨E,hE⟩ := coordinates p R f frac T r e
  obtain ⟨w⟩ := ringEquivExists p
  refine ⟨Finite.of_equiv _ u.toEquiv, ⟨r,⟨E.trans
    ((AddEquiv.piCongrRight fun _ => w.symm.toAddEquiv).prodCongr (v.trans u))⟩⟩, ?_, ?_⟩
  · intro a
    refine ⟨fun h => ?_,killed p a⟩
    have he := hE a
    rw [h,_root_.map_zero] at he
    obtain ⟨m,hm,hx⟩ := ker (e a).2 (congrArg Prod.snd he.symm)
    refine ⟨m,hm,e.injective ?_⟩
    rw [map_nsmul,_root_.map_zero]
    refine Prod.ext ?_ hx
    funext i
    have hi : f ((e a).1 i) = 0 :=
      congrArg (fun y : (Fin r → ℤ_[p.val]) × completion p T => y.1 i) he.symm
    obtain ⟨s,z,hs,hz⟩ := frac ((e a).1 i)
    have h0 := congrArg f hz
    rw [map_mul, hi, zero_mul, map_intCast] at h0
    have hz0 := Int.cast_eq_zero.mp h0.symm
    rw [hz0,Int.cast_zero] at hz
    have h1 := (mul_eq_zero.mp hz).resolve_right hs.ne_zero
    change m • (e a).1 i = 0
    rw [h1,smul_zero]
  · have mem (x : completion p A) (b : Fin r → R)
        (hb : ∀ i, f (b i) = (E x).1 i) : x ∈ LinearMap.range (completionMap p A) := by
      obtain ⟨t,ht⟩ := sur (E x).2
      refine ⟨e.symm (b,t), E.injective ?_⟩
      rw [hE, e.apply_symm_apply]
      exact Prod.ext (funext hb) ht
    apply quotientCriterion
    · rintro x ⟨a,ha⟩
      have he := congrArg E ha
      rw [hE,map_nsmul] at he
      have h (i : Fin r) : p.val • (E x).1 i = f ((e a).1 i) :=
        congrArg (fun y : (Fin r → ℤ_[p.val]) × completion p T => y.1 i) he.symm
      choose b hb using fun i => (residues p R f frac).1 1 _ _ (by rw [pow_one]; exact h i)
      apply mem x b
      intro i
      have hi := congrArg f (hb i)
      rw [pow_one,map_nsmul,← h i, nsmul_eq_mul,nsmul_eq_mul] at hi
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr p.property.ne_zero) hi
    · intro x
      choose b y hy using fun i => (residues p R f frac).2 1 ((E x).1 i)
      refine ⟨E.symm (-y,0), mem _ (-b) ?_⟩
      intro i
      rw [map_sub,map_nsmul,E.apply_symm_apply]
      change f (-b i) = p.val • (-y i) - (E x).1 i
      have hi := hy i
      rw [pow_one] at hi
      rw [map_neg,smul_neg,hi]
      abel

private theorem unitDenom (p : Nat.Primes) [Fact p.val.Prime]
    (s : denominators {q | q ≠ p}) : IsUnit (s.val : ℤ_[p.val]) := by
  obtain ⟨d,hs⟩ := s
  change IsUnit (d : ℤ_[p.val])
  unfold denominators at hs
  induction hs using Submonoid.closure_induction with
  | one => simp
  | mul x y _ _ hx hy => rw [Int.cast_mul]; exact hx.mul hy
  | mem x hx =>
    obtain ⟨q,hq,rfl⟩ := hx
    rw [Int.cast_natCast, ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff]
    exact p.property.coprime_iff_not_dvd.mp
      ((Nat.coprime_primes p.property q.property).mpr (fun h => hq (Subtype.ext h.symm)))

theorem completionStructure : Spec.structureType := by
  intro p A inst h
  have : Fact p.val.Prime := ⟨p.property⟩
  rcases h with h|⟨modA,h⟩
  · exact general p ℤ (Int.castRingHom _) (fun a => ⟨1,a,by simp,by simp⟩) A
  · let S := denominators {q | q ≠ p}
    let R := atPrime p
    have hS : S ≤ ℤ⁰ := by
      intro x hx
      apply mem_nonZeroDivisors_iff_ne_zero.mpr
      exact fun he => (unitDenom p ⟨x,hx⟩).ne_zero (by change (x : ℤ_[p.val]) = 0; rw [he,Int.cast_zero])
    have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hS
    have : CharZero R := by
      constructor
      intro m n hmn
      apply Nat.cast_injective (R := ℤ)
      apply IsLocalization.injective R hS
      rw [map_natCast,map_natCast,hmn]
    have : IsPrincipalIdealRing R := by
      constructor
      intro J
      obtain ⟨z,hz⟩ := Submodule.IsPrincipal.principal (J.under ℤ)
      refine ⟨⟨algebraMap ℤ R z, ?_⟩⟩
      have he := IsLocalization.map_under S R J
      rw [hz, Ideal.map_span, Set.image_singleton] at he
      exact he.symm
    let f : R →+* ℤ_[p.val] := IsLocalization.lift (M := S)
      (g := Int.castRingHom _) (unitDenom p)
    apply general p R f _ A
    intro a
    obtain ⟨⟨z,s⟩,hs⟩ := IsLocalization.surj S a
    have cast (z : ℤ) : algebraMap ℤ R z = (z : R) := by simpa using map_intCast (algebraMap ℤ R) z
    refine ⟨s.val,z,?_,?_⟩
    · simpa only [cast] using IsLocalization.map_units R s
    · simpa only [cast] using hs

end JointTopology.Homotopy.HPadic
