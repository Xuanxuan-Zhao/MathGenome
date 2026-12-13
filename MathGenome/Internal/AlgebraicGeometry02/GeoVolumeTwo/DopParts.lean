import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopParts
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Derivation.Lie
noncomputable section
open TensorProduct KaehlerDifferential
namespace GeoVolumeTwo.DopParts
open Specs.GeoVolumeTwo.DopParts
variable {A : Type} [CommRing A] [Algebra ℂ A]
set_option backward.isDefEq.respectTransparency false

lemma lift_bracket (P : Module.End ℂ A) (b : A) (t : A ⊗[ℂ] A) :
    (bracket P b).liftBaseChange A t = P.liftBaseChange A (diff b * t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, mul_add, map_add]
  | tmul x y =>
    simp only [diff, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, map_sub,
      LinearMap.liftBaseChange_tmul, smul_eq_mul, one_mul, bracket, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.mul_apply']
    ring

lemma kills (k : ℕ) (P : Module.End ℂ A) :
    below k P ↔ ∀ t ∈ diag A ^ k, P.liftBaseChange A t = 0 := by
  induction k generalizing P with
  | zero =>
    rw [below]
    constructor
    · rintro rfl t _
      exact LinearMap.congr_fun (map_zero (LinearMap.liftBaseChangeEquiv A)) t
    · intro h
      ext b
      simpa using h (1 ⊗ₜ[ℂ] b) (by simp)
  | succ k ih =>
    rw [below, pow_succ']
    simp_rw [ih, lift_bracket]
    constructor
    · intro h t ht
      refine Submodule.mul_induction_on ht ?_ (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
      intro x hx y hy
      change x ∈ (diag A).restrictScalars A at hx
      rw [diag, ← submodule_span_range_eq_ideal] at hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨b,rfl⟩ := hx; exact h b y hy
      | zero => simp
      | add x z _ _ hx hz => rw [add_mul, map_add, hx, hz, add_zero]
      | smul a x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]
    · exact fun h b t ht => h _ (Ideal.mul_mem_mul
        (one_smul_sub_smul_one_mem_ideal ℂ b) ht)

lemma eval_lift {m : ℕ} (P : Module.End ℂ A) (L : Parts A m →ₗ[A] A)
    (h : ∀ b, L (jet m b) = P b) (t : A ⊗[ℂ] A) :
    L (Ideal.Quotient.mk (diag A ^ (m+1)) t) = P.liftBaseChange A t := by
  let f := L.comp (Ideal.Quotient.mkₐ A (diag A ^ (m+1))).toLinearMap
  have hf : (LinearMap.liftBaseChangeEquiv A).symm f = P := LinearMap.ext h
  exact LinearMap.congr_fun ((LinearMap.liftBaseChangeEquiv A).symm_apply_eq.mp hf) t

theorem duality : Specs.GeoVolumeTwo.DopParts.duality := by
  intro A _ _ m P
  rw [kills]
  constructor
  · intro h
    let L := ((diag A ^ (m+1)).restrictScalars A).liftQ (P.liftBaseChange A) (fun {t} ht => h t ht)
    have hl : ∀ b, L (jet m b) = P b := fun b => P.liftBaseChange_one_tmul A b
    refine ⟨L, hl, fun M hm => ?_⟩
    refine LinearMap.ext fun t => ?_
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact (eval_lift P M hm t).trans (eval_lift P L hl t).symm
  · rintro ⟨L,h,_⟩ t ht
    rw [← eval_lift P L h, Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]

/-- The dual acts on functions by precomposing with the universal jet. -/
def evaluate (m : ℕ) : (Parts A m →ₗ[A] A) →ₗ[A] Module.End ℂ A where
  toFun L := (L.restrictScalars ℂ).comp
    ((Ideal.Quotient.mkₐ ℂ (diag A ^ (m+1))).comp
      (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] A ⊗[ℂ] A)).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evaluate_injective (m : ℕ) : Function.Injective (evaluate (A := A) m) := by
  intro L M h
  refine LinearMap.ext fun t => ?_
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
  have hl := eval_lift (evaluate m L) L (fun _ => rfl) t
  rw [h] at hl
  exact hl.trans (eval_lift (evaluate m M) M (fun _ => rfl) t).symm

lemma mem_range_evaluate (m : ℕ) (P : Module.End ℂ A) :
    P ∈ LinearMap.range (evaluate m) ↔ below (m+1) P := by
  rw [duality A m P]
  constructor
  · rintro ⟨L,rfl⟩
    exact ⟨L,fun _ => rfl,fun M h => evaluate_injective m (LinearMap.ext h)⟩
  · rintro ⟨L,h,_⟩
    exact ⟨L,LinearMap.ext h⟩

section Chart
variable (A) (n : ℕ) [Algebra (Poly n) A] [IsScalarTower ℂ (Poly n) A]
  [Algebra.FormallyEtale (Poly n) A]

abbrev variableAt (i : Fin n) := algebraMap (Poly n) A (MvPolynomial.X i)

def dxBasis : Module.Basis (Fin n) A Ω[A⁄ℂ] :=
  ((mvPolynomialBasis ℂ (Fin n)).baseChange A).map
    (tensorKaehlerEquivOfFormallyEtale ℂ (Poly n) A)

lemma dxBasis_apply (i : Fin n) : dxBasis A n i = D ℂ A (variableAt A n i) := by
  rw [dxBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    mvPolynomialBasis_apply, tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]

lemma extDer (d e : Derivation ℂ A A)
    (h : ∀ i, d (variableAt A n i) = e (variableAt A n i)) : d = e := by
  have he : d.liftKaehlerDifferential = e.liftKaehlerDifferential := by
    apply (dxBasis A n).ext
    intro i
    rw [dxBasis_apply, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, h]
  rw [← d.liftKaehlerDifferential_comp, he, e.liftKaehlerDifferential_comp]

theorem derivations : Specs.GeoVolumeTwo.DopParts.derivations := by
  intro B _ _ r _ _ _
  change (∃! d, partials (variableAt B r) d) ∧ _
  constructor
  · let d := fun i => ((dxBasis B r).coord i).compDer (D ℂ B)
    have hd : partials (variableAt B r) d := by
      intro i j
      change (dxBasis B r).repr (D ℂ B (variableAt B r j)) i = _
      rw [← dxBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [eq_comm]
    refine ⟨d, hd, fun e he => funext fun i => extDer B r _ _ fun j => ?_⟩
    exact (he i j).trans (hd i j).symm
  · intro d hd i j a
    have h : ⁅d i, d j⁆ = 0 := by
      apply extDer B r
      intro k
      rw [Derivation.commutator_apply, hd, hd]
      split_ifs <;> simp
    exact sub_eq_zero.mp (show ⁅d i,d j⁆ a = 0 by rw [h]; rfl)
end Chart

section Localize
variable {B C : Type} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C] [Algebra B C]
  [IsScalarTower ℂ B C]

omit [IsScalarTower ℂ B C] in
lemma through_nil (j : B →ₐ[ℂ] C) (J : Ideal C)
    (hj : ∀ b, j b - algebraMap B C b ∈ J) (k : ℕ) (L : C →ₗ[B] B)
    (h : ∀ c ∈ J^k, L c = 0) (P : Module.End ℂ B) (hp : ∀ b, P b = L (j b)) :
    below k P := by
  induction k generalizing L P with
  | zero =>
    rw [below]
    exact LinearMap.ext fun b => (hp b).trans (h _ (by simp))
  | succ k ih =>
    rw [below]
    intro a
    refine ih (L.comp (LinearMap.mul B C (j a - algebraMap B C a))) ?_ _ ?_
    · intro c hc
      apply h
      rw [pow_succ']
      exact Ideal.mul_mem_mul (hj a) hc
    · intro b
      change P (a*b) - a * P b = L ((j a - algebraMap B C a) * j b)
      rw [hp, hp, map_mul, sub_mul, map_sub, ← Algebra.smul_def, map_smul, smul_eq_mul]

variable [Algebra A B] [IsScalarTower ℂ A B] (S : Submonoid A) [IsLocalization S B]
include S

omit [Algebra ℂ A] [IsScalarTower ℂ A B] in
lemma unique_local (k : ℕ) (P Q : Module.End ℂ B) (hp : below k P) (hq : below k Q)
    (h : ∀ a : A, P (algebraMap A B a) = Q (algebraMap A B a)) : P = Q := by
  induction k generalizing P Q with
  | zero => rw [below] at hp hq; exact hp.trans hq.symm
  | succ k ih =>
    rw [below] at hp hq
    refine LinearMap.ext fun z => ?_
    obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj S z
    change z * algebraMap A B s.val = algebraMap A B a at hs
    have eq := ih _ _ (hp (algebraMap A B s.val)) (hq (algebraMap A B s.val)) (by
      intro t
      simp only [bracket, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mul_apply',
        ← map_mul, h])
    have e := LinearMap.congr_fun eq z
    simp only [bracket, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mul_apply',
      mul_comm _ z, hs, h] at e
    exact (IsLocalization.map_units B s).mul_right_inj.mp (sub_right_inj.mp e)

lemma extend_jet (f : A →ₐ[ℂ] C) (J : Ideal C) (hJ : IsNilpotent J)
    (hf : ∀ a, f a - algebraMap B C (algebraMap A B a) ∈ J) :
    ∃ j : B →ₐ[ℂ] C, (∀ a, j (algebraMap A B a) = f a) ∧
      ∀ b, j b - algebraMap B C b ∈ J := by
  have hu : ∀ s : S, IsUnit (f s.val) := by
    intro s
    have hn : IsNilpotent (f s.val - algebraMap B C (algebraMap A B s.val)) := by
      obtain ⟨n,hn⟩ := hJ
      refine ⟨n, ?_⟩
      have ht := Ideal.pow_mem_pow (hf s.val) n
      rw [hn] at ht
      exact ht
    simpa using hn.isUnit_add_left_of_commute
      ((IsLocalization.map_units B s).map (algebraMap B C)) (Commute.all _ _)
  let j : B →ₐ[ℂ] C := IsLocalization.liftAlgHom hu
  have hj : ∀ a, j (algebraMap A B a) = f a := fun a =>
    IsLocalization.lift_eq (g := f.toRingHom) hu a
  refine ⟨j,hj,fun b => ?_⟩
  let q := Ideal.Quotient.mkₐ ℂ J
  have he : q.comp j = q.comp (Algebra.algHom ℂ B C) := by
    apply IsLocalization.algHom_ext S
    refine AlgHom.ext fun a => ?_
    change Ideal.Quotient.mk J (j (algebraMap A B a)) = _
    rw [hj]
    exact Ideal.Quotient.eq.mpr (hf a)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he b)

end Localize

lemma local_aux {B T : Type} [CommRing B] [Algebra ℂ B] [Algebra A B]
    [IsScalarTower ℂ A B] (S : Submonoid A) [IsLocalization S B]
    [CommRing T] [Algebra A T] [Algebra ℂ T] [IsScalarTower ℂ A T]
    (m : ℕ) (P : Module.End ℂ A) (L : T →ₗ[A] A) (q : A ⊗[ℂ] A →ₐ[A] T)
    (hq : Ideal.map q.toRingHom (diag A ^ (m+1)) = ⊥)
    (hL : ∀ b, L (q (1 ⊗ₜ[ℂ] b)) = P b) :
    ∃! Q : Module.End ℂ B, below (m+1) Q ∧
      ∀ a, Q (algebraMap A B a) = algebraMap A B (P a) := by
  let C := B ⊗[A] T
  let g : T →ₐ[A] C := Algebra.TensorProduct.includeRight
  let J := ((diag A).map q.toRingHom).map g.toRingHom
  have hn : J ^ (m+1) = ⊥ := by
    unfold J
    rw [← Ideal.map_pow, ← Ideal.map_pow,
      hq, Ideal.map_bot]
  let f : A →ₐ[ℂ] C := (g.restrictScalars ℂ).comp
    ((q.restrictScalars ℂ).comp Algebra.TensorProduct.includeRight)
  have hf : ∀ a, f a - algebraMap B C (algebraMap A B a) ∈ J := by
    intro a
    have he : g (q (a ⊗ₜ[ℂ] (1:A))) = algebraMap B C (algebraMap A B a) := by
      change g (q (algebraMap A (A ⊗[ℂ] A) a)) = _
      rw [q.commutes]
      rw [g.commutes, ← IsScalarTower.algebraMap_apply A B C]
    rw [← he]
    change g (q (1 ⊗ₜ[ℂ] a)) - _ ∈ J
    rw [← map_sub, ← map_sub]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (one_smul_sub_smul_one_mem_ideal ℂ a))
  obtain ⟨j,hj,hjj⟩ := extend_jet (B := B) (C := C) S f J ⟨m+1,hn⟩ hf
  let M : C →ₗ[B] B := ((Algebra.linearMap A B).comp L).liftBaseChange B
  let Q := (M.restrictScalars ℂ).comp j.toLinearMap
  have hQ : below (m+1) Q := through_nil j J hjj _ M
    (by rw [hn]; intro c hc; rw [Ideal.mem_bot.mp hc, map_zero]) _ (fun _ => rfl)
  have he : ∀ a, Q (algebraMap A B a) = algebraMap A B (P a) := by
    intro a
    change M (j _) = _
    rw [hj, ← hL]
    exact LinearMap.liftBaseChange_one_tmul B ((Algebra.linearMap A B).comp L) (q (1 ⊗ₜ[ℂ] a))
  exact ⟨Q, ⟨hQ,he⟩, fun R hr =>
    unique_local S _ R Q hr.1 hQ fun a => (hr.2 a).trans (he a).symm⟩

set_option maxHeartbeats 800000 in
theorem localization : Specs.GeoVolumeTwo.DopParts.localization := by
  intro A B _ _ _ _ _ _ S _ m P hp
  obtain ⟨L,hL,_⟩ := (duality A m P).mp hp
  exact local_aux S m P L (Ideal.Quotient.mkₐ A _) (Ideal.map_quotient_self _) hL

variable {n : ℕ}
abbrev raw (x : Fin n → A) (a : Fin n → ℕ) := ∏ i, diff (x i) ^ a i
def inc (a : Fin n → ℕ) (j : Fin n) := fun i => a i + if j = i then 1 else 0

lemma inc_sum (a : Fin n → ℕ) (j : Fin n) : ∑ i, inc a j i = (∑ i, a i) + 1 := by
  simp [inc, Finset.sum_add_distrib]

lemma raw_inc (x : Fin n → A) (a : Fin n → ℕ) (j : Fin n) :
    raw x (inc a j) = diff (x j) * raw x a := by
  simp only [raw, inc, pow_add, Finset.prod_mul_distrib]
  simp [apply_ite, mul_comm]

lemma raw_mem (x : Fin n → A) (a : Fin n → ℕ) :
    raw x a ∈ diag A ^ (∑ i, a i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow
    (one_smul_sub_smul_one_mem_ideal ℂ (x i)) _

section Span
variable (A) (n : ℕ) [Algebra (Poly n) A] [IsScalarTower ℂ (Poly n) A]
  [Algebra.FormallyEtale (Poly n) A]

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
lemma span_first (p : Submodule A (A ⊗[ℂ] A))
    (h : ∀ t ∈ diag A ^ 2, t ∈ p)
    (hg : ∀ i, diff (variableAt A n i) ∈ p) :
    ∀ t ∈ diag A, t ∈ p := by
  intro t ht
  let u : diag A := ⟨t,ht⟩
  let f := (fromIdeal ℂ A).restrictScalars A
  let v : Fin n → diag A := fun i =>
    ⟨diff (variableAt A n i), one_smul_sub_smul_one_mem_ideal ℂ _⟩
  let b := dxBasis A n
  let w := ∑ i, b.repr (f u) i • v i
  have he : f w = f u := by
    have hv : ∀ i, f (v i) = b i := fun i => (dxBasis_apply A n i).symm
    unfold w
    simp_rw [map_sum, map_smul, hv]
    exact b.sum_repr _
  have ht' : t - w.val ∈ diag A ^ 2 := (Ideal.toCotangent_eq _).mp
    (show (diag A).toCotangent u = (diag A).toCotangent w from he.symm)
  have hw : w.val ∈ p := by
    change (diag A).subtype w ∈ p
    unfold w
    rw [map_sum]
    apply p.sum_mem
    intro i _
    exact p.smul_mem _ (hg i)
  exact (p.sub_mem_iff_left hw).mp (h _ ht')

lemma span_layer (k : ℕ) (p : Submodule A (A ⊗[ℂ] A))
    (h : ∀ t ∈ diag A ^ (k+1), t ∈ p)
    (hg : ∀ a, ∑ i, a i = k → raw (variableAt A n) a ∈ p) :
    ∀ t ∈ diag A ^ k, t ∈ p := by
  induction k generalizing p with
  | zero =>
    have h1 : (1 : A ⊗[ℂ] A) ∈ p := by simpa [raw] using hg (fun _ => 0) (by simp)
    intro t ht; clear ht
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => exact p.add_mem hx hy
    | tmul a b =>
      have hb : diff b ∈ p := h _ (by rw [pow_one]; exact one_smul_sub_smul_one_mem_ideal ℂ b)
      have h' := p.add_mem hb (p.smul_mem b h1)
      rw [diff, Algebra.smul_def, mul_one, Algebra.TensorProduct.algebraMap_apply,
        show algebraMap A A b = b from rfl, sub_add_cancel] at h'
      simpa [smul_tmul'] using p.smul_mem a h'
  | succ k ih =>
    intro t ht
    rw [pow_succ'] at ht
    refine Submodule.mul_induction_on ht ?_ (fun _ _ => p.add_mem)
    intro x hx y hy
    refine ih (p.comap (LinearMap.mul A _ x)) ?_ ?_ y hy
    · intro z hz
      apply h
      rw [pow_succ']
      exact Ideal.mul_mem_mul hx hz
    · intro a ha
      let r := raw (variableAt A n) a
      change x * r ∈ p
      rw [mul_comm]
      refine span_first A n (p.comap (LinearMap.mul A _ r)) ?_ ?_ x hx
      · intro z hz
        apply h
        rw [show k.succ + 1 = k + 2 from rfl, pow_add]
        exact Ideal.mul_mem_mul (ha ▸ raw_mem (variableAt A n) a) hz
      · intro i
        change r * diff (variableAt A n i) ∈ p
        rw [mul_comm, ← raw_inc]
        exact hg _ (by rw [inc_sum, ha])

lemma spans (m : ℕ) :
    Submodule.span A (Set.range fun a : Index n m => mon m (variableAt A n) a.val) = ⊤ := by
  let q := (Ideal.Quotient.mkₐ A (diag A ^ (m+1))).toLinearMap
  let p := (Submodule.span A (Set.range fun a : Index n m => mon m (variableAt A n) a.val)).comap q
  have aux : ∀ k ≤ m+1, ∀ t ∈ diag A ^ k, t ∈ p := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      intro t ht
      change Ideal.Quotient.mk (diag A ^ (m+1)) t ∈ Submodule.span A (Set.range fun a : Index n m => mon m (variableAt A n) a.val)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ht]
      exact zero_mem _
    | of_succ k hk ih =>
      apply span_layer A n k p ih
      intro a ha
      apply Submodule.subset_span
      refine ⟨⟨a,by omega⟩,?_⟩
      change mon m _ a = Ideal.Quotient.mk _ (raw _ a)
      rw [raw, map_prod]
      simp only [mon, map_pow]
  apply top_unique
  intro z _
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact aux 0 (by omega) t (by simp)
end Span

lemma below_add {k : ℕ} {P Q : Module.End ℂ A} (h : below k P) (g : below k Q) :
    below k (P+Q) := by
  induction k generalizing P Q with
  | zero => rw [below] at *; rw [h,g,add_zero]
  | succ k ih =>
    rw [below] at *
    intro b
    convert ih (h b) (g b) using 1
    simp only [bracket, add_mul, mul_add]
    abel

lemma below_mul {k : ℕ} {P : Module.End ℂ A} (h : below k P) (a : A) :
    below k (LinearMap.mul ℂ A a * P) := by
  induction k generalizing P with
  | zero => rw [below] at *; rw [h,mul_zero]
  | succ k ih =>
    rw [below] at *
    intro b
    convert ih (h b) using 1
    ext z
    simp only [bracket, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mul_apply']
    ring

lemma bracket_D (d : Derivation ℂ A A) (P : Module.End ℂ A) (b : A) :
    bracket (d.toLinearMap * P) b =
      d.toLinearMap * bracket P b + LinearMap.mul ℂ A (d b) * P := by
  ext z
  change d (P (b*z)) - b * d (P z) = d (P (b*z) - b * P z) + d b * P z
  rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma below_D (d : Derivation ℂ A A) {k : ℕ} {P : Module.End ℂ A} (h : below k P) :
    below (k+1) (d.toLinearMap * P) := by
  induction k generalizing P with
  | zero =>
    rw [below] at h
    rw [h, mul_zero, below]
    intro b
    simp [below,bracket]
  | succ k ih =>
    rw [below]
    intro b
    rw [bracket_D]
    exact below_add (ih (by rw [below] at h; exact h b)) (below_mul h _)

lemma dec_exists {a : Fin n → ℕ} {j : Fin n} (h : a j ≠ 0) : ∃ b, a = inc b j := by
  refine ⟨fun i => a i - if j = i then 1 else 0, ?_⟩
  funext i
  by_cases hi : j = i
  · subst i; simp [inc]; omega
  · simp [inc,hi]

lemma exp_ind {p : (Fin n → ℕ) → Prop} (hz : p 0)
    (hs : ∀ a i, p a → p (inc a i)) (a : Fin n → ℕ) : p a := by
  induction h : ∑ i, a i using Nat.strong_induction_on generalizing a with
  | h k ih =>
    by_cases ha : ∀ i, a i = 0
    · exact (funext ha : a = 0).symm ▸ hz
    obtain ⟨i,hi⟩ := not_forall.mp ha
    obtain ⟨b,rfl⟩ := dec_exists hi
    rw [inc_sum] at h
    exact hs b i (ih _ (by omega : ∑ j, b j < k) b rfl)

variable {d : Fin n → Derivation ℂ A A}
lemma ordered_zero (d : Fin n → Derivation ℂ A A) : ordered d 0 = 1 := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    unfold ordered
    rw [List.ofFn_succ, List.prod_cons, Pi.zero_apply, pow_zero, one_mul]
    exact ih (fun i => d i.succ)

lemma ordered_inc (hc : ∀ i j, Commute (d i).toLinearMap (d j).toLinearMap)
    (a : Fin n → ℕ) (j : Fin n) :
    ordered d (inc a j) = (d j).toLinearMap * ordered d a := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    unfold ordered
    rw [List.ofFn_succ, List.ofFn_succ (f := fun i => (d i).toLinearMap ^ a i),
      List.prod_cons, List.prod_cons]
    cases j using Fin.cases with
    | zero => simp [inc,pow_succ',mul_assoc, show ∀ i : Fin n, (0 : Fin (n+1)) ≠ i.succ from fun i => (Fin.succ_ne_zero i).symm]
    | succ j =>
      have h := ih (d := fun i => d i.succ) (fun i k => hc _ _) (fun i => a i.succ) j
      simp only [ordered,inc] at h
      simp only [inc, Fin.succ_ne_zero, ↓reduceIte, add_zero, Fin.succ_inj, h]
      rw [← mul_assoc, ((hc 0 j.succ).pow_left _).eq, mul_assoc]

lemma below_ordered (hc : ∀ i j, Commute (d i).toLinearMap (d j).toLinearMap)
    (a : Fin n → ℕ) (m : ℕ) (h : ∑ i, a i ≤ m) : below (m+1) (ordered d a) := by
  induction a using exp_ind generalizing m with
  | hz =>
    rw [ordered_zero, below]
    intro b
    rw [bracket, one_mul, mul_one, sub_self, kills]
    exact fun t _ => LinearMap.congr_fun (map_zero (LinearMap.liftBaseChangeEquiv A)) t
  | hs a i ih =>
    rw [inc_sum] at h
    cases m with
    | zero => omega
    | succ m =>
      rw [ordered_inc hc]
      exact below_D _ (ih m (by omega))

lemma inc_comm (a : Fin n → ℕ) (i j : Fin n) : inc (inc a i) j = inc (inc a j) i := by
  funext k
  simp only [inc, add_right_comm]

lemma inc_inj (j : Fin n) : Function.Injective (fun a => inc a j) := by
  intro a b h
  exact funext fun i => Nat.add_right_cancel (congrFun h i)

abbrev fac (a : Fin n → ℕ) := ∏ i, (a i).factorial

lemma fac_inc (a : Fin n → ℕ) (j : Fin n) :
    fac (inc a j) = (a j + 1) * fac a := by
  have he : ∀ i, (inc a j i).factorial = (if j = i then a i + 1 else 1) * (a i).factorial := by
    intro i
    by_cases h : j = i <;> simp [inc,h,Nat.factorial_succ]
  unfold fac
  simp_rw [he, Finset.prod_mul_distrib]
  simp

variable {x : Fin n → A}
section Pair
variable (hc : ∀ i j, Commute (d i).toLinearMap (d j).toLinearMap) (hd : partials x d)
include hc hd

lemma bracket_missing (a : Fin n → ℕ) (j : Fin n) (ha : a j = 0) :
    bracket (ordered d a) (x j) = 0 := by
  induction a using exp_ind with
  | hz => simp [ordered_zero,bracket]
  | hs a i ih =>
    unfold inc at ha
    have hij : i ≠ j := by intro h; simp [h] at ha
    rw [ordered_inc hc, bracket_D, hd, ite_eq_right hij, ih (by simpa [hij] using ha)]
    simp

lemma bracket_inc (a : Fin n → ℕ) (j : Fin n) :
    bracket (ordered d (inc a j)) (x j) = (a j + 1) • ordered d a := by
  have h1 : LinearMap.mul ℂ A 1 = 1 := by ext z; exact one_mul z
  induction a using exp_ind with
  | hz =>
    rw [ordered_inc hc, bracket_D, hd, ite_eq_left rfl, h1, bracket_missing hc hd 0 j rfl]
    simp
  | hs a i ih =>
    rw [inc_comm a i j, ordered_inc hc (inc a j) i, bracket_D, ih, hd,
      mul_smul_comm, ← ordered_inc hc]
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl, h1, one_mul]
      simp only [inc, ↓reduceIte, add_smul, one_smul]
    · simp [inc,hij]

lemma pair_raw (a b : Fin n → ℕ) :
    (ordered d a).liftBaseChange A (raw x b) = if a = b then (fac a : A) else 0 := by
  classical
  induction b using exp_ind generalizing a with
  | hz =>
    have h0 : raw x 0 = 1 ⊗ₜ[ℂ] (1:A) := by
      simp [raw, Algebra.TensorProduct.one_def]
    rw [h0, LinearMap.liftBaseChange_one_tmul]
    by_cases ha : a = 0
    · subst a
      simp [ordered_zero, fac]
    rw [ite_eq_right ha]
    have hn : ¬∀ i, a i = 0 := fun h => ha (funext h)
    obtain ⟨i,hi⟩ := not_forall.mp hn
    obtain ⟨a,rfl⟩ := dec_exists hi
    rw [ordered_inc hc]
    suffices ∀ b, ordered d b 1 = if b = 0 then 1 else 0 by
      change d i (ordered d a 1) = 0
      rw [this]; split <;> simp
    intro b
    induction b using exp_ind with
    | hz => simp [ordered_zero]
    | hs b j ih =>
      have hne : inc b j ≠ 0 := fun h => by simpa [inc] using congrFun h j
      rw [ite_eq_right hne, ordered_inc hc]
      change d j (ordered d b 1) = 0
      rw [ih]; split <;> simp
  | hs b j ih =>
    rw [raw_inc, ← lift_bracket]
    by_cases h : a j = 0
    · have hne : a ≠ inc b j := by
        intro e
        rw [e] at h
        simp [inc] at h
      rw [ite_eq_right hne, bracket_missing hc hd _ _ h]
      exact LinearMap.congr_fun (map_zero (LinearMap.liftBaseChangeEquiv A)) _
    obtain ⟨c,rfl⟩ := dec_exists h
    rw [bracket_inc hc hd]
    unfold LinearMap.liftBaseChange
    rw [map_nsmul, LinearMap.smul_apply]
    change (c j + 1) • (ordered d c).liftBaseChange A (raw x b) = _
    rw [ih, fac_inc]
    by_cases e : c = b
    · subst c; simp [nsmul_eq_mul]
    · rw [ite_eq_right e, ite_eq_right (show inc c j ≠ inc b j from fun h => e (inc_inj j h)), smul_zero]
end Pair

lemma dual_element (hc : ∀ i j, Commute (d i).toLinearMap (d j).toLinearMap)
    (hd : partials x d) {m : ℕ} (a : Index n m) :
    ∃ L : Parts A m →ₗ[A] A, (∀ b : Index n m, L (mon m x b.val) = if b = a then 1 else 0) ∧
      ∀ z, L (jet m z) = (fac a.val : ℂ)⁻¹ • ordered d a.val z := by
  obtain ⟨F,hF,_⟩ := (duality A m _).mp (below_ordered hc a.val m a.property)
  refine ⟨algebraMap ℂ A (fac a.val : ℂ)⁻¹ • F, ?_, ?_⟩
  · intro b
    have he : mon m x b.val = Ideal.Quotient.mk (diag A ^ (m+1)) (raw x b.val) := by
      rw [raw, map_prod]
      simp only [mon,map_pow]
    rw [LinearMap.smul_apply, he, eval_lift _ F hF, pair_raw hc hd, smul_eq_mul]
    by_cases h : b = a
    · subst b
      have hn : (fac a.val : ℂ) ≠ 0 := by
        exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (a.val i) :
          fac a.val ≠ 0)
      rw [ite_eq_left rfl, ite_eq_left rfl, ← map_natCast (algebraMap ℂ A) (fac a.val),
        ← map_mul, inv_mul_cancel₀ hn, map_one]
    · rw [ite_eq_right h, ite_eq_right (show a.val ≠ b.val from fun e => h (Subtype.ext e.symm)), mul_zero]
  · intro z
    rw [LinearMap.smul_apply, hF, smul_eq_mul, Algebra.smul_def]

omit [Algebra ℂ A] in
lemma basis_of_pair {ι M : Type} [DecidableEq ι] [AddCommGroup M] [Module A M] (v : ι → M)
    (h : Submodule.span A (Set.range v) = ⊤) (L : ι → M →ₗ[A] A)
    (hp : ∀ i j, L i (v j) = if j = i then 1 else 0) :
    ∃ b : Module.Basis ι A M, (∀ i, b i = v i) ∧ ∀ i, b.coord i = L i := by
  have hi : LinearIndependent A v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have e := congrArg (L i) hg
    simpa [map_sum, map_smul, hp, mul_ite, hi] using e
  let b := Module.Basis.mk hi h.ge
  have hb : ∀ i, b i = v i := Module.Basis.mk_apply _ _
  refine ⟨b,hb,fun i => b.ext fun j => ?_⟩
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hb, hp]

theorem coordinates : Specs.GeoVolumeTwo.DopParts.coordinates := by
  intro B _ _ r _ _ _ m
  obtain ⟨⟨d,hd,hu⟩,hc⟩ := derivations B r
  have he : ∀ i j, Commute (d i).toLinearMap (d j).toLinearMap :=
    fun i j => LinearMap.ext (hc d hd i j)
  choose L hL hjet using fun a : Index r m => dual_element he hd a
  obtain ⟨b,hb,hcoord⟩ := basis_of_pair _ (spans B r m) L hL
  refine ⟨b,hb,fun e he a z => ?_⟩
  rw [hu e he, ← Module.Basis.coord_apply, hcoord]
  exact hjet a z

end GeoVolumeTwo.DopParts

namespace GeoVolumeTwo.DopParts
open AlgebraicGeometry CategoryTheory GeoVolumeTwo.Differential Specs.GeoVolumeTwo.DopParts

/-- Specialize the affine charts from Local to the complex structure used for operators. -/
theorem complexCharts (X : Space) (h : SmoothVariety X) (p : X.left) :
    ∃ (U : X.left.Opens) (_ : IsAffineOpen U) (_ : p ∈ U) (n : ℕ)
      (g : Poly n →+* Γ(X.left,U)), g.Etale ∧
      ∀ c : ℂ, g (MvPolynomial.C c) = constant X U c := by
  obtain ⟨V,_,U,hU,hp,e,n,g,hg,het⟩ := (GeoVolumeTwo.Local.etaleCoordinates X.hom).mp h.1 p
  have ht : V = ⊤ := by
    apply top_unique
    intro y _
    have he : X.hom p = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    exact he ▸ (show X.hom p ∈ V from e hp)
  subst V
  let r := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
  let t := MvPolynomial.mapEquiv (Fin n) r
  refine ⟨U,hU,hp,n,g.comp t.toRingHom,?_,?_⟩
  · exact RingHom.Etale.respectsIso.2 g t het
  intro c
  change g (MvPolynomial.map r.toRingHom (MvPolynomial.C c)) = _
  rw [MvPolynomial.map_C]
  exact DFunLike.congr_fun hg (r c)

end GeoVolumeTwo.DopParts
