import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ShiftCode
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_06
import Mathlib.Tactic.Group

namespace PC2D1.FND06.ShiftCode
open PC2D1.FND05.SequenceTrees
universe u
noncomputable section

@[simp] theorem level_mul (x y : F₂) : level (x*y) = level x + level y := by
  simp [level]
@[simp] theorem level_inv (x : F₂) : level x⁻¹ = -level x := by simp [level]
@[simp] theorem level_one : level 1 = 0 := by simp [level]
@[simp] theorem level_a : level a = 1 := by simp [level, exponent, a]
@[simp] theorem level_b : level b = 0 := by simp [level, exponent, b]
@[simp] theorem level_pow (j : ℤ) : level (a ^ j) = j := by
  simp [level, exponent, a]
theorem mem_H (x : F₂) : x ∈ H ↔ level x = 0 := Iff.rfl
@[simp] theorem level_H (h : H) : level h.val = 0 := h.property

private def gen (j : ℤ) : H :=
  ⟨a ^ j * b * a ^ (-j), by rw [mem_H]; simp⟩
private def incl : FreeGroup ℤ →* H := FreeGroup.lift gen

-- Starting at height j, remove the final height after reading x.
private theorem rewriteWord (x : F₂) (j : ℤ) :
    ∃ w, (incl w).val = a ^ j * x * a ^ (-(j + level x)) := by
  induction x using FreeGroup.induction_on generalizing j with
  | one => exact ⟨1, by simp⟩
  | of i =>
    cases i
    · change ∃ w, (incl w).val = a ^ j * a * a ^ (-(j + level a))
      exact ⟨1, by rw [level_a, ← zpow_add_one, zpow_neg]; simp⟩
    · exact ⟨FreeGroup.of j, by change _ = a ^ j * b * a ^ (-(j + level b))
                                simp [incl, gen]⟩
  | inv_of i ih =>
    obtain ⟨w,hw⟩ := ih (j - level (FreeGroup.of i))
    refine ⟨w⁻¹, ?_⟩
    rw [map_inv, Subgroup.coe_inv, hw, level_inv]
    simp [sub_eq_add_neg, mul_assoc]
    rw [← zpow_neg, neg_add_rev, neg_neg]
  | mul x y hx hy =>
    obtain ⟨w,hw⟩ := hx j
    obtain ⟨v,hv⟩ := hy (j + level x)
    refine ⟨w*v, ?_⟩
    rw [map_mul, Subgroup.coe_mul, hw, hv, level_mul, ← add_assoc, zpow_neg]
    group

-- On height zero, a^j b a^(-j) prepends the letter j to the second component.
private abbrev State := ℤ × FreeGroup ℤ
private def stepA : Equiv.Perm State where
  toFun p := (p.1 - 1, p.2)
  invFun p := (p.1 + 1, p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
private def stepB : Equiv.Perm State where
  toFun p := (p.1, FreeGroup.of p.1 * p.2)
  invFun p := (p.1, (FreeGroup.of p.1)⁻¹ * p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

private def act : F₂ →* Equiv.Perm State :=
  FreeGroup.lift fun i => if i then stepB else stepA

private theorem act_pow (j k : ℤ) (w : FreeGroup ℤ) :
    act (a ^ j) (k,w) = (k - j,w) := by
  have ha : act a = stepA := by simp [act,a]
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm (i : ℤ) 1, zpow_add, zpow_one]
    rw [map_mul, ha, Equiv.Perm.mul_apply, ih]
    change (k - i - 1,w) = _
    congr 1
    omega
  | pred i ih =>
    rw [show -(i : ℤ) - 1 = -1 + -i by omega, zpow_add, zpow_neg, zpow_one,
      map_mul, map_inv, ha, Equiv.Perm.mul_apply, ih]
    change (k - -(i : ℤ) + 1,w) = _
    congr 1
    omega

private theorem readWord (x w : FreeGroup ℤ) :
    act (incl x).val (0,w) = (0,x*w) := by
  induction x using FreeGroup.induction_on generalizing w with
  | one => simp
  | of j =>
    have hb : act b = stepB := by simp [act,b]
    simp only [incl, FreeGroup.lift_apply_of, gen, map_mul, Equiv.Perm.mul_apply,
      act_pow, hb, zero_sub, neg_neg]
    change act (a ^ j) (j,FreeGroup.of j * w) = _
    rw [act_pow, sub_self]
  | inv_of i ih =>
    rw [map_inv, Subgroup.coe_inv, map_inv]
    apply (act (incl (FreeGroup.of i)).val).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, ih, mul_inv_cancel_left]
  | mul x y hx hy =>
    rw [map_mul, Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, hy, hx, mul_assoc]

theorem basis : Expected.basis := by
  have inj : Function.Injective incl := by
    intro x y h
    have e := readWord x 1
    rw [h,readWord] at e
    simpa using (congrArg Prod.snd e.symm)
  have sur : Function.Surjective incl := by
    intro h
    obtain ⟨w,hw⟩ := rewriteWord h.val 0
    exact ⟨w, Subtype.ext (by simpa using hw)⟩
  refine ⟨MulEquiv.ofBijective incl ⟨inj,sur⟩, fun j => ?_⟩
  change (incl (FreeGroup.of j)).val = _
  simp [incl,gen]

instance countableF₂ : Countable F₂ := by unfold F₂ FreeGroup; infer_instance

theorem coding : Expected.coding.{u} := by
  intro X m std E he hb hc
  obtain ⟨G, _, cnt, _, _, mg, orb⟩ := C04_06.generation E he hb hc
  obtain ⟨f,hf⟩ := exists_surjective_nat G
  obtain ⟨e,_⟩ := basis
  let s : ℤ → G := fun j => f j.toNat
  have hs : Function.Surjective s := by
    intro g
    obtain ⟨n,rfl⟩ := hf g
    exact ⟨n, by simp [s]⟩
  let q : H →* G := (FreeGroup.lift s).comp e.symm.toMonoidHom
  have hq : Function.Surjective q :=
    (FreeGroup.lift_surjective_of_surjective hs).comp e.symm.surjective
  let ρ := G.subtype.comp q
  have mρ (h : H) : Measurable (ρ h) := (mg _ (q h).property).1
  have oρ (x y) : E x y ↔ ∃ h, ρ h x = y := by
    rw [orb]
    constructor
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨h,hh⟩ := hq ⟨g,hg⟩
      exact ⟨h, by change (q h).val x = g x; rw [hh]⟩
    · rintro ⟨h,rfl⟩
      exact ⟨_,(q h).property,rfl⟩
  obtain ⟨name,mn,_⟩ := C01_02.cantor_embedding X
  let u (x : X) (h : H) := name (ρ h⁻¹ x)
  have inj : Function.Injective u := by
    intro x y h
    apply mn.injective
    simpa only [u, inv_one, map_one, Equiv.Perm.one_apply] using congrFun h 1
  have eqv (h : H) (x : X) : u (ρ h x) = shift h (u x) := by
    funext k
    simp only [u, shift, mul_inv_rev, inv_inv, map_mul, Equiv.Perm.mul_apply]
  refine ⟨ρ,name,u,mρ,oρ,mn.measurable,mn.injective,fun _ _ => rfl,
    measurable_pi_iff.mpr (fun h => mn.measurable.comp (mρ h⁻¹)),inj,eqv,?_⟩
  intro x y
  simp only [oρ, ← eqv, inj.eq_iff]

-- The unique kernel coordinate of g in its exponent level.
def foot (g : F₂) : H :=
  ⟨g * a ^ (-level g), by rw [mem_H]; simp⟩

def binary (u : H → Cantor) (g : F₂) : Bool :=
  if level g < 0 then false else
  if level g = 0 then true else u (foot g) (level g - 1).toNat

theorem marker (u : H → Cantor) (h : H) : binary u h = true := by
  simp [binary]

theorem digit (u : H → Cantor) (h : H) (n : ℕ) :
    binary u (h.val * a ^ (n+1)) = u h n := by
  have l : level (h.val * a ^ (n+1)) = (n : ℤ) + 1 := by
    rw [← zpow_natCast]; simp
  have p : foot (h.val * a ^ (n+1)) = h := by
    apply Subtype.ext
    change h.val * a ^ (n+1) * a ^ (-level _) = _
    rw [l, zpow_neg, ← zpow_natCast, Nat.cast_add, Nat.cast_one, mul_inv_cancel_right]
  unfold binary
  rw [l, p, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

theorem binary_injective : Function.Injective binary := by
  intro u v h
  funext k n
  rw [← digit u k n, h, digit]

theorem binary_shift (h : H) (u : H → Cantor) :
    binary (shift h u) = shift h.val (binary u) := by
  funext g
  have l : level (h.val⁻¹ * g) = level g := by simp
  have p : foot (h.val⁻¹ * g) = h⁻¹ * foot g := by
    apply Subtype.ext
    simp only [foot, l, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
  simp only [shift, binary, l, p]

theorem binary_measurable : Measurable binary := by
  apply measurable_pi_iff.mpr
  intro g
  by_cases hn : level g < 0
  · simp only [binary,ite_eq_left hn]
    exact measurable_const
  by_cases hz : level g = 0
  · simp only [binary,ite_eq_right hn,ite_eq_left hz]
    exact measurable_const
  simp only [binary,ite_eq_right hn,ite_eq_right hz]
  exact (measurable_pi_apply _).comp (measurable_pi_apply _)

private theorem occupied {u : H → Cantor} {g : F₂} (h : binary u g = true) :
    0 ≤ level g := by
  by_contra! hn
  simp [binary,hn] at h

theorem binary_translate (u v : H → Cantor) (g : F₂) :
    shift g (binary u) = binary v ↔ ∃ h : H, h.val = g ∧ shift h u = v := by
  constructor
  · intro e
    have lo : 0 ≤ level g := occupied (u := v) (by
      rw [← e]
      simp [shift,binary])
    have hi : 0 ≤ level g⁻¹ := occupied (u := u) (by
      have t := congrFun e 1
      simpa [shift, show binary v 1 = true by simp [binary]] using t)
    rw [level_inv] at hi
    let h : H := ⟨g,(mem_H g).mpr (by omega)⟩
    refine ⟨h,rfl,binary_injective ?_⟩
    rw [binary_shift]
    exact e
  · rintro ⟨h,rfl,rfl⟩
    exact (binary_shift h u).symm

theorem transfer : Expected.transfer := by
  refine ⟨binary,binary_measurable,binary_injective,marker,digit,
    fun u g hn => by simp [binary,hn],binary_shift,binary_translate,?_,?_⟩
  · intro u v
    constructor
    · rintro ⟨g,hg⟩
      obtain ⟨h,_,hh⟩ := (binary_translate u v g).mp hg
      exact ⟨h,hh⟩
    · rintro ⟨h,rfl⟩
      exact ⟨h.val,(binary_shift h u).symm⟩
  · intro u
    constructor
    · intro hf h hh
      apply Subtype.ext
      exact hf h.val ((binary_shift h u).symm.trans (congrArg binary hh))
    · intro hf g hg
      obtain ⟨h,rfl,hh⟩ := (binary_translate u u g).mp hg
      rw [hf h hh]
      rfl

end
end PC2D1.FND06.ShiftCode
