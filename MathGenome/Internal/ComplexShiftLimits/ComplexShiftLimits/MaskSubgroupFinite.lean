import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueCRT
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskSubgroupFinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement

open Filter Set
open scoped Topology Polynomial

namespace ComplexShiftLimits.MaskSubgroupFinite

private theorem circle_eq_one_of_pos_re_powers (z : Circle)
    (h : ∀ n : ℕ, 0 < ((z ^ n : Circle) : ℂ).re) : z = 1 := by
  have harg (n : ℕ) : |Complex.arg ((z ^ n : Circle) : ℂ)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (h n))
  -- The arguments add without wrapping because every power is in the right semicircle.
  have hlin (n : ℕ) :
      Complex.arg ((z ^ n : Circle) : ℂ) = (n : ℝ) * Complex.arg (z : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hz : |Complex.arg (z : ℂ)| < Real.pi / 2 := by simpa using harg 1
      have hadd : Complex.arg (((z ^ n : Circle) : ℂ)) + Complex.arg (z : ℂ) ∈
          Ioc (-Real.pi) Real.pi := by
        have h₁ := abs_lt.mp (harg n)
        have h₂ := abs_lt.mp hz
        exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
      rw [pow_succ, Circle.coe_mul,
        Complex.arg_mul (Circle.coe_ne_zero _) (Circle.coe_ne_zero _) hadd,
        ih, Nat.cast_succ, add_mul, one_mul]
  have hzero : Complex.arg (z : ℂ) = 0 := by
    by_contra hn
    have hp := abs_pos.mpr hn
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / 2 / |Complex.arg (z : ℂ)|)
    have hlarge := (div_lt_iff₀ hp).mp hn
    have hsmall := harg n
    rw [hlin, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hsmall
    exact (not_lt_of_ge hlarge.le) hsmall
  apply Circle.coe_eq_one.mp
  simpa [hzero, Circle.norm_coe] using (Complex.norm_mul_exp_arg_mul_I (z : ℂ)).symm

private theorem finite_circle_power_fiber {b : ℕ} (hb : 0 < b) (t : Circle) :
    ((fun z : Circle => z ^ b) ⁻¹' {t}).Finite := by
  let P : ℂ[X] := Polynomial.X ^ b - Polynomial.C (t : ℂ)
  refine (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hb (t : ℂ))).of_injOn
    (f := fun z : Circle => (z : ℂ)) ?_ Circle.coe_injective.injOn
  intro z hz
  have he : z ^ b = t := hz
  change P.IsRoot (z : ℂ)
  simp [P, Polynomial.IsRoot, ← Circle.coe_pow, he]

open ComplexShiftLimits (ProfiniteInt residue)

private theorem finite_projection {ι T : Type} [Finite ι] [CommGroup T] [TopologicalSpace T]
    [CompactSpace T] (φ : T →* (ι → Circle)) (hc : Continuous φ) (hi : Function.Injective φ)
    (J : Subgroup (Multiplicative ProfiniteInt × T))
    (hJ : IsClosed (J : Set (Multiplicative ProfiniteInt × T)))
    (hK : Set.Finite {x ∈ (J : Set (Multiplicative ProfiniteInt × T)) | x.1 = 1}) :
    (Prod.snd '' (J : Set (Multiplicative ProfiniteInt × T))).Finite := by
  classical
  let A := Multiplicative ProfiniteInt
  let K := (MonoidHom.fst A T).ker ⊓ J
  let : Finite K := (hK.subset fun x hx => ⟨hx.2, hx.1⟩).to_subtype
  let b := Nat.card K
  have hb : 0 < b := Nat.card_pos
  have hpow (x : A × T) (hx : x ∈ J) (h₁ : x.1 = 1) : x.2 ^ b = 1 := by
    let y : K := ⟨x, h₁, hx⟩
    exact congrArg (fun y : K => (y : A × T).2) (pow_card_eq_one' (x := y))
  have hcoord (i : ι) : ((fun x : A × T => φ x.2 i) '' (J : Set (A × T))).Finite := by
    let χ : (A × T) →* Circle := (Pi.evalMonoidHom (fun _ : ι => Circle) i).comp
      (φ.comp (MonoidHom.snd A T))
    have hχ : Continuous χ := (continuous_apply i).comp (hc.comp continuous_snd)
    have hχpow (x : A × T) (hx : x ∈ J) (h₁ : x.1 = 1) : χ x ^ b = 1 := by
      change φ x.2 i ^ b = 1
      rw [← Pi.pow_apply, ← map_pow, hpow x hx h₁, map_one, Pi.one_apply]
    -- Project the closed set of failures of the semicircle condition. Its image avoids zero.
    let bad := (J : Set (A × T)) ∩ {x | ((χ x ^ b : Circle) : ℂ).re ≤ 0}
    have hbad : IsCompact bad := (hJ.inter (isClosed_le
      (Complex.continuous_re.comp (continuous_subtype_val.comp (hχ.pow b))) continuous_const)).isCompact
    have hclosed : IsClosed ((fun x : A × T => x.1.toAdd) '' bad) :=
      (hbad.image (show Continuous (fun x : A × T => x.1.toAdd) from continuous_fst)).isClosed
    have hzero : (0 : ProfiniteInt) ∈ ((fun x : A × T => x.1.toAdd) '' bad)ᶜ := by
      rintro ⟨x, ⟨hx, hxre⟩, hx0⟩
      change x.1 = 1 at hx0
      have hre : ((χ x ^ b : Circle) : ℂ).re ≤ 0 := hxre
      rw [hχpow x hx hx0] at hre
      exact (by norm_num : ¬ ((1 : ℂ).re ≤ 0)) hre
    have hu := hclosed.isOpen_compl.mem_nhds hzero
    obtain ⟨q, -, hq⟩ :=
      (show (𝓝 (0 : ProfiniteInt)).HasBasis _ _ from ResidueCRT.residueKernelBasis).mem_iff.mp hu
    let r : A →* Multiplicative (ZMod q.val) :=
      (residue q.val).toAddMonoidHom.toMultiplicative
    have hkill (x : A × T) (hx : x ∈ J) (hxr : r x.1 = 1) : χ x ^ b = 1 := by
      apply circle_eq_one_of_pos_re_powers
      intro n
      rw [← pow_right_comm, ← map_pow]
      apply lt_of_not_ge
      intro hn
      have hh : (x ^ n).1.toAdd ∈ (RingHom.ker (residue q.val) : Set ProfiniteInt) := by
        change r (x.1 ^ n) = 1
        rw [map_pow, hxr, one_pow]
      exact hq hh ⟨x ^ n, ⟨J.pow_mem hx n, hn⟩, rfl⟩
    -- The powered coordinate therefore depends only on the residue modulo q.
    have hfib (x y : A × T) (hx : x ∈ J) (hy : y ∈ J) (he : r x.1 = r y.1) :
        χ x ^ b = χ y ^ b := by
      have hr : r (x / y).1 = 1 := by
        change r (x.1 / y.1) = 1
        rw [map_div, he, div_self']
      have hk := hkill (x / y) (J.div_mem hx hy) hr
      rw [map_div, div_pow, div_eq_one] at hk
      exact hk
    let F (a : Multiplicative (ZMod q.val)) : Circle :=
      if h : ∃ x : A × T, x ∈ J ∧ r x.1 = a then χ h.choose ^ b else 1
    have hF (x : A × T) (hx : x ∈ J) : χ x ^ b = F (r x.1) := by
      have h : ∃ y : A × T, y ∈ J ∧ r y.1 = r x.1 := ⟨x, hx, rfl⟩
      rw [show F (r x.1) = χ h.choose ^ b by exact dite_eq_left h]
      exact hfib x h.choose hx h.choose_spec.1 h.choose_spec.2.symm
    apply Set.Finite.of_finite_fibers (fun z : Circle => z ^ b)
    · refine (Set.finite_range F).subset ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r x.1, (hF x hx).symm⟩
    · intro t _
      exact (finite_circle_power_fiber hb t).subset inter_subset_right
  let S := Prod.snd '' (J : Set (A × T))
  let (i : ι) : Finite {z // z ∈ (fun x : A × T => φ x.2 i) '' (J : Set (A × T))} :=
    (hcoord i).to_subtype
  let f (t : S) (i : ι) : {z // z ∈ (fun x : A × T => φ x.2 i) '' (J : Set (A × T))} :=
    ⟨φ t.val i, by
      obtain ⟨x, hx, he⟩ := t.property
      exact ⟨x, hx, congrArg (fun u => φ u i) he⟩⟩
  have : Finite S := Finite.of_injective f fun t u h =>
    Subtype.ext (hi (funext fun i => congrArg (fun g => (g i).val) h))
  exact Set.toFinite S

theorem finiteTorusProjection : MaskSubgroupFiniteSpec.finiteTorusProjectionStatement := by
  intro m J hJ hK
  exact finite_projection (MonoidHom.id (Fin m → Circle)) continuous_id
    Function.injective_id J hJ hK

theorem finiteCircleProjection : MaskSubgroupFiniteSpec.finiteCircleProjectionStatement := by
  intro J hJ hK
  exact finite_projection (ι := Unit)
    { toFun := fun t _ => t, map_one' := rfl, map_mul' := fun _ _ => rfl } (continuous_pi fun _ => continuous_id)
    (fun _ _ h => congrFun h ()) J hJ hK

end ComplexShiftLimits.MaskSubgroupFinite
