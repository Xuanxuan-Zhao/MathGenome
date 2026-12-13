import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.CoefficientRings.CompleteRegularPowerSeries
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FormalArc
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.Tactic.Ring

open IsLocalRing PowerSeries
universe u
noncomputable section
namespace GeoVolumeTwo.FormalArc
variable {k : Type u} [Field k] (B : Branch k)

theorem divExists (n) (x : B.R n) :
    B.t (n+1) ∣ B.step n x - B.c (n+1) (B.res n x) := by
  rw [← B.step_c, ← map_sub]
  exact B.divides _ _ (by rw [map_sub, B.sectionC, sub_self])

def tail (n) (x : B.R n) := (divExists B n x).choose

theorem split (n) (x : B.R n) :
    B.step n x = B.t (n+1) * tail B n x + B.c (n+1) (B.res n x) :=
  sub_eq_iff_eq_add.mp (divExists B n x).choose_spec

theorem tail_eq (n) (x : B.R n) (y : B.R (n+1))
    (h : B.step n x = B.t (n+1) * y + B.c (n+1) (B.res n x)) :
    tail B n x = y :=
  mul_left_cancel₀ (B.ne _) (add_right_cancel ((split B n x).symm.trans h))

def digit : ℕ → ∀ n, B.R n → k
  | 0, n, x => B.res n x
  | i+1, n, x => digit i (n+1) (tail B n x)

def series (n) (x : B.R n) : PowerSeries k := mk fun i => digit B i n x

theorem expand (n) (x : B.R n) :
    series B n x = X * series B (n+1) (tail B n x) + C (B.res n x) :=
  by ext (_|i) <;> simp [series, digit, coeff_succ_X_mul]

theorem add (n) (x y : B.R n) :
    series B n (x+y) = series B n x + series B n y := by
  ext i
  induction i generalizing n with
  | zero => simp [series, digit]
  | succ i ih =>
    have h := tail_eq B n (x+y) (tail B n x + tail B n y) (by
      rw [map_add, split B n x, split B n y, map_add, map_add]; ring)
    rw [expand B n (x+y), expand B n x, expand B n y, h]
    simp only [map_add, coeff_succ_X_mul, coeff_C_of_ne_zero (Nat.succ_ne_zero _), ih, add_zero]

theorem zero (n) : series B n 0 = 0 := by
  have h := add B n 0 0
  rw [add_zero] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem const (n) (a : k) : series B n (B.c n a) = C a := by
  rw [expand, tail_eq B n _ 0 (by simp [B.step_c, B.sectionC]), zero, B.sectionC,
    mul_zero, zero_add]

theorem scalar (n) (a : k) (x : B.R n) :
    series B n (B.c n a * x) = C a * series B n x := by
  ext i
  induction i generalizing n with
  | zero => simp [series, digit, B.sectionC]
  | succ i ih =>
    have h := tail_eq B n (B.c n a * x) (B.c (n+1) a * tail B n x) (by
      rw [map_mul, B.step_c, split B n x, map_mul, B.sectionC, map_mul]; ring)
    rw [expand B n (_ * _), h, expand B n x, mul_add, mul_left_comm (C a) X, ← map_mul]
    simp only [map_add, coeff_succ_X_mul, coeff_C_of_ne_zero (Nat.succ_ne_zero _), ih, add_zero]

theorem shift (n) (x : B.R n) : series B (n+1) (B.step n x) = series B n x := by
  ext i
  induction i generalizing n with
  | zero =>
    simp only [series, coeff_mk, digit]
    rw [split, map_add, map_mul, B.van, B.sectionC, zero_mul, zero_add]
  | succ i ih =>
    have e : B.res (n+1) (B.step n x) = B.res n x := by
      rw [split, map_add, map_mul, B.van, B.sectionC, zero_mul, zero_add]
    have h := tail_eq B (n+1) (B.step n x) (B.step (n+1) (tail B n x)) (by
      rw [e, split B n x, map_add, map_mul, B.step_t, B.step_c])
    rw [expand B (n+1), expand B n, h]
    simp only [map_add, coeff_succ_X_mul, coeff_C_of_ne_zero (Nat.succ_ne_zero _), ih, add_zero]

theorem mul (n) (x y : B.R n) :
    series B n (x*y) = series B n x * series B n y := by
  ext i
  induction i generalizing n with
  | zero => simp [coeff_zero_eq_constantCoeff, series, digit]
  | succ i ih =>
    have h := tail_eq B n (x*y)
      (tail B n x * B.step n y + B.c (n+1) (B.res n x) * tail B n y) (by
        rw [map_mul, split B n x, split B n y, map_mul, map_mul]; ring)
    rw [expand B n (x*y), h, add, scalar, expand B n x, add_mul, mul_assoc,
      show C (B.res n x) * series B n y =
        X * (C (B.res n x) * series B (n+1) (tail B n y)) + C (B.res n (x*y)) by
          rw [expand B n y, map_mul, map_mul]; ring]
    simp only [map_add, coeff_succ_X_mul, coeff_C_of_ne_zero (Nat.succ_ne_zero _), ih, shift]
    ring

def arc (n) : B.R n →+* PowerSeries k where
  toFun := series B n
  map_zero' := zero B n
  map_one' := by simpa using const B n 1
  map_mul' := mul B n
  map_add' := add B n

theorem compat : Compatible B (arc B) := by
  refine ⟨fun n x => by simp [arc, series, digit], const B, ?_, shift B⟩
  intro n
  change series B n _ = _
  rw [expand, tail_eq B n _ 1 (by simp [B.step_t, B.van]), B.van,
    show series B (n+1) 1 = 1 from map_one (arc B _)]
  simp

theorem mapped (n m : ℕ) :
    (maximalIdeal (B.R n) ^ m).map (B.step n) ≤ Ideal.span {B.t (n+1) ^ m} := by
  rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
  apply Ideal.pow_right_mono
  rw [Ideal.map_le_iff_le_comap, ← B.center]
  intro x hx
  exact Ideal.mem_span_singleton.mpr (B.divides _ _ hx)

theorem powers (n j : ℕ) : B.t n ^ j ∉ maximalIdeal (B.R n) ^ (j+1) := by
  intro h
  have e := Ideal.mem_span_singleton.mp (mapped B n (j+1) (Ideal.mem_map_of_mem (B.step n) h))
  rw [map_pow, B.step_t, pow_succ] at e
  obtain ⟨a, ha⟩ := e
  rw [mul_assoc] at ha
  have u := mul_left_cancel₀ (pow_ne_zero j (B.ne (n+1))) ((mul_one _).trans ha)
  apply_fun B.res (n+1) at u
  simp [B.van] at u

theorem truncated (n m : ℕ) (a : ℕ → k)
    (h : (∑ i ∈ Finset.range m, B.c n (a i) * B.t n ^ i) ∈ maximalIdeal (B.R n) ^ m)
    (i : ℕ) (hi : i < m) : a i = 0 := by
  have H := compat B
  have le : (maximalIdeal (B.R n) ^ m).map (arc B n) ≤ Ideal.span {X ^ m} := by
    rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
    apply Ideal.pow_right_mono
    rw [Ideal.map_le_iff_le_comap, ← B.center]
    intro x hx
    exact Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr ((H.1 n x).trans hx))
  have e := X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp
    (le (Ideal.mem_map_of_mem (arc B n) h))) i hi
  simpa [map_sum, H.2.1, H.2.2.1, coeff_C_mul_X_pow, hi] using e

theorem residues (v : ∀ n, B.R n) (a : ℕ → k)
    (hv : ∀ n, B.step n (v n) = B.t (n+1) * (B.c (n+1) (a n) + v (n+1)))
    (hz : ∀ n, B.res n (v n) = 0) (n i : ℕ) :
    coeff (i+1) (arc B n (v n)) = a (n+i) := by
  have H := compat B
  induction i generalizing n with
  | zero =>
    rw [← H.2.2.2 n, hv, map_mul, H.2.2.1, coeff_succ_X_mul, coeff_zero_eq_constantCoeff,
      H.1, map_add, B.sectionC, hz, add_zero, Nat.add_zero]
  | succ i ih =>
    rw [← H.2.2.2 n, hv, map_mul, H.2.2.1, coeff_succ_X_mul, map_add, H.2.1, map_add,
      coeff_C_of_ne_zero (Nat.succ_ne_zero _), zero_add, ih, Nat.add_right_comm n 1 i,
      Nat.add_assoc]

theorem onto (φ : ∀ n, B.R n →+* PowerSeries k) (H : Compatible B φ)
    (hs : Function.Surjective (φ 0)) (n : ℕ) : Function.Surjective (φ n) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    intro y
    obtain ⟨x,rfl⟩ := ih y
    exact ⟨_, H.2.2.2 n x⟩

theorem kernelStep (φ : ∀ n, B.R n →+* PowerSeries k) (H : Compatible B φ)
    (hs : Function.Surjective (φ 0)) (n : ℕ) :
    (RingHom.ker (φ n)).map (B.step n) =
      Ideal.span {B.t (n+1)} * RingHom.ker (φ (n+1)) := by
  let I := (RingHom.ker (φ n)).map (B.step n)
  let t := B.t (n+1)
  let f := B.step n
  let g := φ (n+1)
  have compat' (x) : g (f x) = φ n x := H.2.2.2 n x
  have ht : g t = X := H.2.2.1 _
  have mapped' (x) (hx : φ n x = 0) : f x ∈ I :=
    Ideal.mem_map_of_mem f (show x ∈ RingHom.ker (φ n) from hx)
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change φ n x = 0 at hx
    obtain ⟨y,hy⟩ := B.divides n x (by rw [← H.1, hx, map_zero])
    refine Ideal.mem_span_singleton_mul.mpr ⟨y, ?_, hy.symm⟩
    rw [← H.2.2.2 n, hy, map_mul, H.2.2.1] at hx
    exact (mul_eq_zero.mp hx).resolve_left X_ne_zero
  let P (y : B.R (n+1)) := ∀ x, g y = φ n x → t * (y - f x) ∈ I
  have base (a) : P (f a) := by
    intro x hx
    apply I.mul_mem_left
    rw [← map_sub]
    exact mapped' _ (by rw [map_sub, ← compat' a, hx, sub_self])
  have prod (a b) (ha : P a) (hb : P b) : P (a*b) := by
    intro x hx
    obtain ⟨u,hu⟩ := onto B φ H hs n (g a)
    have e : g (f u * b) = φ n x := by rw [map_mul, compat', hu, ← map_mul, hx]
    obtain ⟨v,hv⟩ := onto B φ H hs n (g b)
    have d := base (u*v) x (by rw [compat', map_mul, hu, hv, ← map_mul, hx])
    rw [map_mul] at d
    rw [show t*(a*b-f x) = b*(t*(a-f u)) + f u*(t*(b-f v)) +
        t*(f u*f v-f x) by ring]
    exact I.add_mem (I.add_mem (I.mul_mem_left _ (ha u hu.symm))
      (I.mul_mem_left _ (hb v hv.symm))) d
  let D : Subring (B.R (n+1)) :=
    { carrier := {y | P y}
      zero_mem' := by simpa using base 0
      one_mem' := by simpa using base 1
      mul_mem' := fun {a b} => prod a b
      add_mem' := by
        intro a b ha hb x hx
        obtain ⟨u,hu⟩ := onto B φ H hs n (g a)
        have h : g b = φ n (x-u) := by rw [map_sub, hu, ← hx, map_add]; ring
        rw [show t*(a+b-f x) = t*(a-f u) + t*(b-f (x-u)) by rw [map_sub]; ring]
        exact I.add_mem (ha u hu.symm) (hb _ h)
      neg_mem' := by
        intro a ha x hx
        have h : g a = φ n (-x) := by rw [map_neg, ← hx, map_neg, neg_neg]
        rw [show t*(-a-f x) = -(t*(a-f (-x))) by rw [map_neg]; ring]
        exact I.neg_mem (ha _ h) }
  have top : D = ⊤ := by
    refine B.generated n D base ?_ ?_
    · intro x y h z hz
      change f x = t*y at h
      rw [mul_sub, ← h, show t = f (B.t n) from (B.step_t n).symm, ← map_mul, ← map_sub]
      apply mapped'
      rw [map_sub, ← compat' x, h, map_mul, ht, hz, map_mul, H.2.2.1, sub_self]
    · intro x y hx h z hz
      have d := prod x (f z) hx (base z) 1 (by
        rw [map_mul, compat', ← hz, ← map_mul, h, map_one, map_one])
      rw [map_one] at d
      rw [show t*(y-f z) = -y*(t*(x*f z-1)) by
        calc
          _ = -y*(t*(x*f z-1)) + t*f z*(x*y-1) := by ring
          _ = _ := by rw [h]; ring]
      exact I.mul_mem_left _ d
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
  have h : z ∈ D := by rw [top]; trivial
  simpa [t] using (show P z from h) 0 (by rw [map_zero]; exact hz)

theorem transforms (φ : ∀ n, B.R n →+* PowerSeries k) (H : Compatible B φ)
    (hs : Function.Surjective (φ 0)) : Transforms B φ := by
  intro n
  induction n with
  | zero => simp [Branch.toStage]
  | succ n ih =>
    rw [Branch.toStage, ← Ideal.map_map, ih, Ideal.map_mul, Ideal.map_span,
      Set.image_singleton, map_pow, B.step_t, kernelStep B φ H hs, ← mul_assoc,
      Ideal.span_singleton_mul_span_singleton, pow_succ]

theorem tower : Specs.GeoVolumeTwo.FormalArc.tower.{u} := by
  intro k _ B
  exact ⟨powers B, truncated B, arc B, compat B, residues B, transforms B _ (compat B)⟩

theorem series_id (g : PowerSeries k →+* PowerSeries k)
    (hc : ∀ a, g (C a) = C a) (hx : g X = X) (p : PowerSeries k) : g p = p := by
  ext i
  induction i generalizing p with
  | zero =>
    rw [eq_X_mul_shift_add_const p, map_add, map_mul, hx, hc]
    simp
  | succ i ih =>
    rw [eq_X_mul_shift_add_const p, map_add, map_mul, hx, hc]
    simp only [map_add, coeff_succ_X_mul, ih]

theorem surj (F : MvPowerSeries (Fin 3) k →+* B.R 0)
    (hc : ∀ a, F (MvPowerSeries.C a) = B.c 0 a) (ht : F (MvPowerSeries.X 0) = B.t 0)
    (φ : ∀ n, B.R n →+* PowerSeries k) (H : Compatible B φ) :
    Function.Surjective (φ 0) := by
  let j : PowerSeries k →+* MvPowerSeries (Fin 3) k :=
    (MvPowerSeries.rename (fun _ : Unit => (0 : Fin 3))).toRingHom
  intro p
  refine ⟨F (j p), series_id ((φ 0).comp (F.comp j)) ?_ ?_ p⟩
  · intro a
    have h : j (C a) = MvPowerSeries.C a := MvPowerSeries.rename_C _ _
    rw [RingHom.comp_apply, RingHom.comp_apply, h, hc, H.2.1]
  · have h : j X = MvPowerSeries.X 0 := MvPowerSeries.rename_X (fun _ : Unit => (0 : Fin 3)) ()
    rw [RingHom.comp_apply, RingHom.comp_apply, h, ht, H.2.2.1]

theorem height (hd : ringKrullDim (B.R 0) = 2) (φ : ∀ n, B.R n →+* PowerSeries k)
    (H : Compatible B φ) (hs : Function.Surjective (φ 0)) :
    (RingHom.ker (φ 0)).height = 1 := by
  let : (RingHom.ker (φ 0)).IsPrime := RingHom.ker_isPrime _
  have hp : RingHom.ker (φ 0) < maximalIdeal (B.R 0) := by
    rw [← B.center]
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      rw [RingHom.mem_ker, ← H.1, show φ 0 x = 0 from hx, map_zero]
    · intro h
      have ht : B.t 0 ∈ RingHom.ker (φ 0) := h.symm ▸ (show B.t 0 ∈ RingHom.ker (B.res 0) from B.van 0)
      exact X_ne_zero ((H.2.2.1 0).symm.trans ht)
  apply le_antisymm
  · have hm : (maximalIdeal (B.R 0)).height ≤ 2 := by
      have h := Ideal.height_le_ringKrullDim_of_isPrime (I := maximalIdeal (B.R 0))
      rw [hd] at h
      exact WithBot.coe_le_coe.mp h
    have h := (Ideal.height_add_one_le_of_lt_of_isPrime hp).trans hm
    exact (ENat.add_le_add_iff_right (show (1 : ℕ∞) ≠ ⊤ by simp)).mp h
  · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    intro h
    have e := ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective (φ 0)
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr h, hs⟩)
    rw [hd, IsDiscreteValuationRing.ringKrullDim_eq_one] at e
    exact (by decide : (2 : WithBot ℕ∞) ≠ 1) e

theorem substitution (g : MvPowerSeries (Fin 3) k →+* PowerSeries k)
    (hc : ∀ a, g (MvPowerSeries.C a) = C a) (p : MvPowerSeries (Fin 3) k) :
    MvPowerSeries.subst (fun i => g (MvPowerSeries.X i)) p = g p := by
  let a : Fin 3 → PowerSeries k := fun i => g (MvPowerSeries.X i)
  have ha (i) : constantCoeff (a i) = 0 := by
    by_contra h
    have u : IsUnit (MvPowerSeries.X i - MvPowerSeries.C (constantCoeff (a i)) :
        MvPowerSeries (Fin 3) k) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simp [h]
    have d := (u.map g).map constantCoeff
    rw [map_sub, hc, map_sub, constantCoeff_C, show g (MvPowerSeries.X i) = a i from rfl,
      sub_self] at d
    exact not_isUnit_zero d
  have hs : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  let e : MvPowerSeries (Fin 3) k →+* PowerSeries k :=
    (MvPowerSeries.substAlgHom (R := k) hs).toRingHom
  have ec (b : k) : e (MvPowerSeries.C b) = C b := by
    change MvPowerSeries.substAlgHom (R := k) hs _ = _
    rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_C]; rfl
  have ex (i) : e (MvPowerSeries.X i) = a i := MvPowerSeries.substAlgHom_X hs i
  have aux (n : ℕ) (w : MvPowerSeries (Fin 3) k) : X ^ n ∣ e w - g w := by
    induction n generalizing w with
    | zero => simp
    | succ n ih =>
      have gen (z : MvPowerSeries (Fin 3) k) (hz : z ∈ Ideal.span (Set.range MvPowerSeries.X)) :
          ∀ y, X ^ (n+1) ∣ e (y*z) - g (y*z) := by
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨i,rfl⟩ := hz
          intro y
          rw [map_mul, map_mul, ex, show g (MvPowerSeries.X i) = a i from rfl,
            ← sub_mul, pow_succ]
          exact mul_dvd_mul (ih y) (X_dvd_iff.mpr (ha i))
        | zero => simp
        | add x y _ _ hx hy =>
          intro t
          rw [mul_add, map_add, map_add, add_sub_add_comm]
          exact dvd_add (hx t) (hy t)
        | smul x y _ hy =>
          intro t
          rw [smul_eq_mul, ← mul_assoc]
          exact hy _
      have hw : w - MvPowerSeries.C (MvPowerSeries.constantCoeff w) ∈
          maximalIdeal (MvPowerSeries (Fin 3) k) := by
        change ¬ IsUnit _
        simp [MvPowerSeries.isUnit_iff_constantCoeff]
      rw [(CommutativeAlgebraNotes.CompleteRegularPowerSeries.overField k 3).2.2.2.1] at hw
      simpa only [one_mul, map_sub, ec, hc, sub_sub_sub_cancel_right] using gen _ hw 1
  rw [← MvPowerSeries.substAlgHom_apply hs]
  change e p = g p
  apply sub_eq_zero.mp
  ext i
  rw [map_zero]
  exact X_pow_dvd_iff.mp (aux (i+1) p) i (Nat.lt_succ_self i)

theorem hypersurface : Specs.GeoVolumeTwo.FormalArc.hypersurface.{u} := by
  intro k _ B hd F f hf hc ht φ H
  have hs := surj B F hc ht φ H
  have h : f ∈ RingHom.ker F := by rw [hf]; exact Ideal.subset_span rfl
  have e : (φ 0).comp F f = 0 := by rw [RingHom.comp_apply, show F f = 0 from h, map_zero]
  refine ⟨onto B φ H hs, height B hd φ H hs, e, ?_⟩
  exact (substitution ((φ 0).comp F) (by intro a; rw [RingHom.comp_apply, hc, H.2.1]) f).trans e

/-- Divide any chosen generating family by the exceptional power. -/
theorem generators {φ : ∀ n, B.R n →+* PowerSeries k} (h : Transforms B φ)
    {ι : Type*} (v : ι → B.R 0) (hv : Ideal.span (Set.range v) = RingHom.ker (φ 0))
    (n : ℕ) : ∃ w : ι → B.R n, (∀ i, B.toStage n (v i) = B.t n ^ n * w i) ∧
      Ideal.span (Set.range w) = RingHom.ker (φ n) := by
  have d (i : ι) : ∃ z ∈ RingHom.ker (φ n), B.t n ^ n * z = B.toStage n (v i) := by
    rw [← Ideal.mem_span_singleton_mul, ← h n, ← hv]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))
  choose w hw he using d
  refine ⟨w, fun i => (he i).symm, le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hw i
  · apply (Ideal.span_singleton_mul_left_mono (pow_ne_zero n (B.ne n))).mp
    rw [mul_comm, ← h n, ← hv, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact Ideal.mem_mul_span_singleton.mpr ⟨w i, Ideal.subset_span (Set.mem_range_self i),
      (mul_comm _ _).trans (he i)⟩

end GeoVolumeTwo.FormalArc
