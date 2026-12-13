import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Tropical
noncomputable section
namespace GeoVolumeTwo.Tropical
universe u
abbrev RealVal := @GeoVolumeTwo.Trop.RealVal.{u}
abbrev nu := @GeoVolumeTwo.Trop.nu.{u}
abbrev unitValue := @GeoVolumeTwo.Trop.unitValue.{u}
abbrev valueGroup := @GeoVolumeTwo.Trop.valueGroup.{u}
abbrev integers := @GeoVolumeTwo.Trop.integers.{u}
abbrev residueField := @GeoVolumeTwo.Trop.residueField.{u}
abbrev vector := @GeoVolumeTwo.Trop.vector.{u}
abbrev pairing := @GeoVolumeTwo.Trop.pairing
abbrev weight := @GeoVolumeTwo.Trop.weight.{u}
abbrev active := @GeoVolumeTwo.Trop.active.{u}
abbrev tieLocus := @GeoVolumeTwo.Trop.tieLocus.{u}
abbrev twist := @GeoVolumeTwo.Trop.twist.{u}
abbrev rescale := @GeoVolumeTwo.Trop.rescale.{u}
abbrev integralLaurent := @GeoVolumeTwo.Trop.integralLaurent.{u}
abbrev extend := @GeoVolumeTwo.Trop.extend.{u}
abbrev reduce := @GeoVolumeTwo.Trop.reduce.{u}
abbrev leastCoeff := @GeoVolumeTwo.Trop.leastCoeff.{u}
abbrev normalize := @GeoVolumeTwo.Trop.normalize.{u}
abbrev initialForm := @GeoVolumeTwo.Trop.initialForm.{u}
abbrev reductions := @GeoVolumeTwo.Trop.reductions.{u}
abbrev initialIdeal := @GeoVolumeTwo.Trop.initialIdeal.{u}
abbrev residuePoint := @GeoVolumeTwo.Trop.residuePoint.{u}
open Toric
variable {K A B : Type u} [Field K] [CommRing A] [CommRing B] {n : ℕ}

private theorem scaleSingle (a : Fin n → Aˣ) (m : Exponents n) (c : A) :
    rescale a (AddMonoidAlgebra.single m c) =
    AddMonoidAlgebra.single m (c * ∏ i, ((a i ^ m i : Aˣ) : A)) := by
  simp [rescale, Trop.rescale, Trop.twist]

private theorem scaleMul (a b : Fin n → Aˣ) (f : AddMonoidAlgebra A (Exponents n)) :
    rescale a (rescale b f) = rescale (a * b) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | single m c =>
    simp only [scaleSingle, Pi.mul_apply, mul_zpow, Units.val_mul, Finset.prod_mul_distrib]
    rw [mul_right_comm, mul_assoc]

private theorem scaleCancel (a : Fin n → Aˣ) (f : AddMonoidAlgebra A (Exponents n)) :
    rescale a (rescale a⁻¹ f) = f := by
  rw [scaleMul, mul_inv_cancel]
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | single m c => simp [scaleSingle]

private theorem scaleMap (φ : A →+* B) (a : Fin n → Aˣ)
    (f : AddMonoidAlgebra A (Exponents n)) :
    AddMonoidAlgebra.mapRingHom _ φ (rescale a f) =
      rescale (fun i => Units.map φ.toMonoidHom (a i))
        (AddMonoidAlgebra.mapRingHom _ φ f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | single m c =>
    simp only [scaleSingle, AddMonoidAlgebra.mapRingHom_single, map_mul, map_prod,
      ← map_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe]
    rfl

private theorem ratio (v : RealVal K) (x y : Kˣ) (h : unitValue v x = unitValue v y) :
    ∃ a : (integers v)ˣ, (↑a : integers v).val * (x : K) = (y : K) := by
  have e : v x = v y := by
    have l := neg_injective (show -WithZero.log (v x) = -WithZero.log (v y) from h)
    simpa [WithZero.exp_log (v.ne_zero_iff.mpr x.ne_zero),
      WithZero.exp_log (v.ne_zero_iff.mpr y.ne_zero)] using congrArg WithZero.exp l
  let a : integers v := ⟨(y : K) / x, by
    change v _ ≤ 1
    rw [map_div₀, e, div_self (v.ne_zero_iff.mpr y.ne_zero)]⟩
  let b : integers v := ⟨(x : K) / y, by
    change v _ ≤ 1
    rw [map_div₀, e, div_self (v.ne_zero_iff.mpr y.ne_zero)]⟩
  have hab : a * b = 1 := by
    apply Subtype.ext
    change (y : K) / x * (x / y) = 1
    simp
  exact ⟨⟨a,b,hab,(mul_comm b a).trans hab⟩, div_mul_cancel₀ _ x.ne_zero⟩

private theorem transport (v : RealVal K) (x y : Fin n → Kˣ) (a : Fin n → (integers v)ˣ)
    (ha : (fun i => Units.map (integers v).subtype.toMonoidHom (a i)) * x = y)
    (I : Ideal (CoordLaurent K n)) {g} (hg : g ∈ reductions v x I) :
    rescale (residuePoint v a) g ∈ reductions v y I := by
  obtain ⟨p, rfl, f, hf, hp⟩ := hg
  refine ⟨rescale a p, scaleMap (IsLocalRing.residue (integers v)) a p, f, hf, ?_⟩
  change AddMonoidAlgebra.mapRingHom _ (integers v).subtype (rescale a p) = _
  rw [scaleMap]
  change rescale _ (extend v p) = _
  rw [hp, scaleMul, ha]

theorem changeLifts (v : RealVal K) {n : ℕ} (x y : Fin n → Kˣ) (h : vector v x = vector v y) :
    ∃ a : Fin n → (integers v)ˣ,
      (∀ i, (↑(a i) : integers v).val * (x i : K) = (y i : K)) ∧
      ∀ I : Ideal (CoordLaurent K n), initialIdeal v y I =
        Ideal.map (rescale (residuePoint v a)) (initialIdeal v x I) := by
  choose a ha using fun i => ratio v (x i) (y i) (congrFun h i)
  refine ⟨a, ha, fun I => ?_⟩
  have e : (fun i => Units.map (integers v).subtype.toMonoidHom (a i)) * x = y :=
    funext fun i => Units.ext (ha i)
  have ei : (fun i => Units.map (integers v).subtype.toMonoidHom (a⁻¹ i)) * y = x := by
    rw [← e]
    funext i
    simp
  unfold initialIdeal Trop.initialIdeal
  rw [Ideal.map_span]
  apply congrArg Ideal.span
  ext g
  constructor
  · intro hg
    refine ⟨_, transport v y x a⁻¹ ei I hg, ?_⟩
    have inv : residuePoint v a⁻¹ = (residuePoint v a)⁻¹ := by
      funext i
      simp [residuePoint, Trop.residuePoint]
    rw [inv, scaleCancel]
  · rintro ⟨p,hp,rfl⟩
    exact transport v x y a e I hp

theorem extend_normalize (v : RealVal K) (f : CoordLaurent K n) (m : Exponents n)
    (h : leastCoeff v f m) :
    extend v (normalize v f m h) =
      AddMonoidAlgebra.single 0 (f.coeff m)⁻¹ * f := by
  have e : (∑ j ∈ f.coeff.support, AddMonoidAlgebra.single j (f.coeff j)) = f :=
    AddMonoidAlgebra.sum_coeff_single f
  conv_rhs => arg 2; rw [← e]
  unfold extend Trop.extend normalize Trop.normalize
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.single_mul_single, zero_add]
  change AddMonoidAlgebra.single j (f.coeff j / f.coeff m) = _
  rw [div_eq_mul_inv, mul_comm]

theorem initialForm_mem (v : RealVal K) (x : Fin n → Kˣ) {I : Ideal (CoordLaurent K n)}
    {f : CoordLaurent K n} (hf : f ∈ I) (m : Exponents n)
    (h : leastCoeff v (rescale x f) m) :
    initialForm v x f m h ∈ initialIdeal v x I := by
  apply Ideal.subset_span
  refine ⟨normalize v (rescale x f) m h, rfl, _,
    I.mul_mem_left (AddMonoidAlgebra.single 0 ((rescale x f).coeff m)⁻¹) hf, ?_⟩
  rw [extend_normalize, map_mul, scaleSingle]
  simp

end GeoVolumeTwo.Tropical
