import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveBound
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ReducedMultiple
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA06

open AlgebraicGeometry CategoryTheory Submodule
universe u

namespace GeoVolumeTwo.SURA06

section
variable {R : Type*} [CommRing R]

lemma length_torsion_dvd (M : Type*) [AddCommGroup M] [Module R M]
    {a b : R} (h : a ∣ b) :
    Module.length R (torsionBy R M a) ≤ Module.length R (torsionBy R M b) :=
  Module.length_le_of_injective _ (inclusion_injective (torsionBy_le_torsionBy_of_dvd a b h))

lemma length_torsion_pow (M : Type*) [AddCommGroup M] [Module R M] (c : R) (n : ℕ) :
    Module.length R (torsionBy R M (c ^ n)) ≤ n * Module.length R (torsionBy R M c) := by
  induction n with
  | zero => rw [pow_zero, torsionBy_one, Module.length_bot, Nat.cast_zero, zero_mul]
  | succ n ih =>
    let T := torsionBy R M (c ^ (n + 1))
    let g : T →ₗ[R] torsionBy R M (c ^ n) :=
      (c • T.subtype).codRestrict _ fun x => by
        change c ^ n • (c • (x : M)) = 0
        rw [← mul_smul, ← pow_succ]
        exact x.property
    -- The kernel of multiplication by c embeds into the first torsion layer.
    let k : LinearMap.ker g.rangeRestrict →ₗ[R] torsionBy R M c :=
      (T.subtype.comp (LinearMap.ker g.rangeRestrict).subtype).codRestrict _ fun x => by
        have hx : g.rangeRestrict x.val = 0 := x.property
        exact congrArg (fun y : LinearMap.range g => (y.val.val : M)) hx
    have hk : Function.Injective k := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : torsionBy R M c => z.val) h))
    rw [Module.length_eq_add_of_exact _ g.rangeRestrict
      (Submodule.subtype_injective _) g.surjective_rangeRestrict
      (LinearMap.exact_subtype_ker_map _), Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    exact add_le_add (Module.length_le_of_injective k hk)
      ((Module.length_le_of_injective _ (Submodule.subtype_injective (LinearMap.range g))).trans ih)

end

open CurveBound in
theorem uniformBound : Specs.GeoVolumeTwo.SURA06.uniformBound.{u} := by
  intro A _ _ _ _ _ _ hd hc a ha
  by_cases hu : IsUnit a
  · refine ⟨0, ?_⟩
    intro W f _
    unfold CurveBound.torsion
    exact (length_torsion_dvd _ (isUnit_iff_dvd_one.mp hu)).trans (by
      rw [torsionBy_one, Module.length_bot, Nat.cast_zero])
  obtain ⟨c,hn,hr,n,_,hdvd⟩ :=
    ReducedMultiple.exists_reduced_multiple A hd a ha hu
  have hnu : ¬ IsUnit c := fun h => hu (isUnit_of_dvd_unit hdvd (h.pow n))
  have hfin := (normalization A hd hc c hn hnu hr).2
  refine ⟨n * (Module.length A (delta c)).toNat, ?_⟩
  intro W f hm
  obtain ⟨e,he⟩ := (model A hd hc c hn hnu hr f hm).2.2.2.2
  rw [Nat.cast_mul, ENat.natCast_toNat (Module.length_ne_top_iff.mpr hfin)]
  exact (length_torsion_dvd _ hdvd).trans ((length_torsion_pow _ c n).trans
    (mul_le_mul_right (Module.length_le_of_injective e he) _))

end GeoVolumeTwo.SURA06
