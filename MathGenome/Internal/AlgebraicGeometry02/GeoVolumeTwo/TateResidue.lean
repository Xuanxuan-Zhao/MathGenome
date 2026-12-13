import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TateDivision
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TateResidue
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

noncomputable section
namespace GeoVolumeTwo.TateResidue
open Gauss TateDivision UniformSpace
universe u v
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

lemma constants_surjective : Function.Surjective (algebraMap K (Tate K 0)) := by
  intro x
  refine ⟨coeff x 0, ?_⟩
  have he (c : K) : algebraMap K (Tate K 0) c =
      (↑(AddMonoidAlgebra.single (0 : Fin 0 → ℕ) c) : Tate K 0) := by
    calc
      _ = c • mon K (0 : Fin 0 → ℕ) := by rw [mon_zero, Algebra.smul_def, mul_one]
      _ = _ := by simp [mon, ← Completion.coe_smul, AddMonoidAlgebra.smul_single]
  rw [he]
  apply coeff_ext
  funext m
  rw [Subsingleton.elim m 0, coeff_coe]
  simp

omit [CompleteSpace K] in
lemma not_field (n : ℕ) : ¬ IsField (Tate K (n+1)) := by
  intro h
  obtain ⟨φ, -, hz⟩ := substitution (K := K) (n := n+1) (fun _ => 0) (by simp)
  have hx : X K (Fin.last n) ≠ 0 := norm_ne_zero_iff.mp (by rw [x_norm]; exact one_ne_zero)
  obtain ⟨q,hq⟩ := h.mul_inv_cancel hx
  have he := congrArg φ hq
  rw [map_mul, hz, zero_mul, map_one] at he
  exact hx (by rw [← mul_one (X K (Fin.last n)), ← he, mul_zero])

variable {L : Type v} [Field L] [Algebra K L]

omit [CompleteSpace K] in
lemma exists_relation {n : ℕ} (φ : Tate K (n+1) →ₐ[K] L) (h : φ.Finite) :
    ∃ f, f ≠ 0 ∧ φ f = 0 := by
  by_contra! hn
  have hi : Function.Injective φ := by
    intro x y he
    by_contra hne
    exact hn (x-y) (sub_ne_zero.mpr hne) (by rw [map_sub, he, sub_self])
  let := φ.toRingHom.toAlgebra
  have : Module.Finite (Tate K (n+1)) L := h
  exact not_field n (isField_of_isIntegral_of_isField (R := Tate K (n+1)) hi (Field.toIsField L))

/-- Descend a finite map into a field along a normalized relation. -/
lemma descend {n : ℕ} (φ : Tate K (n+1) →ₐ[K] L) (h : φ.Finite) :
    ∃ ψ : Tate K n →ₐ[K] L, ψ.Finite := by
  obtain ⟨f,hf,hz⟩ := exists_relation φ h
  obtain ⟨ι,hi⟩ := inclusion K n
  obtain ⟨c,σ,b,d,-,-,-,hg⟩ := normalize K n ι hi f hf
  let g := ι b * σ (c • f)
  let τ := φ.comp σ.symm.toAlgHom
  have ht : τ.Finite := h.comp (.of_surjective _ σ.symm.surjective)
  have hzero : τ g = 0 := by
    simp [τ, g, hz]
  let I := Ideal.span ({g} : Set (Tate K (n+1)))
  have hI : I ≤ RingHom.ker τ.toRingHom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzero)
  let ρ := Ideal.Quotient.lift I τ.toRingHom (fun x hx => hI hx)
  have hr : ρ.Finite := by
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk I)
    exact ht
  exact ⟨τ.comp ι, hr.comp (TateDivision.finite K n ι hi g d hg)⟩

theorem finite_field (n : ℕ) (φ : Tate K n →ₐ[K] L) (h : φ.Finite) :
    Module.Finite K L := by
  induction n with
  | zero =>
    rw [← RingHom.finite_algebraMap, ← φ.comp_algebraMap]
    exact RingHom.Finite.comp (g := φ.toRingHom) h
      (.of_surjective _ constants_surjective)
  | succ n ih =>
    obtain ⟨ψ,hψ⟩ := descend φ h
    exact ih ψ hψ

theorem finite : TateResidueTypes.finite.{u,v} := by
  intro K _ _ _ n A _ _ π hπ m hm
  let := Ideal.Quotient.field m
  apply finite_field n ((Ideal.Quotient.mkₐ K m).comp π)
  exact .of_surjective _ ((Ideal.Quotient.mk_surjective (I := m)).comp hπ)

lemma coordinate_bound {n : ℕ} (φ : Tate K n →ₐ[K] K) (i : Fin n) :
    ‖φ (X K i)‖ ≤ 1 := by
  by_contra! h
  have hu := (TateRings.units K (Fin n → ℕ)).2 (X K i) (φ (X K i))
    (by rwa [x_norm])
  have hn := (hu.map φ).ne_zero
  exact hn (by rw [map_sub, φ.commutes]; exact sub_self _)

theorem coordinates : TateResidueTypes.coordinates.{u,v} := by
  intro K _ _ _ _ n A _ _ π hπ m hm
  have : Module.Finite K (A ⧸ m) := finite K n A π hπ m
  let e := (AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := A ⧸ m))).symm
  exact ⟨e, coordinate_bound (e.toAlgHom.comp ((Ideal.Quotient.mkₐ K m).comp π))⟩

end GeoVolumeTwo.TateResidue
