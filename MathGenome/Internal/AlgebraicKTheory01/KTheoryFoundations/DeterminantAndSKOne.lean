import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.WhiteheadLemma
import Mathlib.LinearAlgebra.Matrix.Transvection
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DeterminantAndSKOne

/-! Determinants on the stable linear group and the splitting of absolute `K₁`. -/

noncomputable section

universe u

namespace KTheoryFoundations

open scoped QuotientGroup

variable {R : Type u} [CommRing R]

namespace FiniteGL

/-- The determinant of a finite invertible matrix as a unit. -/
abbrev det (n : ℕ) : FiniteGL R n →* Rˣ :=
  Specs.DeterminantAndSKOne.finiteDet n

@[simp]
theorem det_val {n : ℕ} (A : FiniteGL R n) : (det n A).val = A.val.det := rfl

@[simp]
theorem det_blockGL {n m : ℕ} (h : n ≤ m) (A : FiniteGL R n) :
    det m (blockGL h A) = det n A :=
  Specs.DeterminantAndSKOne.finiteDet_blockGL h A

@[simp]
theorem det_transvection {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a : R) :
    det n (finiteTransvection i j hij a) = 1 := by
  apply Units.ext
  exact Matrix.det_transvection_of_ne i j hij a

private theorem det_unitDiagonal_one (a : Rˣ) : det 1 (unitDiagonal le_rfl a) = a := by
  change det 1 (blockGL le_rfl
    (Units.map (Matrix.uniqueRingEquiv (m := Fin 1) (A := R)).symm.toMonoidHom a)) = a
  rw [det_blockGL]
  apply Units.ext
  rw [det_val, Matrix.det_fin_one]
  rfl

end FiniteGL

namespace StableGL

/-- The determinant on stable invertible matrices. -/
abbrev det (R : Type u) [CommRing R] : StableGL R →* Rˣ :=
  Specs.DeterminantAndSKOne.stableDet R

@[simp]
theorem det_ofFinite {n : ℕ} (A : FiniteGL R n) : det R (ofFinite n A) = FiniteGL.det n A :=
  rfl

end StableGL

/-- The subgroup of finite invertible matrices of determinant one. -/
abbrev FiniteSLSubgroup (R : Type u) [CommRing R] (n : ℕ) : Subgroup (FiniteGL R n) :=
  Specs.DeterminantAndSKOne.finiteSLSubgroup R n

/-- The subgroup of stable invertible matrices of determinant one. -/
abbrev StableSLSubgroup (R : Type u) [CommRing R] : Subgroup (StableGL R) :=
  Specs.DeterminantAndSKOne.stableSLSubgroup R

abbrev StableSL (R : Type u) [CommRing R] := ↥(StableSLSubgroup R)

theorem mem_stableSLSubgroup_iff (x : StableGL R) :
    x ∈ StableSLSubgroup R ↔
      ∃ (n : ℕ) (A : FiniteGL R n), A ∈ FiniteSLSubgroup R n ∧ StableGL.ofFinite n A = x := by
  constructor
  · obtain ⟨n, A, rfl⟩ := StableGL.exists_ofFinite x
    intro hx
    exact ⟨n, A, (StableGL.det_ofFinite A).symm.trans hx, rfl⟩
  · rintro ⟨n, A, hA, rfl⟩
    exact (StableGL.det_ofFinite A).trans hA

theorem elementarySubgroup_le_stableSLSubgroup (R : Type u) [CommRing R] :
    ElementarySubgroup R ≤ StableSLSubgroup R := by
  rw [elementarySubgroup_eq_commutator]
  exact Abelianization.commutator_subset_ker (StableGL.det R)

/-- Stable elementary matrices as a subgroup of stable SL. -/
abbrev elementaryInSL (R : Type u) [CommRing R] : Subgroup (StableSL R) :=
  Specs.DeterminantAndSKOne.elementaryInSL R

instance elementaryInSL_normal (R : Type u) [CommRing R] : (elementaryInSL R).Normal :=
  (elementarySubgroup_normal R).subgroupOf (StableSLSubgroup R)

/-- The special Whitehead group `SL(R)/E(R)`. -/
abbrev SKOne (R : Type u) [CommRing R] := StableSL R ⧸ elementaryInSL R

namespace KOne

/-- The determinant on absolute `K₁`. -/
abbrev det (R : Type u) [CommRing R] : KOne R →* Rˣ :=
  Specs.DeterminantAndSKOne.det R

@[simp]
theorem det_of (x : StableGL R) : det R (of x) = StableGL.det R x := rfl

/-- The section that sends a unit to its stable diagonal class. -/
abbrev unitSection (R : Type u) [CommRing R] : Rˣ →* KOne R :=
  Specs.DeterminantAndSKOne.unitSection R

theorem unitSection_of_diagonal {n : ℕ} (h : 1 ≤ n) (a : Rˣ) :
    unitSection R a = of (StableGL.ofFinite n (FiniteGL.unitDiagonal h a)) :=
  congrArg of (StableGL.ofFinite_unitDiagonal h a).symm

@[simp]
theorem det_unitSection (a : Rˣ) : det R (unitSection R a) = a := by
  rw [unitSection_of_diagonal le_rfl, det_of, StableGL.det_ofFinite, FiniteGL.det_unitDiagonal_one]

theorem det_comp_unitSection (R : Type u) [CommRing R] :
    (det R).comp (unitSection R) = MonoidHom.id Rˣ :=
  MonoidHom.ext det_unitSection

theorem det_surjective (R : Type u) [CommRing R] : Function.Surjective (det R) :=
  Function.RightInverse.surjective det_unitSection

end KOne

namespace SKOne

/-- The stable class homomorphism restricted to determinant-one matrices and classes. -/
private def toDetKer (R : Type u) [CommRing R] : StableSL R →* (KOne.det R).ker :=
  (KOne.of.comp (StableSLSubgroup R).subtype).codRestrict (KOne.det R).ker
    (fun x => MonoidHom.mem_ker.mpr ((KOne.det_of (x : StableGL R)).trans x.property))

private theorem toDetKer_surjective (R : Type u) [CommRing R] :
    Function.Surjective (toDetKer R) := by
  rintro ⟨c, hc⟩
  obtain ⟨g, rfl⟩ : ∃ g : StableGL R, KOne.of g = c :=
    QuotientGroup.mk_surjective c
  exact ⟨⟨g, (KOne.det_of g).symm.trans hc⟩, rfl⟩

private theorem elementaryInSL_eq_ker (R : Type u) [CommRing R] :
    elementaryInSL R = (toDetKer R).ker := by
  ext x
  change (x : StableGL R) ∈ ElementarySubgroup R ↔ toDetKer R x = 1
  rw [elementarySubgroup_eq_commutator, ← Abelianization.ker_of, MonoidHom.mem_ker]
  constructor
  · intro h
    exact Subtype.ext (show (toDetKer R x : KOne R) = (1 : (KOne.det R).ker).val from h)
  · intro h
    exact congrArg Subtype.val h

/-- The canonical isomorphism sending a special-linear coset to its class in the kernel. -/
def equivDetKer (R : Type u) [CommRing R] : SKOne R ≃* (KOne.det R).ker :=
  QuotientGroup.liftEquiv (elementaryInSL R) (toDetKer_surjective R) (elementaryInSL_eq_ker R)

@[simp]
theorem equivDetKer_mk (x : StableSL R) :
    (equivDetKer R (QuotientGroup.mk x) : KOne R) = KOne.of (x : StableGL R) := rfl

theorem exists_equivDetKer (R : Type u) [CommRing R] :
    ∃ h : (elementaryInSL R).Normal, letI := h
      ∃ e : SKOne R ≃* (KOne.det R).ker, ∀ x : StableSL R,
        (e (QuotientGroup.mk x) : KOne R) = KOne.of (x : StableGL R) :=
  ⟨elementaryInSL_normal R, equivDetKer R, equivDetKer_mk⟩

end SKOne

namespace KOne

private def equivUnitsProdDetKer (R : Type u) [CommRing R] : KOne R ≃* (Rˣ × (det R).ker) where
  toFun c := (det R c, ⟨(unitSection R (det R c))⁻¹ * c, by
    simp [MonoidHom.mem_ker]⟩)
  invFun p := unitSection R p.1 * (p.2 : KOne R)
  left_inv c := mul_inv_cancel_left _ _
  right_inv := by
    rintro ⟨a, k⟩
    have hk : det R (k : KOne R) = 1 := k.property
    apply Prod.ext
    · simp [hk]
    · apply Subtype.ext
      change (unitSection R (det R (unitSection R a * (k : KOne R))))⁻¹ *
        (unitSection R a * (k : KOne R)) = k
      simp [hk]
  map_mul' c d := by
    apply Prod.ext
    · exact map_mul (det R) c d
    · apply Subtype.ext
      change (unitSection R (det R (c * d)))⁻¹ * (c * d) =
        ((unitSection R (det R c))⁻¹ * c) * ((unitSection R (det R d))⁻¹ * d)
      simp only [map_mul, mul_inv_rev]
      ac_rfl

/-- The product splitting with the units factor first and the special Whitehead group second. -/
def equivUnitsProdSKOne (R : Type u) [CommRing R] : KOne R ≃* (Rˣ × SKOne R) :=
  (equivUnitsProdDetKer R).trans
    (MulEquiv.prodCongr (MulEquiv.refl Rˣ) (SKOne.equivDetKer R).symm)

@[simp]
theorem equivUnitsProdSKOne_fst (c : KOne R) :
    (equivUnitsProdSKOne R c).1 = det R c := rfl

@[simp]
theorem equivUnitsProdSKOne_symm_mk (a : Rˣ) (x : StableSL R) :
    (equivUnitsProdSKOne R).symm (a, QuotientGroup.mk x) =
      unitSection R a * of (x : StableGL R) := rfl

theorem exists_equivUnitsProdSKOne (R : Type u) [CommRing R] :
    ∃ h : (elementaryInSL R).Normal, letI := h
      ∃ e : KOne R ≃* (Rˣ × SKOne R), ∀ (a : Rˣ) (x : StableSL R),
        e.symm (a, QuotientGroup.mk x) = unitSection R a * of (x : StableGL R) :=
  ⟨elementaryInSL_normal R, equivUnitsProdSKOne R, equivUnitsProdSKOne_symm_mk⟩

end KOne

end KTheoryFoundations
