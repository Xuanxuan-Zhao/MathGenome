import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.PeriodNormalization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Basis

open Function Module
open scoped ContDiff Manifold TensorProduct

namespace GeoEleven.D02.PeriodNormalization

open Specs.GeoEleven.PeriodNormalization
open GeoEleven.C05 (compactAbelian)
open GeoEleven.C05.TorusLattices

set_option linter.overlappingInstances false

open private characterForm_unique character_ext cocharacter_ext velocity_unique
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices

noncomputable section

abbrev periodLattice := @periodLatticeValue
abbrev realCharacter := @realCharacterValue

local notation "τ" => (2 * Real.pi)

private theorem period_ne_zero : τ ≠ 0 := by positivity

theorem circleNormalization : circleNormalizationType := by
  let h := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  let e : UnitAddCircle ≃+ Additive Circle :=
    { toEquiv := h.toEquiv
      map_add' := by
        intro x y
        change h (x + y) = h x * h y
        simp only [h, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add] }
  refine ⟨e, ?_, h.continuous, h.symm.continuous⟩
  intro t
  change h (t : UnitAddCircle) = _
  simp [h, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CommGroup T] [TopologicalSpace T] [T2Space T]
  [SecondCountableTopology T] [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T]
  [LieGroup 𝓘(ℝ, E) ∞ T] [ConnectedSpace T] [CompactSpace T]

local notation "expT" => (Exponential.exp (E := E) (G := T))
local notation "Λ" => periodLattice E T

private theorem periodModel :
    (∀ x : E, x ∈ Λ ↔ expT x = 1) ∧
      ∃ (b : Basis (Fin (finrank ℝ E)) ℝ E) (bZ : Basis (Fin (finrank ℝ E)) ℤ Λ),
        ∀ i, (bZ i : E) = b i := by
  obtain ⟨f, hf, _, _, _, ⟨b, hb⟩, _, _⟩ := compactAbelian (E := E) (T := T)
  let ker := f.ker.toAddSubgroup'.toIntSubmodule
  have hp : {x : E | expT x = 1} = (ker : Set E) := by
    ext x
    change expT x = 1 ↔ f (Multiplicative.ofAdd x) = 1
    exact Iff.of_eq (congrArg (· = 1) (hf x)).symm
  have hΛ : Λ = ker := by
    change Submodule.span ℤ {x : E | expT x = 1} = ker
    rw [hp, Submodule.span_eq]
  let bZ := (b.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ (hb.trans hΛ.symm))
  refine ⟨fun x => ?_, b, bZ, fun i => by simp [bZ]⟩
  rw [hΛ]
  exact Iff.of_eq (congrArg (· = 1) (hf x))

theorem memPeriodLattice : memPeriodLatticeType := by
  intro E T _ _ _ _ _ _ _ _ _ _ _ _
  exact (periodModel (E := E) (T := T)).1

theorem periodRealification : periodRealificationType := by
  intro E T _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨b, bZ, hZ⟩ := (periodModel (E := E) (T := T)).2
  let L := periodLattice E T
  let e := (bZ.baseChange ℝ).equiv b (Equiv.refl _)
  have he (i) : e (1 ⊗ₜ[ℤ] bZ i) = b i := by
    simpa only [Basis.baseChange_apply, Equiv.refl_apply] using
      (bZ.baseChange ℝ).equiv_apply i b (Equiv.refl _)
  refine ⟨e, fun r x => ?_⟩
  let F : L →ₗ[ℤ] E :=
    (e.toLinearMap.restrictScalars ℤ).comp (TensorProduct.mk ℤ ℝ L r)
  let G : L →ₗ[ℤ] E := r • L.subtype
  have hFG : F = G := bZ.ext fun i => by
    change e (r ⊗ₜ[ℤ] bZ i) = r • (bZ i : E)
    calc
      e (r ⊗ₜ[ℤ] bZ i) = e (r • (1 ⊗ₜ[ℤ] bZ i)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      _ = _ := by rw [map_smul, he, hZ]
  exact LinearMap.congr_fun hFG x

omit [FiniteDimensional ℝ E] [T2Space T] [SecondCountableTopology T]
  [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T] [ConnectedSpace T] [CompactSpace T] in
private theorem realCharacter_eq_of_radian {χ : SmoothCharacter E T} {l : E →ₗ[ℝ] ℝ}
    (hd : ∀ x : E, characterDifferential χ x = (l x : ℂ) * Complex.I) :
    realCharacter χ = τ⁻¹ • l := by
  ext x
  change τ⁻¹ * (characterDifferential χ x).im = τ⁻¹ * l x
  rw [hd]
  simp

omit [FiniteDimensional ℝ E] [T2Space T] [SecondCountableTopology T]
  [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T] [ConnectedSpace T] [CompactSpace T] in
private theorem radian_eq {χ : SmoothCharacter E T} {l : E →ₗ[ℝ] ℝ}
    (hd : ∀ x : E, characterDifferential χ x = (l x : ℂ) * Complex.I) (x : E) :
    τ * realCharacter χ x = l x := by
  rw [realCharacter_eq_of_radian hd]
  change τ * (τ⁻¹ * l x) = l x
  rw [← mul_assoc, mul_inv_cancel₀ period_ne_zero, one_mul]

theorem realCharacterFormula : realCharacterFormulaType := by
  intro E T _ _ _ _ _ _ _ _ _ _ _ _ χ x
  obtain ⟨l, ⟨_, he, hd⟩, _⟩ := characterLinearForm (E := E) (T := T) χ
  have hr := radian_eq hd x
  refine ⟨(he x).trans (congrArg Circle.exp hr.symm), ?_⟩
  change characterDifferential χ x = _
  rw [hd, ← hr]
  push_cast
  ring

private theorem realCharacter_add (χ ψ : SmoothCharacter E T) :
    realCharacter (χ + ψ) = realCharacter χ + realCharacter ψ := by
  obtain ⟨l, ⟨_, hl, hld⟩, _⟩ := characterLinearForm (E := E) (T := T) χ
  obtain ⟨k, ⟨_, hk, hkd⟩, _⟩ := characterLinearForm (E := E) (T := T) ψ
  obtain ⟨m, ⟨_, hm, hmd⟩, _⟩ := characterLinearForm (E := E) (T := T) (χ + ψ)
  have h : m = l + k := by
    apply characterForm_unique hm
    intro x
    change characterHom (χ + ψ) (expT x) = Circle.exp (l x + k x)
    exact (characterHom_add χ ψ (expT x)).trans
      ((congrArg₂ (· * ·) (hl x) (hk x)).trans (Circle.exp_add _ _).symm)
  rw [realCharacter_eq_of_radian hmd, realCharacter_eq_of_radian hld,
    realCharacter_eq_of_radian hkd, h, smul_add]

private theorem integerRestriction (χ : SmoothCharacter E T) :
    ∃ f : Λ →ₗ[ℤ] ℤ, ∀ x : Λ, realCharacter χ (x : E) = (f x : ℝ) := by
  obtain ⟨l, ⟨hi, _, hd⟩, _⟩ := characterLinearForm (E := E) (T := T) χ
  have h (x : Λ) : ∃ n : ℤ, realCharacter χ (x : E) = (n : ℝ) := by
    obtain ⟨n, hn⟩ := hi x ((memPeriodLattice (E := E) (T := T) x).1 x.property)
    refine ⟨n, mul_left_cancel₀ period_ne_zero ?_⟩
    rw [radian_eq hd, hn, mul_comm]
  choose f hf using h
  have ha (x y : Λ) : f (x + y) = f x + f y := by
    have hh : (f (x + y) : ℝ) = (f x : ℝ) + (f y : ℝ) := by
      rw [← hf, ← hf, ← hf]
      exact map_add (realCharacter χ) (x : E) (y : E)
    exact_mod_cast hh
  exact ⟨(AddMonoidHom.mk' f ha).toIntLinearMap, hf⟩

private theorem extendIntegral (f : Λ →ₗ[ℤ] ℤ) :
    ∃! l : E →ₗ[ℝ] ℝ, ∀ x : Λ, l (x : E) = (f x : ℝ) := by
  obtain ⟨b, bZ, hZ⟩ := (periodModel (E := E) (T := T)).2
  let l := b.constr ℝ (fun i => (f (bZ i) : ℝ))
  have hl (i) : l (b i) = (f (bZ i) : ℝ) := b.constr_basis ℝ _ i
  let g := ((Int.castAddHom ℝ).toIntLinearMap).comp f
  have he : (l.restrictScalars ℤ).comp (Submodule.subtype (periodLattice E T)) = g :=
    bZ.ext fun i => by
      change l (bZ i : E) = (f (bZ i) : ℝ)
      rw [hZ, hl]
  refine ⟨l, LinearMap.congr_fun he, fun k hk => b.ext fun i => ?_⟩
  rw [← hZ i, hk, hZ, hl]

private theorem characterIdentification :
    ∃ a : SmoothCharacter E T ≃+ (Λ →ₗ[ℤ] ℤ),
      ∀ χ (x : Λ), realCharacter χ (x : E) = (a χ x : ℝ) := by
  classical
  choose a ha using fun χ : SmoothCharacter E T => integerRestriction χ
  have hadd (χ ψ : SmoothCharacter E T) : a (χ + ψ) = a χ + a ψ := by
    ext x
    change a (χ + ψ) x = a χ x + a ψ x
    have h : (a (χ + ψ) x : ℝ) = (a χ x : ℝ) + (a ψ x : ℝ) := by
      rw [← ha, ← ha, ← ha, realCharacter_add]
      rfl
    exact_mod_cast h
  let A := AddMonoidHom.mk' a hadd
  have hinj : Injective A := by
    intro χ ψ h
    change a χ = a ψ at h
    obtain ⟨l, _, hu⟩ := extendIntegral (a χ)
    have he : realCharacter χ = realCharacter ψ :=
      (hu _ (ha χ)).trans (hu _ (by simpa only [h] using ha ψ)).symm
    apply character_ext
    intro x
    exact ((realCharacterFormula χ x).1).trans
      ((congrArg (fun f : E →ₗ[ℝ] ℝ => Circle.exp (τ * f x)) he).trans
        (realCharacterFormula ψ x).1.symm)
  have hsurj : Surjective A := by
    intro f
    obtain ⟨l, hl, _⟩ := extendIntegral f
    let m : E →ₗ[ℝ] ℝ := τ • l
    have hm (x : E) (hx : expT x = 1) : ∃ n : ℤ, m x = (n : ℝ) * τ := by
      let y : Λ := ⟨x, (memPeriodLattice (E := E) (T := T) x).2 hx⟩
      refine ⟨f y, ?_⟩
      change τ * l (y : E) = (f y : ℝ) * τ
      rw [hl, mul_comm]
    obtain ⟨χ, hχ, _⟩ := characterDescent (E := E) (T := T) m hm
    have hr : τ • realCharacter χ = m := characterForm_unique
      (fun x => (realCharacterFormula χ x).1) hχ
    have he (x : E) : realCharacter χ x = l x :=
      mul_left_cancel₀ period_ne_zero (LinearMap.congr_fun hr x)
    refine ⟨χ, LinearMap.ext fun x => ?_⟩
    have hx : (a χ x : ℝ) = (f x : ℝ) := (ha χ x).symm.trans ((he x).trans (hl x))
    change a χ x = f x
    exact_mod_cast hx
  exact ⟨AddEquiv.ofBijective A ⟨hinj, hsurj⟩, ha⟩

private theorem cocharacterIdentification :
    ∃ (c : SmoothCocharacter E T ≃+ Λ) (v : SmoothCocharacter E T → E),
      (∀ κ, (c κ : E) = τ • v κ) ∧
      (∀ (κ : SmoothCocharacter E T) (t : ℝ), cocharacterHom κ (Circle.exp t) = expT (t • v κ)) := by
  classical
  choose v hv using fun κ : SmoothCocharacter E T => (cocharacterVelocity (E := E) (T := T) κ).exists
  let c (κ : SmoothCocharacter E T) : Λ :=
    ⟨τ • v κ, (memPeriodLattice (E := E) (T := T) _).2 (hv κ).1⟩
  have hadd (κ η : SmoothCocharacter E T) : c (κ + η) = c κ + c η := by
    have h : v (κ + η) = v κ + v η := by
      apply velocity_unique (hv (κ + η)).2
      intro t
      rw [cocharacterHom_add, (hv κ).2, (hv η).2, smul_add]
      exact (AbelianExponential.exp_add _ _).symm
    apply Subtype.ext
    change τ • v (κ + η) = τ • v κ + τ • v η
    rw [h, smul_add]
  let C := AddMonoidHom.mk' c hadd
  have hinj : Injective C := by
    intro κ η h
    have he : τ • v κ = τ • v η := congrArg Subtype.val h
    have he' : v κ = v η := smul_right_injective E period_ne_zero he
    exact cocharacter_ext fun t => ((hv κ).2 t).trans (by rw [he', (hv η).2])
  have hsurj : Surjective C := by
    intro x
    let w : E := τ⁻¹ • (x : E)
    have hw : τ • w = (x : E) := by
      change τ • (τ⁻¹ • (x : E)) = (x : E)
      rw [smul_smul, mul_inv_cancel₀ period_ne_zero, one_smul]
    obtain ⟨κ, hκ, _⟩ := cocharacterDescent (E := E) (T := T) w
      (hw ▸ (memPeriodLattice (E := E) (T := T) x).1 x.property)
    refine ⟨κ, Subtype.ext ?_⟩
    change τ • v κ = (x : E)
    rw [velocity_unique (hv κ).2 hκ, hw]
  exact ⟨AddEquiv.ofBijective C ⟨hinj, hsurj⟩, v, fun _ => rfl, fun κ => (hv κ).2⟩

theorem latticeIdentifications : latticeIdentificationsType := by
  intro E T _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨c, v, hc, hv⟩ := cocharacterIdentification (E := E) (T := T)
  obtain ⟨a, ha⟩ := characterIdentification (E := E) (T := T)
  refine ⟨c, a, ?_, ?_, ?_⟩
  · intro κ t
    change cocharacterHom κ (Circle.exp (τ * t)) = Exponential.exp (t • (c κ : E))
    rw [hv, hc, smul_smul, mul_comm τ t]
  · intro χ
    refine ⟨ha χ, fun l hl => ?_⟩
    obtain ⟨k, _, hk⟩ := extendIntegral (a χ)
    exact (hk l hl).trans (hk _ (ha χ)).symm
  · intro χ κ
    obtain ⟨l, ⟨_, he, hd⟩, _⟩ := characterLinearForm (E := E) (T := T) χ
    have hp := (pairingInteger (E := E) (T := T) χ κ l (v κ) he (hv κ)).2
    have hvalue : (a χ (c κ) : ℝ) = l (v κ) := by
      rw [← ha, hc, map_smul]
      exact radian_eq hd (v κ)
    constructor
    · have h := hvalue.trans hp.symm
      exact_mod_cast h
    · rw [complexCharacterDifferential_tmul, (realCharacterFormula χ (c κ : E)).2, ha]
      have hτ : (τ : ℂ) ≠ 0 := by exact_mod_cast period_ne_zero
      rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hτ Complex.I_ne_zero), one_mul]
      norm_cast

end

end GeoEleven.D02.PeriodNormalization
