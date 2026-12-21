import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusLattices
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CharacterDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactAbelian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.CirclePeriod
import Batteries.Tactic.OpenPrivate

open Function Filter Module
open scoped ContDiff Manifold Topology GeoEleven.VectorGroup

namespace GeoEleven.C05.TorusLattices

open Specs.GeoEleven.TorusLattices
open private smooth_of_local_sections exp_sections from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AbelianClassification

set_option linter.overlappingInstances false

noncomputable section

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CommGroup T] [TopologicalSpace T] [T2Space T]
  [SecondCountableTopology T] [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T]
  [LieGroup 𝓘(ℝ, E) ∞ T] [ConnectedSpace T] [CompactSpace T]

local notation "J" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "τ" => (2 * Real.pi)
local notation "expT" => (Exponential.exp (E := E) (G := T))

private theorem period_ne_zero : τ ≠ 0 := by positivity

omit [FiniteDimensional ℝ E] in
private theorem radialDerivative {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [ChartedSpace F H] {K : ModelWithCorners ℝ F F} {f : E → H}
    (hf : MDifferentiableAt J K f 0) (v : E) :
    mfderiv R K (fun t : ℝ => f (t • v)) 0 (1 : ℝ) = mfderiv J K f 0 v := by
  let r : ℝ → E := fun t => t • v
  have hr : HasFDerivAt r ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const v
  have h := mfderiv_comp_apply_of_eq (0 : ℝ) hf hr.hasMFDerivAt.mdifferentiableAt
    (show r 0 = 0 from zero_smul ℝ v) (show TangentSpace R (0 : ℝ) from (1 : ℝ))
  rw [hr.hasMFDerivAt.mfderiv] at h
  exact h.trans (by change mfderiv J K f 0 ((1 : ℝ) • v) = _; rw [one_smul])

private theorem angleDerivative (r : ℝ) :
    deriv (fun t : ℝ => (Circle.exp (t * r) : ℂ)) 0 = (r : ℂ) * Complex.I := by
  have hscale : HasDerivAt (fun t : ℝ => t * r) r 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
  have h := (CirclePeriod.angleDerivative (0 * r)).scomp 0 hscale
  simpa [Function.comp_def, mul_comm] using h.deriv

private theorem angle_unique {a b : ℝ}
    (h : ∀ t : ℝ, Circle.exp (t * a) = Circle.exp (t * b)) : a = b := by
  have he : (fun t : ℝ => (Circle.exp (t * a) : ℂ)) =
      fun t : ℝ => (Circle.exp (t * b) : ℂ) := funext fun t => congrArg Subtype.val (h t)
  have hd := congrArg (fun f : ℝ → ℂ => deriv f 0) he
  rw [angleDerivative, angleDerivative] at hd
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hd

private theorem circleLieExp (X : TangentSpace (𝓡 1) (1 : Circle)) (r : ℝ)
    (hr : circleTangentInclusion X = (r : ℂ) * Complex.I) :
    Exponential.exp X = Circle.exp r := by
  have hs : ContMDiff R (𝓡 1) ∞ (fun t : ℝ => Circle.exp (t * r)) :=
    contMDiff_circleExp.comp ((contDiff_id.mul contDiff_const).contMDiff)
  have hd : MDifferentiableAt R (𝓡 1) Circle.exp 0 :=
    (contMDiff_circleExp (m := ∞) (0 : ℝ)).mdifferentiableAt (by simp)
  have hv : mfderiv R (𝓡 1) (fun t : ℝ => Circle.exp (t * r)) 0 (1 : ℝ) = X := by
    have h := radialDerivative hd r
    change mfderiv R (𝓡 1) (fun t : ℝ => Circle.exp (t * r)) 0 (1 : ℝ) =
      mfderiv R (𝓡 1) Circle.exp 0 r at h
    rw [h]
    apply circleTangentInclusion_injective
    rw [hr]
    let u : TangentSpace R (0 : ℝ) := (1 : ℝ)
    have hu : r • u = (show TangentSpace R (0 : ℝ) from r) := by change r * 1 = r; exact mul_one r
    calc
      _ = circleTangentInclusion (mfderiv R (𝓡 1) Circle.exp 0 (r • u)) :=
        congrArg (fun y : TangentSpace R (0 : ℝ) =>
          circleTangentInclusion (mfderiv R (𝓡 1) Circle.exp 0 y)) hu.symm
      _ = r • Complex.I := by
        have hm := (mfderiv R (𝓡 1) Circle.exp 0).map_smul r u
        have hi := circleTangentInclusion.map_smul r
          (show TangentSpace (𝓡 1) (1 : Circle) from mfderiv R (𝓡 1) Circle.exp 0 u)
        exact (congrArg (fun y : TangentSpace (𝓡 1) (Circle.exp 0) =>
          circleTangentInclusion y) hm).trans
            (hi.trans (congrArg (r • ·) circleTangentInclusion_exp))
      _ = _ := rfl
  have h := Exponential.gamma_unique X (fun t : ℝ => Circle.exp (t * r))
    ⟨hs, by simp, fun s t => by simp only [add_mul, Circle.exp_add], hv⟩
  simpa [Exponential.exp, Specs.GeoEleven.Exponential.expValue] using (congrFun h 1).symm

omit [FiniteDimensional ℝ E] [T2Space T] [SecondCountableTopology T]
  [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T] [ConnectedSpace T] [CompactSpace T] in
private theorem characterForm_unique {χ : SmoothCharacter E T} {l k : E →ₗ[ℝ] ℝ}
    (hl : ∀ x, characterHom χ (expT x) = Circle.exp (l x))
    (hk : ∀ x, characterHom χ (expT x) = Circle.exp (k x)) : l = k := by
  ext x
  apply angle_unique
  intro t
  simpa only [map_smul, smul_eq_mul] using (hl (t • x)).symm.trans (hk (t • x))

theorem characterLinearForm : characterLinearFormFor E T := by
  intro χ
  let l : E →ₗ[ℝ] ℝ := Complex.imLm.comp (characterDifferential χ).toLinearMap
  have hl (x : E) : characterDifferential χ x = (l x : ℂ) * Complex.I := by
    have hx := characterDifferential_mem χ x
    change characterDifferential χ x ∈ ℝ ∙ Complex.I at hx
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
    have him : l x = r := by
      change (characterDifferential χ x).im = r
      rw [← hr]
      simp
    rw [him, ← hr]
    rfl
  have hp (x : E) : characterHom χ (expT x) = Circle.exp (l x) := by
    refine (Exponential.map_exp (characterHom χ) (characterHom_smooth χ) x).trans ?_
    apply circleLieExp
    change circleTangentInclusion (groupHomDifferential (characterHom χ) x) = _
    exact (congrArg (fun y : TangentSpace (𝓡 1) (1 : Circle) => circleTangentInclusion y)
      (groupHomDifferential_apply (characterHom χ) x)).trans
        ((characterDifferential_factor χ x).symm.trans (hl x))
  refine ⟨l, ⟨?_, hp, hl⟩, fun k hk => characterForm_unique hk.2.1 hp⟩
  intro x hx
  apply Circle.exp_eq_one.mp
  rw [← hp]
  exact (congrArg (characterHom χ) hx).trans (map_one _)

private def angleHom : Multiplicative ℝ →* Circle where
  toFun t := Circle.exp t.toAdd
  map_one' := Circle.exp_zero
  map_mul' s t := Circle.exp_add s.toAdd t.toAdd

theorem characterDescent : characterDescentFor E T := by
  intro l hl
  obtain ⟨f, hf, _, hsurj, _, _, _, _⟩ := compactAbelian (E := E) (T := T)
  let g : Multiplicative E →* Circle :=
    angleHom.comp l.toAddMonoidHom.toMultiplicative
  have hker : f.ker ≤ g.ker := by
    intro x hx
    change f x = 1 at hx
    change Circle.exp (l x.toAdd) = 1
    exact Circle.exp_eq_one.mpr (hl x.toAdd ((hf x.toAdd).symm.trans hx))
  let q := f.liftOfSurjective hsurj ⟨g, hker⟩
  have hq (x : E) : q (f (Multiplicative.ofAdd x)) = Circle.exp (l x) :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ (rightInverse_surjInv _) _ _
  have hs : ContMDiff J (𝓡 1) ∞ q := by
    apply smooth_of_local_sections (exp_sections f hf hsurj)
    rw [show (q : T → Circle) ∘ f = (fun x : Multiplicative E => Circle.exp (l x.toAdd))
      from funext hq]
    exact contMDiff_circleExp.comp l.toContinuousLinearMap.contDiff.contMDiff
  let χ : SmoothCharacter E T := Additive.ofMul ⟨q, hs⟩
  have hχ (x : E) : characterHom χ (expT x) = Circle.exp (l x) := by
    exact (congrArg q (hf x).symm).trans (hq x)
  refine ⟨χ, hχ, fun ψ hψ => ?_⟩
  apply Subtype.ext
  apply MonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  change characterHom ψ (f x) = q (f x)
  exact ((congrArg (characterHom ψ) (hf x.toAdd)).trans (hψ x.toAdd)).trans
    (hq x.toAdd).symm

omit [ConnectedSpace T] [CompactSpace T] in
private theorem exp_radialDerivative (v : E) :
    mfderiv R J (fun t : ℝ => expT (t • v)) 0 (1 : ℝ) = v := by
  rw [radialDerivative (Exponential.contMDiff_exp.mdifferentiableAt (by simp)),
    ExpLocal.mfderiv_exp_zero]
  rfl

private theorem velocity_unique {c : SmoothCocharacter E T} {v w : E}
    (hv : ∀ t : ℝ, cocharacterHom c (Circle.exp t) = expT (t • v))
    (hw : ∀ t : ℝ, cocharacterHom c (Circle.exp t) = expT (t • w)) : v = w := by
  rw [← exp_radialDerivative (T := T) v, ← exp_radialDerivative (T := T) w]
  exact congrArg (fun f : ℝ → T => mfderiv R J f 0 (1 : ℝ))
    (funext fun t => (hv t).symm.trans (hw t))

theorem cocharacterVelocity : cocharacterVelocityFor E T := by
  intro c
  let γ : ℝ → T := fun t => cocharacterHom c (Circle.exp t)
  let v : E := mfderiv R J γ 0 (1 : ℝ)
  have hγ : Specs.GeoEleven.OneParameter.HasInitialVelocity v γ :=
    ⟨(cocharacterHom_smooth c).comp contMDiff_circleExp,
      by simp [γ], fun s t => by simp [γ, Circle.exp_add], rfl⟩
  have hv (t : ℝ) : γ t = expT (t • v) :=
    (congrFun (Exponential.gamma_unique v γ hγ) t).trans (Exponential.gamma_eq_exp_smul v t)
  refine ⟨v, ⟨?_, hv⟩, fun w hw => velocity_unique hw.2 hv⟩
  exact (hv τ).symm.trans (show cocharacterHom c (Circle.exp τ) = 1 by
    rw [Circle.exp_eq_one.mpr ⟨1, by simp⟩, map_one])

theorem cocharacterDescent : cocharacterDescentFor E T := by
  intro v hv
  obtain ⟨hp, hker, _, hlocal⟩ := CirclePeriod.periodMapProperties
  let p : Multiplicative ℝ →* Circle := CirclePeriod.periodMap.toMultiplicativeLeft
  have hp' : Surjective p := fun z => hp (Additive.ofMul z)
  have hp_eq (s : ℝ) : p (Multiplicative.ofAdd s) = Circle.exp (τ * s) := rfl
  let g : Multiplicative ℝ →* T :=
    { toFun := fun s => expT ((τ * s.toAdd) • v)
      map_one' := by
        change expT ((τ * 0) • v) = 1
        rw [mul_zero, zero_smul]
        exact Exponential.exp_zero
      map_mul' := fun s t => by
        change expT ((τ * (s.toAdd + t.toAdd)) • v) = _
        rw [mul_add, add_smul]
        exact AbelianExponential.exp_add _ _ }
  have hk : p.ker ≤ g.ker := by
    intro s hs
    change s.toAdd ∈ Specs.GeoEleven.CirclePeriod.periodMapValue.ker at hs
    rw [hker, AddSubgroup.mem_zmultiples_iff] at hs
    obtain ⟨n, hn⟩ := hs
    change expT ((τ * s.toAdd) • v) = 1
    rw [← hn, zsmul_eq_mul, mul_one, mul_comm, ← smul_smul]
    exact (Exponential.exp_int_smul (τ • v) n).trans (by
      rw [show expT (τ • v) = 1 from hv, one_zpow])
  let q := p.liftOfSurjective hp' ⟨g, hk⟩
  have hq (s : ℝ) : q (p (Multiplicative.ofAdd s)) = expT ((τ * s) • v) :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ (rightInverse_surjInv _) _ _
  have hs : ContMDiff (𝓡 1) J ∞ q := by
    apply smooth_of_local_sections (I := R) (f := fun s : ℝ => p (Multiplicative.ofAdd s))
    · intro z
      obtain ⟨s, rfl⟩ := hp' z
      exact ⟨(hlocal s.toAdd).localInverse, (hlocal s.toAdd).contMDiffAt_localInverse,
        (hlocal s.toAdd).localInverse_eventuallyEq_right⟩
    · rw [show (q : Circle → T) ∘ (fun s : ℝ => p (Multiplicative.ofAdd s)) =
          (fun s : ℝ => expT ((τ * s) • v)) from funext hq]
      exact Exponential.contMDiff_exp.comp
        (((contDiff_const.mul contDiff_id).smul contDiff_const).contMDiff)
  let c : SmoothCocharacter E T := Additive.ofMul ⟨q, hs⟩
  have hc (t : ℝ) : cocharacterHom c (Circle.exp t) = expT (t • v) := by
    have hτ : τ * (t / τ) = t := by field_simp
    change q (Circle.exp t) = expT (t • v)
    simpa only [hp_eq, hτ] using hq (t / τ)
  refine ⟨c, hc, fun d hd => ?_⟩
  apply Subtype.ext
  ext z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact (hd t).trans (hc t).symm

theorem pairingInteger : pairingIntegerFor E T := by
  intro χ c l v hl hv
  have he (t : ℝ) : characterHom χ (cocharacterHom c (Circle.exp t)) =
      Circle.exp (t * l v) := by
    rw [hv, hl, map_smul, smul_eq_mul]
  have hp : Circle.exp (τ * l v) = 1 := by
    rw [← he, Circle.exp_eq_one.mpr ⟨1, by simp⟩, map_one, map_one]
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hp
  have hnv : (n : ℝ) = l v :=
    mul_left_cancel₀ period_ne_zero (by simpa only [mul_comm (n : ℝ) τ] using hn.symm)
  have hnPair : IsCharacterPairing χ c n := fun t => by
    simpa only [hnv, mul_comm (l v) t] using he t
  have hu : ∃! n, IsCharacterPairing χ c n := ⟨n, hnPair, fun m hm => by
    have h := angle_unique fun t => (he t).symm.trans ((hm t).trans
      (congrArg Circle.exp (mul_comm (m : ℝ) t)))
    exact_mod_cast h.symm.trans hnv.symm⟩
  refine ⟨hu, ?_⟩
  have h := angle_unique fun t => (he t).symm.trans ((characterPairing_spec χ c hu t).trans
    (congrArg Circle.exp (mul_comm (characterPairing χ c : ℝ) t)))
  exact h.symm

private theorem character_ext {χ ψ : SmoothCharacter E T}
    (h : ∀ x : E, characterHom χ (expT x) = characterHom ψ (expT x)) : χ = ψ := by
  obtain ⟨f, hf, _, hsurj, _, _, _, _⟩ := compactAbelian (E := E) (T := T)
  apply Subtype.ext
  apply MonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  change characterHom χ (f x) = characterHom ψ (f x)
  exact ((congrArg (characterHom χ) (hf x.toAdd)).trans (h x.toAdd)).trans
    (congrArg (characterHom ψ) (hf x.toAdd).symm)

omit [FiniteDimensional ℝ E] [T2Space T] [SecondCountableTopology T]
  [IsManifold 𝓘(ℝ, E) ∞ T] [ConnectedSpace T] [CompactSpace T] in
private theorem cocharacter_ext {c d : SmoothCocharacter E T}
    (h : ∀ t : ℝ, cocharacterHom c (Circle.exp t) = cocharacterHom d (Circle.exp t)) : c = d := by
  apply Subtype.ext
  ext z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact h t

theorem perfectPairing : perfectPairingFor E T := by
  classical
  obtain ⟨f, hf, _, _, _, ⟨b₀, hb₀⟩, _, _⟩ := compactAbelian (E := E) (T := T)
  let e : E ≃ₗ[ℝ] E := LinearEquiv.smulOfUnit (Units.mk0 τ period_ne_zero)
  let b := b₀.map e.symm
  have he (v : E) : e v = τ • v := rfl
  have hb (v : E) : expT (τ • v) = 1 ↔
      ∀ i, ∃ n : ℤ, (n : ℝ) = b.repr v i := by
    have hf' : f (Multiplicative.ofAdd (e v)) = expT (τ • v) :=
      (hf (e v)).trans (congrArg expT (he v))
    rw [← hf']
    change e v ∈ f.ker.toAddSubgroup'.toIntSubmodule ↔ _
    rw [← hb₀, Basis.mem_span_iff_repr_mem]
    simp only [b, Basis.map_repr, LinearEquiv.symm_symm]
    rfl
  have hform (l : E →ₗ[ℝ] ℝ) :
      (∀ x : E, expT x = 1 → ∃ n : ℤ, l x = (n : ℝ) * τ) ↔
      ∀ i, ∃ n : ℤ, (n : ℝ) = l (b i) := by
    constructor
    · intro h i
      have hi : expT (τ • b i) = 1 := by
        apply (hb _).2
        intro j
        by_cases hij : i = j
        · subst j
          exact ⟨1, by simp⟩
        · exact ⟨0, by simp [Basis.repr_self, Ne.symm hij]⟩
      obtain ⟨n, hn⟩ := h _ hi
      rw [map_smul, smul_eq_mul, mul_comm (n : ℝ) τ] at hn
      exact ⟨n, (mul_left_cancel₀ period_ne_zero hn).symm⟩
    · intro h x hx
      let v := e.symm x
      have hv : τ • v = x := (he v).symm.trans (e.apply_symm_apply x)
      choose m hm using (hb v).1 (by rwa [hv])
      choose n hn using h
      refine ⟨∑ i, m i * n i, ?_⟩
      calc
        l x = τ * l v := by rw [← hv, map_smul, smul_eq_mul]
        _ = τ * ∑ i, (m i : ℝ) * (n i : ℝ) := by
          congr 1
          conv_lhs => rw [← b.sum_repr v]
          simp only [map_sum, map_smul, smul_eq_mul, hm, hn]
        _ = (↑(∑ i, m i * n i) : ℝ) * τ := by push_cast; ring
  let l (χ : SmoothCharacter E T) := (characterLinearForm χ).exists.choose
  have hl (χ : SmoothCharacter E T) :
      (∀ x : E, expT x = 1 → ∃ n : ℤ, l χ x = (n : ℝ) * τ) ∧
      (∀ x : E, characterHom χ (expT x) = Circle.exp (l χ x)) ∧
      (∀ x : E, characterDifferential χ x = (l χ x : ℂ) * Complex.I) :=
    (characterLinearForm χ).exists.choose_spec
  let v (c : SmoothCocharacter E T) := (cocharacterVelocity c).exists.choose
  have hv (c : SmoothCocharacter E T) :
      expT (τ • v c) = 1 ∧ ∀ t : ℝ, cocharacterHom c (Circle.exp t) = expT (t • v c) :=
    (cocharacterVelocity c).exists.choose_spec
  have hladd (χ ψ : SmoothCharacter E T) : l (χ + ψ) = l χ + l ψ := by
    apply characterForm_unique (hl (χ + ψ)).2.1
    intro x
    change characterHom (χ + ψ) (expT x) = Circle.exp (l χ x + l ψ x)
    exact (characterHom_add χ ψ (expT x)).trans
      ((congrArg₂ (· * ·) ((hl χ).2.1 x) ((hl ψ).2.1 x)).trans (Circle.exp_add _ _).symm)
  have hvadd (c d : SmoothCocharacter E T) : v (c + d) = v c + v d := by
    apply velocity_unique (hv (c + d)).2
    intro t
    rw [cocharacterHom_add, (hv c).2, (hv d).2, smul_add]
    exact (AbelianExponential.exp_add _ _).symm
  choose a ha using fun χ => (hform (l χ)).1 (hl χ).1
  choose k hk using fun c => (hb (v c)).1 (hv c).1
  have haInj : Injective a := by
    intro χ ψ h
    have hlEq : l χ = l ψ := b.ext fun i => by rw [← ha, ← ha, h]
    exact character_ext fun x => by rw [(hl χ).2.1, (hl ψ).2.1, hlEq]
  have haSurj : Surjective a := by
    intro m
    let p : E →ₗ[ℝ] ℝ := b.constr ℝ (fun i => (m i : ℝ))
    have hp (i) : p (b i) = (m i : ℝ) := b.constr_basis ℝ _ i
    obtain ⟨χ, hχ, _⟩ := characterDescent p ((hform p).2 fun i => ⟨m i, (hp i).symm⟩)
    have heq := characterForm_unique (hl χ).2.1 hχ
    refine ⟨χ, funext fun i => ?_⟩
    exact_mod_cast (ha χ i).trans ((congrArg (fun f : E →ₗ[ℝ] ℝ => f (b i)) heq).trans (hp i))
  have hkInj : Injective k := by
    intro c d h
    have hvEq : v c = v d := b.repr.injective (Finsupp.ext fun i => by rw [← hk, ← hk, h])
    exact cocharacter_ext fun t => by rw [(hv c).2, (hv d).2, hvEq]
  have hkSurj : Surjective k := by
    intro m
    let w := b.equivFun.symm (fun i => (m i : ℝ))
    have hw (i) : b.repr w i = (m i : ℝ) :=
      congrFun (b.equivFun.apply_symm_apply _) i
    obtain ⟨c, hc, _⟩ := cocharacterDescent w ((hb w).2 fun i => ⟨m i, (hw i).symm⟩)
    have heq := velocity_unique (hv c).2 hc
    refine ⟨c, funext fun i => ?_⟩
    exact_mod_cast (hk c i).trans ((congrArg (fun w => b.repr w i) heq).trans (hw i))
  let A : SmoothCharacter E T →+ (Fin (finrank ℝ E) → ℤ) :=
    AddMonoidHom.mk' a fun χ ψ => funext fun i => by
      have h : (a (χ + ψ) i : ℝ) = (a χ i : ℝ) + (a ψ i : ℝ) := by
        rw [ha, ha, ha, hladd]
        rfl
      exact_mod_cast h
  let B : SmoothCocharacter E T →+ (Fin (finrank ℝ E) → ℤ) :=
    AddMonoidHom.mk' k fun c d => funext fun i => by
      have h : (k (c + d) i : ℝ) = (k c i : ℝ) + (k d i : ℝ) := by
        rw [hk, hk, hk, hvadd, map_add, Finsupp.add_apply]
      exact_mod_cast h
  refine ⟨AddEquiv.ofBijective A ⟨haInj, haSurj⟩, AddEquiv.ofBijective B ⟨hkInj, hkSurj⟩,
    fun χ c => ?_⟩
  change characterPairing χ c = ∑ i, a χ i * k c i
  have hpair := (pairingInteger χ c (l χ) (v c) (hl χ).2.1 (hv c).2).2
  have hsum : l χ (v c) = ∑ i, (a χ i : ℝ) * (k c i : ℝ) := by
    conv_lhs => rw [← b.sum_repr (v c)]
    simp only [map_sum, map_smul, smul_eq_mul, ha, hk, mul_comm]
  exact_mod_cast hpair.trans hsum

end

end GeoEleven.C05.TorusLattices
