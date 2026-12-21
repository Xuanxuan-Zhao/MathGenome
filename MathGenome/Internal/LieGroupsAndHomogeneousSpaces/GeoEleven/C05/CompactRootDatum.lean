import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactRootDatum
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactCoroot
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.RealRootComparison
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.PeriodNormalization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.IntegralDatum
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.RootSystems

set_option linter.style.haveILetI false

open scoped ContDiff Manifold TensorProduct

namespace GeoEleven.C05.CompactRootDatum

open _root_.GeoEleven.D02
open Specs.GeoEleven.C05.CompactRootDatum
open Specs.GeoEleven
open Specs.GeoEleven.C05.CompactCoroot
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.Complexification (space ofReal)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map)
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)
open Specs.GeoEleven.PeriodNormalization
open Specs.GeoEleven.CharacterDefs
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.RealRootSpace
open LieAlgebrasAndRepresentations (IsRootSystem rootReflection)
open private scalarExtension_injective from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights
open private velocity_unique angle_unique from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices
open private periodModel from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.PeriodNormalization
open private adjointLinear_mul adjointLinear_one from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Adjoint

noncomputable section

local notation "τ" => (2 * Real.pi)

private theorem fullTurnVelocity
    {U T : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace U T] [IsManifold 𝓘(ℝ, U) ∞ T] [LieGroup 𝓘(ℝ, U) ∞ T]
    [CompactSpace T] [ConnectedSpace T]
    (κ : SmoothCocharacterValue U T) (v w : U)
    (hv : ∀ t : ℝ, cocharacterHomValue κ (Circle.exp t) =
      Specs.GeoEleven.Exponential.expValue (G := T) (t • v))
    (hw : ∀ t : ℝ, cocharacterHomValue κ (Circle.exp (τ * t)) =
      Specs.GeoEleven.Exponential.expValue (G := T) (t • w)) :
    w = τ • v := by
  have hτ : τ ≠ 0 := by positivity
  have he : ∀ t : ℝ, cocharacterHomValue κ (Circle.exp t) =
      Specs.GeoEleven.Exponential.expValue (G := T) (t • (τ⁻¹ • w)) := by
    intro t
    have ht : τ * (t * τ⁻¹) = t := by field_simp
    calc
      cocharacterHomValue κ (Circle.exp t) =
          cocharacterHomValue κ (Circle.exp (τ * (t * τ⁻¹))) := by rw [ht]
      _ = Specs.GeoEleven.Exponential.expValue (G := T) ((t * τ⁻¹) • w) := hw _
      _ = _ := congrArg (Specs.GeoEleven.Exponential.expValue (G := T)) (smul_smul t τ⁻¹ w).symm
  calc
    w = τ • (τ⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hτ, one_smul]
    _ = τ • v := congrArg (τ • ·) (velocity_unique he hv)

private def pullbackCore {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗ[ℝ] F) :
    InnerProductSpace.Core ℝ E where
  inner x y := inner ℝ (e x) (e y)
  conj_inner_symm x y := real_inner_comm _ _
  re_inner_nonneg x := real_inner_self_nonneg
  definite x hx := e.map_eq_zero_iff.mp (inner_self_eq_zero.mp hx)
  add_left x y z := by simp [inner_add_left]
  smul_left x y r := by simp [inner_smul_left]

private theorem rootSystem_pullback {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗ[ℝ] F)
    (R : Set E) (hR : IsRootSystem (e '' R)) :
    letI := (pullbackCore e).toNormedAddCommGroup
    letI := InnerProductSpace.ofCore (pullbackCore e).toCore
    IsRootSystem R := by
  letI := (pullbackCore e).toNormedAddCommGroup
  letI := InnerProductSpace.ofCore (pullbackCore e).toCore
  have hmem (x : E) : e x ∈ e '' R ↔ x ∈ R := by simp
  have hinner (x y : E) : inner ℝ x y = inner ℝ (e x) (e y) := rfl
  refine ⟨⟨(Set.finite_image_iff e.injective.injOn).mp hR.finite, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx h
    exact hR.nonzero (e x) ((hmem x).2 hx) (by rw [h, map_zero])
  · intro x hx y hy
    apply (hmem _).1
    simpa only [rootReflection, map_sub, map_smul, hinner] using
      hR.reflection_mem (e x) ((hmem x).2 hx) (e y) ((hmem y).2 hy)
  · intro x hx y hy
    simpa only [hinner] using hR.integral (e x) ((hmem x).2 hx) (e y) ((hmem y).2 hy)
  · intro x hx y hy h
    have he : e y ∈ Submodule.span ℝ ({e x} : Set F) := by
      rw [← Set.image_singleton]
      change e y ∈ Submodule.span ℝ (e.toLinearMap '' {x})
      rw [← Submodule.map_span]
      exact ⟨y, h, rfl⟩
    rcases hR.reduced (e x) ((hmem x).2 hx) (e y) ((hmem y).2 hy) he with hp | hn
    · exact Or.inl (e.injective hp)
    · exact Or.inr (e.injective (hn.trans (e.map_neg x).symm))
  · apply Submodule.map_injective_of_injective e.injective
    rw [Submodule.map_span]
    change Submodule.span ℝ (e '' R) = Submodule.map e.toLinearMap ⊤
    rw [hR.span_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]

private theorem euclideanOfComparison
    {Λ Q : Type*} [AddCommGroup Λ] [Module ℤ Λ] [AddCommGroup Q] [Module ℝ Q]
    (core : InnerProductSpace.Core ℝ (Module.Dual ℝ Q))
    (roots : Set (Module.Dual ℤ Λ)) (coroots : Set Λ) (k : roots ≃ coroots)
    (e : IntegralRootDatum.corootSpan coroots ≃ₗ[ℝ] Q)
    (S : Set (Module.Dual ℝ Q)) (hS : e.symm.dualMap ''
      IntegralRootDatum.restrictedRoots roots coroots = S)
    (h : letI := core.toNormedAddCommGroup
         letI := InnerProductSpace.ofCore core.toCore
         IsRootSystem S ∧ ∀ α β : roots,
           (β.val (k α).val : ℝ) =
             inner ℝ (e.symm.dualMap (IntegralRootDatum.restrictRoot coroots β.val))
               (LieAlgebrasAndRepresentations.coroot
                 (e.symm.dualMap (IntegralRootDatum.restrictRoot coroots α.val)))) :
    IntegralRootDatum.HasEuclideanRootSystem roots coroots k := by
  letI := core.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore core.toCore
  refine ⟨pullbackCore e.symm.dualMap, rootSystem_pullback _ _ (hS.symm ▸ h.1), ?_⟩
  intro α β
  rw [h.2 α β, LieAlgebrasAndRepresentations.coroot, real_inner_smul_right]
  change (2 / inner ℝ (e.symm.dualMap (IntegralRootDatum.restrictRoot coroots α.val))
      (e.symm.dualMap (IntegralRootDatum.restrictRoot coroots α.val))) * _ = _
  let x := IntegralRootDatum.restrictRoot coroots α.val
  let y := IntegralRootDatum.restrictRoot coroots β.val
  change (2 / inner ℝ (e.symm.dualMap x) (e.symm.dualMap x)) *
    inner ℝ (e.symm.dualMap y) (e.symm.dualMap x) =
      2 * inner ℝ (e.symm.dualMap y) (e.symm.dualMap x) /
        inner ℝ (e.symm.dualMap x) (e.symm.dualMap x)
  exact div_mul_eq_mul_div _ _ _

private theorem spanComparison {X Y Z : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (f : X →ₗ[ℝ] Z) (g : Y →ₗ[ℝ] Z) (hf : Function.Injective f) (hg : Function.Injective g)
    (S : Set X) (T : Set Y) (h : f '' S = g '' T) :
    ∃ e : Submodule.span ℝ S ≃ₗ[ℝ] Submodule.span ℝ T, ∀ x, g (e x : Y) = f (x : X) := by
  have he : (Submodule.span ℝ S).map f = (Submodule.span ℝ T).map g := by
    rw [Submodule.map_span, Submodule.map_span, h]
  let f' := Submodule.equivMapOfInjective f hf (Submodule.span ℝ S)
  let g' := Submodule.equivMapOfInjective g hg (Submodule.span ℝ T)
  refine ⟨f'.trans ((LinearEquiv.ofEq _ _ he).trans g'.symm), ?_⟩
  intro x
  change g (g'.symm (LinearEquiv.ofEq _ _ he (f' x)) : Y) = _
  rw [Submodule.map_equivMapOfInjective_symm_apply]
  rfl

private theorem range_equiv_subtype {α β γ : Type*} {s : Set β}
    (r : α ≃ s) (f : β → γ) : Set.range (fun x : α => f (r x).val) = f '' s := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(r y).val, (r y).property, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨y, hy⟩ := r.surjective ⟨b, hb⟩
    exact ⟨y, congrArg (fun z : s => f z.val) hy⟩

private theorem cartanRootInjections
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) (d : Realization H) {R : Type*} (r : R ≃ rootSet_value H) :
    let root (χ : R) := rootRestriction H (r χ).val
    let h (χ : R) := coroot_value H (r χ).val
    Function.Injective root ∧ Function.Injective h ∧
      Set.range root = realRoots H ∧ Set.range h = coroot_value H '' rootSet_value H ∧ Finite R := by
  let root (χ : R) := rootRestriction H (r χ).val
  let h (χ : R) := coroot_value H (r χ).val
  letI := d.normedAddCommGroup
  letI := d.innerProductSpace
  have hi : Function.Injective root := by
    intro χ ψ he
    apply r.injective
    apply Subtype.ext
    have hh := congrArg (extension H d.killing_positive) he
    exact (d.extension_root _ (r χ).property).symm.trans
      (hh.trans (d.extension_root _ (r ψ).property))
  have hj : Function.Injective h := by
    intro χ ψ he
    apply hi
    have hz : LieAlgebrasAndRepresentations.coroot (root χ) =
        LieAlgebrasAndRepresentations.coroot (root ψ) := by
      apply (riesz H d.killing_positive).injective
      apply Subtype.ext
      exact (d.riesz_coroot _ (r χ).property).trans (he.trans (d.riesz_coroot _ (r ψ).property).symm)
    simpa only [LieAlgebrasAndRepresentations.coroot_coroot] using
      congrArg LieAlgebrasAndRepresentations.coroot hz
  have hr' : Set.range root = realRoots H := range_equiv_subtype r (rootRestriction H)
  have hf : (Set.range root).Finite := hr'.symm ▸ d.root_system.finite
  letI := hf.to_subtype
  exact ⟨hi, hj, hr', range_equiv_subtype r (coroot_value H), Finite.of_injective
    (fun χ : R => (⟨root χ, χ, rfl⟩ : Set.range root)) (fun _ _ he => hi (congrArg Subtype.val he))⟩

section KillingTransport

open LieAlgebrasAndRepresentations hiding coroot rootReflection IsRootSystem

private theorem killingForm_map_equiv {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (u : L ≃ₗ⁅ℂ⁆ L) (x y : L) :
    LieAlgebrasAndRepresentations.killingForm ℂ L (u x) (u y) = LieAlgebrasAndRepresentations.killingForm ℂ L x y := by
  have he (x : L) : LieAlgebra.ad ℂ L (u x) = u.toLinearEquiv.conj (LieAlgebra.ad ℂ L x) := by
    ext z
    obtain ⟨w, rfl⟩ := u.surjective z
    change ⁅u x, u w⁆ = u ⁅x, u.symm (u w)⁆
    rw [u.symm_apply_apply, u.map_lie]
  change LinearMap.trace ℂ L (LieAlgebra.ad ℂ L (u x) * LieAlgebra.ad ℂ L (u y)) =
    LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x * LieAlgebra.ad ℂ L y)
  let A := LieAlgebra.ad ℂ L x
  let B := LieAlgebra.ad ℂ L y
  rw [he, he]
  change LinearMap.trace ℂ L (u.toLinearEquiv.conj A * u.toLinearEquiv.conj B) =
    LinearMap.trace ℂ L (A * B)
  have hm : u.toLinearEquiv.conj A * u.toLinearEquiv.conj B = u.toLinearEquiv.conj (A * B) := by
    ext z
    change u (A (u.symm (u (B (u.symm z))))) = u (A (B (u.symm z)))
    rw [u.symm_apply_apply]
  rw [hm, LinearMap.trace_conj']

private theorem killingCoroot_invariant {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (hss : IsSemisimple ℂ L) (H : LieSubalgebra ℂ L)
    (hH : IsMaximalToral H) (u : L ≃ₗ⁅ℂ⁆ L) (v : H ≃ₗ[ℂ] H)
    (hv : ∀ x : H, (v x : L) = u x) (α : Module.Dual ℂ H) :
    v (killingCoroot H α) = killingCoroot H (v.symm.dualMap α) := by
  have hdual : v (tAlpha H α) = tAlpha H (v.symm.dualMap α) := by
    apply tAlpha_unique hss H hH
    intro x
    obtain ⟨y, rfl⟩ := v.surjective x
    rw [hv, hv, killingForm_map_equiv, tAlpha_pairing hss H hH,
      LinearEquiv.dualMap_apply, v.symm_apply_apply]
  have hform : rootForm H (v.symm.dualMap α) (v.symm.dualMap α) = rootForm H α α := by
    rw [rootForm_apply, rootForm_apply, ← hdual, hv, killingForm_map_equiv]
  rw [killingCoroot_eq, killingCoroot_eq, map_smul, hdual, hform]

end KillingTransport

section NormalizerAction

open IntegralRootDatum

private theorem exponential_conjugate {V G : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    (g : G) (X : GroupLieAlgebra 𝓘(ℝ, V) G) :
    Specs.GeoEleven.Exponential.expValue
      (G := G) (Adjoint.adjointLinearValue (E := V) g X) =
        g * Specs.GeoEleven.Exponential.expValue (G := G) X * g⁻¹ := by
  let f : G →* G := (MulAut.conj g).toMonoidHom
  have hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have h := GeoEleven.Exponential.map_exp f hf X
  change g * GeoEleven.Exponential.exp (G := G) X * g⁻¹ =
    GeoEleven.Exponential.exp (G := G) (GeoEleven.groupHomDifferential f X) at h
  rw [GeoEleven.groupHomDifferential_apply] at h
  change g * GeoEleven.Exponential.exp (G := G) X * g⁻¹ =
    GeoEleven.Exponential.exp (G := G) (Adjoint.adjointLinearValue (E := V) g X) at h
  exact h.symm

private def restrictEquiv {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (e : E ≃ₗ[R] E) (S : Submodule R E)
    (he : ∀ x ∈ S, e x ∈ S) (hi : ∀ x ∈ S, e.symm x ∈ S) : S ≃ₗ[R] S where
  toFun x := ⟨e x, he x x.property⟩
  invFun x := ⟨e.symm x, hi x x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_add' x y := Subtype.ext (e.map_add x y)
  map_smul' r x := Subtype.ext (e.map_smul r x)

private theorem characterAction {U T Λ : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [AddCommGroup Λ] [Module ℤ Λ]
    [CommGroup T] [TopologicalSpace T] [ChartedSpace U T]
    (a : SmoothCharacterValue U T ≃+ Module.Dual ℤ Λ)
    (p : GeoEleven.D02.IntegralRootDatum.Realification Λ ≃ₗ[ℝ] U)
    (F : U ≃ₗ[ℝ] U) (f : Λ ≃ₗ[ℤ] Λ)
    (hf : ∀ x, p (GeoEleven.D02.IntegralRootDatum.toReal (f x)) =
      F (p (GeoEleven.D02.IntegralRootDatum.toReal x)))
    (hre : ∀ χ, GeoEleven.D02.IntegralRootDatum.realRoot (a χ) =
      (PeriodNormalization.realCharacterValue χ).comp p.toLinearMap)
    (χ : SmoothCharacterValue U T) :
    PeriodNormalization.realCharacterValue
      (a.symm (GeoEleven.D02.IntegralRootDatum.transportRoot f (a χ))) =
      (PeriodNormalization.realCharacterValue χ).comp F.symm.toLinearMap := by
  let ψ := a.symm (IntegralRootDatum.transportRoot f (a χ))
  have he : realRoot (a ψ) = (realRoot (a χ)).comp (p.symm.toLinearMap.comp
      (F.symm.toLinearMap.comp p.toLinearMap)) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r x
    have hx : r ⊗ₜ[ℤ] x = r • (1 ⊗ₜ[ℤ] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hx, map_smul, map_smul]
    congr 1
    have hh : p.symm (F.symm (p (toReal x))) = toReal (f.symm x) := by
      apply p.injective
      rw [p.apply_symm_apply]
      apply F.injective
      rw [F.apply_symm_apply, ← hf (f.symm x), f.apply_symm_apply]
    change realRoot (a ψ) (toReal x) =
      realRoot (a χ) (p.symm (F.symm (p (toReal x))))
    rw [hh, GeoEleven.D02.IntegralRootDatum.realRoot_toReal,
      GeoEleven.D02.IntegralRootDatum.realRoot_toReal]
    change (a (a.symm (transportRoot f (a χ))) x : ℝ) = _
    rw [a.apply_symm_apply]
    rfl
  ext u
  have h := LinearMap.congr_fun he (p.symm u)
  rw [hre ψ, hre χ] at h
  simpa using h


private noncomputable def adjointEquiv {V G : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    (g : G) :
    letI := TangentLie.tangentLieRingValue (E := V) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
    GroupLieAlgebra 𝓘(ℝ, V) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, V) G := by
  let L := GroupLieAlgebra 𝓘(ℝ, V) G
  letI := TangentLie.tangentLieRingValue (E := V) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
  let A (h : G) := Adjoint.adjointLinearValue (E := V) h
  have hinv (h : G) (x : L) : A h⁻¹ (A h x) = x := by
    have hp : A h⁻¹ * A h = 1 := by
      change GeoEleven.adjointLinear h⁻¹ * GeoEleven.adjointLinear h = _
      rw [← adjointLinear_mul, inv_mul_cancel, adjointLinear_one]
      rfl
    exact DFunLike.congr_fun hp x
  exact
    { (A g).toLinearMap with
      invFun := A g⁻¹
      left_inv := hinv g
      right_inv := fun x => by
        change A g (A g⁻¹ x) = (x : L)
        simpa [inv_inv] using hinv g⁻¹ x
      map_lie' := fun {x y} => GeoEleven.adjoint_preservesBracket g x y }

end NormalizerAction

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem compactRootDatum : compactRootDatumType := by
  classical
  intro V G _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro T hT
  let L := GroupLieAlgebra 𝓘(ℝ, V) G
  letI : LieRing L := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := V) (G := G)
  letI : LieAlgebra ℝ L := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := V) (G := G)
  let D := LieAlgebra.derivedSeries ℝ L 1
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ V›
  letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  obtain ⟨atlasSU, grpSU, δ, _, s, _, _, coroots⟩ :=
    GeoEleven.C05.CompactCoroot.compactCoroot (V := V) (G := G)
  letI : ChartedSpace SU2Model Specs.GeoEleven.QuaternionMatrices.SU₂ := atlasSU
  letI : LieGroup 𝓘(ℝ, SU2Model) ∞ Specs.GeoEleven.QuaternionMatrices.SU₂ := grpSU
  obtain ⟨A, hA, atlas, grpT, emb, e, he, core, ρ, hρ, i, hi, r, hr, hw, hc⟩ := coroots T hT
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  let U : Submodule ℝ V := A.toSubmodule
  letI : ChartedSpace U T := atlas
  letI : LieGroup 𝓘(ℝ, U) ∞ T := grpT
  letI : SecondCountableTopology T := emb.2.secondCountableTopology
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  letI : NormedAddCommGroup (space L) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (space L) := InnerProductSpace.ofCore core.toCore
  refine ⟨A, hA, atlas, grpT, emb, e, he, core, ρ, hρ, ?_⟩
  let Λ := periodLatticeValue U T
  obtain ⟨p, hp⟩ := GeoEleven.D02.PeriodNormalization.periodRealification (E := U) (T := T)
  obtain ⟨c, a, hturn, ha, hpair⟩ :=
    GeoEleven.D02.PeriodNormalization.latticeIdentifications (E := U) (T := T)
  have hΛ := GeoEleven.D02.PeriodNormalization.memPeriodLattice (E := U) (T := T)
  obtain ⟨_, _, bZ, _⟩ := periodModel (E := U) (T := T)
  letI : Module.Free ℤ Λ := Module.Free.of_basis bZ
  letI : Module.Finite ℤ Λ := Module.Finite.of_basis bZ
  let C := A.comap D.incl
  let H := complexSubalgebra C
  let W := characterWeightSpaceValue (E := U) (unitaryToRepresentation ρ)
  let R := {χ : SmoothCharacterValue U T | χ ≠ 0 ∧ W χ ≠ ⊥}
  have hcochar (χ : R) : ∃ v : U, ∃ κ : SmoothCocharacterValue U T,
      ofReal L (e v : L) = Complex.I • map D.incl (coroot_value H (r χ).val : space D) ∧
      (c κ : U) = τ • v ∧ characterPairingValue (E := U) (G := T) χ.val κ = 2 := by
    obtain ⟨_, v, hv, _, κ, hκ, _, _, htwo, _⟩ := hc χ
    exact ⟨v, κ, (congrArg (ofReal L) (he v)).trans hv,
      fullTurnVelocity κ v (c κ : U) hκ (hturn κ), htwo⟩
  choose v κ hv hκ htwo using hcochar
  have hnormalized (χ : R) :
      ofReal L (e (c (κ χ) : U) : L) =
        ((τ : ℂ) * Complex.I) • map D.incl (coroot_value H (r χ).val : space D) := by
    rw [hκ χ, map_smul, Submodule.coe_smul, map_smul, hv χ,
      ← Complex.coe_smul, smul_smul]
    push_cast
    rfl
  have hroot (χ : R) (y : C) :
      (r χ).val (Specs.GeoEleven.C05.RealRootComparison.cartanPoint C 1 y) =
        (τ : ℂ) * Complex.I * (realCharacterValue χ.val
          (e.symm ⟨(y : D), y.property⟩) : ℂ) := by
    let yA : A := ⟨(y : D), y.property⟩
    let yH := Specs.GeoEleven.C05.RealRootComparison.cartanPoint C 1 y
    have hi' : i yH = (1 : ℂ) ⊗ₜ[ℝ] yA :=
      scalarExtension_injective A.incl Subtype.val_injective ((hi yH).trans rfl)
    change (r χ).val yH = (τ : ℂ) * Complex.I * (realCharacterValue χ.val (e.symm yA) : ℂ)
    rw [show (r χ).val yH = complexCharacterDifferentialValue χ.val
      ((e.symm.toLinearMap.baseChange ℂ) (i yH)) from LinearMap.congr_fun (hr χ) yH]
    rw [hi', LinearMap.baseChange_tmul, GeoEleven.complexCharacterDifferential_tmul, one_mul]
    exact (GeoEleven.D02.PeriodNormalization.realCharacterFormula χ.val (e.symm yA)).2
  have hre (χ : SmoothCharacterValue U T) :
      IntegralRootDatum.realRoot (a χ) = (realCharacterValue χ).comp p.toLinearMap := by
    have h := (ha χ).2 ((IntegralRootDatum.realRoot (a χ)).comp p.symm.toLinearMap) (fun x => by
      have ht : p.symm (x : U) = IntegralRootDatum.toReal x := by
        apply p.injective
        rw [p.apply_symm_apply]
        exact (by simpa [IntegralRootDatum.toReal] using (hp 1 x).symm)
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ht, IntegralRootDatum.realRoot_toReal])
    apply LinearMap.ext
    intro x
    simpa using LinearMap.congr_fun h (p x)
  obtain ⟨A', hA', d, hCartan, heval, _⟩ :=
    GeoEleven.C05.RealRootComparison.realRootComparison (E := V) (G := G) T hT
  have heq : A' = A := SetLike.coe_injective (hA'.trans hA.symm)
  subst A'
  let algRoot (χ : R) := Specs.LieAlgebrasAndRepresentations.RealRootSpace.rootRestriction H (r χ).val
  let algCoroot (χ : R) := coroot_value H (r χ).val
  letI := d.normedAddCommGroup
  letI := d.innerProductSpace
  obtain ⟨_, halgCoroot, harange, hcrange, hfin⟩ := cartanRootInjections H d r
  let j : IntegralRootDatum.Realification Λ →ₗ[ℝ] L :=
    A.incl.toLinearMap.comp (e.toLinearMap.comp p.toLinearMap)
  have hj : Function.Injective j := Subtype.val_injective.comp (e.injective.comp p.injective)
  let z : ℂ := (τ : ℂ) * Complex.I
  have hz : z ≠ 0 := mul_ne_zero (by exact_mod_cast (show τ ≠ 0 by positivity)) Complex.I_ne_zero
  let f : IntegralRootDatum.Realification Λ →ₗ[ℝ] space L :=
    (z⁻¹ • (LinearMap.id : space L →ₗ[ℂ] space L)).restrictScalars ℝ |>.comp
      ((ofReal L).toLinearMap.comp j)
  have hf : Function.Injective f := by
    intro x y h
    apply hj
    apply LieAlgebrasAndRepresentations.RealForms.one_tmul_injective
    exact (smul_right_injective _ (inv_ne_zero hz)) h
  let g : H →ₗ[ℝ] space L :=
    ((map D.incl).toLinearMap.comp H.incl.toLinearMap).restrictScalars ℝ
  have hg : Function.Injective g :=
    (scalarExtension_injective D.incl Subtype.val_injective).comp Subtype.val_injective
  let k (χ : R) : Λ := c (κ χ)
  have hfg (χ : R) : f (IntegralRootDatum.toReal (k χ)) = g (algCoroot χ) := by
    change z⁻¹ • ofReal L (j (IntegralRootDatum.toReal (k χ))) = _
    have ht : p (IntegralRootDatum.toReal (k χ)) = (k χ : U) := by
      simpa [IntegralRootDatum.toReal] using hp 1 (k χ)
    change z⁻¹ • ofReal L (e (p (IntegralRootDatum.toReal (k χ))) : L) = _
    rw [ht]
    have h : ofReal L (e (k χ : U) : L) = z • g (algCoroot χ) := hnormalized χ
    rw [h, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hk : Function.Injective k := by
    intro χ ψ h
    apply halgCoroot
    apply hg
    rw [← hfg χ, ← hfg ψ, h]
  let roots := a '' R
  let coroots := Set.range k
  let rootEquiv : R ≃ roots := Equiv.Set.image a R a.injective
  let corootEquiv : R ≃ coroots := Equiv.ofInjective k hk
  let pairing : roots ≃ coroots := rootEquiv.symm.trans corootEquiv
  have himages : f '' (IntegralRootDatum.toReal '' coroots) =
      g '' (coroot_value H '' rootSet_value H) := by
    rw [← hcrange, Set.image_image, ← Set.range_comp', ← Set.range_comp']
    exact congrArg Set.range (funext hfg)
  obtain ⟨q, hq⟩ : ∃ q : IntegralRootDatum.corootSpan coroots ≃ₗ[ℝ] realCartan H,
      ∀ x, g (q x : H) = f (x : IntegralRootDatum.Realification Λ) :=
    spanComparison f g hf hg _ _ himages
  have hscale (x : IntegralRootDatum.corootSpan coroots) (χ : R) :
      Specs.LieAlgebrasAndRepresentations.RealRootSpace.rootRestriction H (r χ).val (q x) =
        IntegralRootDatum.restrictRoot coroots (a χ.val) x := by
    let y := (q x : H)
    have hy : i y = z⁻¹ ⊗ₜ[ℝ] e (p x.val) := by
      apply scalarExtension_injective A.incl Subtype.val_injective
      rw [hi]
      have h := hq x
      change map D.incl (y : space D) = z⁻¹ • ofReal L (e (p x.val) : L) at h
      rw [h]
      change z⁻¹ • ((1 : ℂ) ⊗ₜ[ℝ] (e (p x.val) : L)) =
        z⁻¹ ⊗ₜ[ℝ] (e (p x.val) : L)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hb : (r χ).val y = (realCharacterValue χ.val (p x.val) : ℂ) := by
      rw [show (r χ).val y = complexCharacterDifferentialValue χ.val
        ((e.symm.toLinearMap.baseChange ℂ) (i y)) from LinearMap.congr_fun (hr χ) y]
      rw [hy, LinearMap.baseChange_tmul, LinearEquiv.coe_coe, e.symm_apply_apply,
        GeoEleven.complexCharacterDifferential_tmul,
        (GeoEleven.D02.PeriodNormalization.realCharacterFormula χ.val (p x.val)).2]
      change z⁻¹ * (z * _) = _
      rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    change ((r χ).val y).re = IntegralRootDatum.realRoot (a χ.val) x.val
    rw [hb, Complex.ofReal_re, hre, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hdual (χ : R) :
      q.symm.dualMap (IntegralRootDatum.restrictRoot coroots (a χ.val)) = algRoot χ := by
    ext x
    change IntegralRootDatum.restrictRoot coroots (a χ.val) (q.symm x) = algRoot χ x
    rw [← hscale, q.apply_symm_apply]
  have hrtrans :
      q.symm.dualMap '' IntegralRootDatum.restrictedRoots roots coroots =
        Specs.LieAlgebrasAndRepresentations.RealRootSpace.realRoots H := by
    rw [← harange]
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨χ, hχ, rfl⟩, rfl⟩, rfl⟩
      exact ⟨⟨χ, hχ⟩, (hdual ⟨χ, hχ⟩).symm⟩
    · rintro ⟨χ, rfl⟩
      exact ⟨_, ⟨_, ⟨χ.val, χ.property, rfl⟩, rfl⟩, hdual χ⟩
  have hpairEq (χ : R) : (pairing (rootEquiv χ)).val = k χ := by
    change (corootEquiv (rootEquiv.symm (rootEquiv χ))).val = k χ
    rw [Equiv.symm_apply_apply]
    rfl
  have hqcoroot (χ : R) :
      (q ⟨IntegralRootDatum.toReal (k χ), Submodule.subset_span ⟨k χ, ⟨χ, rfl⟩, rfl⟩⟩ : H) =
        algCoroot χ := hg ((hq _).trans (hfg χ))
  have heuclidean : IntegralRootDatum.HasEuclideanRootSystem roots coroots pairing := by
    refine euclideanOfComparison
      (Specs.LieAlgebrasAndRepresentations.RealRootSpace.dualCore H d.killing_positive)
      roots coroots pairing q _ hrtrans ⟨d.root_system, ?_⟩
    intro α β
    obtain ⟨χ, rfl⟩ := rootEquiv.surjective α
    obtain ⟨ψ, rfl⟩ := rootEquiv.surjective β
    change (a ψ.val (pairing (rootEquiv χ)).val : ℝ) =
      inner ℝ (q.symm.dualMap (IntegralRootDatum.restrictRoot coroots (a ψ.val)))
        (LieAlgebrasAndRepresentations.coroot
          (q.symm.dualMap (IntegralRootDatum.restrictRoot coroots (a χ.val))))
    rw [hpairEq χ, hdual ψ, hdual χ]
    let x : IntegralRootDatum.corootSpan coroots :=
      ⟨IntegralRootDatum.toReal (k χ), Submodule.subset_span ⟨k χ, ⟨χ, rfl⟩, rfl⟩⟩
    have hx : q x =
        ⟨algCoroot χ, Submodule.subset_span ⟨(r χ).val, (r χ).property, rfl⟩⟩ :=
      Subtype.ext (hqcoroot χ)
    have hav := hscale x ψ
    rw [hx, (heval _ (r χ).property).2.2.2] at hav
    exact (IntegralRootDatum.realRoot_toReal (a ψ.val) (k χ)).symm.trans hav.symm
  let cartanPoint := Specs.GeoEleven.C05.RealRootComparison.cartanPoint C Complex.I
  have hrealmatch (x : IntegralRootDatum.Realification Λ) (y : C) :
      f x = g (cartanPoint y) ↔ j x = (-τ) • (((y : D) : L)) := by
    have hpoint : z • g (cartanPoint y) = ofReal L ((-τ) • (((y : D) : L))) := by
      change z • (Complex.I ⊗ₜ[ℝ] (((y : D) : L))) =
        (1 : ℂ) ⊗ₜ[ℝ] ((-τ) • (((y : D) : L)))
      rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul]
      have hzI : z * Complex.I = (-τ : ℝ) • (1 : ℂ) := by
        rw [show z = (τ : ℂ) * Complex.I from rfl, mul_assoc, Complex.I_mul_I]
        simp [Complex.real_smul]
      rw [smul_eq_mul, hzI]
    have hfx : z • f x = ofReal L (j x) := by
      change z • (z⁻¹ • ofReal L (j x)) = _
      rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
    constructor
    · intro h
      apply LieAlgebrasAndRepresentations.RealForms.one_tmul_injective
      exact hfx.symm.trans ((congrArg (z • ·) h).trans hpoint)
    · intro h
      apply smul_right_injective (space L) hz
      change z • f x = z • g (cartanPoint y)
      rw [hfx, hpoint, h]
  have hspan : (IntegralRootDatum.corootSpan coroots).map j = D.toSubmodule ⊓ A.toSubmodule := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hqmem : (q ⟨x, hx⟩ : H) ∈ realCartan H := (q ⟨x, hx⟩).property
      have himem : (q ⟨x, hx⟩ : H) ∈
          Specs.GeoEleven.C05.RealRootComparison.imaginaryCartan C := (le_of_eq hCartan) hqmem
      obtain ⟨y, hy⟩ := himem
      have he' := hq ⟨x, hx⟩
      rw [← hy] at he'
      rw [(hrealmatch x y).1 he'.symm]
      exact ⟨D.toSubmodule.smul_mem _ (y : D).property, A.smul_mem _ y.property⟩
    · rintro ⟨huD, huA⟩
      have hτ : (-τ : ℝ) ≠ 0 := neg_ne_zero.mpr (by positivity)
      let y : C := ⟨⟨(-τ)⁻¹ • u, D.toSubmodule.smul_mem _ huD⟩, A.smul_mem _ huA⟩
      have hy : cartanPoint y ∈ Specs.LieAlgebrasAndRepresentations.RealRootSpace.realCartan H :=
        hCartan.symm ▸ ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := q.surjective ⟨cartanPoint y, hy⟩
      refine ⟨x.val, x.property, ?_⟩
      have he' := hq x
      rw [hx] at he'
      rw [(hrealmatch x.val y).1 he'.symm]
      change (-τ) • ((-τ)⁻¹ • u) = u
      rw [smul_smul, mul_inv_cancel₀ hτ, one_smul]
  let Z := LieAlgebra.center ℝ L
  have hcenter (χ : R) (u : U) (hu : (e u : L) ∈ Z) : realCharacterValue χ.val u = 0 := by
    have had (t : ℝ) : Specs.GeoEleven.AdExp.adOperatorValue (E := V) (G := G)
        (e (t • u) : L) = 0 := by
      ext y
      change ⁅(e (t • u) : L), (show L from y)⁆ = (0 : L)
      rw [map_smul, Submodule.coe_smul, smul_lie, ← lie_skew (e u : L),
        (LieModule.mem_maxTrivSubmodule ℝ L L _).mp hu y, neg_zero, smul_zero]
    have hincl (t : ℝ) :
        (Specs.GeoEleven.Exponential.expValue (G := T) (t • u) : G) =
          Specs.GeoEleven.Exponential.expValue (G := G) (e (t • u) : L) :=
      (GeoEleven.Exponential.map_exp T.subtype emb.1.1 (t • u)).trans
        (congrArg (Specs.GeoEleven.Exponential.expValue (G := G)) (he (t • u)).symm)
    have hfix (t : ℝ) (v : space L) :
        ρ (Specs.GeoEleven.Exponential.expValue (G := T) (t • u)) v = v := by
      induction v using TensorProduct.induction_on with
      | zero => exact map_zero _
      | tmul w y =>
        rw [hρ, hincl, GeoEleven.adjoint_exp, had, NormedSpace.exp_zero]
        rfl
      | add x y hx hy =>
        rw [map_add, hx, hy]
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot χ.property.2
    have hχ (t : ℝ) :
        characterHomValue χ.val (Specs.GeoEleven.Exponential.expValue (G := T) (t • u)) = 1 := by
      apply Subtype.ext
      apply (smul_left_injective ℂ hw0)
      change (_ : ℂ) • w = (1 : ℂ) • w
      have hw' := (GeoEleven.mem_characterWeightSpace _ _ _).1 hw
        (Specs.GeoEleven.Exponential.expValue (G := T) (t • u))
      exact hw'.symm.trans ((hfix t w).trans (one_smul ℂ w).symm)
    have hz' : τ * realCharacterValue χ.val u = 0 := by
      apply angle_unique
      intro t
      have h := (GeoEleven.D02.PeriodNormalization.realCharacterFormula χ.val (t • u)).1
      rw [hχ, map_smul, smul_eq_mul] at h
      calc
        Circle.exp (t * (τ * realCharacterValue χ.val u)) =
            Circle.exp (τ * (t * realCharacterValue χ.val u)) := by congr 1; ring
        _ = 1 := h.symm
        _ = Circle.exp (t * 0) := by rw [mul_zero, Circle.exp_zero]
    exact (mul_eq_zero.mp hz').resolve_left (by positivity)
  obtain ⟨A', hA', hZA, _, _, _, hmax, _⟩ :=
    GeoEleven.C05.AdjointWeights.adjointWeights (E := V) T hT
  have heq : A' = A := SetLike.coe_injective (hA'.trans hA.symm)
  subst A'
  obtain ⟨_, _, _, _, hZD, _, _, hss⟩ :=
    GeoEleven.C05.CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := V) (G := G)
  have hsup' : Z.toSubmodule ⊔ (D.toSubmodule ⊓ A.toSubmodule) = A.toSubmodule := by
    refine le_antisymm (sup_le hZA inf_le_right) ?_
    intro x hx
    have htop : Z.toSubmodule ⊔ D.toSubmodule = ⊤ := by
      rw [← LieSubmodule.sup_toSubmodule, hZD.sup_eq_top, LieSubmodule.top_toSubmodule]
    obtain ⟨w, hw, y, hy, hwy⟩ := Submodule.mem_sup.mp
      (show x ∈ Z.toSubmodule ⊔ D.toSubmodule by rw [htop]; trivial)
    have hyA : y ∈ A := by
      have h := A.sub_mem hx (hZA hw)
      rwa [← hwy, add_sub_cancel_left] at h
    exact Submodule.mem_sup.mpr ⟨w, hw, y, ⟨hy, hyA⟩, hwy⟩
  have hjrange : j.range = A.toSubmodule := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      exact (e (p x)).property
    · intro hu
      refine ⟨p.symm (e.symm ⟨u, hu⟩), ?_⟩
      change (e (p (p.symm (e.symm ⟨u, hu⟩))) : L) = u
      rw [p.apply_symm_apply, e.apply_symm_apply]
  have hkerChar (x : IntegralRootDatum.Realification Λ) :
      x ∈ IntegralRootDatum.rootKernel roots ↔ ∀ χ : R, realCharacterValue χ.val (p x) = 0 := by
    change (x ∈ ⨅ α : roots, (IntegralRootDatum.realRoot α.val).ker) ↔ _
    rw [Submodule.mem_iInf]
    constructor
    · intro h χ
      have hh : IntegralRootDatum.realRoot (a χ.val) x = 0 := h (rootEquiv χ)
      simpa [hre] using hh
    · intro h α
      obtain ⟨χ, rfl⟩ := rootEquiv.surjective α
      change IntegralRootDatum.realRoot (a χ.val) x = 0
      simpa [hre] using h χ
  have hker : (IntegralRootDatum.rootKernel roots).map j = Z.toSubmodule := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hu : j x ∈ A.toSubmodule := (e (p x)).property
      rw [← hsup'] at hu
      obtain ⟨w, hw, y, hy, hwy⟩ := Submodule.mem_sup.mp hu
      let wA : A := ⟨w, hZA hw⟩
      let yC : C := ⟨⟨y, hy.1⟩, hy.2⟩
      let yA : A := ⟨y, hy.2⟩
      have he : wA + yA = e (p x) := Subtype.ext hwy
      have hp' : p x = e.symm wA + e.symm yA := by rw [← map_add, he, e.symm_apply_apply]
      have huv (χ : R) : realCharacterValue χ.val (e.symm yA) = 0 := by
        have hh := (hkerChar x).1 hx χ
        rw [hp', map_add, hcenter χ _ (by simpa [wA] using hw), zero_add] at hh
        exact hh
      have hy0 : Specs.GeoEleven.C05.RealRootComparison.cartanPoint C 1 yC = 0 := by
        apply Module.eval_apply_injective ℂ
        rw [map_zero]
        apply LinearMap.ext_on d.roots_span
        intro β hβ
        obtain ⟨χ, hχ⟩ := r.surjective ⟨β, hβ⟩
        have hh := hroot χ yC
        rw [show (r χ).val = β from congrArg Subtype.val hχ] at hh
        change β (Specs.GeoEleven.C05.RealRootComparison.cartanPoint C 1 yC) =
          (τ : ℂ) * Complex.I * (realCharacterValue χ.val (e.symm yA) : ℂ) at hh
        rw [huv χ, Complex.ofReal_zero, mul_zero] at hh
        exact hh
      have hyz : y = 0 := by
        have hh := congrArg (fun b : H => (b : space D)) hy0
        change (1 : ℂ) ⊗ₜ[ℝ] (yC : D) = 0 at hh
        rw [← TensorProduct.tmul_zero (R := ℝ) (↥D) (1 : ℂ)] at hh
        exact congrArg Subtype.val (LieAlgebrasAndRepresentations.RealForms.one_tmul_injective hh)
      rw [← hwy, hyz, add_zero]
      exact hw
    · intro hu
      have huA : u ∈ A.toSubmodule := hZA hu
      have huj : u ∈ j.range := hjrange.symm ▸ huA
      obtain ⟨x, rfl⟩ := huj
      exact ⟨x, (hkerChar x).2 fun χ => hcenter χ (p x) hu, rfl⟩
  have hcomp : IsCompl (IntegralRootDatum.corootSpan coroots) (IntegralRootDatum.rootKernel roots) := by
    have hdisj' : Disjoint (D.toSubmodule ⊓ A.toSubmodule) Z.toSubmodule := by
      have hd : Disjoint Z.toSubmodule D.toSubmodule := by
        rw [disjoint_iff]
        simpa only [LieSubmodule.inf_toSubmodule, LieSubmodule.bot_toSubmodule] using
          congrArg LieSubmodule.toSubmodule (disjoint_iff.mp hZD.disjoint)
      exact hd.symm.mono_left inf_le_left
    refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · apply Submodule.map_injective_of_injective hj
      rw [Submodule.map_inf j hj, Submodule.map_bot, hspan, hker, disjoint_iff.mp hdisj']
    · apply Submodule.map_injective_of_injective hj
      rw [Submodule.map_sup, Submodule.map_top, hspan, hker, sup_comm, hsup', hjrange]
  letI : Finite R := hfin
  let datum : IntegralRootDatum Λ :=
    ⟨inferInstance, inferInstance, roots, coroots, Set.finite_coe_iff.mp
      (Finite.of_equiv R rootEquiv), pairing, hcomp, heuclidean⟩
  refine ⟨c, a, p, datum, r, hΛ, hp, hturn, fun χ => (ha χ).1, fun χ κ' => (hpair χ κ').1,
    rfl, ?_, hspan, hker, ?_⟩
  · intro χ
    refine ⟨hroot χ, ?_⟩
    change ofReal L (e ((pairing (rootEquiv χ)).val : U) : L) = _
    rw [hpairEq]
    exact hnormalized χ
  · intro n hn
    let adj := adjointEquiv (V := V) n
    have hAconj (m : G) (hm : m ∈ Subgroup.normalizer (T : Set G)) (x : L) (hx : x ∈ A) :
        Adjoint.adjointLinearValue (E := V) m x ∈ A := by
      change (Adjoint.adjointLinearValue (E := V) m x : L) ∈ (A : Set L)
      rw [hA]
      intro t
      have hx' : x ∈ ClosedDirections.directionsValue T := hA ▸ hx
      have ht := exponential_conjugate m (t • x)
      rw [map_smul] at ht
      rw [ht]
      exact ((Subgroup.mem_normalizer_iff.mp hm) _).1 (hx' t)
    let Aeq : A ≃ₗ[ℝ] A :=
      restrictEquiv adj.toLinearEquiv A.toSubmodule
        (fun x hx => hAconj n hn x hx)
        (fun x hx => hAconj n⁻¹ ((Subgroup.normalizer (T : Set G)).inv_mem hn) x hx)
    let F : U ≃ₗ[ℝ] U := (e.trans Aeq).trans e.symm
    have hF (x : U) : (e (F x) : L) = adj (e x : L) := by
      change (e (e.symm (Aeq (e x))) : L) = _
      rw [e.apply_symm_apply]
      rfl
    have hFi (x : U) : (e (F.symm x) : L) = adj.symm (e x : L) := by
      apply adj.injective
      change adj (e (F.symm x) : L) = adj (adj.symm (e x : L))
      rw [adj.apply_symm_apply, ← hF, F.apply_symm_apply]
    have hinc (x : U) :
        (Specs.GeoEleven.Exponential.expValue (G := T) x : G) =
          Specs.GeoEleven.Exponential.expValue (G := G) (e x : L) :=
      (GeoEleven.Exponential.map_exp T.subtype emb.1.1 x).trans
        (congrArg (Specs.GeoEleven.Exponential.expValue (G := G)) (he x).symm)
    have hexp (x : U) : (Specs.GeoEleven.Exponential.expValue (G := T) (F x) : G) =
        n * (Specs.GeoEleven.Exponential.expValue (G := T) x : G) * n⁻¹ := by
      rw [hinc, hF, hinc]
      exact exponential_conjugate n (e x : L)
    have hexpi (x : U) : (Specs.GeoEleven.Exponential.expValue (G := T) (F.symm x) : G) =
        n⁻¹ * (Specs.GeoEleven.Exponential.expValue (G := T) x : G) * n := by
      rw [hinc, hFi, hinc]
      change Specs.GeoEleven.Exponential.expValue (G := G)
        (Adjoint.adjointLinearValue (E := V) n⁻¹ (e x : L)) = _
      simpa only [inv_inv] using exponential_conjugate n⁻¹ (e x : L)
    have hΛF (x : U) (hx : x ∈ Λ) : F x ∈ Λ := by
      apply (hΛ _).2
      apply T.subtype_injective
      change (Specs.GeoEleven.Exponential.expValue (G := T) (F x) : G) = 1
      have hx' : (Specs.GeoEleven.Exponential.expValue (G := T) x : G) = 1 :=
        congrArg Subtype.val ((hΛ x).1 hx)
      rw [hexp, hx', mul_one, mul_inv_cancel]
    have hΛFi (x : U) (hx : x ∈ Λ) : F.symm x ∈ Λ := by
      apply (hΛ _).2
      apply T.subtype_injective
      change (Specs.GeoEleven.Exponential.expValue (G := T) (F.symm x) : G) = 1
      have hx' : (Specs.GeoEleven.Exponential.expValue (G := T) x : G) = 1 :=
        congrArg Subtype.val ((hΛ x).1 hx)
      rw [hexpi, hx', mul_one, inv_mul_cancel]
    let ℓ : Λ ≃ₗ[ℤ] Λ := restrictEquiv (F.restrictScalars ℤ) Λ hΛF hΛFi
    have hℓ (x : Λ) : p (IntegralRootDatum.toReal (ℓ x)) = F (p (IntegralRootDatum.toReal x)) := by
      change p (1 ⊗ₜ[ℤ] ℓ x) = F (p (1 ⊗ₜ[ℤ] x))
      rw [hp, hp, one_smul, one_smul]
      rfl
    let char (χ : SmoothCharacterValue U T) :=
      a.symm (IntegralRootDatum.transportRoot ℓ (a χ))
    have hchar := characterAction a p F ℓ hℓ hre
    have hcochar (κ' : SmoothCocharacterValue U T) (z' : Circle) :
        (cocharacterHomValue (E := U) (G := T) (c.symm (ℓ (c κ'))) z' : G) =
          n * (cocharacterHomValue (E := U) (G := T) κ' z' : G) * n⁻¹ := by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z'
      have hτ : τ ≠ 0 := by positivity
      let u := t / τ
      have ht : τ * u = t := by dsimp [u]; field_simp
      rw [← ht, hturn, hturn, c.apply_symm_apply]
      change (Specs.GeoEleven.Exponential.expValue (G := T) (u • F (c κ' : U)) : G) = _
      rw [← map_smul, hexp]
    have hExpSurj : Function.Surjective (fun x : U => Specs.GeoEleven.Exponential.expValue (G := T) x) := by
      obtain ⟨fT, hTexp, _, hTsurj, _⟩ := GeoEleven.C05.compactAbelian (E := U) (T := T)
      intro t
      obtain ⟨x, hx⟩ := hTsurj t
      exact ⟨x.toAdd, (hTexp x.toAdd).symm.trans hx⟩
    have hchareval (χ : SmoothCharacterValue U T) (t t' : T)
        (h : (t' : G) = n⁻¹ * (t : G) * n) :
        characterHomValue (char χ) t = characterHomValue χ t' := by
      obtain ⟨x, rfl⟩ := hExpSurj t
      have ht : t' = Specs.GeoEleven.Exponential.expValue (G := T) (F.symm x) :=
        T.subtype_injective (h.trans (hexpi x).symm)
      rw [ht, (GeoEleven.D02.PeriodNormalization.realCharacterFormula (char χ) x).1,
        (GeoEleven.D02.PeriodNormalization.realCharacterFormula χ (F.symm x)).1, hchar χ]
      rfl
    have hpairInv (χ : SmoothCharacterValue U T) (κ' : SmoothCocharacterValue U T) :
        characterPairingValue (E := U) (G := T) (char χ) (c.symm (ℓ (c κ'))) =
          characterPairingValue (E := U) (G := T) χ κ' := by
      rw [← (hpair (char χ) _).1, ← (hpair χ κ').1, c.apply_symm_apply]
      change a (a.symm (IntegralRootDatum.transportRoot ℓ (a χ))) (ℓ (c κ')) = _
      rw [a.apply_symm_apply]
      change a χ (ℓ.symm (ℓ (c κ'))) = _
      rw [ℓ.symm_apply_apply]
    let charEquiv : SmoothCharacterValue U T ≃+ SmoothCharacterValue U T :=
      (a.trans ℓ.symm.dualMap.toAddEquiv).trans a.symm
    have hzero : charEquiv 0 = 0 := map_zero _
    let adjℂ := Specs.GeoEleven.C05.ComplexLieBaseChange.mapEquiv adj
    have hinter (t t' : T) (heq : (t' : G) = n⁻¹ * (t : G) * n)
        (v : space L) : ρ t (adjℂ v) = adjℂ (ρ t' v) := by
      induction v using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | tmul w y =>
        change ρ t (w ⊗ₜ[ℝ] adj y) = adjℂ (ρ t' (w ⊗ₜ[ℝ] y))
        rw [hρ, hρ]
        change w ⊗ₜ[ℝ] (Adjoint.adjointLinearValue (E := V) (t : G) (adj y) : L) =
          w ⊗ₜ[ℝ] adj (Adjoint.adjointLinearValue (E := V) (t' : G) y)
        have hh : (t : G) * n = n * (t' : G) := by rw [heq]; group
        have h := congrArg (GeoEleven.adjointLinear (E := V)) hh
        rw [adjointLinear_mul, adjointLinear_mul] at h
        exact congrArg (fun x : L => w ⊗ₜ[ℝ] x) (DFunLike.congr_fun h y)
      | add x y hx hy => simp only [map_add, hx, hy]
    have hwt (χ : SmoothCharacterValue U T) (v : space L) (hv : v ∈ W χ) :
        adjℂ v ∈ W (char χ) := by
      intro t
      let t' : T := ⟨n⁻¹ * (t : G) * n,
        (Subgroup.mem_normalizer_iff''.mp hn _).1 t.property⟩
      have ht := (GeoEleven.mem_characterWeightSpace _ _ _).1 hv t'
      change ρ t' v = (characterHomValue χ t' : ℂ) • v at ht
      change ρ t (adjℂ v) = (characterHomValue (char χ) t : ℂ) • adjℂ v
      rw [hinter t t' rfl, ht, map_smul, hchareval χ t t' rfl]
    let charRoot (χ : R) : R := by
      refine ⟨char χ.val, ?_, ?_⟩
      · intro hc
        apply χ.property.1
        exact charEquiv.injective (hc.trans hzero.symm)
      · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot χ.property.2
        exact (Submodule.ne_bot_iff _).mpr ⟨adjℂ v, hwt χ.val v hv,
          fun h => hv0 (adjℂ.injective (h.trans (map_zero _).symm))⟩
    have hcharInj : Function.Injective charRoot := fun _ _ h =>
      Subtype.ext (charEquiv.injective (congrArg Subtype.val h))
    have hcharSurj := Finite.surjective_of_injective hcharInj
    have hRootMem (β : Module.Dual ℤ Λ) :
        IntegralRootDatum.transportRoot ℓ β ∈ roots ↔ β ∈ roots := by
      constructor
      · rintro ⟨χ, hχ, hh⟩
        obtain ⟨ψ, hψ⟩ := hcharSurj ⟨χ, hχ⟩
        have hh' : IntegralRootDatum.transportRoot ℓ (a ψ.val) =
            IntegralRootDatum.transportRoot ℓ β := by
          rw [← hh, ← show (charRoot ψ).val = χ from congrArg Subtype.val hψ]
          exact (a.apply_symm_apply _).symm
        exact ⟨ψ.val, ψ.property, ℓ.symm.dualMap.injective hh'⟩
      · rintro ⟨χ, hχ, rfl⟩
        exact ⟨(charRoot ⟨χ, hχ⟩).val, (charRoot ⟨χ, hχ⟩).property, a.apply_symm_apply _⟩
    have hD (u : L ≃ₗ⁅ℝ⁆ L) (x : L) (hx : x ∈ D) : u x ∈ D :=
      (LieIdeal.derivedSeries_map_le (f := u.toLieHom) 1) ((show u x ∈ D.map u.toLieHom from LieIdeal.mem_map hx))
    let adjD₀ := restrictEquiv adj.toLinearEquiv D.toSubmodule
      (hD adj) (hD adj.symm)
    let adjD : D ≃ₗ⁅ℝ⁆ D :=
      { adjD₀ with map_lie' := fun {x y} => Subtype.ext (adj.map_lie x y) }
    let adjDℂ := Specs.GeoEleven.C05.ComplexLieBaseChange.mapEquiv adjD
    have hC (x : D) (hx : x ∈ C) : adjD x ∈ C := hAconj n hn x hx
    have hCi (x : D) (hx : x ∈ C) : adjD.symm x ∈ C :=
      hAconj n⁻¹ ((Subgroup.normalizer (T : Set G)).inv_mem hn) x hx
    let adjC := restrictEquiv adjD.toLinearEquiv C.toSubmodule hC hCi
    let adjCℂ := adjC.baseChange ℝ ℂ C C
    have hStable (x : space C) :
        adjDℂ (map C.incl x) = map C.incl (adjCℂ x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul w y => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    have hH (x : space D) (hx : x ∈ H) : adjDℂ x ∈ H := by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨adjCℂ y, (hStable y).symm⟩
    have hHi (x : space D) (hx : x ∈ H) : adjDℂ.symm x ∈ H := by
      obtain ⟨y, rfl⟩ := hx
      refine ⟨adjCℂ.symm y, adjDℂ.injective ?_⟩
      change adjDℂ (map C.incl (adjCℂ.symm y)) = adjDℂ (adjDℂ.symm (map C.incl y))
      rw [hStable, adjCℂ.apply_symm_apply, adjDℂ.apply_symm_apply]
    let adjH := restrictEquiv adjDℂ.toLinearEquiv H.toSubmodule hH hHi
    have hAmbient (v : space D) :
        adjℂ (map D.incl v) = map D.incl (adjDℂ v) := by
      induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul w y => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    have hAlgebraRoot (χ : R) :
        (r (charRoot χ)).val = adjH.symm.dualMap (r χ).val := by
      let Vχ := Specs.LieAlgebrasAndRepresentations.RootDecomposition.rootSpace_value H (r χ).val
      let Vψ := Specs.LieAlgebrasAndRepresentations.RootDecomposition.rootSpace_value H
        (r (charRoot χ)).val
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (r χ).property.2
      have hvW : map D.incl v ∈ W χ.val := by
        have hW : Vχ.map (map D.incl).toLinearMap = W χ.val := hw χ
        rw [← hW]
        exact ⟨v, hv, rfl⟩
      have hvT : map D.incl (adjDℂ v) ∈ W (charRoot χ).val := by
        rw [← hAmbient]
        exact hwt χ.val _ hvW
      have hvψ : adjDℂ v ∈ Vψ := by
        have hvT' : map D.incl (adjDℂ v) ∈ Vψ.map (map D.incl).toLinearMap :=
          (hw (charRoot χ)).symm ▸ hvT
        obtain ⟨w, hw', he⟩ := hvT'
        rwa [← scalarExtension_injective D.incl Subtype.val_injective he]
      apply LinearMap.ext
      intro x
      have hx := (LieAlgebrasAndRepresentations.mem_rootSpace H (r χ).val v).mp hv
        (adjH.symm x)
      have hψ := (LieAlgebrasAndRepresentations.mem_rootSpace H (r (charRoot χ)).val
        (adjDℂ v)).mp hvψ x
      have h := congrArg adjDℂ hx
      rw [adjDℂ.map_lie, map_smul] at h
      have he' : adjDℂ (adjH.symm x : H) = (x : space D) :=
        congrArg Subtype.val (adjH.apply_symm_apply x)
      rw [he', hψ] at h
      have hnz : adjDℂ v ≠ 0 := by
        intro he
        exact hv0 (adjDℂ.injective (he.trans (map_zero adjDℂ).symm))
      exact (smul_left_injective ℂ hnz) h
    have hMapK (χ : R) : ℓ (k χ) = k (charRoot χ) := by
      apply Subtype.ext
      apply e.injective
      apply Subtype.ext
      apply LieAlgebrasAndRepresentations.RealForms.one_tmul_injective
      change ofReal L (e (F (k χ : U)) : L) = ofReal L (e (k (charRoot χ) : U) : L)
      have hCoroot : adjH (algCoroot χ) = algCoroot (charRoot χ) := by
        rw [show algCoroot (charRoot χ) = coroot_value H (adjH.symm.dualMap (r χ).val) by
          change coroot_value H (r (charRoot χ)).val = _
          rw [hAlgebraRoot χ]]
        exact killingCoroot_invariant hss H hmax adjDℂ adjH (fun _ => rfl) _
      rw [hF]
      change adjℂ (ofReal L (e (k χ : U) : L)) = _
      rw [hnormalized χ, hnormalized (charRoot χ), map_smul, hAmbient]
      exact congrArg (fun x : H => ((τ : ℂ) * Complex.I) • map D.incl (x : space D)) hCoroot
    let iso : IntegralRootDatum.Iso datum datum :=
      { latticeEquiv := ℓ
        root_mem_iff := hRootMem
        map_coroot := by
          intro β
          obtain ⟨χ, rfl⟩ := rootEquiv.surjective β
          have hh : (⟨IntegralRootDatum.transportRoot ℓ (a χ.val),
              (hRootMem _).2 (rootEquiv χ).property⟩ : roots) = rootEquiv (charRoot χ) :=
            Subtype.ext (a.apply_symm_apply _).symm
          change ℓ (pairing (rootEquiv χ)).val =
            (pairing ⟨IntegralRootDatum.transportRoot ℓ (a χ.val), _⟩).val
          rw [hh, hpairEq, hpairEq, hMapK] }
    exact ⟨iso, hcochar, hchareval, hpairInv⟩

end

end GeoEleven.C05.CompactRootDatum
