import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NaturalGeodesics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveLeviCivita
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GeodesicBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential

open Function Set
open scoped ContDiff Manifold

set_option linter.overlappingInstances false

namespace GeoEleven.NaturalGeodesics

open Specs.GeoEleven.NaturalGeodesics Specs.GeoEleven.ReductiveDefs
  Specs.GeoEleven.NomizuConstruction Specs.GeoEleven.AffineDefs
  Specs.GeoEleven.GeodesicDefs Specs.GeoEleven.GeodesicBasic

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {H : Subgroup G} (P : ReductivePresentationValue (E := E) H)

local notation "GI" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra GI G

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem halfBracket_of_naturallyReductive
    (b : LinearMap.BilinForm ℝ P.m) (hn : IsNaturallyReductiveValue P b)
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m)
    (hα : ∀ x y z, 2 * b (α x y) z =
      b (bracketMValue P x y) z - b (bracketMValue P y z) x + b (bracketMValue P z x) y)
    (x y : P.m) : α x y = (1 / 2 : ℝ) • bracketMValue P x y := by
  have hneg (a d : P.m) : bracketMValue P a d = -bracketMValue P d a := by
    unfold bracketMValue
    have hbr : ⁅(a : 𝔤), (d : 𝔤)⁆ = -⁅(d : 𝔤), (a : 𝔤)⁆ := by
      simp only [GroupLieAlgebra.bracket_def]
      exact VectorField.mlieBracket_swap_apply
    rw [hbr, map_neg]
  have hcyc (a d z : P.m) : b (bracketMValue P d z) a = b (bracketMValue P a d) z := by
    have h := hn.2 d z a
    rw [hneg d a, map_neg, hn.1.1.eq z (bracketMValue P a d)] at h
    linarith only [h]
  have hpair (z : P.m) : b (α x y) z = b ((1 / 2 : ℝ) • bracketMValue P x y) z := by
    have h := hα x y z
    rw [hcyc y z x, hcyc x y z] at h
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    linarith only [h]
  by_contra hne
  let d := α x y - (1 / 2 : ℝ) • bracketMValue P x y
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hz : b d d = 0 := by
    change b (α x y - (1 / 2 : ℝ) • bracketMValue P x y) d = 0
    rw [b.map_sub, LinearMap.sub_apply, hpair, sub_self]
  exact (ne_of_gt (hn.1.2.1 d hd)) hz

section Quotient

variable {B : Submodule ℝ E} [ChartedSpace B (G ⧸ H)]
  [IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H)] [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]

local notation "J" => 𝓘(ℝ, B)
local notation "π" => (QuotientGroup.mk : G → G ⧸ H)
local notation "o" => (π (1 : G))
local notation "TM" => TangentBundle J (G ⧸ H)

private theorem maximal_exponential
    (hp : SmoothSubmersion GI J π)
    (hs : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) J)
    (hb : ∀ g : G, Bijective
      ((frameValue (E := E) (H := H) (B := B) g).toLinearMap.comp P.m.subtype))
    (e : P.m ≃ₗ[ℝ] TangentSpace J o)
    (he : ∀ x : P.m, e x = mfderiv GI J π (1 : G) x.val)
    (C : AffineConnectionValue (M := G ⧸ H) J)
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) (hr : RealizesValue P α hs hb C)
    (x : P.m) (hx : α x x = 0) :
    ∃ K : D13Unified.OpenTimeInterval, K.carrier = univ ∧
      IsMaximalThroughValue C ⟨o, e x⟩ K (fun t =>
        let a := Exponential.exp (t • x.val)
        ⟨π a, frameValue (E := E) (H := H) (B := B) a x.val⟩) := by
  let γ := Exponential.gamma x.val
  let w (a : G) : TangentSpace GI a :=
    mfderiv GI GI (Specs.GeoEleven.LieGroups.leftTranslationValue a) 1 x.val
  let F (a : G) : TM := ⟨π a, frameValue (E := E) (H := H) (B := B) a x.val⟩
  let q : ℝ → TM := F ∘ γ
  have hγ := Exponential.gamma_hasInitialVelocity x.val
  have hdiff := hγ.1.mdifferentiable (by simp)
  have hvel (t : ℝ) :
      mfderiv 𝓘(ℝ) GI γ t ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1) = w (γ t) := by
    have h := OneParameter.homomorphism_integralCurve x.val γ hγ t
    rw [h.mfderiv]
    change (1 : ℝ) • w (γ t) = w (γ t)
    exact one_smul _ _
  have hinit : q 0 = ⟨o, e x⟩ := by
    change F (γ 0) = _
    have hγ0 : γ 0 = 1 := hγ.2.1
    rw [hγ0]
    refine congrArg (fun v : TangentSpace J o => (⟨o, v⟩ : TM)) ?_
    change frameValue (E := E) (H := H) (B := B) (1 : G) x.val = e x
    rw [he]
    unfold frameValue
    rw [show Specs.GeoEleven.LieGroups.leftTranslationValue (1 : G) = id from funext one_mul,
      mfderiv_id]
    rfl
  have hgeo : IsGeodesicOnValue C (fun t => (q t).proj) (fun t => (q t).2) univ := by
    constructor
    · intro t _
      have hπ := hp.1.mdifferentiable (by simp) (γ t)
      have hcomp : MDifferentiableAt 𝓘(ℝ) J (π ∘ γ) t := hπ.comp t (hdiff t)
      refine ⟨mfderiv 𝓘(ℝ) J (π ∘ γ) t, hcomp.hasMFDerivAt.hasMFDerivWithinAt, ?_⟩
      rw [mfderiv_comp_apply t hπ (hdiff t), hvel t]
      rfl
    · intro t _
      have hm : Specs.GeoEleven.MaurerForm.maurerFormValue (E := E) (γ t) (fun _ => w (γ t)) =
          x.val := (maurerForm_leftFrame (γ t)).1 x.val
      have hH : projHValue P x.val = 0 := Submodule.projectionOnto_apply_right P.isCompl x
      have hM : projMValue P x.val = x := Submodule.projectionOnto_apply_left P.isCompl.symm x
      have hconst : deriv (fun _ : ℝ => (show E from x.val)) t = 0 := deriv_const t _
      have had : (Specs.GeoEleven.InfinitesimalAdjoint.adValue (E := E) (G := G) 0) x.val = 0 := by
        have hzero : mulInvariantVectorField (I := GI) (0 : 𝔤) = 0 := by
          funext a
          exact (mfderiv GI GI (a * ·) 1).map_zero
        change ⁅(0 : 𝔤), (x.val : 𝔤)⁆ = 0
        rw [GroupLieAlgebra.bracket_def, hzero, VectorField.mlieBracket_zero_left]
        rfl
      have hc : curveValue P α γ (fun _ => x) t = 0 := by
        simp only [curveValue, correctionValue, hvel, hm, hH, hM, hx, hconst, had,
          Submodule.coe_zero]
        change (0 : E) + (0 + 0) = 0
        simp
      have hD := hr.2.2 γ (fun _ => x) t (hdiff t) (differentiableAt_const _)
      rw [hc, map_zero] at hD
      exact hD
  let K : D13Unified.OpenTimeInterval :=
    ⟨⟨univ, univ_nonempty, ordConnected_univ⟩, isOpen_univ⟩
  obtain ⟨family, hfamily, _⟩ := GeoEleven.GeodesicBasic.family_exists C
  let initial : TM := ⟨o, e x⟩
  have hmax := hfamily initial
  obtain ⟨_, hEq⟩ := hmax.2.2.2 K q (mem_univ _) hinit hgeo
  have hqMax : IsMaximalThroughValue C initial K q := by
    refine ⟨mem_univ _, hinit, hgeo, ?_⟩
    intro L r h0 hi hr
    obtain ⟨_, hEqR⟩ := hmax.2.2.2 L r h0 hi hr
    exact ⟨subset_univ _, fun t ht => (hEq (mem_univ t)).symm.trans (hEqR ht)⟩
  have hqExp : q = fun t =>
      let a := Exponential.exp (t • x.val)
      (⟨π a, frameValue (E := E) (H := H) (B := B) a x.val⟩ : TM) := by
    funext t
    change F (γ t) = F (Exponential.exp (t • x.val))
    exact congrArg F (Exponential.gamma_eq_exp_smul x.val t)
  exact ⟨K, rfl, hqExp ▸ hqMax⟩

end Quotient

theorem naturalGeodesics : naturalGeodesicsType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H P
  obtain ⟨t, s, B, c, m, hp, hs, hb, e, he, hLC⟩ := ReductiveLeviCivita.reductiveLeviCivita H P
  letI := t
  letI := s
  letI := c
  letI := m
  refine ⟨t, s, B, c, m, hp, hs, hb, e, he, ?_⟩
  intro b hbform
  obtain ⟨g, C, α, hg, hC, hEquiv, hr, hFormula⟩ := hLC b hbform
  refine ⟨g, C, α, hg, hC, hEquiv, hr, hFormula, ?_⟩
  intro hn
  have hhalf := halfBracket_of_naturallyReductive P b hn α hFormula
  refine ⟨hhalf, fun x => maximal_exponential P hp hs hb e he C α hr x ?_⟩
  rw [hhalf]
  simp [bracketMValue, GroupLieAlgebra.bracket_def]

end GeoEleven.NaturalGeodesics
