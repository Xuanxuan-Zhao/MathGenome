import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SingularWeylOrbits
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanDoubleCosets

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ChamberFundamental
open scoped ContDiff Manifold
open DoubleCoset Set

namespace GeoEleven.D01.CartanDoubleCosets

open Specs.GeoEleven
open Specs.GeoEleven.D01
open Specs.GeoEleven.D01.CartanDoubleCosets
open private mem_cartan from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SingularWeylOrbits
open CartanData AutomorphismLie RestrictedRootDefs RestrictedWeyl
open GeoEleven.D01.MirrorChambers

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

universe u v

private theorem exp_conjugate {E : Type u} {G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (k : G) (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
    Exponential.expValue (E := E) (G := G) (Adjoint.adjointLinearValue (E := E) k X) =
      k * Exponential.expValue (E := E) (G := G) X * k⁻¹ := by
  let f := (MulAut.conj k).toMonoidHom
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f : G → G) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have h := GeoEleven.Exponential.map_exp (E := E) (F := E) f hf X
  change _ = Exponential.expValue (E := E) (G := G)
    (GeoEleven.groupHomDifferential (E := E) (F := E) f X) at h
  rw [GeoEleven.groupHomDifferential_apply] at h
  exact h.symm

theorem cartanDoubleCosets_conditional
    (fundamental : ChamberFundamental.chamberFundamentalType.{u,v}) :
    cartanDoubleCosetsType.{u,v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro d hc A hA
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let K := cartanSubgroupValue d A
  let P := pValue L d
  let exp := Exponential.expValue (E := E) (G := G)
  let D := fun g : G => doubleCoset g (K : Set G) K
  obtain ⟨A', hA', hpolar⟩ := GeoEleven.D01.CartanPolar.cartanPolar (E := E) (G := G) d hc
  have hAA : A' = A := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    exact DFunLike.ext _ _ fun X => (hA' g X).trans (hA g X).symm
  subst A'
  obtain ⟨_, _, _, hpreserve, T, hT, c, m, l, _, _, ⟨e, he, _⟩, _⟩ := hpolar
  -- Only the underlying polar bijection is needed for the double-coset argument.
  let e' : K × P ≃ G := e.toEquiv
  have he' (k : K) (X : P) : e' (k, X) = (k : G) * exp X.val := he k X
  have hact (k : K) (X : L) :
      cartanActionValue d A k X = Adjoint.adjointLinearValue (E := E) (k : G) X :=
    hA k X
  have hExp (k : K) (X : L) :
      exp (cartanActionValue d A k X) = (k : G) * exp X * (k : G)⁻¹ := by
    rw [hact]
    exact exp_conjugate (E := E) (G := G) (k : G) X
  have hdouble (X Y : P) :
      exp Y.val ∈ D (exp X.val) ↔ ∃ k : K, cartanActionValue d A k X.val = Y.val := by
    constructor
    · intro h
      obtain ⟨k₁, hk₁, k₂, hk₂, hmul⟩ := mem_doubleCoset.mp h
      let k : K := ⟨k₂, hk₂⟩
      let Z : P := ⟨cartanActionValue d A k⁻¹ X.val,
        (hpreserve k⁻¹ X.val).2.mpr X.property⟩
      have hpair : e' (1, Y) = e' ((⟨k₁, hk₁⟩ : K) * k, Z) := by
        rw [he', he']
        change 1 * exp Y.val = (k₁ * k₂) * exp (cartanActionValue d A k⁻¹ X.val)
        rw [one_mul, hmul, hExp]
        change k₁ * exp X.val * k₂ = (k₁ * k₂) * (k₂⁻¹ * exp X.val * (k₂⁻¹)⁻¹)
        simp [mul_assoc]
      exact ⟨k⁻¹, congrArg (fun p : K × P => p.2.val) (e'.injective hpair).symm⟩
    · rintro ⟨k, hk⟩
      exact mem_doubleCoset.mpr ⟨k, k.property, k⁻¹, (k⁻¹ : K).property,
        (congrArg exp hk.symm).trans (hExp k X.val)⟩
  have hpolarSurj (g : G) : ∃ (k : K) (X : P), g = (k : G) * exp X.val := by
    obtain ⟨⟨k, X⟩, h⟩ := e'.surjective g
    exact ⟨k, X, h.symm.trans (he' k X)⟩
  refine ⟨hdouble, ?_, ?_⟩
  · intro hp
    apply (Subgroup.eq_top_iff' K).mpr
    intro g
    obtain ⟨k, X, rfl⟩ := hpolarSurj g
    have hX : X.val = 0 := (Submodule.mem_bot ℝ).mp (hp ▸ X.property)
    rw [hX, show exp 0 = 1 from GeoEleven.Exponential.exp_zero, mul_one]
    exact k.property
  · intro a ha
    let p (X : a) : P := ⟨X.val, ha.1 X.property⟩
    have hW (X Y : a) :
        exp Y.val ∈ D (exp X.val) ↔
          ∃ w : WeylGroupValue (cartanActionValue d A) a,
            actionValue (cartanActionValue d A) a w X = Y :=
      (hdouble (p X) (p Y)).trans
        (GeoEleven.D01.SingularWeylOrbits.orbit_equivalence (E := E) (G := G)
          d hc A hA a ha X Y)
    have hmeet (g : G) : ∃ Y : a, D (exp Y.val) = D g := by
      obtain ⟨k₀, X, h₀⟩ := hpolarSurj g
      have h₀mem : g ∈ D (exp X.val) := mem_doubleCoset.mpr
        ⟨k₀, k₀.property, 1, K.one_mem, by simpa only [mul_one] using h₀⟩
      obtain ⟨k, hk, hY⟩ := GeoEleven.D01.CartanConjugacy.element_conjugacy
        (E := E) (G := G) d hc a ha X.val X.property
      let Y : a := ⟨Specs.GeoEleven.D01.CartanConjugacy.adjointMap (E := E) k X.val, hY⟩
      have hkK : k ∈ K := by
        letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
        exact (mem_cartan d A hA k).mpr hk
      have hYmem : exp Y.val ∈ D (exp X.val) :=
        (hdouble X (p Y)).mpr ⟨⟨k, hkK⟩, hact ⟨k, hkK⟩ X.val⟩
      exact ⟨Y, (doubleCoset_eq_of_mem hYmem).trans (doubleCoset_eq_of_mem h₀mem).symm⟩
    have hfund := fundamental (E := E) (G := G) d hc A hA a ha
    letI := CartanData.normedAddCommGroup d
    letI := CartanData.innerProductSpace d
    let regular := regularSet (fun χ : restrictedRootsValue L a => χ.val)
    intro x hx
    let C := closure (connectedComponentIn regular x)
    let expA := fun H : a => exp H.val
    constructor
    · intro g
      obtain ⟨Y, hY⟩ := hmeet g
      obtain ⟨H, ⟨hHC, hHW⟩, huniq⟩ := hfund x hx Y
      have hH : expA H ∈ D g := hY ▸ (hW Y H).mpr hHW
      have heq (J : a) (hJC : J ∈ C) (hJ : expA J ∈ D g) : J = H :=
        huniq J ⟨hJC, (hW Y J).mp (hY.symm ▸ hJ)⟩
      constructor
      · refine ⟨expA H, ⟨hH, ⟨H, hHC, rfl⟩⟩, ?_⟩
        rintro q ⟨hq, J, hJC, rfl⟩
        exact congrArg expA (heq J hJC hq)
      · refine ⟨H, ⟨hHC, ?_⟩, ?_⟩
        · have hcoset : D (expA H) = D g := doubleCoset_eq_of_mem hH
          have hg : g ∈ D (expA H) := hcoset.symm ▸ mem_doubleCoset_self K K g
          obtain ⟨k₁, hk₁, k₂, hk₂, hmul⟩ := mem_doubleCoset.mp hg
          exact ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, hmul⟩
        · rintro J ⟨hJC, k₁, k₂, hmul⟩
          have hg : g ∈ D (expA J) :=
            mem_doubleCoset.mpr ⟨k₁, k₁.property, k₂, k₂.property, hmul⟩
          have hcoset : D g = D (expA J) := doubleCoset_eq_of_mem hg
          exact heq J hJC (hcoset.symm ▸ mem_doubleCoset_self K K (expA J))
    · intro hp
      have hz (J : a) : J = 0 :=
        Subtype.ext ((Submodule.mem_bot ℝ).mp (hp ▸ (p J).property))
      ext J
      rw [hz J]
      exact iff_of_true (hz x ▸ subset_closure (mem_connectedComponentIn hx)) (by simp)

end GeoEleven.D01.CartanDoubleCosets

universe v8_closure_9744d110f88ea500_u0 v8_closure_9744d110f88ea500_u1
theorem _root_.«GeoEleven».«D01».«CartanDoubleCosets».«cartanDoubleCosets» : _root_.«Specs».«GeoEleven».«D01».«CartanDoubleCosets».«cartanDoubleCosetsType».{v8_closure_9744d110f88ea500_u0, v8_closure_9744d110f88ea500_u1} :=
  @_root_.«GeoEleven».«D01».«CartanDoubleCosets».«cartanDoubleCosets_conditional».{v8_closure_9744d110f88ea500_u0, v8_closure_9744d110f88ea500_u1} (@_root_.«GeoEleven».«D01».«ChamberFundamental».«chamberFundamental».{v8_closure_9744d110f88ea500_u0, v8_closure_9744d110f88ea500_u1})
