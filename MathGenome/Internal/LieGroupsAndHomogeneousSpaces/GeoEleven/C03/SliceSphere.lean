import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SliceSphere
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Slice
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.CompactSubconjugacy
import Batteries.Tactic.OpenPrivate

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace GeoEleven.SliceSphere

open Specs.GeoEleven Specs.GeoEleven.SliceSphere SmoothActions OrbitTypes

private noncomputable def quotientHomeomorph
    {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f : A → B} {g : A → C} (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (he : ∀ a b, f a = f b ↔ g a = g b) :
    {e : B ≃ₜ C // ∀ a, e (f a) = g a} := by
  let F : B → C := g ∘ surjInv hf.surjective
  let G : C → B := f ∘ surjInv hg.surjective
  have hF (a : A) : F (f a) = g a :=
    (he _ _).mp (surjInv_eq hf.surjective _)
  have hG (a : A) : G (g a) = f a :=
    (he _ _).mpr (surjInv_eq hg.surjective _)
  refine ⟨⟨⟨F, G, ?_, ?_⟩, ?_, ?_⟩, hF⟩
  · intro b
    obtain ⟨a, rfl⟩ := hf.surjective b
    change G (F (f a)) = f a
    rw [hF, hG]
  · intro c
    obtain ⟨a, rfl⟩ := hg.surjective c
    change F (G (g a)) = g a
    rw [hG, hF]
  · exact hf.continuous_iff.mpr (by simpa only [show F ∘ f = g from funext hF] using hg.continuous)
  · exact hg.continuous_iff.mpr (by simpa only [show G ∘ g = f from funext hG] using hf.continuous)

private noncomputable def quotientOpenEmbedding
    {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f : A → B} {g : A → C} (hf : IsQuotientMap f)
    (hc : Continuous g) (ho : IsOpenMap g)
    (he : ∀ a b, f a = f b ↔ g a = g b) :
    {e : B → C // IsOpenEmbedding e ∧ ∀ a, e (f a) = g a} := by
  let e : B → C := g ∘ surjInv hf.surjective
  have h (a : A) : e (f a) = g a := (he _ _).mp (surjInv_eq hf.surjective _)
  refine ⟨e, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_, h⟩
  · exact hf.continuous_iff.mpr (by simpa only [show e ∘ f = g from funext h] using hc)
  · intro b b'
    obtain ⟨a, rfl⟩ := hf.surjective b
    obtain ⟨a', rfl⟩ := hf.surjective b'
    intro hh
    exact (he a a').mpr ((h a).symm.trans (hh.trans (h a')))
  · intro S hS
    have eq : e '' S = g '' (f ⁻¹' S) := by
      calc
        e '' S = e '' (f '' (f ⁻¹' S)) := by rw [hf.surjective.image_preimage]
        _ = g '' (f ⁻¹' S) := by rw [← image_comp, show e ∘ f = g from funext h]
    rw [eq]
    exact ho _ (hS.preimage hf.continuous)

private theorem orbitProjection_eq_iff {H X : Type*} [Group H] [MulAction H X] (x y : X) :
    leftOrbitProjectionValue (G := H) x = leftOrbitProjectionValue (G := H) y ↔
      ∃ h : H, h • y = x :=
  Quotient.eq''.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

section Polar

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℝ}

private theorem norm_radialBallPoint (t : Radius r) (u : UnitSphere X) :
    ‖(radialBallPoint t u).val‖ = t.val := by
  have hu : ‖u.val‖ = 1 := by simpa using u.property
  simp [radialBallPoint, norm_smul, abs_of_nonneg t.property.1, hu]

private theorem norm_polarBallPoint (t : PositiveRadius r) (u : UnitSphere X) :
    ‖(polarBallPoint t u).val‖ = t.val :=
  norm_radialBallPoint ⟨t.val, t.property.1.le, t.property.2⟩ u

private noncomputable def direction (v : X) (hv : v ≠ 0) : UnitSphere X :=
  ⟨‖v‖⁻¹ • v, by simpa using norm_smul_inv_norm (𝕜 := ℝ) hv⟩

private theorem norm_smul_direction (v : X) (hv : v ≠ 0) :
    ‖v‖ • (direction v hv).val = v := by
  simp [direction, smul_smul, norm_ne_zero_iff.mpr hv]

private noncomputable def polarHomeomorph : PositiveRadius r × UnitSphere X ≃ₜ PuncturedBall X r where
  toFun p := polarBallPoint p.1 p.2
  invFun v := (⟨‖v.val‖, v.property⟩, direction v.val (norm_pos_iff.mp v.property.1))
  left_inv := by
    rintro ⟨t, u⟩
    apply Prod.ext
    · exact Subtype.ext (norm_polarBallPoint t u)
    · apply Subtype.ext
      change ‖(polarBallPoint t u).val‖⁻¹ • (t.val • u.val) = u.val
      rw [norm_polarBallPoint, smul_smul, inv_mul_cancel₀ t.property.1.ne', one_smul]
  right_inv v := Subtype.ext (norm_smul_direction v.val (norm_pos_iff.mp v.property.1))
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_fst |>.smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    have hn : Continuous (fun v : PuncturedBall X r => ‖v.val‖) := continuous_subtype_val.norm
    refine (hn.subtype_mk _).prodMk ((?_: Continuous fun v : PuncturedBall X r => ‖v.val‖⁻¹ • v.val).subtype_mk _)
    exact (hn.inv₀ fun v => v.property.1.ne').smul continuous_subtype_val

private theorem radialBallPoint_isQuotientMap [FiniteDimensional ℝ X] [Nontrivial X] (hr : 0 < r) :
    IsQuotientMap (fun p : Radius r × UnitSphere X => radialBallPoint p.1 p.2) := by
  letI : ProperSpace X := FiniteDimensional.proper ℝ X
  letI : CompactSpace (UnitSphere X) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let radius (w : OpenBall X r) : Radius r :=
    ⟨‖w.val‖, norm_nonneg _, by simpa only [Metric.mem_ball, dist_zero_right] using w.property⟩
  have hrad : Continuous radius := continuous_subtype_val.norm.subtype_mk _
  refine IsClosedMap.isQuotientMap ?_ ((continuous_subtype_val.comp continuous_fst |>.smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _) ?_
  · intro C hC
    let D : Set (OpenBall X r × UnitSphere X) :=
      (fun p => (radius p.1, p.2)) ⁻¹' C ∩
        {p | p.1.val = ‖p.1.val‖ • p.2.val}
    have hD : IsClosed D :=
      (hC.preimage ((hrad.comp continuous_fst).prodMk continuous_snd)).inter
        (isClosed_eq (continuous_subtype_val.comp continuous_fst)
          ((continuous_subtype_val.comp continuous_fst).norm.smul
            (continuous_subtype_val.comp continuous_snd)))
    have he : (fun p : Radius r × UnitSphere X => radialBallPoint p.1 p.2) '' C =
        Prod.fst '' D := by
      ext w
      constructor
      · rintro ⟨⟨t, u⟩, htu, rfl⟩
        have ht : radius (radialBallPoint t u) = t := Subtype.ext (norm_radialBallPoint t u)
        exact ⟨(radialBallPoint t u, u), ⟨by simpa only [Set.mem_preimage, ht] using htu,
          by simp only [mem_ofPred_eq, norm_radialBallPoint]; rfl⟩, rfl⟩
      · rintro ⟨⟨w, u⟩, ⟨hmem, heq⟩, rfl⟩
        exact ⟨(radius w, u), hmem, Subtype.ext heq.symm⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ hD
  · intro w
    by_cases hw : w.val = 0
    · obtain ⟨v, hv⟩ := exists_ne (0 : X)
      exact ⟨(⟨0, le_rfl, hr⟩, direction v hv), Subtype.ext (by simpa [radialBallPoint] using hw.symm)⟩
    · exact ⟨(radius w, direction w.val hw), Subtype.ext (norm_smul_direction w.val hw)⟩

end Polar

/-- Polar coordinates descend through the sphere action, with the entire zero
fiber collapsed in the unpunctured ball. -/
theorem radialQuotients : radialQuotientsType := by
  intro H X _ _ _ _ _ ρ hi r hr
  letI := restrictedAction ρ (Metric.sphere (0 : X) 1) (by intro h v; simp [hi])
  letI := restrictedAction ρ (Metric.ball (0 : X) r) (by
    intro h v; simp [Metric.mem_ball, dist_zero_right, hi])
  letI := restrictedAction ρ {w : X | 0 < ‖w‖ ∧ ‖w‖ < r} (by intro h v; simp [hi])
  let qs := leftOrbitProjectionValue (G := H) (M := UnitSphere X)
  let qb := leftOrbitProjectionValue (G := H) (M := OpenBall X r)
  let qp := leftOrbitProjectionValue (G := H) (M := PuncturedBall X r)
  have hs : IsOpenQuotientMap qs := by
    letI : ContinuousConstSMul H (UnitSphere X) :=
      ⟨fun h => ((ρ h).toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
    exact MulAction.isOpenQuotientMap_quotientMk
  have hqbOpen : IsOpenQuotientMap qb := by
    letI : ContinuousConstSMul H (OpenBall X r) :=
      ⟨fun h => ((ρ h).toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
    exact MulAction.isOpenQuotientMap_quotientMk
  have hqb := hqbOpen.isQuotientMap
  have hqp : IsQuotientMap qp := isQuotientMap_quotient_mk'
  have hp : IsQuotientMap (fun p : PositiveRadius r × UnitSphere X => (p.1, qs p.2)) :=
    (IsOpenQuotientMap.id.prodMap hs).isQuotientMap
  have hc : IsQuotientMap (fun p : Radius r × UnitSphere X => radialPoint r p.1 (qs p.2)) :=
    isQuotientMap_quotient_mk'.comp (IsOpenQuotientMap.id.prodMap hs).isQuotientMap
  have hrp : IsQuotientMap (fun p : PositiveRadius r × UnitSphere X => qp (polarBallPoint p.1 p.2)) :=
    hqp.comp (polarHomeomorph (X := X) (r := r)).isQuotientMap
  have hrc : IsQuotientMap (fun p : Radius r × UnitSphere X => qb (radialBallPoint p.1 p.2)) :=
    hqb.comp (radialBallPoint_isQuotientMap hr)
  have hcompare (t t' : ℝ) (u u' : UnitSphere X) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
      (t = t' ∧ (t = 0 ∨ qs u = qs u')) ↔ ∃ h : H, t' • ρ h u'.val = t • u.val := by
    constructor
    · rintro ⟨rfl, hz | hd⟩
      · exact ⟨1, by simp [hz]⟩
      · obtain ⟨h, hh⟩ := (orbitProjection_eq_iff _ _).mp hd
        exact ⟨h, congrArg (fun v : UnitSphere X => t • v.val) hh⟩
    · rintro ⟨h, hh⟩
      have hnu : ‖u.val‖ = 1 := by simpa using u.property
      have hnu' : ‖u'.val‖ = 1 := by simpa using u'.property
      have htEq : t' = t := by
        simpa only [norm_smul, hi, hnu, hnu', Real.norm_eq_abs, abs_of_nonneg ht,
          abs_of_nonneg ht', mul_one] using congrArg norm hh
      subst t'
      refine ⟨rfl, or_iff_not_imp_left.mpr fun hn => ?_⟩
      apply (orbitProjection_eq_iff _ _).mpr
      refine ⟨h, Subtype.ext ?_⟩
      change ρ h u'.val = u.val
      exact (smul_right_inj hn).mp hh
  let p := quotientHomeomorph hp hrp (by
    rintro ⟨t, u⟩ ⟨t', u'⟩
    change (t, qs u) = (t', qs u') ↔ qp (polarBallPoint t u) = qp (polarBallPoint t' u')
    rw [Prod.mk.injEq, orbitProjection_eq_iff (polarBallPoint t u)]
    simp only [Subtype.ext_iff]
    change (t.val = t'.val ∧ qs u = qs u') ↔
      ∃ h : H, ρ h (t'.val • u'.val) = t.val • u.val
    simp only [map_smul]
    simpa only [t.property.1.ne', false_or] using
      hcompare t.val t'.val u u' t.property.1.le t'.property.1.le)
  let c := quotientHomeomorph hc hrc (by
    rintro ⟨t, u⟩ ⟨t', u'⟩
    change (Quotient.mk (radialSetoid r _) (t, qs u) =
      Quotient.mk (radialSetoid r _) (t', qs u')) ↔
        qb (radialBallPoint t u) = qb (radialBallPoint t' u')
    rw [Quotient.eq, orbitProjection_eq_iff (radialBallPoint t u)]
    change (t = t' ∧ (t.val = 0 ∨ qs u = qs u')) ↔
      ∃ h : H, (h • radialBallPoint t' u') = radialBallPoint t u
    simp only [Subtype.ext_iff]
    change (t.val = t'.val ∧ (t.val = 0 ∨ qs u = qs u')) ↔
      ∃ h : H, ρ h (t'.val • u'.val) = t.val • u.val
    simpa only [map_smul] using hcompare t.val t'.val u u' t.property.1 t'.property.1)
  let i : PuncturedBall X r → OpenBall X r := fun w =>
    ⟨w.val, by simpa only [Metric.mem_ball, dist_zero_right] using w.property.2⟩
  have hiOpen : IsOpenEmbedding i :=
    IsOpenEmbedding.of_comp i Metric.isOpen_ball.isOpenEmbedding_subtypeVal
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).isOpenEmbedding_subtypeVal
  let k := quotientOpenEmbedding hqp (hqb.continuous.comp hiOpen.continuous)
      (hqbOpen.isOpenMap.comp hiOpen.isOpenMap) (by
        intro v w
        change qp v = qp w ↔ qb (i v) = qb (i w)
        rw [orbitProjection_eq_iff, orbitProjection_eq_iff]
        exact exists_congr fun h => by
          simp only [Subtype.ext_iff]
          rfl)
  let j := k.val ∘ p.val
  have hj (t : PositiveRadius r) (u : UnitSphere X) :
      j (t, qs u) = qb (radialBallPoint ⟨t.val, t.property.1.le, t.property.2⟩ u) :=
    (congrArg k.val (p.property (t, u))).trans (k.property.2 (polarBallPoint t u))
  let zero : OpenBall X r := ⟨0, by simpa using hr⟩
  refine ⟨p.val, c.val, fun t u => p.property (t, u), fun t u => c.property (t, u), j,
    k.property.1.comp p.val.isOpenEmbedding, ?_, ?_⟩
  · ext q
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    change qb w ∈ range j ↔ qb w ≠ qb zero
    constructor
    · rintro ⟨⟨t, y⟩, he⟩ hz
      obtain ⟨u, rfl⟩ := Quotient.exists_rep y
      change j (t, qs u) = qb w at he
      rw [hj] at he
      obtain ⟨h, hh⟩ := (orbitProjection_eq_iff _ _).mp (he.trans hz)
      have hv := congrArg (fun z : OpenBall X r => ‖z.val‖) hh
      change ‖ρ h 0‖ = ‖(radialBallPoint _ _).val‖ at hv
      rw [map_zero, norm_zero, norm_radialBallPoint] at hv
      exact t.property.1.ne' hv.symm
    · intro hn
      have hw : w.val ≠ 0 := fun e => hn (congrArg qb (Subtype.ext e))
      let t : PositiveRadius r := ⟨‖w.val‖, norm_pos_iff.mpr hw,
        by simpa only [Metric.mem_ball, dist_zero_right] using w.property⟩
      refine ⟨(t, qs (direction w.val hw)), (hj t _).trans ?_⟩
      exact congrArg qb (Subtype.ext (norm_smul_direction w.val hw))
  · intro t y
    obtain ⟨u, rfl⟩ := Quotient.exists_rep y
    exact (hj t u).trans (c.property (⟨t.val, t.property.1.le, t.property.2⟩, u)).symm


private def InnerModel (V : Type*) := ULift.{0} V

section InnerRealization
local instance {V : Type*} [AddCommGroup V] : AddCommGroup (InnerModel V) :=
  ULift.addCommGroup
local instance {V : Type*} [AddCommGroup V] [Module ℝ V] : Module ℝ (InnerModel V) :=
  ULift.module'

universe v

private theorem exists_innerRealization {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : LinearMap.BilinForm ℝ V) (hb : b.IsSymm) (hpos : ∀ v ≠ 0, 0 < b v v) :
    ∃ (X : Type v) (ng : NormedAddCommGroup X),
      letI := ng
      ∃ (ns : InnerProductSpace ℝ X),
        letI := ns
        FiniteDimensional ℝ X ∧
        ∃ L : X ≃L[ℝ] V, ∀ z z', b (L z) (L z') = inner ℝ z z' := by
  let L : InnerModel V ≃ₗ[ℝ] V := ULift.moduleEquiv
  let c : InnerProductSpace.Core ℝ (InnerModel V) :=
    { inner := fun z z' => b (L z) (L z')
      conj_inner_symm := by intro z z'; exact hb.eq (L z') (L z)
      re_inner_nonneg := by
        intro z
        change 0 ≤ b (L z) (L z)
        by_cases hz : L z = 0
        · simp [hz]
        · exact (hpos _ hz).le
      add_left := by intro z w y; simp
      smul_left := by intro z y a; simp
      definite := by
        intro z hz
        apply L.injective
        by_contra hn
        have hp := hpos (L z) (by simpa only [map_zero] using hn)
        exact hp.ne' hz }
  letI : NormedAddCommGroup (InnerModel V) := c.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (InnerModel V) := InnerProductSpace.ofCore c.toCore
  letI : FiniteDimensional ℝ (InnerModel V) := Module.Finite.equiv L.symm
  exact ⟨InnerModel V, inferInstance, inferInstance, inferInstance, L.toContinuousLinearEquiv, fun _ _ => rfl⟩

end InnerRealization

private def conjugateRepresentation {H X V : Type*} [Group H]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup V] [Module ℝ V]
    (L : X ≃ₗ[ℝ] V) (ρ : H →* (V ≃ₗ[ℝ] V)) : H →* (X ≃ₗ[ℝ] X) where
  toFun h := (L.trans (ρ h)).trans L.symm
  map_one' := by ext z; simp
  map_mul' h k := by ext z; simp

private def subspaceRepresentation {H X : Type*} [Group H] [AddCommGroup X] [Module ℝ X]
    (σ : H →* (X ≃ₗ[ℝ] X)) (W : Submodule ℝ X)
    (hW : ∀ h z, z ∈ W → σ h z ∈ W) : H →* (W ≃ₗ[ℝ] W) where
  toFun h := (σ h).ofSubmodules W W (by
    apply le_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hW h z hz
    · intro z hz
      exact ⟨σ h⁻¹ z, hW h⁻¹ z hz, by simp [← LinearEquiv.mul_apply, ← map_mul]⟩)
  map_one' := by ext z; simp [LinearEquiv.ofSubmodules_apply]
  map_mul' h k := by ext z; simp [LinearEquiv.ofSubmodules_apply]

private theorem orthogonal_invariant {H X : Type*} [Group H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (σ : H →* (X ≃ₗ[ℝ] X))
    (hi : ∀ h z w, inner ℝ (σ h z) (σ h w) = inner ℝ z w)
    (h : H) (z : X) (hz : z ∈ (fixedSpace σ)ᗮ) : σ h z ∈ (fixedSpace σ)ᗮ := by
  rw [Submodule.mem_orthogonal] at hz ⊢
  intro u hu
  have he : σ h u = u := hu h
  rw [← he, hi]
  exact hz u hu

private theorem sphereStabilizer_radial {H X : Type*} [Group H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ρ : H →* (X ≃ₗ[ℝ] X)) (hi : ∀ h z, ‖ρ h z‖ = ‖z‖) (r : ℝ) :
    letI := restrictedAction ρ (Metric.ball (0 : X) r) (by
      intro h v; simp [Metric.mem_ball, dist_zero_right, hi])
    letI := restrictedAction ρ (Metric.sphere (0 : X) 1) (by intro h v; simp [hi])
    ∀ (t : PositiveRadius r) (u : UnitSphere X),
      leftStabilizerValue (G := H)
        (radialBallPoint ⟨t.val, t.property.1.le, t.property.2⟩ u) =
      leftStabilizerValue (G := H) u := by
  intro t u
  ext h
  simp only [MulAction.mem_stabilizer_iff, Subtype.ext_iff]
  change ρ h (t.val • u.val) = t.val • u.val ↔ ρ h u.val = u.val
  rw [map_smul, smul_right_inj t.property.1.ne']

private theorem smoothProperSphere {H A X : Type*} [Group H] [TopologicalSpace H]
    [CompactSpace H] [NormedAddCommGroup A] [NormedSpace ℝ A] [ChartedSpace A H]
    [IsManifold 𝓘(ℝ, A) ∞ H] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {n : ℕ} [Fact (Module.finrank ℝ X = n + 1)]
    (τ : H →* (X ≃ₗ[ℝ] X)) (hτ : ∀ h z, ‖τ h z‖ = ‖z‖)
    (hs : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, X)) 𝓘(ℝ, X) ∞
      (fun p : H × X => τ p.1 p.2)) :
    letI := restrictedAction τ (Metric.sphere (0 : X) 1) (by intro h v; simp [hτ])
    CompactSpace (UnitSphere X) ∧ CompactSpace (LeftOrbitSpaceValue H (UnitSphere X)) ∧
    IsManifold (𝓡 n) ∞ (UnitSphere X) ∧
    SmoothLeftActionValue (E := A) (G := H) (M := UnitSphere X) (𝓡 n) ∧
    ProperLeftActionValue H (UnitSphere X) := by
  letI := restrictedAction τ (Metric.sphere (0 : X) 1) (by intro h v; simp [hτ])
  letI : ProperSpace X := FiniteDimensional.proper ℝ X
  letI : CompactSpace (UnitSphere X) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : IsManifold (𝓡 n) ∞ (UnitSphere X) := IsManifold.of_le (by simp : (∞ : ℕ∞ω) ≤ ω)
  have hsm : ContMDiff (𝓘(ℝ, A).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : H × UnitSphere X => p.1 • p.2) := by
    apply ContMDiff.codRestrict_sphere
    exact hs.comp (contMDiff_fst.prodMk (contMDiff_coe_sphere.comp contMDiff_snd))
  exact ⟨inferInstance, inferInstance, inferInstance, ⟨hsm⟩,
    ⟨(hsm.continuous.prodMk continuous_snd).isProperMap⟩⟩


open NormalSlice SliceLocal CosetPrincipal Slice
open Specs.GeoEleven.AssociatedBundle (orbitSetoid)

private theorem sliceOrbitEmbedding
    {E G F M V K Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M] [ContinuousConstSMul G M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [TopologicalSpace Q] [ChartedSpace (K × V) Q]
    {x : M} {H : Subgroup G} {D : Opens V} [MulAction H D]
    {o : D} {s : V → M} {m : G × D → Q}
    (hs : sliceOnBall (E := E) (F := F) (K := K) x H D o s m) :
    ∃ e : LeftOrbitSpaceValue H D → LeftOrbitSpaceValue G M,
      IsOpenEmbedding e ∧
      (∀ v, e (leftOrbitProjectionValue (G := H) v) =
        leftOrbitProjectionValue (G := G) (s v.val)) ∧
      ∀ v : D, leftStabilizerValue (G := G) (s v.val) =
        (leftStabilizerValue (G := H) v).map H.subtype := by
  letI := rightMulAction H
  obtain ⟨R, φ, _, _, _, U, hU, _, d, _, hd, heq, k, hk⟩ := hs
  letI := invariantOpenAction U hU
  letI : ContinuousConstSMul G U :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  let qU := leftOrbitProjectionValue (G := G) (M := U)
  let qM := leftOrbitProjectionValue (G := G) (M := M)
  have hqU : IsOpenQuotientMap qU := MulAction.isOpenQuotientMap_quotientMk
  have hqM : IsOpenQuotientMap qM := MulAction.isOpenQuotientMap_quotientMk
  let j := quotientOpenEmbedding hqU.isQuotientMap
    (hqM.continuous.comp continuous_subtype_val)
    (hqM.isOpenMap.comp U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap) (by
      intro a b
      change qU a = qU b ↔ qM a.val = qM b.val
      rw [orbitProjection_eq_iff, orbitProjection_eq_iff]
      exact exists_congr fun g => Subtype.ext_iff)
  refine ⟨j.val ∘ k.symm, j.property.1.comp k.symm.isOpenEmbedding, ?_, ?_⟩
  · intro v
    have hk' := congrArg k.symm (hk 1 v)
    change _ = k.symm (leftOrbitProjectionValue (G := H) v) at hk'
    rw [Homeomorph.symm_apply_apply] at hk'
    change j.val (k.symm (leftOrbitProjectionValue (G := H) v)) = _
    rw [← hk', j.property.2]
    change qM (d (φ (Specs.GeoEleven.AssociatedBundle.mk (H := H) 1 v))).val = _
    rw [hd, one_smul]
  · intro v
    have orbitEq (g : G) : g • s v.val = s v.val ↔
        Specs.GeoEleven.AssociatedBundle.mk (H := H) g v = Specs.GeoEleven.AssociatedBundle.mk (H := H) 1 v := by
      have hg := congrArg Subtype.val (heq g (Specs.GeoEleven.AssociatedBundle.mk (H := H) 1 v))
      change (d (φ (Specs.GeoEleven.AssociatedBundle.mk (H := H) (g * 1) v))).val =
        g • (d (φ (Specs.GeoEleven.AssociatedBundle.mk (H := H) 1 v))).val at hg
      rw [mul_one, hd 1, one_smul] at hg
      rw [← hg, ← show (d (φ (Specs.GeoEleven.AssociatedBundle.mk (H := H) 1 v))).val = s v.val by rw [hd, one_smul]]
      exact ⟨fun h => φ.injective (d.injective (Subtype.ext h)),
        fun h => congrArg (fun z => (d (φ z)).val) h⟩
    ext g
    rw [MulAction.mem_stabilizer_iff, orbitEq, Subgroup.mem_map]
    constructor
    · intro eq
      obtain ⟨h, hg, hv⟩ := Quotient.exact (s := orbitSetoid H) eq
      change g * h.val = 1 at hg
      exact ⟨h⁻¹, MulAction.mem_stabilizer_iff.mpr hv, by
        change h.val⁻¹ = g
        calc
          h.val⁻¹ = (g * h.val) * h.val⁻¹ := by rw [hg, one_mul]
          _ = g := by simp⟩
    · rintro ⟨h, hfix, rfl⟩
      apply Quotient.sound (s := orbitSetoid H)
      exact ⟨h⁻¹, mul_inv_cancel _, by simpa using MulAction.mem_stabilizer_iff.mp hfix⟩

open private stabilizerDifferential_smooth from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SliceLocal

set_option maxHeartbeats 2000000 in
theorem exists_sliceSphere : exists_sliceSphereType := by
  classical
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hact hp x
  let H := leftStabilizerValue (G := G) x
  let T := orbitTangent (E := E) (F := F) (G := G) x
  let V := F ⧸ T
  letI : IsClosed (T : Set F) := T.closed_of_finiteDimensional
  letI : NormedAddCommGroup V := inferInstanceAs (NormedAddCommGroup (F ⧸ T))
  letI : NormedSpace ℝ V := inferInstanceAs (NormedSpace ℝ (F ⧸ T))
  letI : FiniteDimensional ℝ V := inferInstanceAs (FiniteDimensional ℝ (F ⧸ T))
  letI : MulAction Hᵐᵒᵖ G := rightMulAction H
  letI : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G M := hact
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hClosed : IsClosed (H : Set G) := GeoEleven.leftStabilizer_isClosed hact x
  have hCompact : IsCompact (H : Set G) := GeoEleven.properLeftStabilizer_isCompact hp x
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hCompact
  obtain ⟨_, _, A, _, cH, _, mH, lH, hinc, _⟩ :=
    GeoEleven.cosetPrincipalBundle (E := E) H hClosed
  letI : ChartedSpace A H := cH
  letI : LieGroup 𝓘(ℝ, A) ∞ H := lH
  letI : IsManifold 𝓘(ℝ, A) ∞ H := mH
  have hsub : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ (Subtype.val : H → G) := hinc.1.1
  obtain ⟨ρ, b, hρ, hb, hpos, hi, s, hs0, R, hB, _, _, K, cQ, _, ε, hε, hεR, hsmall⟩ :=
    GeoEleven.exists_slice hact hp x
  obtain ⟨X, ng, ns, hfd, L, hL⟩ := exists_innerRealization b hb hpos
  letI : NormedAddCommGroup X := ng
  letI : InnerProductSpace ℝ X := ns
  letI : FiniteDimensional ℝ X := hfd
  let σ := conjugateRepresentation L.toLinearEquiv ρ
  have hσ h z : L (σ h z) = ρ h (L z) := L.apply_symm_apply _
  have hinner h z w : inner ℝ (σ h z) (σ h w) = inner ℝ z w := by
    rw [← hL, hσ, hσ, hi, hL]
  let P := fixedSpace σ
  let W := Pᗮ
  let τ := subspaceRepresentation σ W (orthogonal_invariant σ hinner)
  have hτ h (w : W) : (τ h w : X) = σ h w := rfl
  have hnorm h (w : W) : ‖τ h w‖ = ‖w‖ := by
    change ‖(τ h w : X)‖ = ‖(w : X)‖
    rw [hτ, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner]
  let a : (P × W) ≃L[ℝ] X := (P.prodEquivOfIsCompl W P.isCompl_orthogonal).toContinuousLinearEquiv
  have ha (p : P × W) : a p = (p.1 : X) + (p.2 : X) := rfl
  obtain ⟨hD, hsphereSlice⟩ := hsmall ε hε le_rfl
  let B : Opens V := ⟨normalBall b R, hB⟩
  letI : MulAction H B := ballAction ρ b R hi
  let D : Opens V := ⟨normalBall b ε, hD⟩
  letI : MulAction H D := ballAction ρ b ε hi
  let o : D := ⟨0, by change Real.sqrt (b 0 0) < ε; simpa using hε⟩
  letI := cQ
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hball (u : OpenBall P r) (w : OpenBall W r) :
      L ((u.val : X) + (w.val : X)) ∈ D := by
    change Real.sqrt (b _ _) < ε
    rw [hL, ← norm_eq_sqrt_real_inner]
    have hu : ‖u.val‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using u.property
    have hw : ‖w.val‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
    have hsum := add_lt_add hu hw
    have hr2 : r + r = ε := by dsimp [r]; ring
    rw [hr2] at hsum
    exact (norm_add_le _ _).trans_lt hsum
  obtain ⟨j, hj, hj_formula, hj_stab⟩ := sliceOrbitEmbedding hsphereSlice
  letI := restrictedAction τ (Metric.ball (0 : W) r) (by
    intro h w; simp [Metric.mem_ball, dist_zero_right, hnorm])
  letI := restrictedAction τ (Metric.sphere (0 : W) 1) (by intro h w; simp [hnorm])
  letI : ContinuousConstSMul H (OpenBall W r) :=
    ⟨fun h => ((τ h).toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
  letI : ContinuousConstSMul H D :=
    ⟨fun h => ((ρ h).toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
  let f : OpenBall P r × OpenBall W r → D :=
    fun p => ⟨L ((p.1.val : X) + (p.2.val : X)), hball p.1 p.2⟩
  let qw := leftOrbitProjectionValue (G := H) (M := OpenBall W r)
  let qd := leftOrbitProjectionValue (G := H) (M := D)
  have hf : IsOpenEmbedding f := by
    apply IsOpenEmbedding.of_comp f D.isOpen.isOpenEmbedding_subtypeVal
    change IsOpenEmbedding (L ∘ a ∘ Prod.map Subtype.val Subtype.val)
    exact L.toHomeomorph.isOpenEmbedding.comp (a.toHomeomorph.isOpenEmbedding.comp
      (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.prodMap
        Metric.isOpen_ball.isOpenEmbedding_subtypeVal))
  have hfw (h : H) (u : OpenBall P r) (w : OpenBall W r) :
      f (u, h • w) = h • f (u, w) := by
    apply Subtype.ext
    change L ((u.val : X) + (τ h w.val : X)) = ρ h (L ((u.val : X) + (w.val : X)))
    rw [← hσ, hτ, map_add (σ h), show σ h u.val = u.val from u.val.property h]
  have hqw : IsOpenQuotientMap qw := MulAction.isOpenQuotientMap_quotientMk
  have hqd : IsOpenQuotientMap qd := MulAction.isOpenQuotientMap_quotientMk
  let j' := quotientOpenEmbedding (IsOpenQuotientMap.id.prodMap hqw).isQuotientMap
      (hqd.continuous.comp hf.continuous) (hqd.isOpenMap.comp hf.isOpenMap) (by
        rintro ⟨u, w⟩ ⟨u', w'⟩
        change (u, qw w) = (u', qw w') ↔ qd (f (u,w)) = qd (f (u',w'))
        rw [Prod.mk.injEq, orbitProjection_eq_iff w, orbitProjection_eq_iff (f (u,w))]
        constructor
        · rintro ⟨rfl, h, rfl⟩
          exact ⟨h, (hfw h u w').symm⟩
        · rintro ⟨h, he⟩
          rw [← hfw] at he
          have eq := hf.injective he
          exact ⟨(congrArg Prod.fst eq).symm, h, congrArg Prod.snd eq⟩)
  let e := j ∘ j'.val
  have he : IsOpenEmbedding e := hj.comp j'.property.1
  have he_formula (u : OpenBall P r) (w : OpenBall W r) :
      e (u, qw w) = leftOrbitProjectionValue (G := G) (s (L ((u.val : X) + (w.val : X)))) :=
    (congrArg j (j'.property.2 (u, w))).trans (hj_formula (f (u, w)))
  have hstab (u : OpenBall P r) (w : OpenBall W r) :
      leftStabilizerValue (G := G) (s (L ((u.val : X) + (w.val : X)))) =
        (leftStabilizerValue (G := H) w).map H.subtype := by
    rw [hj_stab (f (u, w))]
    congr 1
    ext h
    simp only [MulAction.mem_stabilizer_iff, ← hfw]
    exact ⟨fun eq => congrArg Prod.snd (hf.injective eq), fun eq => by rw [eq]⟩
  have hzero (u : OpenBall P r) (w : OpenBall W r) (hw : w.val = 0) :
      leftStabilizerValue (G := G) (s (L ((u.val : X) + (w.val : X)))) = H := by
    rw [hstab]
    have eH : leftStabilizerValue (G := H) w = ⊤ := by
      apply top_unique
      intro h _
      exact MulAction.mem_stabilizer_iff.mpr (Subtype.ext (by
        change τ h w.val = w.val
        rw [hw, map_zero]))
    rw [eH, Subgroup.map_top, H.range_subtype]
  let u₀ : OpenBall P r := ⟨0, by simpa using hr⟩
  let w₀ : OpenBall W r := ⟨0, by simpa using hr⟩
  refine ⟨A, cH, lH, inferInstance, hsub, X, ng, ns, hfd, L, ρ, σ, b, hρ, hσ, hL,
    hi, τ, hnorm, hτ, a, ha, R, ε, r, hr, hεR, hB, hD, K, cQ, o, s, rfl, hs0, hsphereSlice,
    hball, e, he, he_formula, ⟨(u₀, qw w₀), ?_⟩, hstab, hzero, ?_, ?_, ?_⟩
  · rw [he_formula]
    exact congrArg (leftOrbitProjectionValue (G := G)) (by simpa [u₀, w₀] using hs0)
  · intro w hw
    have hIncl : (leftStabilizerValue (G := H) w).map H.subtype ≤ H := by
      rintro _ ⟨h, _, rfl⟩
      exact h.property
    refine ⟨⟨1, by simpa using hIncl⟩, fun hc => ?_⟩
    have hFix : ∀ h : H, τ h w.val = w.val := by
      have hJclosed : IsClosed (((leftStabilizerValue (G := H) w).map H.subtype : Subgroup G) : Set G) := by
        rw [← hstab u₀ w]
        exact GeoEleven.leftStabilizer_isClosed hact _
      have hJ := hCompact.inter_right hJclosed
      have hEq := GeoEleven.eq_of_le_of_stabilizerConjugate (E := E)
        (show IsCompact (((leftStabilizerValue (G := H) w).map H.subtype : Subgroup G) : Set G)
          from (inter_eq_right.mpr hIncl) ▸ hJ) hIncl hc
      intro h
      have hm : h.val ∈ (leftStabilizerValue (G := H) w).map H.subtype := hEq.symm ▸ h.property
      obtain ⟨k, hk, heq⟩ := Subgroup.mem_map.mp hm
      have eq : k = h := Subtype.ext heq
      subst k
      exact congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hk)
    have hP : (w.val : X) ∈ P := fun h => (hτ h w.val).symm.trans (congrArg Subtype.val (hFix h))
    have hz : inner ℝ (w.val : X) (w.val : X) = 0 :=
      (Submodule.mem_orthogonal P _).mp w.val.property _ hP
    exact hw (Subtype.ext (inner_self_eq_zero.mp hz))
  · intro hW
    have wz (w : OpenBall W r) : w = w₀ := by
      apply Subtype.ext
      apply Subtype.ext
      have hm : (w.val : X) ∈ W := w.val.property
      change W = ⊥ at hW
      exact hW.le hm
    letI : Unique (LeftOrbitSpaceValue H (OpenBall W r)) :=
      ⟨⟨qw w₀⟩, fun q => by
        obtain ⟨w, rfl⟩ := Quotient.exists_rep q
        exact congrArg qw (wz w)⟩
    exact ⟨(Homeomorph.prodUnique _ _).symm.trans he.isEmbedding.toHomeomorph,
      fun u => by
        change e (u, qw w₀) = _
        simpa [w₀] using he_formula u w₀⟩
  · intro hW
    letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    have hposW : 0 < Module.finrank ℝ W := Module.finrank_pos
    let n := Module.finrank ℝ W - 1
    let hn : Fact (Module.finrank ℝ W = n + 1) := ⟨by dsimp [n]; omega⟩
    letI := hn
    obtain ⟨j0, hj0⟩ := T.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr T.mkQ_surjective)
    let J : V →L[ℝ] F := j0.toContinuousLinearMap
    let Q : F →L[ℝ] V := T.mkQ.toContinuousLinearMap
    have hj0' (v : V) : T.mkQ (J v) = v := LinearMap.congr_fun hj0 v
    have hst := stabilizerDifferential_smooth (E := E) (F := F) x hsub
    have hσs : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, W)) 𝓘(ℝ, X) ∞
        (fun p : H × W => (τ p.1 p.2 : X)) := by
      have eq : (fun p : H × W => (τ p.1 p.2 : X)) =
          fun p => L.symm (Q (stabilizerDifferential x p.1 (J (L p.2)))) := by
        funext p
        apply L.injective
        rw [hτ, hσ, L.apply_symm_apply]
        change ρ p.1 (L p.2) = T.mkQ (stabilizerDifferential x p.1 (J (L p.2)))
        rw [← hρ, hj0']
      rw [eq]
      exact L.symm.toContinuousLinearMap.contMDiff.comp (Q.contMDiff.comp
        ((hst.comp contMDiff_fst).clm_apply
          ((J.comp (L.toContinuousLinearMap.comp W.subtypeL)).contMDiff.comp contMDiff_snd)))
    have hτs : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, W)) 𝓘(ℝ, W) ∞
        (fun p : H × W => τ p.1 p.2) := by
      have eq : W.orthogonalProjectionOnto ∘ (fun p : H × W => (τ p.1 p.2 : X)) =
          fun p => τ p.1 p.2 :=
        funext fun p => W.orthogonalProjectionOnto_mem_subspace_eq_self (τ p.1 p.2)
      rw [← eq]
      exact W.orthogonalProjectionOnto.contMDiff.comp hσs
    obtain ⟨hs, hq, hm, hsm, hpr⟩ := smoothProperSphere (n := n) τ hnorm hτs
    have hdim : Module.finrank ℝ W ≤ Module.finrank ℝ F :=
      W.finrank_le.trans (L.toLinearEquiv.finrank_eq.le.trans T.finrank_quotient_le)
    exact ⟨radialQuotients τ hnorm r hr, hs, hq, n, hn, by dsimp [n]; omega, hm, hsm, hpr,
      sphereStabilizer_radial τ hnorm r⟩

end GeoEleven.SliceSphere
