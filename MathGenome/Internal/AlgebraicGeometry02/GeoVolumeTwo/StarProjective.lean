import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SupportBundle
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.StarSupport
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricProper
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Ample
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StarProjective

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
namespace GeoVolumeTwo.StarProjective
open Toric SupportSpec
universe u
variable {k N : Type u} [Field k] [AddCommGroup N] {Δ Γ : Set (Set (RealSpace N))}

/-- Enumerate every cone above the old chart, using its exposing character.
The subdivision covers the chart, so the resulting lower bound is attained. -/
lemma presentation (fan : IsFan Γ) (sub : Subdivides Γ Δ)
    {h : RealSpace N → ℝ} (hh : IntegralSupport Δ Γ h) : Support Γ Δ h := by
  classical
  intro σ hs
  let C := {τ ∈ Γ | τ ⊆ σ}
  have fin : C.Finite := fan.2.1.1.subset fun _ ht => ht.1
  let := fin.fintype
  let e := (Fintype.equivFin C).symm
  choose a ha using fun i => hh σ hs (e i).val (e i).property.1 (e i).property.2
  refine ⟨_, a, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨τ, ht, hi, hxt⟩ := sub.2 σ hs x hx
    obtain ⟨i, hi'⟩ := e.surjective ⟨τ, ht, hi⟩
    refine ⟨fun j => (ha j x hx).1, i, (ha i x hx).2.mpr ?_⟩
    rw [hi']
    exact hxt
  · intro i
    have he : {x ∈ σ | h x = extendCharacter N (a i) x} = (e i).val := by
      ext x
      exact ⟨fun hx => (ha i x hx.1).2.mp hx.2, fun hx =>
        ⟨(e i).property.2 hx, (ha i x ((e i).property.2 hx)).2.mpr hx⟩⟩
    rw [he]
    exact (e i).property.1
  · intro τ ht hi
    obtain ⟨i, hi'⟩ := e.surjective ⟨τ, ht, hi⟩
    refine ⟨i, fun x hx => (ha i x (hi hx)).2.mpr ?_⟩
    rw [hi']
    exact hx

/-- Identifying the map after a further refinement uses the same identity
on both coefficients and lattices, even if a step changes no cones. -/
lemma composite {Θ : Set (Set (RealSpace N))}
    (A : Model k Γ) (B : Model k Δ) (C : Model k Θ)
    {p : A.X.left ⟶ B.X.left} {q : B.X.left ⟶ C.X.left} {r : A.X.left ⟶ C.X.left}
    (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (hq : Induced B C (RingHom.id k) LinearMap.id q)
    (hr : Induced A C (RingHom.id k) LinearMap.id r) : p ≫ q = r := by
  apply (ToricCharts.maps A C _ _ hr.1).unique _ hr
  have h := ToricCharts.composition A B C (RingHom.id k) (RingHom.id k) LinearMap.id LinearMap.id p q hp hq
  rw [RingHom.id_comp, LinearMap.id_comp] at h
  exact h

lemma unchanged (A : Model k Γ) (B : Model k Δ) (sub : Subdivides Γ Δ)
    {p : A.X.left ⟶ B.X.left} (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (σ) (s : σ ∈ Δ) (t : σ ∈ Γ) :
    IsPullback (A.j σ t) (𝟙 (chartSpec k σ)) p (B.j σ s) := by
  have := A.immersion σ t
  have := B.immersion σ s
  refine (IsOpenImmersion.isPullback _ _ _ _ ?_ ?_).flip
  · rw [SupportBundle.refinementMap hp t s (Set.Subset.refl σ), ToricCharts.faceMap_id]
  · ext x
    change p x ∈ Set.range (B.j σ s) ↔ x ∈ Set.range (A.j σ t)
    rw [SupportBundle.preimageChart sub hp s]
    constructor
    · rintro ⟨τ, u, i, y, rfl⟩
      refine ⟨faceMap k i y, ?_⟩
      exact congrArg (fun f : chartSpec k τ ⟶ A.X.left => f y) (A.restrict σ t τ u i)
    · exact fun hx => ⟨σ, t, Set.Subset.refl σ, hx⟩

theorem projective : StarProjectiveSpec.projective.{u} := by
  intro k N _ _ Δ Γ A B seq
  obtain ⟨fan, sub, h, hh⟩ := StarSupport.sequence B.fan seq
  refine ⟨sub, ToricCharts.maps A B _ _ ?_, ?_⟩
  · intro τ ht
    obtain ⟨σ, hs, hi⟩ := sub.1 τ ht
    refine ⟨σ, hs, ?_⟩
    rw [realMap, LinearMap.baseChange_id]
    exact fun _ hx => hi hx
  intro p hp
  obtain ⟨proper, torus_eq⟩ := ToricProper.subdivision A B sub p hp
  have pres := presentation fan sub hh
  obtain ⟨L, frames, ample, _⟩ := SupportBundle.bundle A B p sub hp h pres
  refine ⟨proper, torus_eq, ⟨h, L, hh, pres, frames, ample⟩, ?_, unchanged A B sub hp⟩
  intro U
  have : LocallyOfFiniteType B.X.hom := B.finiteType.1
  have : IsLocallyNoetherian B.X.left := LocallyOfFiniteType.isLocallyNoetherian B.X.hom
  obtain ⟨_, _, _, _, pr⟩ := (Ample.relative p L).mp ample U
  exact pr proper

end GeoVolumeTwo.StarProjective
