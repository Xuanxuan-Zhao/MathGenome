import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FreeProperActionQuotient
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FreeProperActionSlices
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothQuotientDescent
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.FreeProperQuotient

namespace Geo06.FreeProperActionQuotient

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.FreeProperSliceData SmoothManifolds.FreeProperQuotientData
open SmoothManifolds.FreeProperQuotient
open Specs.Geo06.FreeProperActionQuotient

universe u v

/-- A smooth identity with smooth inverse identifies the tangent dimensions. -/
private theorem dimension_eq_of_smooth_identities
    {j k : ℕ} {a b : ModelKind} {X : Type u} [TopologicalSpace X]
    (S : SmoothManifold j a X) (T : SmoothManifold k b X)
    (hST : IsSmoothMap S T id) (hTS : IsSmoothMap T S id) (x : X) :
    j = k := by
  let e : Diffeomorph S.smoothStructure.val T.smoothStructure.val :=
    ⟨Equiv.refl X, hST, hTS⟩
  obtain ⟨D, _⟩ := SmoothManifolds.differential_diffeomorph S T e x
  exact (SmoothManifolds.tangent_dimension S x).2.symm.trans
    (D.finrank_eq.trans (SmoothManifolds.tangent_dimension T (e.toEquiv x)).2)

/-- A free proper smooth action yields the smooth orbit manifold on the
actual quotient, with uniqueness, smooth descent, and discrete covering. -/
theorem free_proper_action_quotient : free_proper_action_quotientType.{u,v} := by
  intro d n a b c e G M _ _ _ _ hM A B P R hA hB hP hR hmul hinv hact hfree hp
  obtain ⟨H⟩ := Geo06.FreeProperActionSlices.smoothLieAction_of_products
    A B P R hA hB hP hR hmul hinv hact
  obtain ⟨hdim, hslices⟩ := Geo06.FreeProperActionSlices.free_proper_slices A B H hfree hp
  have hglobal (x : M) : Nonempty (GlobalSlice A B x) := by
    obtain ⟨_, _, _, _, S, _⟩ := hslices x
    exact ⟨S⟩
  obtain ⟨_, hopen, hHausdorff, hCountable, Q, hQ, hq, hsub, hsec, htest, hunique, hcover⟩ :=
    quotient_geometry_of_globalSlices.{u,v} A B H hfree hp hdim hglobal
  let q : M → OrbitSpace G M := orbitProjection
  have hsurj : Function.Surjective q := hopen.surjective
  let : T2Space M := B.topologicalManifold.hausdorff
  let : LocallyCompactSpace M :=
    SmoothManifolds.TopologicalManifold.locallyCompactSpace B.topologicalManifold
  have hc : Continuous (fun z : G × M => z.1 • z.2) :=
    continuous_iff_continuousAt.mpr (fun z => (hact z).1)
  have hclosed := closed_orbit_relation hc hp
  refine ⟨hdim, hclosed, hopen, hHausdorff, hCountable, Q, hQ, hq, hsub, hsec,
    ?_, hunique.2, htest, ?_, hcover⟩
  · intro k f T hqT hsubT
    obtain ⟨hQT, hTQ⟩ := hunique.1 T hqT hsubT
    obtain ⟨x⟩ := hM
    exact ⟨dimension_eq_of_smooth_identities T Q hTQ hQT (q x),
      boundary_empty_of_surjective_submersion B T q hsurj hB hqT hsubT,
      hQT, hTQ⟩
  · intro k f N _ T h hh hinvariant
    apply Geo06.SmoothQuotientDescent.descent B Q T q hsurj hq hsec h hh
    intro x y hxy
    obtain ⟨g, hg⟩ := (projection_eq_iff (G := G) x y).mp hxy
    rw [← hg, hinvariant]

end Geo06.FreeProperActionQuotient
