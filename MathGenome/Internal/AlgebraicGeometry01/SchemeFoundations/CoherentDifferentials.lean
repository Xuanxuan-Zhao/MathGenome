import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentDifferentials
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.CoherentDifferentials

/-- Relative differentials are coherent over a locally Noetherian base
when the morphism is locally of finite type. -/
theorem coherent {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    [IsLocallyNoetherian S] : CoherentModules.IsCoherent (relativeDifferentials f) := by
  classical
  let := LocallyOfFiniteType.isLocallyNoetherian f
  have charts (x : X) : ∃ (U : X.Opens) (V : S.Opens),
      x ∈ U ∧ IsAffineOpen U ∧ IsAffineOpen V ∧ U ≤ f ⁻¹ᵁ V := by
    obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
      (x := f x) (U := ⊤) trivial
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (x := x) (U := f ⁻¹ᵁ V) hxV
    exact ⟨U, V, hxU, hU, hV, hUV⟩
  choose U V hxU hU hV hUV using charts
  apply (CoherentModules.coherent_iff_finite_affine_cover X (relativeDifferentials f)).2
  refine ⟨X, U, ?_, hU, ?_⟩
  · apply IsOpenCover.mk
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxU x⟩
  · intro x
    obtain ⟨e, _⟩ :=
      QuasiCoherentDifferentials.affine_restriction f (U x) (V x) (hU x) (hV x) (hUV x)
    let φ := f.appLE (V x) (U x) (hUV x)
    refine ⟨CommRingCat.KaehlerDifferential φ, ?_, ⟨e⟩⟩
    let := φ.hom.toAlgebra
    have : Algebra.FiniteType Γ(S, V x) Γ(X, U x) :=
      f.finiteType_appLE (hV x) (hU x) (hUV x)
    change Module.Finite Γ(X, U x) (KaehlerDifferential Γ(S, V x) Γ(X, U x))
    exact KaehlerDifferential.finite Γ(S, V x) Γ(X, U x)

end SchemeFoundations.CoherentDifferentials
