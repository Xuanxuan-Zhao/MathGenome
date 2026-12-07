import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothProjectiveCanonicalLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothEmbeddingAdjunction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.TopExteriorPullback
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.SmoothProjectiveCanonicalLine
open Specs.SchemeFoundations.SmoothEmbeddingAdjunction (PureDimension projective)

universe u

namespace SchemeFoundations.SmoothProjectiveCanonicalLine

open LineBundleSpecs (unit restrictSection)
open SmoothEmbeddingAdjunction
  (conormalRank regularEmbedding shortExactConormalSequence smooth_differentials_finite_locally_free)
open private sectionCofanIsColimit from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.TopExteriorPullback

private theorem differentials_rank (k : Type u) [Field k] (n d : ℕ) {Z : Scheme.{u}}
    (i : Z ⟶ (projective k n).left) [IsClosedImmersion i]
    [Smooth (i ≫ (projective k n).hom)] (hZ : PureDimension Z d) :
    IsLocallyFreeOfRank (relativeDifferentials (i ≫ (projective k n).hom)) d := by
  intro z
  let : Nonempty Z := ⟨z⟩
  let p := (projective k n).hom
  have hd := (regularEmbedding k n d i hZ).1
  obtain ⟨q⟩ := shortExactConormalSequence k n i
  let A := ShortComplex.mk q.inclusion q.projection q.zero
  have hA : IsLocallyFreeOfRank A.X₁ (n - d) := conormalRank k n d i hZ
  have hB : IsLocallyFreeOfRank A.X₂ ((n - d) + d) := by
    rw [Nat.sub_add_cancel hd]
    intro y
    obtain ⟨U, hy, ⟨b⟩⟩ := TopExteriorPullback.projectiveDifferentialsRank k n (i y)
    obtain ⟨b', _⟩ := TopExteriorPullback.pullbackLocalFrame i b
    exact ⟨i ⁻¹ᵁ U, hy, ⟨b'⟩⟩
  exact DeterminantExactSequence.quotientRank A q.exact (n - d) d hA hB
    (smooth_differentials_finite_locally_free (i ≫ p)) z

set_option backward.isDefEq.respectTransparency false in
private theorem frame_sections_bijective {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {n : ℕ}
    (b : LocalFrame M U n) (V : X.Opens) (hV : V ≤ U) :
    Function.Bijective (fun r : Fin n → Γ(X, V) ↦
      ∑ j, r j • restrictSection (homOfLE hV) (b.basis (Over.mk (𝟙 U)) j)) := by
  let a : Over.mk (homOfLE hV : V ⟶ U) ⟶ Over.mk (𝟙 U) := Over.homMk (homOfLE hV)
  have ha (j : Fin n) :
      restrictSection (homOfLE hV) (b.basis (Over.mk (𝟙 U)) j) =
        b.basis (Over.mk (homOfLE hV)) j :=
    b.map_basis a j
  have h :
      (fun r : Fin n → Γ(X, V) ↦
        ∑ j, r j • restrictSection (homOfLE hV) (b.basis (Over.mk (𝟙 U)) j)) =
        (b.basis (Over.mk (homOfLE hV))).equivFun.symm := by
    funext r
    simp only [ha, Module.Basis.equivFun_symm_apply] <;> rfl
  rw [h]
  exact (b.basis (Over.mk (homOfLE hV))).equivFun.symm.bijective

/-- A compatible rank-one frame gives a trivialization of the restricted sheaf. -/
private noncomputable def trivializationOfFrame {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (b : LocalFrame M U 1) : M.restrict U.ι ≅ unit U.toScheme := by
  let s : Fin 1 → Γ(M, U) := b.basis (Over.mk (𝟙 U))
  exact (sectionCofanIsColimit s (frame_sections_bijective b)).coconePointUniqueUpToIso
    (colimitCoconeOfUnique (fun _ : Fin 1 ↦ unit U.toScheme)).isColimit

/-- The sheaf of top differential forms of the smooth projective source is a line bundle. -/
theorem canonical_isLineBundle : CanonicalIsLineBundle.{u} := by
  intro k _ n d Z i _ _ hZ z
  obtain ⟨U, hz, ⟨b⟩⟩ := exteriorPower_isLocallyFreeOfRank_one (differentials_rank k n d i hZ) z
  exact ⟨U, hz, ⟨trivializationOfFrame b⟩⟩

/-- The same top differential sheaf is quasi-coherent. -/
theorem canonical_isQuasicoherent : CanonicalIsQuasicoherent.{u} := by
  intro k _ n d Z i _ _ hZ
  apply FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent
  intro z
  obtain ⟨U, hz, ⟨e⟩⟩ := canonical_isLineBundle k n d i hZ z
  let e₁ : SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin 1)) ≅
      unit U.toScheme := coproductUniqueIso _
  exact ⟨U, hz, 1, ⟨e ≪≫ e₁.symm⟩⟩

end SchemeFoundations.SmoothProjectiveCanonicalLine
