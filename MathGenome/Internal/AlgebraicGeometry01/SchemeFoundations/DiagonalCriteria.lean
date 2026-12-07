import Mathlib.AlgebraicGeometry.Morphisms.Immersion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u v

namespace SchemeFoundations.DiagonalCriteria

variable {X S Z : Scheme.{u}}

/-- The diagonal of every scheme morphism is an immersion. -/
theorem diagonal_isImmersion (f : X ⟶ S) : IsImmersion (pullback.diagonal f) :=
  inferInstance

theorem diagonal_factors_through_open (f : X ⟶ S) :
    ∃ (U : (pullback f f).Opens) (i : X ⟶ U),
      IsClosedImmersion i ∧ i ≫ U.ι = pullback.diagonal f :=
  ⟨(pullback.diagonal f).coborderRange, (pullback.diagonal f).liftCoborder,
    inferInstance, (pullback.diagonal f).liftCoborder_ι⟩

theorem isSeparated_iff_closedImmersion_diagonal (f : X ⟶ S) :
    IsSeparated f ↔ IsClosedImmersion (pullback.diagonal f) :=
  isSeparated_iff f

/-- For the diagonal, the topological closed-image condition suffices for separatedness. -/
theorem isSeparated_iff_isClosed_diagonal (f : X ⟶ S) :
    IsSeparated f ↔ IsClosed (Set.range (pullback.diagonal f)) := by
  rw [isSeparated_iff_closedImmersion_diagonal, IsClosedImmersion.iff_isPreimmersion]
  exact ⟨And.right, fun h => ⟨inferInstance, h⟩⟩

theorem quasiSeparated_iff_quasiCompact_diagonal (f : X ⟶ S) :
    QuasiSeparated f ↔ QuasiCompact (pullback.diagonal f) :=
  quasiSeparated_iff f

theorem isSeparated_iff_on_openCover (f : X ⟶ S) {I : Type v}
    (U : I → S.Opens) (hU : iSup U = ⊤) :
    IsSeparated f ↔ ∀ i, IsSeparated (f ∣_ U i) :=
  IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsSeparated) U hU

set_option backward.isDefEq.respectTransparency false in
theorem quasiSeparated_iff_on_openCover (f : X ⟶ S) {I : Type v}
    (U : I → S.Opens) (hU : iSup U = ⊤) :
    QuasiSeparated f ↔ ∀ i, QuasiSeparated (f ∣_ U i) :=
  IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @QuasiSeparated) U hU

theorem isSeparated_comp (f : X ⟶ S) (g : S ⟶ Z)
    (hf : IsSeparated f) (hg : IsSeparated g) : IsSeparated (f ≫ g) :=
  MorphismProperty.comp_mem @IsSeparated f g hf hg

theorem quasiSeparated_comp (f : X ⟶ S) (g : S ⟶ Z)
    (hf : QuasiSeparated f) (hg : QuasiSeparated g) : QuasiSeparated (f ≫ g) :=
  MorphismProperty.comp_mem @QuasiSeparated f g hf hg

theorem isSeparated_baseChange {X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {p : X' ⟶ X} {f' : X' ⟶ S'} (sq : IsPullback p f' f g)
    (hf : IsSeparated f) : IsSeparated f' :=
  MorphismProperty.of_isPullback (P := @IsSeparated) sq hf

theorem quasiSeparated_baseChange {X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {p : X' ⟶ X} {f' : X' ⟶ S'} (sq : IsPullback p f' f g)
    (hf : QuasiSeparated f) : QuasiSeparated f' :=
  MorphismProperty.of_isPullback (P := @QuasiSeparated) sq hf

theorem isSeparated_of_isAffineHom (f : X ⟶ S) (hf : IsAffineHom f) : IsSeparated f :=
  IsSeparated.of_isAffineHom f

/-- The graph of a map over the base is a closed immersion when the target is separated
over that base. -/
theorem graph_isClosedImmersion {T X S : Scheme.{u}} (f : X ⟶ S) (t : T ⟶ S) (h : T ⟶ X)
    (comm : t = h ≫ f) (hf : IsSeparated f) :
    IsClosedImmersion (pullback.lift (𝟙 T) h ((Category.id_comp t).trans comm)) := by
  subst t
  infer_instance

end SchemeFoundations.DiagonalCriteria
