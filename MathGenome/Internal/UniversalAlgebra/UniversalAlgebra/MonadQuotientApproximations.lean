import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.MonadQuotientApproximations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.CoequalizersOfFreeFinitelyPresentableAlgebras
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraCoequalizers
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.MonadAlgebraRegularImages

/-! The filtered diagram of quotients used in the proof of Result B11. -/

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- Approximate a regular quotient of a finitely presentable free algebra by
the coequalizers obtained from any small filtered presentation of its relations. -/
theorem hasMonadQuotientApproximation :
    Specs.UniversalAlgebra.hasMonadQuotientApproximation.{w, v, u} := by
  classical
  intro C _ _ _ T _ hT P _ B R q r s hq kernel J _ _ relations hfp
  let u (j : J) : T.free.obj (relations.diag.obj j) ⟶ R :=
    (T.adj.homEquiv (relations.diag.obj j) R).symm (relations.ι.app j)
  have hu {i j : J} (f : i ⟶ j) : T.free.map (relations.diag.map f) ≫ u j = u i := by
    dsimp [u]
    rw [← T.adj.homEquiv_naturality_left_symm, relations.w]
  have jointlyEpic {Y : T.Algebra} {g h : R ⟶ Y}
      (eq : ∀ j, u j ≫ g = u j ≫ h) : g = h := by
    apply T.forget.map_injective
    apply relations.isColimit.hom_ext
    intro j
    apply (T.adj.homEquiv (relations.diag.obj j) Y).symm.injective
    simpa only [Adjunction.homEquiv_naturality_right_symm] using eq j
  choose stage π hπ hreg hcolim using fun j : J =>
    exists_coequalizer_with_underlyingRegularEpi.{w, v, u} T hT (u j ≫ r) (u j ≫ s)
  let coeq (j : J) : IsColimit (Cofork.ofπ (π j) (hπ j)) := (hcolim j).some
  let (j : J) : Epi (π j) := by
    have : IsRegularEpi (π j).f := hreg j
    exact Monad.algebra_epi_of_epi T (π j)
  have eqOfMap {i j : J} (f : i ⟶ j) :
      (u i ≫ r) ≫ π j = (u i ≫ s) ≫ π j := by
    rw [← hu f]
    simpa only [Category.assoc] using
      congrArg (fun k => T.free.map (relations.diag.map f) ≫ k) (hπ j)
  let transition {i j : J} (f : i ⟶ j) : stage i ⟶ stage j :=
    Cofork.IsColimit.desc (coeq i) (π j) (eqOfMap f)
  have π_transition {i j : J} (f : i ⟶ j) : π i ≫ transition f = π j :=
    Cofork.IsColimit.π_desc' (coeq i) _ _
  let D : J ⥤ T.Algebra :=
    { obj := stage
      map := transition
      map_id i := by
        apply (cancel_epi (π i)).1
        rw [π_transition (𝟙 i), Category.comp_id]
      map_comp f g := by
        apply (cancel_epi (π _)).1
        rw [π_transition (f ≫ g), ← Category.assoc, π_transition f, π_transition g] }
  let quotient : (Functor.const J).obj (T.free.obj P) ⟶ D :=
    { app := π
      naturality i j f := by
        change 𝟙 _ ≫ π j = π i ≫ transition f
        rw [Category.id_comp, π_transition f] }
  have eqOfQ (j : J) : (u j ≫ r) ≫ q = (u j ≫ s) ≫ q := by
    simp only [Category.assoc, kernel.w]
  let d (j : J) : stage j ⟶ B := Cofork.IsColimit.desc (coeq j) q (eqOfQ j)
  have π_d (j : J) : π j ≫ d j = q := Cofork.IsColimit.π_desc' (coeq j) _ _
  let legs : D ⟶ (Functor.const J).obj B :=
    { app := d
      naturality i j f := by
        change transition f ≫ d j = d i ≫ 𝟙 _
        apply (cancel_epi (π i)).1
        rw [Category.comp_id, ← Category.assoc, π_transition f, π_d, π_d] }
  obtain ⟨coeqQ⟩ :=
    isColimit_kernelPair_of_underlyingRegularEpi.{w, v, u} T hT q r s kernel hq
  have : IsRegularEpi q.f := hq
  have : Epi q := Monad.algebra_epi_of_epi T q
  obtain ⟨j₀⟩ := IsFiltered.nonempty (C := J)
  -- After precomposing with the stage quotients, every cocone leg gives
  -- the same map from the free algebra, by passing to a common successor.
  have coconeDesc (t : Cocone D) : ∃ m : B ⟶ t.pt, ∀ j, d j ≫ m = t.ι.app j := by
    have comp {i j : J} (f : i ⟶ j) : π i ≫ t.ι.app i = π j ≫ t.ι.app j := by
      have hw : transition f ≫ t.ι.app j = t.ι.app i := t.w f
      rw [← π_transition f, Category.assoc, hw]
    have same (j : J) : π j ≫ t.ι.app j = π j₀ ≫ t.ι.app j₀ :=
      (comp (IsFiltered.leftToMax j j₀)).trans (comp (IsFiltered.rightToMax j j₀)).symm
    have eq : r ≫ π j₀ ≫ t.ι.app j₀ = s ≫ π j₀ ≫ t.ι.app j₀ := by
      apply jointlyEpic
      intro j
      rw [← same j]
      simpa only [Category.assoc] using congrArg (fun k => k ≫ t.ι.app j) (hπ j)
    let m : B ⟶ t.pt :=
      Cofork.IsColimit.desc coeqQ (π j₀ ≫ t.ι.app j₀) eq
    have hm : q ≫ m = π j₀ ≫ t.ι.app j₀ := Cofork.IsColimit.π_desc' coeqQ _ _
    refine ⟨m, fun j => (cancel_epi (π j)).1 ?_⟩
    rw [← Category.assoc, π_d, hm, same j]
  choose desc fac using coconeDesc
  let pres : ColimitPresentation J B :=
    { diag := D
      ι := legs
      isColimit :=
        { desc := desc
          fac := fac
          uniq t m hm := by
            have h : d j₀ ≫ m = t.ι.app j₀ := hm j₀
            apply (cancel_epi q).1
            rw [← π_d j₀, Category.assoc, Category.assoc, h, fac] } }
  refine ⟨{
    presentation := pres
    quotient := quotient
    condition := hπ
    isCoequalizer := coeq
    regularEpi_quotient := hreg
    quotient_comp_ι := π_d
    epi_map := ?_
    finitelyPresentable := ?_ }⟩
  · intro i j f
    change Epi (transition f)
    exact epi_of_epi_fac (π_transition f)
  · intro j
    let : IsFinitelyPresentable.{w} (relations.diag.obj j) := hfp j
    exact isFinitelyPresentable_of_isCoequalizer_freeObj.{w, v, u} T hT _ (coeq j)

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Every kernel pair of a regular quotient of a finitely presentable free
algebra admits the filtered approximation. -/
theorem existsMonadQuotientApproximation :
    Specs.UniversalAlgebra.existsMonadQuotientApproximation.{w, v, u} := by
  intro C _ _ _ T _ hT P _ B R q r s hq kernel
  obtain ⟨G, _, hG⟩ := HasCardinalFilteredGenerator.exists_generator C Cardinal.aleph0.{w}
  obtain ⟨J, _, hJ, ⟨relations⟩⟩ := hG.exists_colimitsOfShape (T.forget.obj R)
  let : IsFiltered J := (isCardinalFiltered_aleph0_iff J).1 hJ
  have hfp (j : J) : IsFinitelyPresentable.{w} (relations.diag.obj j) :=
    hG.le_isCardinalPresentable _ (relations.prop_diag_obj j)
  exact ⟨J, inferInstance, inferInstance, relations.toColimitPresentation, hfp,
    hasMonadQuotientApproximation.{w, v, u} T hT q r s hq kernel
      relations.toColimitPresentation hfp⟩

end UniversalAlgebra
