import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Simplicial
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanProduct

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
universe u

def kanExponentialIso (A Y : SSet.{u}) :
    (ihom A).obj Y ≅ SimplicialExponential A Y :=
  NatIso.ofComponents (fun n =>
    (SSet.yonedaEquiv.symm.trans
      ((ihom.adjunction A).homEquiv (SSet.stdSimplex.obj n.unop) Y).symm).toIso)
    (by
      intro n m f
      ext x
      change uncurry (SSet.yonedaEquiv.symm (((ihom A).obj Y).map f x)) =
        A ◁ SSet.stdSimplex.map f.unop ≫ uncurry (SSet.yonedaEquiv.symm x)
      rw [← uncurry_natural_left, SSet.yonedaEquiv_symm_naturality_left]
      rfl)

theorem kanExponentialIso_pre {A B Y : SSet.{u}} (i : A ⟶ B)
    (n : ℕ) (x : ((ihom B).obj Y) _⦋n⦌) :
    (kanExponentialIso A Y).hom.app _ (((pre i).app Y).app _ x) =
      i ▷ Δ[n] ≫ (kanExponentialIso B Y).hom.app _ x := by
  change uncurry (SSet.yonedaEquiv.symm (((pre i).app Y).app _ x)) =
    i ▷ Δ[n] ≫ uncurry (SSet.yonedaEquiv.symm x)
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]

theorem kanExponentialIso_map {A E S : SSet.{u}} (p : E ⟶ S)
    (n : ℕ) (x : ((ihom A).obj E) _⦋n⦌) :
    (kanExponentialIso A S).hom.app _ (((ihom A).map p).app _ x) =
      (kanExponentialIso A E).hom.app _ x ≫ p := by
  change uncurry (SSet.yonedaEquiv.symm (((ihom A).map p).app _ x)) =
    uncurry (SSet.yonedaEquiv.symm x) ≫ p
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right]

theorem kanExponentialComparison :
  ∀ (A Y : SSet.{u}), Nonempty ((ihom A).obj Y ≅ SimplicialExponential A Y) :=
  fun A Y => ⟨kanExponentialIso A Y⟩

theorem kanFibration_iff_fibration {E S : SSet.{u}} (p : E ⟶ S) :
    IsKanFibration p ↔ Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  constructor
  · intro hp X Y i hi
    simp only [J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    exact hp n k
  · intro hp n k
    exact hp _ (horn_ι_mem_J (n+1) k)

theorem kanRelativeExponential :
  ∀ {A B E S : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ S),
    IsKanFibration p → ∀ (sq : internalHom.PullbackObjObj i p), IsKanFibration sq.π := by
  intro A B E S i hi p hp sq
  have := (kanFibration_iff_fibration p).mp hp
  exact (kanFibration_iff_fibration _).mpr (SSet.fibration_pullbackObjObjπ sq)

theorem kanRestriction :
  ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (K : SSet.{u}) [IsKanComplex K],
    IsKanFibration ((pre i).app K) := by
  intro A B i hi K hK
  exact (kanFibration_iff_fibration _).mpr inferInstance

private theorem productLift {A B E S X Y : SSet.{u}} {i : A ⟶ B} [Mono i]
    {p : E ⟶ S} (hp : IsKanFibration p) {j : X ⟶ Y}
    (hj : SSet.anodyneExtensions j) (sq : (curriedTensor SSet).PushoutObjObj i j) :
    LiftsAgainst sq.ι p :=
  SSet.anodyneExtensions_pushoutObjObjι sq hj p
    ((HomotopicalAlgebra.fibration_iff p).mp ((kanFibration_iff_fibration p).mp hp))

theorem kanProductHorn :
  ∀ {A B E S : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ S),
    IsKanFibration p → ∀ (n : ℕ) (k : Fin (n + 2))
      (sq : (curriedTensor SSet).PushoutObjObj i (HornInclusion (n+1) k)),
      LiftsAgainst sq.ι p := by
  intro A B E S i hi p hp n k sq
  exact productLift hp (SSet.anodyneExtensions.horn_ι (n := n+1) k) sq

private theorem endpointAnodyne (k : Fin 2) :
    SSet.anodyneExtensions.{u} (SSet.stdSimplex.δ k) := by
  let j : Fin 2 := 1 - k
  have h : SSet.Subcomplex.range (SSet.stdSimplex.δ.{u} k) = SSet.horn 1 j := by
    rw [SSet.stdSimplex.range_δ, SSet.horn_eq_iSup]
    apply le_antisymm
    · exact le_iSup (fun t : ({j}ᶜ : Set (Fin 2)) => SSet.stdSimplex.face {t.val}ᶜ)
        ⟨k, show k ≠ j from (show ∀ a : Fin 2, a ≠ 1 - a by decide) k⟩
    · apply iSup_le
      rintro ⟨t, ht⟩
      have ht' : t ≠ j := ht
      have : t = k := (show ∀ a b : Fin 2, b ≠ 1 - a → b = a by decide) k t ht'
      subst t
      exact le_rfl
  have ha : SSet.anodyneExtensions (Subfunctor.range (SSet.stdSimplex.δ.{u} k)).ι := by
    change SSet.anodyneExtensions (SSet.Subcomplex.range (SSet.stdSimplex.δ.{u} k)).ι
    rw [h]
    exact SSet.anodyneExtensions.horn_ι j
  refine (SSet.anodyneExtensions.arrow_mk_iso_iff ?_).2 ha
  exact Arrow.isoMk (asIso (Subfunctor.toRange _)) (Iso.refl _) (by simp)

theorem kanHomotopyExtension :
  ∀ {A B E S : SSet.{u}} (i : A ⟶ B) [Mono i] (p : E ⟶ S),
    IsKanFibration p → ∀ (k : Fin 2)
      (sq : (curriedTensor SSet).PushoutObjObj i (SSet.stdSimplex.δ k)),
      LiftsAgainst sq.ι p := by
  intro A B E S i hi p hp k sq
  exact productLift hp (endpointAnodyne k) sq

end JointFoundations.FND08
