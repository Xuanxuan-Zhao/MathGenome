import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.DerivedBarSegalComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeCubeLifting
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullback

/-! Realization of the degreewise comparison for the homotopy pullback bar model. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory
open scoped Simplicial Topology

universe u

namespace KTheoryFoundations.Topology.DerivedBarSegalComparison

open P202.Topology (homeomorph_weakHomotopyEquivalence weakHomotopyEquivalence_comp)
open RelativeCubeLifting (weakEquivalence_iff_hasRelativeCubeLifting)
open private coarsen from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback

abbrev kRealization := DerivedBarSegalComparisonSpec.kRealization
abbrev chart := @DerivedBarSegalComparisonSpec.chart
abbrev simplicialPower := DerivedBarSegalComparisonSpec.simplicialPower
abbrev powerProjection := @DerivedBarSegalComparisonSpec.powerProjection
abbrev topologicalPower := DerivedBarSegalComparisonSpec.topologicalPower

open DerivedBarSegalComparisonSpec (kificationFunctor moduleChart)

theorem chart_apply : DerivedBarSegalComparisonSpec.chartCoordinates.{u} :=
  fun _ _ _ _ _ _ ↦ rfl

/-- The underlying identity between the kification and the original realization. -/
private def realizationIso (X : SSet.{u}) :
    kRealization.obj X ≅ SSet.toTop.obj X := by
  let A := SSet.toTop.obj X
  letI : CompactlyGeneratedSpace A := compactlyGeneratedRealization X
  exact TopCat.isoOfHomeo
    { toEquiv := Equiv.refl A
      continuous_toFun := coarsen A
      continuous_invFun := (kificationContinuity A A id).2 continuous_id }

private def kProductIso {A B A' B' : TopCat.{u}} (a : A ≅ A') (b : B ≅ B') :
    compactlyGeneratedProduct A B ≅ compactlyGeneratedProduct A' B' :=
  kificationFunctor.mapIso
    (TopCat.isoOfHomeo ((TopCat.homeoOfIso a).prodCongr (TopCat.homeoOfIso b)))

private theorem kRealizationProduct (X Y : SSet.{u}) :
    ∃ e : kRealization.obj (X ⊗ Y) ≅
        compactlyGeneratedProduct (kRealization.obj X) (kRealization.obj Y),
      ∀ z, e.hom z = (kRealization.map (fst X Y) z, kRealization.map (snd X Y) z) := by
  obtain ⟨e, he⟩ := realizationProduct X Y
  refine ⟨realizationIso (X ⊗ Y) ≪≫ e ≪≫
    kProductIso (realizationIso X).symm (realizationIso Y).symm, ?_⟩
  intro z
  exact he z

private theorem weakEquivalence_iso {A B : TopCat.{u}} (e : A ≅ B) :
    IsWeakEquivalence e.hom.hom :=
  (whiteheadCompatibility _).2 (homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso e))

private theorem weakEquivalence_comp {A B C : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : IsWeakEquivalence f.hom) (hg : IsWeakEquivalence g.hom) :
    IsWeakEquivalence (f ≫ g).hom :=
  (whiteheadCompatibility _).2 (weakHomotopyEquivalence_comp f.hom g.hom
    ((whiteheadCompatibility _).1 hf) ((whiteheadCompatibility _).1 hg))

private theorem weakEquivalence_kRealization {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : IsWeakEquivalence (SSet.toTop.map f).hom) :
    IsWeakEquivalence (kRealization.map f).hom := by
  have hf : kRealization.map f =
      (realizationIso X).hom ≫ SSet.toTop.map f ≫ (realizationIso Y).inv := by
    ext x
    rfl
  rw [hf]
  exact weakEquivalence_comp _ _ (weakEquivalence_iso (realizationIso X))
    (weakEquivalence_comp _ _ h (weakEquivalence_iso (realizationIso Y).symm))

private theorem moduleChart_weakEquivalence {P S R : SSet.{u}} (a : P ⟶ S) (r : P ⟶ R)
    (h : IsWeakEquivalence (SSet.toTop.map (lift a r)).hom) :
    IsWeakEquivalence (moduleChart a r).hom := by
  obtain ⟨e, he⟩ := kRealizationProduct S R
  have hc : moduleChart a r = kRealization.map (lift a r) ≫ e.hom := by
    ext x
    change (kRealization.map a x, kRealization.map r x) =
      e.hom (kRealization.map (lift a r) x)
    rw [he]
    simp only [← TopCat.comp_app, ← Functor.map_comp, lift_fst, lift_snd]
  rw [hc]
  exact weakEquivalence_comp _ _ (weakEquivalence_kRealization h) (weakEquivalence_iso e)

/-- The exact row map is a weak equivalence under the three realized Segal conditions. -/
theorem chart_weakEquivalence : DerivedBarSegalComparisonSpec.chartWeakEquivalence.{u} := by
  intro P Q X S R L f g s r l hs hr hl
  unfold DerivedBarSegalComparisonSpec.chart
  refine weakEquivalence_comp _ _ ?_
    (PathPullback.projectedProduct_weakEquivalence _ _ _)
  apply (weakEquivalence_iff_hasRelativeCubeLifting _).2
  apply PathPullback.map_hasRelativeCubeLifting
  · exact (weakEquivalence_iff_hasRelativeCubeLifting _).1 (moduleChart_weakEquivalence _ _ hr)
  · exact (weakEquivalence_iff_hasRelativeCubeLifting _).1 (moduleChart_weakEquivalence _ _ hl)
  · exact (weakEquivalence_iff_hasRelativeCubeLifting _).1 (weakEquivalence_kRealization hs)

private def simplicialPowerZero (M : SSet.{u}) : simplicialPower M 0 ≅ Δ[0] := by
  let toPower (Y : SSet.{u}) : Y ⟶ simplicialPower M 0 :=
    { app := fun _ ↦ ↾fun _ i ↦ Fin.elim0 i
      naturality := by
        intro m m' f
        ext x
        exact funext fun i ↦ Fin.elim0 i }
  exact (IsTerminal.ofUniqueHom toPower (fun _ _ ↦ by
    ext m x
    exact funext fun i ↦ Fin.elim0 i)).uniqueUpToIso SSet.stdSimplex.isTerminalObj₀

private def simplicialPowerSucc (M : SSet.{u}) (n : ℕ) :
    simplicialPower M (n + 1) ≅ simplicialPower M n ⊗ M :=
  NatIso.ofComponents (fun m ↦
    { hom := ↾fun x ↦ (Fin.init x, x (Fin.last n))
      inv := ↾fun p ↦ Fin.snoc p.1 p.2
      hom_inv_id := by ext x; exact Fin.snoc_init_self x
      inv_hom_id := by
        ext p
        let xs : Fin n → M.obj m := p.1
        let x : M.obj m := p.2
        let ys : Fin (n + 1) → M.obj m := Fin.snoc xs x
        change (Fin.init ys, ys (Fin.last n)) = (xs, x)
        exact Prod.ext (Fin.init_snoc (α := fun _ ↦ M.obj m) x xs)
          (Fin.snoc_last (α := fun _ ↦ M.obj m) x xs) })
    (by intro m m' f; ext x; rfl)

private theorem continuous_powerProjection (A : TopCat.{u}) {n : ℕ} (i : Fin n) :
    Continuous (fun x : topologicalPower A n ↦ x i) :=
  (continuous_apply i).comp (coarsen (TopCat.of (Fin n → A)))

private def topologicalPowerSucc (A : TopCat.{u}) (n : ℕ) :
    compactlyGeneratedProduct (topologicalPower A n) A ≅ topologicalPower A (n + 1) := by
  let B := topologicalPower A n
  let D := compactlyGeneratedProduct B A
  let E := topologicalPower A (n + 1)
  letI : CompactlyGeneratedSpace D := compactlyGeneratedKification (TopCat.of (B × A))
  letI : CompactlyGeneratedSpace E := compactlyGeneratedKification (TopCat.of (Fin (n + 1) → A))
  refine TopCat.isoOfHomeo (X := D) (Y := E)
    { toEquiv :=
        { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ (A : Type u)) p.1 p.2
          invFun := fun x ↦ (Fin.init (α := fun _ ↦ (A : Type u)) x, x (Fin.last n))
          left_inv := ?_
          right_inv := ?_ }
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · rintro ⟨xs, x⟩
    exact Prod.ext (Fin.init_snoc (α := fun _ ↦ (A : Type u)) x xs)
      (Fin.snoc_last (α := fun _ ↦ (A : Type u)) x xs)
  · exact Fin.snoc_init_self
  · apply (kificationContinuity D (TopCat.of (Fin (n + 1) → A)) _).2
    refine continuous_pi (fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · convert continuous_snd.comp (coarsen (TopCat.of (B × A))) using 1
      exact funext fun p ↦ Fin.snoc_last (α := fun _ ↦ (A : Type u)) p.2 p.1
    · convert (continuous_powerProjection A j).comp
          (continuous_fst.comp (coarsen (TopCat.of (B × A)))) using 1
      exact funext fun p ↦ Fin.snoc_castSucc (α := fun _ ↦ (A : Type u)) p.2 p.1 j
  · apply (compactlyGeneratedProductContinuity E B A _).2
    refine ⟨(kificationContinuity E (TopCat.of (Fin n → A)) _).2
      (continuous_pi fun i ↦ continuous_powerProjection A i.castSucc),
      continuous_powerProjection A (Fin.last n)⟩

/-- The comparison for every finite power, with the realized map in each coordinate. -/
theorem realizationPower : DerivedBarSegalComparisonSpec.realizationPower.{u} := by
  intro M n
  induction n with
  | zero =>
    let : Unique (kRealization.obj (Δ[0] : SSet.{u})) :=
      inferInstanceAs (Unique (SSet.toTop.obj (Δ[0] : SSet.{u})))
    let : Unique (topologicalPower (kRealization.obj M) 0) :=
      ⟨⟨fun i ↦ Fin.elim0 i⟩, fun x ↦ funext fun i ↦ Fin.elim0 i⟩
    exact ⟨kRealization.mapIso (simplicialPowerZero M) ≪≫
      TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique _ _), fun _ i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨p, hp⟩ := kRealizationProduct (simplicialPower M n) M
    let d := simplicialPowerSucc M n
    refine ⟨kRealization.mapIso d ≪≫ p ≪≫ kProductIso e (Iso.refl _) ≪≫
      topologicalPowerSucc _ n, ?_⟩
    intro z i
    let y := kRealization.map d.hom z
    let a := kRealization.map (fst (simplicialPower M n) M) y
    let b := kRealization.map (snd (simplicialPower M n) M) y
    let xs : Fin n → kRealization.obj M := e.hom a
    change Fin.snoc (α := fun _ ↦ (kRealization.obj M : Type u))
      (e.hom (p.hom y).1) (p.hom y).2 i = _
    rw [hp y]
    change Fin.snoc (α := fun _ ↦ (kRealization.obj M : Type u)) xs b i = _
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · refine (Fin.snoc_last (α := fun _ ↦ (kRealization.obj M : Type u)) b xs).trans ?_
      dsimp only [b, y]
      rw [← TopCat.comp_app, ← Functor.map_comp]
      rfl
    · refine (Fin.snoc_castSucc (α := fun _ ↦ (kRealization.obj M : Type u)) b xs j).trans ?_
      change e.hom a j = _
      rw [he]
      dsimp only [a, y]
      rw [← TopCat.comp_app, ← Functor.map_comp, ← TopCat.comp_app, ← Functor.map_comp]
      rfl

end KTheoryFoundations.Topology.DerivedBarSegalComparison
