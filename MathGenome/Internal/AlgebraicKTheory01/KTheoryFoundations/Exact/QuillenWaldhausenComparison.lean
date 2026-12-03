import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenWaldhausenComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenWaldhausenFlagComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedRealizationWhitehead

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.ConnectiveSpectrum
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology

universe u v

namespace KTheoryFoundations.QuillenWaldhausen

open Specs.C09 Specs.C09Flags IntervalNerveSpec
open TopologyModelSpec TopologyBisimplicialSpec
open Waldhausen (WaldhausenStructure)
open Waldhausen.SConstructionSpec

open private weakEquivalence_of_homotopyInverse from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

attribute [local instance] Specs.C03.categoryValue

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private def isoDiagramProperty (D : Type u) [Category.{u} D] (m : SimplexCategory) :
    ObjectProperty (Fin (m.len + 1) ⥤ D) :=
  fun X => ∀ ⦃i j⦄ (f : i ⟶ j), IsIso (X.map f)

private abbrev IsoDiagrams (D : Type u) [Category.{u} D] (m : SimplexCategory) :=
  (isoDiagramProperty D m).FullSubcategory

private def constantIsoDiagram (D : Type u) [Category.{u} D] (m : SimplexCategory) :
    D ⥤ IsoDiagrams D m :=
  (isoDiagramProperty D m).lift (Functor.const _) (fun X i j f => by
    change IsIso (𝟙 X)
    infer_instance)

private def isoDiagramEvaluation (D : Type u) [Category.{u} D] (m : SimplexCategory) :
    IsoDiagrams D m ⥤ D :=
  (isoDiagramProperty D m).ι ⋙ (evaluation _ _).obj 0

private def constantIsoDiagramEquiv (D : Type u) [Category.{u} D] (m : SimplexCategory) :
    D ≌ IsoDiagrams D m :=
  CategoryTheory.Equivalence.mk (constantIsoDiagram D m) (isoDiagramEvaluation D m)
    (Iso.refl _) (NatIso.ofComponents (fun (X : IsoDiagrams D m) =>
      ObjectProperty.isoMk (P := isoDiagramProperty D m)
        (NatIso.ofComponents (fun i => by
          let f : (0 : Fin (m.len + 1)) ⟶ i := homOfLE (Fin.zero_le i)
          exact @asIso D _ _ _ (X.obj.map f) (X.property f)) (by
            intro i j f
            change 𝟙 _ ≫ X.obj.map (homOfLE (Fin.zero_le j)) =
              X.obj.map (homOfLE (Fin.zero_le i)) ≫ X.obj.map f
            rw [Category.id_comp, ← CategoryTheory.Functor.map_comp]
            rfl))) (by
      intro X Y f
      apply ObjectProperty.hom_ext
      ext i
      exact (f.hom.naturality (homOfLE (Fin.zero_le i))).symm))

private def transposeString {D : Type u} [Category.{u} D] {m n : SimplexCategory}
    (x : Fin (m.len + 1) ⥤ Core (Fin (n.len + 1) ⥤ D)) :
    Fin (n.len + 1) ⥤ IsoDiagrams D m :=
  (isoDiagramProperty D m).lift (x ⋙ Core.inclusion _).flip (fun i a b f => by
    change IsIso ((x.map f).iso.hom.app i)
    infer_instance)

private def untransposeString {D : Type u} [Category.{u} D] {m n : SimplexCategory}
    (x : Fin (n.len + 1) ⥤ IsoDiagrams D m) : Fin (m.len + 1) ⥤ Core (Fin (n.len + 1) ⥤ D) where
  obj i := ⟨((x ⋙ (isoDiagramProperty D m).ι).flip).obj i⟩
  map {i j} f := ⟨NatIso.ofComponents (fun a => by
    letI := (x.obj a).property f
    exact asIso ((x.obj a).obj.map f))
    (by intro a b g; exact ((x.map g).hom.naturality f).symm)⟩
  map_id i := by
    apply Core.hom_ext
    ext a
    exact (x.obj a).obj.map_id i
  map_comp f g := by
    apply Core.hom_ext
    ext a
    exact (x.obj a).obj.map_comp f g

private def transposedRow {E : Type u} [Category.{u} E] [Preadditive E]
    [HasFiniteBiproducts E] (A : ExactStructure E) (m : SimplexCategory) :
    (rows.obj (transpose.obj (stringDoubleNerve A))).obj (op m) ≅
      nerve (IsoDiagrams (QuillenCategory A) m) :=
  NatIso.ofComponents (fun n => {
    hom := ↾fun x => transposeString (n := n.unop) x
    inv := ↾fun x => untransposeString (n := n.unop) x
    hom_inv_id := by
      apply ConcreteCategory.hom_ext
      intro x
      change untransposeString (transposeString x) = x
      refine CategoryTheory.Functor.ext (F := untransposeString (transposeString x)) (G := x)
        (fun _ => rfl) ?_
      intro i j f
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      apply Core.hom_ext
      exact NatTrans.ext rfl
    inv_hom_id := by
      apply ConcreteCategory.hom_ext
      intro x
      change transposeString (untransposeString x) = x
      refine CategoryTheory.Functor.ext (F := transposeString (untransposeString x)) (G := x) (fun _ => rfl) ?_
      intros
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact ObjectProperty.hom_ext _ (NatTrans.ext rfl) }) (by
    intro n k f
    apply ConcreteCategory.hom_ext
    intro x
    rfl)

private theorem constantStrings_weak {E : Type u} [Category.{u} E] [Preadditive E]
    [HasFiniteBiproducts E] (A : ExactStructure E) :
    IsWeakEquivalence (bisimplicialRealization.map (constantStrings A)).hom := by
  apply KTheoryFoundations.Topology.bisimplicialWeakEquivalence
  right
  intro m
  let e := transposedRow A m.unop
  let f := ((rows.map (transpose.map (constantStrings A))).app m)
  have hf : f ≫ e.hom = nerveMap (constantIsoDiagram (QuillenCategory A) m.unop) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have h := KTheoryFoundations.Topology.classifyingEquivalence
    (constantIsoDiagramEquiv (QuillenCategory A) m.unop)
  have h' := weakEquivalence_of_homotopyInverse _ h
  change IsWeakEquivalence (realization.map f).hom
  have hc : realization.map f ≫ realization.map e.hom =
      realization.map (nerveMap (constantIsoDiagram (QuillenCategory A) m.unop)) := by
    rw [← Functor.map_comp, hf]
  apply (KTheoryFoundations.Topology.whiteheadCompatibility _).mpr
  apply P202.Topology.weakHomotopyEquivalence_of_comp _ (realization.map e.hom).hom
  · exact P202.Topology.homeomorph_weakHomotopyEquivalence
      (TopCat.homeoOfIso (realization.mapIso e))
  · apply (KTheoryFoundations.Topology.whiteheadCompatibility _).mp
    change IsWeakEquivalence (realization.map f ≫ realization.map e.hom).hom
    rw [hc]
    change IsWeakEquivalence
      (classifyingSpace.map (constantIsoDiagramEquiv (QuillenCategory A) m.unop).functor.toCatHom).hom
    exact h'

private abbrev comparisonNerve {E : Type u} [Category.{u} E] [Preadditive E]
    [HasFiniteBiproducts E] {A : ExactStructure E} {W : WaldhausenStructure E}
    (T : Comparison A W) :
    horizontalPairedSubdivision.obj (doubleNerve W) ⟶ stringDoubleNerve A :=
  Functor.uncurry.map (Functor.whiskerRight T.simplicialMap nerveFunctor)

private theorem comparisonNerve_weak {E : Type u} [Category.{u} E] [Preadditive E]
    [HasFiniteBiproducts E] {A : ExactStructure E} {W : WaldhausenStructure E}
    (T : Comparison A W) (hT : ∀ n, (T.degree n).IsEquivalence) :
    IsWeakEquivalence (bisimplicialRealization.map (comparisonNerve T)).hom := by
  apply KTheoryFoundations.Topology.bisimplicialWeakEquivalence
  left
  intro n
  let := hT n.unop
  let L := pairedOrdinal.op ⋙ simplicialWeakS W ⋙ nerveFunctor
  let R := simplicialStrings A ⋙ nerveFunctor
  let f : L ⟶ R := Functor.whiskerRight T.simplicialMap nerveFunctor
  let eL := (Functor.currying.unitIso.app L).app n
  let eR := (Functor.currying.unitIso.app R).app n
  let g := (rows.map (comparisonNerve T)).app n
  have hs : f.app n ≫ eR.hom = eL.hom ≫ g :=
    congrArg (fun t => NatTrans.app t n) (Functor.currying.unitIso.hom.naturality f)
  have hg : g = eL.inv ≫ f.app n ≫ eR.hom := by
    rw [hs, Iso.inv_hom_id_assoc]
  change IsWeakEquivalence (realization.map g).hom
  rw [hg, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  apply (KTheoryFoundations.Topology.whiteheadCompatibility _).mpr
  apply P202.Topology.weakHomotopyEquivalence_comp
  · exact P202.Topology.homeomorph_weakHomotopyEquivalence
      (TopCat.homeoOfIso (realization.mapIso eL.symm))
  · apply P202.Topology.weakHomotopyEquivalence_comp
    · apply (KTheoryFoundations.Topology.whiteheadCompatibility _).mp
      change IsWeakEquivalence (classifyingSpace.map (T.degree n.unop).toCatHom).hom
      exact weakEquivalence_of_homotopyInverse _
        (KTheoryFoundations.Topology.classifyingEquivalence (T.degree n.unop).asEquivalence)
    · exact P202.Topology.homeomorph_weakHomotopyEquivalence
        (TopCat.homeoOfIso (realization.mapIso eR))



section Pointing

open ContinuousMap

private def homotopyPrecomp {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {y : Y} {f g : C(Y, Z)} (H : f.HomotopyRel g {y}) (a : C(X, Y))
    (ha : a x = y) : (f.comp a).HomotopyRel (g.comp a) {x} := by
  refine ⟨H.toHomotopy.compContinuousMap a, ?_⟩
  intro t v hv
  apply H.eq_fst
  obtain rfl : v = x := hv
  exact ha

private theorem homotopicPrecomp {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {y : Y} {f g : C(Y, Z)} (H : f.HomotopicRel g {y}) (a : C(X, Y))
    (ha : a x = y) : (f.comp a).HomotopicRel (g.comp a) {x} :=
  H.map fun h => homotopyPrecomp h a ha

private def composeEquiv {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x : X} {y : Y} {z : Z}
    (d : BasedHomotopyEquiv y z) (e : BasedHomotopyEquiv x y) : BasedHomotopyEquiv x z where
  forward := d.forward.comp e.forward
  backward := e.backward.comp d.backward
  left := by
    have h := (homotopyPrecomp d.left e.forward.map e.forward.point).compContinuousMap e.backward.map
    exact (by simpa only [P202Specs.Topology.PointedMap.comp, P202Specs.Topology.PointedMap.id, comp_assoc, id_comp] using h :
      ((e.backward.comp d.backward).comp (d.forward.comp e.forward)).map.HomotopyRel
        (e.backward.comp e.forward).map {x}).trans e.left
  right := by
    have h := (homotopyPrecomp e.right d.backward.map d.backward.point).compContinuousMap d.forward.map
    exact (by simpa only [P202Specs.Topology.PointedMap.comp, P202Specs.Topology.PointedMap.id, comp_assoc, id_comp] using h :
      ((d.forward.comp e.forward).comp (e.backward.comp d.backward)).map.HomotopyRel
        (d.forward.comp d.backward).map {z}).trans d.right

private def invertEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : BasedHomotopyEquiv x y) : BasedHomotopyEquiv y x :=
  ⟨e.backward, e.forward, e.right, e.left⟩

private def pointedIso {X Y : TopCat.{u}} {x : X} {y : Y}
    (p : X ≅ Y) (hp : p.hom x = y) : BasedHomotopyEquiv x y where
  forward := ⟨p.hom.hom, hp⟩
  backward := ⟨p.inv.hom, hp ▸ p.hom_inv_id_apply x⟩
  left := by
    change (p.inv.hom.comp p.hom.hom).HomotopyRel (ContinuousMap.id X) {x}
    rw [show p.inv.hom.comp p.hom.hom = ContinuousMap.id X from
      congrArg TopCat.Hom.hom p.hom_inv_id]
    exact HomotopyRel.refl _ _
  right := by
    change (p.hom.hom.comp p.inv.hom).HomotopyRel (ContinuousMap.id Y) {y}
    rw [show p.hom.hom.comp p.inv.hom = ContinuousMap.id Y from
      congrArg TopCat.Hom.hom p.inv_hom_id]
    exact HomotopyRel.refl _ _

open private realizationMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private abbrev one : BisimplicialSet.{u} := (Functor.const _).obj PUnit.{u + 1}

private theorem paired_preserves_zero {E : Type u} [Category.{u} E]
    (W : WaldhausenStructure E)
    (p : horizontalPairedSubdivision.{u} ⋙ bisimplicialRealization ≅ bisimplicialRealization) :
    p.hom.app (doubleNerve W) (subdividedZero W) = realizedBasepoint W := by
  let i : one ⟶ doubleNerve W :=
    { app n := ↾fun _ => (Functor.const _).obj (⟨zeroFlag W n.1.unop.len⟩ : wS W n.1.unop.len)
      naturality := by
        intro a b f
        apply ConcreteCategory.hom_ext
        intro z
        rfl }
  let x : bisimplicialRealization.obj (horizontalPairedSubdivision.obj one) :=
    vertex (X := bisimplicialDiagonal.obj (horizontalPairedSubdivision.obj one)) PUnit.unit
  have hsub : bisimplicialRealization.map (horizontalPairedSubdivision.map i) x =
      subdividedZero W := by
    exact KTheoryFoundations.Topology.vertexNaturality _ _
  rw [← hsub]
  have h := congrArg (fun f : _ ⟶ _ => TopCat.Hom.hom f x) (p.hom.naturality i)
  change p.hom.app (doubleNerve W) (bisimplicialRealization.map
    (horizontalPairedSubdivision.map i) x) = bisimplicialRealization.map i (p.hom.app one x) at h
  rw [h]
  have hi : bisimplicialDiagonal.map i =
      SSet.const (nerveEquiv.symm (⟨zeroFlag W 0⟩ : wS W 0)) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  change realization.map (bisimplicialDiagonal.map i) (p.hom.app one x) = _
  rw [hi]
  exact realizationMap_const _ _

private theorem comparisonNerve_vertex {E : Type u} [Category.{u} E] [Preadditive E]
    [HasFiniteBiproducts E] {A : ExactStructure E} {W : WaldhausenStructure E}
    (hW : Models A W) (T : Comparison A W) :
    (bisimplicialDiagonal.map (comparisonNerve T)).app (op ⦋0⦌)
      (nerveEquiv.symm (⟨zeroFlag W 1⟩ : wS W 1)) =
      (bisimplicialDiagonal.map (constantStrings A)).app (op ⦋0⦌)
        (nerveEquiv.symm (⟨A.zeroObject⟩ : QuillenCategory A)) := by
  change (nerveMap (T.degree ⦋0⦌)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (⟨zeroFlag W 1⟩ : wS W 1)) = _
  rw [nerveMap_app_mk₀]
  apply congrArg ComposableArrows.mk₀
  apply congrArg Core.mk
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i
    exact congrArg QuillenObject.mk (((T.formula ⦋0⦌).1 _ _).trans hW.1)
  · intro i j f
    have hij : i = j := (Fin.eq_zero i).trans (Fin.eq_zero j).symm
    subst j
    have hf : f = 𝟙 i := Subsingleton.elim _ _
    subst f
    simp

private theorem pointedZigzag {X Y Z : SSet.{u}} {U : TopCat.{u}}
    (p : realization.obj X ≅ U) (t : X ⟶ Z) (j : Y ⟶ Z)
    (v : X _⦋0⦌) (a : Y _⦋0⦌) (x : U) (hp : p.hom (vertex v) = x)
    (htj : t.app _ v = j.app _ a)
    (ht : IsWeakEquivalence (realization.map t).hom)
    (hj : IsWeakEquivalence (realization.map j).hom) :
    ∃ e : BasedHomotopyEquiv x (vertex a),
      ((realization.map j).hom.comp (e.forward.map.comp p.hom.hom)).HomotopicRel
        (realization.map t).hom {vertex v} := by
  let b := j.app (op ⦋0⦌) a
  obtain ⟨jE, hj⟩ := KTheoryFoundations.Topology.realizedPointedWhitehead j a b rfl hj
  obtain ⟨tE, ht⟩ := KTheoryFoundations.Topology.realizedPointedWhitehead t v b htj ht
  let e := pointedIso p hp
  refine ⟨composeEquiv (invertEquiv jE) (composeEquiv tE (invertEquiv e)), ?_⟩
  change ((realization.map j).hom.comp
    (jE.backward.map.comp (tE.forward.map.comp (e.backward.map.comp e.forward.map)))).HomotopicRel
      (realization.map t).hom {vertex v}
  rw [← hj, ← ht]
  have he : e.backward.map.comp e.forward.map = ContinuousMap.id _ :=
    congrArg TopCat.Hom.hom p.hom_inv_id
  rw [he, comp_id, ← comp_assoc]
  exact ⟨by simpa only [P202Specs.Topology.PointedMap.comp, P202Specs.Topology.PointedMap.id, id_comp] using homotopyPrecomp jE.right tE.forward.map tE.forward.point⟩

private theorem existsSpaceComparison {E : Type u} [Category.{u} E] [Preadditive E]
    [HasFiniteBiproducts E] {A : ExactStructure E} {W : WaldhausenStructure E}
    (hW : Models A W)
    (p : horizontalPairedSubdivision.{u} ⋙ bisimplicialRealization ≅ bisimplicialRealization) :
    Nonempty (SpaceComparison A W p) := by
  obtain ⟨T, hT⟩ := flagComparison A W hW
  have hp := paired_preserves_zero W p
  obtain ⟨e, he⟩ := pointedZigzag
    (p.app (doubleNerve W))
    (bisimplicialDiagonal.map (comparisonNerve T))
    (bisimplicialDiagonal.map (constantStrings A))
    (nerveEquiv.symm (⟨zeroFlag W 1⟩ : wS W 1))
    (nerveEquiv.symm (⟨A.zeroObject⟩ : QuillenCategory A)) (realizedBasepoint W) hp
    (comparisonNerve_vertex hW T) (comparisonNerve_weak T hT) (constantStrings_weak A)
  exact ⟨⟨T, hT, hp, e, he⟩⟩

end Pointing

open private piSuccMap_comp piSuccMap_of_homotopy piSuccMap_id loopHomotopy loopMap_comp
  positiveAdjunction_rep
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

section Groups

open QuillenKSpace

private def groupEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : BasedHomotopyEquiv x y) (n : ℕ) :
    PiSucc n x ≃* PiSucc n y := by
  refine MulEquiv.ofBijective (piSuccMap n e.forward) ⟨?_, ?_⟩
  · have h := piSuccMap_of_homotopy ⟨e.left⟩ n
    rw [piSuccMap_comp, piSuccMap_id] at h
    exact (show Function.LeftInverse (piSuccMap n e.backward) (piSuccMap n e.forward)
      from DFunLike.congr_fun h).injective
  · have h := piSuccMap_of_homotopy ⟨e.right⟩ n
    rw [piSuccMap_comp, piSuccMap_id] at h
    exact (show Function.RightInverse (piSuccMap n e.backward) (piSuccMap n e.forward)
      from DFunLike.congr_fun h).surjective

private def compareGroups {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : BasedHomotopyEquiv x y) : GroupComparison e where
  groups := groupEquiv e
  formula _ := rfl
  components := (zeroAdjunctionIso x).trans (groupEquiv e 0)
  components_formula a := (zeroAdjunction_natural e.forward a).symm
  positive n := (positiveAdjunctionIso x n).trans (groupEquiv e (n + 1))
  positive_formula := ⟨positiveAdjunctionIso y, fun _ _ h => positiveAdjunction_rep _ _ h,
    fun n => (positiveAdjunction_natural e.forward n).symm⟩

end Groups

open private exactWaldhausenFunctor exactNormalized normalizedZero exactDegreeIso
  formula_unique from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenWaldhausenFlagComparison

section Naturality

open QuillenCategory (ofIso of)

private theorem functor_eq_of_iso_components {C : Type v} {D : Type u}
    [Category.{v} C] [Category.{u} D] {K L R : C ⥤ D}
    (α : K ≅ L) (β : K ≅ R) (h : ∀ x, L.obj x = R.obj x)
    (hh : ∀ x, α.hom.app x ≫ eqToHom (h x) = β.hom.app x) : L = R := by
  refine CategoryTheory.Functor.ext h ?_
  intro x y f
  have : IsIso (α.hom.app x) := inferInstance
  apply (cancel_epi (α.hom.app x)).mp
  calc
    α.hom.app x ≫ L.map f = K.map f ≫ α.hom.app y := (α.hom.naturality f).symm
    _ = K.map f ≫ β.hom.app y ≫ eqToHom (h y).symm := by
      rw [← hh]
      simp
    _ = β.hom.app x ≫ R.map f ≫ eqToHom (h y).symm := β.hom.naturality_assoc f _
    _ = _ := by rw [← hh]; simp [Category.assoc]

variable {E D : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  [Category.{u} D] [Preadditive D] [HasFiniteBiproducts D]
  {A : ExactStructure E} {B : ExactStructure D}
  {W : WaldhausenStructure E} {V : WaldhausenStructure D} {F : E ⥤ D}

private def normalizedQComponent (V : WaldhausenStructure D) (Y : QuillenCategory B) :
    Y ≅ of B (normalizedObj V Y.obj) :=
  ofIso (normalizationIso V Y.obj)

private def normalizedQFunctor (V : WaldhausenStructure D) (B : ExactStructure D) :
    QuillenCategory B ⥤ QuillenCategory B where
  obj Y := of B (normalizedObj V Y.obj)
  map {X Y} f := (normalizedQComponent V X).inv ≫ f ≫ (normalizedQComponent V Y).hom
  map_id _ := by simp
  map_comp _ _ := by simp

private def normalizedQIso (V : WaldhausenStructure D) (B : ExactStructure D) :
    𝟭 (QuillenCategory B) ≅ normalizedQFunctor V B :=
  NatIso.ofComponents (normalizedQComponent V) (by
    intro X Y f
    simp [normalizedQFunctor])

private abbrev normQ (V : WaldhausenStructure D) (hF : A.IsExactFunctor B F) :=
  QuillenCategory.map hF ⋙ normalizedQFunctor V B

private def normQIso (V : WaldhausenStructure D) (hF : A.IsExactFunctor B F) :
    QuillenCategory.map hF ≅ normQ V hF :=
  CategoryTheory.Functor.isoWhiskerLeft (QuillenCategory.map hF) (normalizedQIso V B)

private theorem degrees_natural_strict (hW : Models A W) (hV : Models B V)
    (hF : A.IsExactFunctor B F) (n : SimplexCategory) :
    degreeComparison hW n ⋙ mapStrings (normQ V hF) n =
      mapWeakSStrict W V (F ⋙ normalizeZeros V) (exactNormalized hW hV hF)
        (normalizedZero hW hV hF) (doubled n).len ⋙ degreeComparison hV n := by
  let α := CategoryTheory.Functor.isoWhiskerLeft (degreeComparison hW n)
    (((Functor.whiskeringRight _ _ _).mapIso (normQIso V hF)).core)
  let β := exactDegreeIso hW hV hF n
  have e (X : wS W (doubled n).len) :
      ((degreeComparison hW n ⋙ mapStrings (normQ V hF) n).obj X).of =
      ((mapWeakSStrict W V (F ⋙ normalizeZeros V) (exactNormalized hW hV hF)
        (normalizedZero hW hV hF) (doubled n).len ⋙ degreeComparison hV n).obj X).of := by
    let Lx := ((degreeComparison hW n ⋙ mapStrings (normQ V hF) n).obj X).of
    let Rx := ((mapWeakSStrict W V (F ⋙ normalizeZeros V) (exactNormalized hW hV hF)
      (normalizedZero hW hV hF) (doubled n).len ⋙ degreeComparison hV n).obj X).of
    let Kx := ((degreeComparison hW n ⋙ mapStrings (QuillenCategory.map hF) n).obj X).of
    let αX : Kx ≅ Lx := (α.hom.app X).iso
    let βX : Kx ≅ Rx := (β.hom.app X).iso
    refine functor_eq_of_iso_components αX βX (fun _ => rfl) ?_
    intro i
    rw [eqToHom_refl]
    exact Category.comp_id (αX.hom.app i)
  apply functor_eq_of_iso_components α β (fun X => congrArg Core.mk (e X))
  intro X
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  change (α.hom.app X).iso.hom.app i ≫
      ((eqToHom (congrArg Core.mk (e X)) : _ ⟶ _).iso.hom).app i = _
  have heq {L R : Fin (n.len + 1) ⥤ QuillenCategory B} (h : L = R) :
      (eqToHom (congrArg Core.mk h)).iso.hom = eqToHom h := by cases h; rfl
  rw [heq (e X), eqToHom_app (e X) i]
  have hi : Functor.congr_obj (e X) i = rfl := Subsingleton.elim _ _
  rw [hi, eqToHom_refl]
  exact Category.comp_id ((α.hom.app X).iso.hom.app i)

private def stringMap (h : QuillenCategory A ⥤ QuillenCategory B) :
    stringDoubleNerve A ⟶ stringDoubleNerve B :=
  Functor.uncurry.map (Functor.whiskerRight
    ({ app := fun n => (mapStrings h n.unop).toCatHom
       naturality := by intro n m f; rfl } : simplicialStrings A ⟶ simplicialStrings B)
    nerveFunctor)

private def verticalMap (f : nerve (QuillenCategory A) ⟶ nerve (QuillenCategory B)) :
    constantVertical (nerve (QuillenCategory A)) ⟶ constantVertical (nerve (QuillenCategory B)) :=
  Functor.whiskerLeft (CategoryTheory.Prod.fst _ _) f

private theorem section_natural (h : QuillenCategory A ⥤ QuillenCategory B) :
    constantStrings A ≫ stringMap h = verticalMap (nerveMap h) ≫ constantStrings B := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  change (Fin (n.1.unop.len + 1) ⥤ QuillenCategory A) at x
  change (Functor.const _).obj (Core.mk x) ⋙ mapStrings h n.1.unop =
    (Functor.const _).obj (Core.mk (x ⋙ h))
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i; rfl
  · intro i j f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (mapStrings h n.1.unop).map_id _

private theorem flagNerve_natural (hW : Models A W) (hV : Models B V)
    (hF : A.IsExactFunctor B F) (T : Comparison A W) (U : Comparison B V) :
    comparisonNerve T ≫ stringMap (normQ V hF) =
      horizontalPairedSubdivision.map (exactDoubleNerve W V (F ⋙ normalizeZeros V)
        (exactNormalized hW hV hF) (normalizedZero hW hV hF)) ≫ comparisonNerve U := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  have ht := formula_unique (T.formula n.1.unop) (degreeComparison_formula hW n.1.unop)
  have hu := formula_unique (U.formula n.1.unop) (degreeComparison_formula hV n.1.unop)
  change x ⋙ (T.degree n.1.unop ⋙ mapStrings (normQ V hF) n.1.unop) =
    x ⋙ (mapWeakSStrict W V (F ⋙ normalizeZeros V) (exactNormalized hW hV hF)
      (normalizedZero hW hV hF) (doubled n.1.unop).len ⋙ U.degree n.1.unop)
  rw [ht, hu, degrees_natural_strict hW hV hF]

end Naturality

section ComparisonNaturality

open ContinuousMap

private theorem cancelPostcomp {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {y : Y} {z : Z} {f g : C(X, Y)} (e : BasedHomotopyEquiv y z)
    (hf : f x = y) (hg : g x = y)
    (h : (e.forward.map.comp f).HomotopicRel (e.forward.map.comp g) {x}) :
    f.HomotopicRel g {x} := by
  have hl : ∀ (k : C(X, Y)), k x = y →
      (e.backward.map.comp (e.forward.map.comp k)).HomotopicRel k {x} := by
    intro k hk
    exact ⟨by simpa only [P202Specs.Topology.PointedMap.comp, P202Specs.Topology.PointedMap.id,
      comp_assoc, id_comp] using homotopyPrecomp e.left k hk⟩
  exact (hl f hf).symm.trans ((h.comp_continuousMap e.backward.map).trans (hl g hg))

private theorem naturalZigzag
    {S S' R R' Q Q' Z Z' : TopCat.{u}}
    {s : S} {s' : S'} {r : R} {r' : R'} {q : Q} {q' : Q'} {z' : Z'}
    (p : S ≅ R) (p' : S' ⟶ R') (hp : p.hom s = r)
    (t : S ⟶ Z) (t' : S' ⟶ Z') (j : Q ⟶ Z)
    (j' : BasedHomotopyEquiv q' z')
    (e : BasedHomotopyEquiv r q) (e' : BasedHomotopyEquiv r' q')
    (f : BasedMap r r') (g : BasedMap q q')
    (L : S ⟶ S') (N : Z ⟶ Z') (hL : L s = s')
    (hpL : f.map.comp p.hom.hom = p'.hom.comp L.hom)
    (hjN : N.hom.comp j.hom = j'.forward.map.comp g.map)
    (htN : N.hom.comp t.hom = t'.hom.comp L.hom)
    (h : (j.hom.comp (e.forward.map.comp p.hom.hom)).HomotopicRel t.hom {s})
    (h' : (j'.forward.map.comp (e'.forward.map.comp p'.hom)).HomotopicRel t'.hom {s'}) :
    (g.map.comp e.forward.map).HomotopicRel (e'.forward.map.comp f.map) {r} := by
  have h₁ := h.comp_continuousMap N.hom
  rw [← comp_assoc N.hom j.hom, hjN, htN, comp_assoc] at h₁
  have h₂ := homotopicPrecomp h' L.hom hL
  have h₄ :
      ((j'.forward.map.comp (g.map.comp e.forward.map)).comp p.hom.hom).HomotopicRel
      ((j'.forward.map.comp (e'.forward.map.comp f.map)).comp p.hom.hom) {s} := by
    simp only [comp_assoc, hpL]
    exact h₁.trans (by simpa only [comp_assoc] using h₂.symm)
  have h₅ := homotopicPrecomp h₄ p.inv.hom (hp ▸ p.hom_inv_id_apply s)
  have hpi : p.hom.hom.comp p.inv.hom = ContinuousMap.id R :=
    congrArg TopCat.Hom.hom p.inv_hom_id
  simp only [comp_assoc, hpi, comp_id] at h₅
  exact cancelPostcomp j'
    ((congrArg g.map e.forward.point).trans g.point)
    ((congrArg e'.forward.map f.point).trans e'.forward.point) h₅

open private qZero pointedQFunctor_zero zeroHomSubsingleton
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

variable {E D : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
  [Category.{u} D] [Preadditive D] [HasFiniteBiproducts D]
  {A : ExactStructure E} {B : ExactStructure D}
  {W : WaldhausenStructure E} {V : WaldhausenStructure D} {F : E ⥤ D}

private theorem normQ_zero (hV : Models B V) (hF : A.IsExactFunctor B F) :
    (normQ V hF).obj (qZero A) = qZero B := by
  have : F.Additive := hF.additive
  exact congrArg QuillenObject.mk ((ite_eq_left (F.map_isZero A.isZero_zeroObject)).trans hV.1)

private def bqNormMap (hV : Models B V) (hF : A.IsExactFunctor B F) :
    BasedMap (Specs.C04.zeroVertex A) (Specs.C04.zeroVertex B) :=
  ⟨(classifyingSpace.map (normQ V hF).toCatHom).hom,
    (KTheoryFoundations.Topology.basedClassifyingMap (normQ V hF) (qZero A)).point.trans
      (congrArg classifyingVertex (normQ_zero hV hF))⟩

private theorem bqNormMap_homotopy (hV : Models B V) (hF : A.IsExactFunctor B F) :
    (QuillenKSpace.bqMap hF).map.HomotopicRel (bqNormMap hV hF).map {Specs.C04.zeroVertex A} := by
  let η := (QuillenKSpace.pointedQIso hF).symm ≪≫ normQIso V hF
  have hF₀ := pointedQFunctor_zero hF
  have hG₀ := normQ_zero hV hF
  have hh : HEq (η.hom.app (qZero A)) (𝟙 (qZero B)) := by
    let b := qZero B
    let : Subsingleton (b ⟶ b) := zeroHomSubsingleton (A := B) (X := b) (Y := b)
      B.isZero_zeroObject B.isZero_zeroObject
    have eq : eqToHom hF₀.symm ≫ η.hom.app (qZero A) ≫ eqToHom hG₀ = 𝟙 b :=
      Subsingleton.elim _ _
    exact (comp_eqToHom_heq (η.hom.app (qZero A)) hG₀).symm.trans
      ((eqToHom_comp_heq (η.hom.app (qZero A) ≫ eqToHom hG₀) hF₀.symm).symm.trans (heq_of_eq eq))
  refine ⟨⟨QuillenKSpace.classifyingIsoHomotopy η, ?_⟩⟩
  intro t a ha
  obtain rfl : a = Specs.C04.zeroVertex A := ha
  exact (QuillenKSpace.classifyingIsoHomotopy_fixed η _ _ hF₀ hG₀ hh t).trans
    (QuillenKSpace.bqMap hF).point.symm

private theorem spaceComparison_natural
    (p : horizontalPairedSubdivision.{u} ⋙ bisimplicialRealization ≅ bisimplicialRealization)
    (hW : Models A W) (hV : Models B V) (hF : A.IsExactFunctor B F)
    (e : SpaceComparison A W p) (e' : SpaceComparison B V p) :
    let h := exactWaldhausenFunctor hW hV hF
    let f := realizedMapStrict W V (F ⋙ normalizeZeros V)
      (exactComposite h (normalize_isExact V)) (ite_eq_left h.1)
    ((QuillenKSpace.bqMap hF).map.comp e.equivalence.forward.map).HomotopicRel
      (e'.equivalence.forward.map.comp f.map) {realizedBasepoint W} := by
  let f := realizedMapStrict W V (F ⋙ normalizeZeros V) (exactNormalized hW hV hF)
    (normalizedZero hW hV hF)
  let l := exactDoubleNerve W V (F ⋙ normalizeZeros V) (exactNormalized hW hV hF)
    (normalizedZero hW hV hF)
  let q := normQ V hF
  let a := nerveEquiv.symm (qZero B)
  let j := bisimplicialDiagonal.map (constantStrings B)
  obtain ⟨J, hJ⟩ := KTheoryFoundations.Topology.realizedPointedWhitehead j a (j.app _ a) rfl
    (constantStrings_weak B)
  have hpL : f.map.comp (p.hom.app (doubleNerve W)).hom =
      (p.hom.app (doubleNerve V)).hom.comp
        (bisimplicialRealization.map (horizontalPairedSubdivision.map l)).hom :=
    congrArg TopCat.Hom.hom (p.hom.naturality l).symm
  have hjN : (bisimplicialRealization.map (stringMap q)).hom.comp
      (bisimplicialRealization.map (constantStrings A)).hom =
      J.forward.map.comp (bqNormMap hV hF).map := by
    rw [hJ]
    have h := congrArg (fun t => (bisimplicialRealization.map t).hom) (section_natural q)
    have hdiag : bisimplicialDiagonal.map (verticalMap (nerveMap q)) = nerveMap q := by
      apply NatTrans.ext
      funext n
      rfl
    change _ = (realization.map j).hom.comp (realization.map (nerveMap q)).hom
    simpa only [Functor.map_comp, TopCat.hom_comp, bisimplicialRealization, CategoryTheory.Functor.comp_map, hdiag] using h
  have htN : (bisimplicialRealization.map (stringMap q)).hom.comp
      (bisimplicialRealization.map (comparisonNerve e.flags)).hom =
      (bisimplicialRealization.map (comparisonNerve e'.flags)).hom.comp
        (bisimplicialRealization.map (horizontalPairedSubdivision.map l)).hom := by
    have h := congrArg (fun t => (bisimplicialRealization.map t).hom)
      (flagNerve_natural hW hV hF e.flags e'.flags)
    simpa only [Functor.map_comp, TopCat.hom_comp] using h
  have hL : bisimplicialRealization.map (horizontalPairedSubdivision.map l) (subdividedZero W) =
      subdividedZero V := by
    apply (TopCat.homeoOfIso (p.app (doubleNerve V))).injective
    change p.hom.app (doubleNerve V)
      (bisimplicialRealization.map (horizontalPairedSubdivision.map l) (subdividedZero W)) =
        p.hom.app (doubleNerve V) (subdividedZero V)
    rw [e'.paired_point]
    change ((p.hom.app (doubleNerve V)).hom.comp
      (bisimplicialRealization.map (horizontalPairedSubdivision.map l)).hom) (subdividedZero W) = _
    rw [← hpL]
    change f.map (p.hom.app (doubleNerve W) (subdividedZero W)) = _
    rw [e.paired_point]
    exact f.point
  have hd := e'.diagram
  change ((realization.map j).hom.comp
    (e'.equivalence.forward.map.comp (p.hom.app (doubleNerve V)).hom)).HomotopicRel _ _ at hd
  rw [← hJ] at hd
  have H := naturalZigzag (p.app (doubleNerve W)) (p.hom.app (doubleNerve V)) e.paired_point
    (bisimplicialRealization.map (comparisonNerve e.flags))
    (bisimplicialRealization.map (comparisonNerve e'.flags))
    (bisimplicialRealization.map (constantStrings A)) J e.equivalence e'.equivalence
    f (bqNormMap hV hF) _ _ hL hpL hjN htN e.diagram hd
  exact (homotopicPrecomp (bqNormMap_homotopy hV hF) e.equivalence.forward.map
    e.equivalence.forward.point).trans H

end ComparisonNaturality

open Waldhausen.ConnectiveSpectrumSpec

/-- C09 conditional on the two full SC07 propositions. -/
theorem comparisonWithQ_conditional
    (construction : ConnectiveSpectrumConstruction.{u})
    (_additivity : SpectrumAdditivity.{u}) :
    ComparisonWithQ.{u} := by
  obtain ⟨M, _, _, _, _, hSpectrum, hFunctoriality, _, hStable⟩ := construction
  obtain ⟨p⟩ := horizontalPairedRealization.{u}
  let H : ∀ {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
      (A : ExactStructure E) (W : WaldhausenStructure E), Models A W → SpaceComparison A W p :=
    fun _ _ h => Classical.choice (existsSpaceComparison h p)
  refine ⟨M, hSpectrum, hFunctoriality, hStable, p, H,
    fun A W h => compareGroups (H A W h).equivalence, fun h => QuillenKSpace.exactMaps h, ?_⟩
  intro E D _ _ _ _ _ _ A B F hF W V hW hV
  refine ⟨exactWaldhausenFunctor hW hV hF, ?_⟩
  let e := (H A W hW).equivalence.forward
  let d := (H B V hV).equivalence.forward
  let f := realizedMapStrict W V (F ⋙ normalizeZeros V) (exactNormalized hW hV hF)
    (normalizedZero hW hV hF)
  have h := spaceComparison_natural p hW hV hF (H A W hW) (H B V hV)
  refine ⟨h, ?_, ?_⟩
  · obtain ⟨L⟩ := h
    change ((loopMap (QuillenKSpace.bqMap hF)).map.comp (loopMap e).map).HomotopicRel
      ((loopMap d).map.comp (loopMap f).map) _
    rw [← loopMap_comp, ← loopMap_comp]
    exact ⟨loopHomotopy L⟩
  · intro n
    change (piSuccMap n (QuillenKSpace.bqMap hF)).comp (piSuccMap n e) =
      (piSuccMap n d).comp (piSuccMap n f)
    rw [← piSuccMap_comp, ← piSuccMap_comp]
    exact piSuccMap_of_homotopy h n

end KTheoryFoundations.QuillenWaldhausen

universe v8_closure_664ffb30ac5a4a81_u0
theorem _root_.«KTheoryFoundations».«QuillenWaldhausen».«comparisonWithQ» : _root_.«KTheoryFoundations».«Specs».«C09».«ComparisonWithQ».{v8_closure_664ffb30ac5a4a81_u0} :=
  @_root_.«KTheoryFoundations».«QuillenWaldhausen».«comparisonWithQ_conditional».{v8_closure_664ffb30ac5a4a81_u0} (@_root_.«KTheoryFoundations».«Waldhausen».«connectiveSpectrumConstruction».{v8_closure_664ffb30ac5a4a81_u0}) (@_root_.«KTheoryFoundations».«Waldhausen».«spectrumAdditivity».{v8_closure_664ffb30ac5a4a81_u0})
