import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.NerveVertexHomology
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SimplicialComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-! Fat realization and the constant-coefficient comparison at a nerve vertex. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Convexity
open scoped Simplicial unitInterval

set_option backward.isDefEq.respectTransparency false

universe u

namespace KTheoryFoundations.NerveVertexHomology

section Fat

/-- A simplex formed by freely adjoining degeneracies to the face diagram. -/
private structure FatSimplex (X : SSet.{u}) (n : SimplexCategory) where
  base : SimplexCategory
  projection : n ⟶ base
  epi_projection : Epi projection
  label : X.obj (op base)

attribute [local instance] FatSimplex.epi_projection

private abbrev FatSimplex.restrict {X : SSet.{u}} {m n : SimplexCategory}
    (a : m ⟶ n) (s : FatSimplex X n) : FatSimplex X m where
  base := image (a ≫ s.projection)
  projection := factorThruImage (a ≫ s.projection)
  epi_projection := inferInstance
  label := X.map (image.ι (a ≫ s.projection)).op s.label

private lemma FatSimplex.restrict_eq {X : SSet.{u}} {m n k : SimplexCategory}
    (a : m ⟶ n) (s : FatSimplex X n) (p : m ⟶ k) [Epi p]
    (i : k ⟶ s.base) [Mono i] (h : p ≫ i = a ≫ s.projection) :
    s.restrict a = ⟨k, p, inferInstance, X.map i.op s.label⟩ := by
  have hk := SimplexCategory.image_eq h
  subst k
  have hp := SimplexCategory.factorThruImage_eq h
  have hi := SimplexCategory.image_ι_eq h
  simp only [FatSimplex.restrict]
  cases hp
  cases hi
  rfl

private lemma FatSimplex.restrict_id {X : SSet.{u}} {n : SimplexCategory}
    (s : FatSimplex X n) : s.restrict (𝟙 n) = s := by
  rw [s.restrict_eq (𝟙 n) s.projection (𝟙 _) (by simp)]
  simp

private lemma FatSimplex.restrict_comp {X : SSet.{u}} {l m n : SimplexCategory}
    (s : FatSimplex X n) (a : l ⟶ m) (b : m ⟶ n) :
    s.restrict (a ≫ b) = (s.restrict b).restrict a := by
  let e := factorThruImage (a ≫ (s.restrict b).projection)
  let i := image.ι (a ≫ (s.restrict b).projection)
  let j := image.ι (b ≫ s.projection)
  have h : e ≫ (i ≫ j) = (a ≫ b) ≫ s.projection := by
    dsimp [e, i, j]
    rw [← Category.assoc, image.fac, Category.assoc, image.fac, Category.assoc]
  rw [s.restrict_eq (a ≫ b) e (i ≫ j) h]
  change FatSimplex.mk _ e _ _ = FatSimplex.mk _ e _ _
  congr 1
  change X.map ((i ≫ j).op) s.label = X.map i.op (X.map j.op s.label)
  rw [op_comp, X.map_comp]
  rfl

/-- The simplicial set whose ordinary realization imposes only the original face relations. -/
private abbrev fat (X : SSet.{u}) : SSet.{u} where
  obj n := FatSimplex X n.unop
  map a := ↾fun s ↦ s.restrict a.unop
  map_id n := by ext s; exact s.restrict_id
  map_comp a b := by ext s; exact s.restrict_comp b.unop a.unop

private def fatMap {X Y : SSet.{u}} (f : X ⟶ Y) : fat X ⟶ fat Y where
  app n := ↾fun s ↦ ⟨s.base, s.projection, inferInstance, f.app _ s.label⟩
  naturality a b g := by
    ext s
    change FatSimplex.mk _ _ _ _ = FatSimplex.mk _ _ _ _
    congr 1
    exact NatTrans.naturality_apply f _ _

private abbrev fatFunctor : SSet.{u} ⥤ SSet.{u} where
  obj := fat
  map := fatMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map imposing the original degeneracy relations. -/
private def fatComparison : fatFunctor.{u} ⟶ 𝟭 SSet.{u} where
  app X :=
    { app := fun _ ↦ ↾fun s ↦ X.map s.projection.op s.label
      naturality := by
        intro n m a
        ext s
        change X.map (factorThruImage (a.unop ≫ s.projection)).op
          (X.map (image.ι (a.unop ≫ s.projection)).op s.label) =
          X.map a (X.map s.projection.op s.label)
        rw [← types_comp_apply, ← X.map_comp, ← op_comp, image.fac, op_comp, X.map_comp]
        rfl }
  naturality X Y f := by
    ext n s
    change Y.map s.projection.op (f.app (op s.base) s.label) =
      f.app n (X.map s.projection.op s.label)
    exact (NatTrans.naturality_apply f s.projection.op s.label).symm

private abbrev fatGenerator (X : SSet.{u}) {n : SimplexCategory} (x : X.obj (op n)) :
    (fat X).obj (op n) := ⟨n, 𝟙 n, inferInstance, x⟩

private lemma fatGenerator_map_mono (X : SSet.{u}) {m n : SimplexCategory}
    (a : m ⟶ n) [Mono a] (x : X.obj (op n)) :
    (fat X).map a.op (fatGenerator X x) = fatGenerator X (X.map a.op x) := by
  have h := (fatGenerator X x).restrict_eq a (𝟙 m) a (by simp [fatGenerator])
  exact h

private lemma fatGenerator_map_epi (X : SSet.{u}) {m n : SimplexCategory}
    (a : m ⟶ n) [Epi a] (x : X.obj (op n)) :
    (fat X).map a.op (fatGenerator X x) = ⟨n, a, inferInstance, x⟩ := by
  have h := (fatGenerator X x).restrict_eq a a (𝟙 n) (by simp [fatGenerator])
  have hv : X.map (𝟙 n).op x = x := by
    rw [op_id, X.map_id]; rfl
  exact h.trans (congrArg (FatSimplex.mk n a inferInstance) hv)

open KTheoryFoundations.Topology

open private addZero
  coneCoordinates
  coneCoordinates_continuous
  coneCoordinates_map
  coneCoordinates_zero
  coneCoordinates_one
  everyRealizationPoint
  topologicalSimplex_contractible
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

private lemma chart_map_apply {X : SSet.{u}} {m n : SimplexCategory}
    (a : m ⟶ n) (x : X.obj (op n)) (p : SimplexCategory.toTop.obj m) :
    simplexMap x (SimplexCategory.toTop.map a p) = simplexMap (X.map a.op x) p :=
  ConcreteCategory.congr_hom (simplexOperators a x) p

/-- Adding a cone vertex at the beginning, naturally in the simplex operators,
contracts the realization to that vertex. -/
private theorem contractible_of_cone (X : SSet.{u})
    (cone : ∀ {n : SimplexCategory}, X.obj (op n) → X.obj (op ⦋n.len + 1⦌))
    (v : X _⦋0⦌)
    (naturality : ∀ {m n : SimplexCategory} (a : m ⟶ n) (x : X.obj (op n)),
      X.map (addZero a).op (cone x) = cone (X.map a.op x))
    (skip : ∀ {n : SimplexCategory} (x : X.obj (op n)),
      X.map (SimplexCategory.δ (0 : Fin (n.len + 2))).op (cone x) = x)
    (first : ∀ {n : SimplexCategory} (x : X.obj (op n)),
      X.map ((⦋0⦌).const ⦋n.len + 1⦌ 0).op (cone x) = v) :
    ContractibleSpace (realization.obj X) := by
  let s : Cocone (simplexDiagram X) :=
    { pt := TopCat.of C(unitInterval, realization.obj X)
      ι :=
        { app j := TopCat.ofHom (ContinuousMap.curry
            ⟨fun p ↦ simplexMap (cone j.unop.val) (coneCoordinates.{u} p.2 p.1),
              (simplexMap (cone j.unop.val)).hom.continuous.comp
                (coneCoordinates_continuous j.unop.obj.unop)⟩)
          naturality j k f := by
            ext p : 1
            apply ContinuousMap.ext
            intro t
            let a := f.unop.hom.unop
            change simplexMap (cone k.unop.val)
                (coneCoordinates.{u} t (SimplexCategory.toTop.map a p)) =
              simplexMap (cone j.unop.val) (coneCoordinates.{u} t p)
            have hx : X.map a.op k.unop.val = j.unop.val := f.unop.map_val
            rw [← coneCoordinates_map, chart_map_apply, naturality, hx] } }
  let g := (realizationCoconeIsColimit X).desc s
  have hg {n : SimplexCategory} (x : X.obj (op n)) (p : SimplexCategory.toTop.obj n)
      (t : unitInterval) : g (simplexMap x p) t = simplexMap (cone x) (coneCoordinates.{u} t p) :=
    congrArg (fun f : SimplexCategory.toTop.obj n ⟶ s.pt ↦ f p t)
      ((realizationCoconeIsColimit X).fac s (op (X.elementsMk (op n) x)))
  let q : SimplexCategory.toTop.{u}.obj ⦋0⦌ := ⟨StdSimplex.single 0⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨simplexMap v q, ⟨{
    toContinuousMap := g.hom.uncurry.comp ContinuousMap.prodSwap
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro y
    obtain ⟨n, x, p, rfl⟩ := everyRealizationPoint y
    change g (simplexMap x p) 0 = simplexMap x p
    rw [hg, coneCoordinates_zero, chart_map_apply, skip]
  · intro y
    obtain ⟨n, x, p, rfl⟩ := everyRealizationPoint y
    change g (simplexMap x p) 1 = simplexMap v q
    rw [hg, coneCoordinates_one p q, chart_map_apply, first]

private lemma addZero_epi {m n : SimplexCategory} (a : m ⟶ n) [Epi a] :
    Epi (addZero a) := by
  rw [SimplexCategory.epi_iff_surjective]
  intro k
  cases k using Fin.cases with
  | zero => exact ⟨0, rfl⟩
  | succ k =>
    obtain ⟨i, hi⟩ := (SimplexCategory.epi_iff_surjective (f := a)).mp inferInstance k
    exact ⟨i.succ, congrArg Fin.succ hi⟩

private lemma addZero_mono {m n : SimplexCategory} (a : m ⟶ n) [Mono a] :
    Mono (addZero a) := by
  rw [SimplexCategory.mono_iff_injective]
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact (Fin.succ_ne_zero _ h.symm).elim
  · exact (Fin.succ_ne_zero _ h).elim
  · exact congrArg Fin.succ
      ((SimplexCategory.mono_iff_injective (f := a)).mp inferInstance (Fin.succ_injective _ h))

private lemma addZero_comp {l m n : SimplexCategory} (a : l ⟶ m) (b : m ⟶ n) :
    addZero (a ≫ b) = addZero a ≫ addZero b := by
  apply SimplexCategory.Hom.ext
  ext i : 2
  cases i using Fin.cases <;> rfl

private def prependZero {m k : SimplexCategory} (a : m ⟶ k) : ⦋m.len + 1⦌ ⟶ k :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases 0 a.toOrderHom, by
      intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact le_rfl
      · exact Fin.zero_le _
      · exact (not_lt_of_ge h (Fin.succ_pos _)).elim
      · exact a.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)⟩

private lemma addZero_prependZero {l m k : SimplexCategory} (a : l ⟶ m) (b : m ⟶ k) :
    addZero a ≫ prependZero b = prependZero (a ≫ b) := by
  apply SimplexCategory.Hom.ext
  ext i : 2
  cases i using Fin.cases <;> rfl

private abbrev fatStdCone {n k : SimplexCategory} (x : (fat (SSet.stdSimplex.{u}.obj k)).obj (op n)) :
    (fat (SSet.stdSimplex.{u}.obj k)).obj (op ⦋n.len + 1⦌) :=
  ⟨⦋x.base.len + 1⦌, addZero x.projection, addZero_epi x.projection,
    SSet.stdSimplex.objEquiv.symm (prependZero (SSet.stdSimplex.objEquiv x.label))⟩

private lemma fatStdCone_naturality {m n k : SimplexCategory} (a : m ⟶ n)
    (x : (fat (SSet.stdSimplex.{u}.obj k)).obj (op n)) :
    (fat (SSet.stdSimplex.{u}.obj k)).map (addZero a).op (fatStdCone x) =
      fatStdCone ((fat (SSet.stdSimplex.{u}.obj k)).map a.op x) := by
  let f := a ≫ x.projection
  have := addZero_epi (factorThruImage f)
  have := addZero_mono (image.ι f)
  change (fatStdCone x).restrict (addZero a) = fatStdCone (x.restrict a)
  rw [(fatStdCone x).restrict_eq (addZero a) (addZero (factorThruImage f)) (addZero (image.ι f))
    (by change _ = addZero a ≫ addZero x.projection; rw [← addZero_comp, image.fac, addZero_comp])]
  change FatSimplex.mk _ _ _ _ = FatSimplex.mk _ _ _ _
  congr 1
  change SSet.stdSimplex.objEquiv.symm
      (addZero (image.ι f) ≫ prependZero (SSet.stdSimplex.objEquiv x.label)) =
    SSet.stdSimplex.objEquiv.symm
      (prependZero (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj k).map (image.ι f).op x.label)))
  rw [addZero_prependZero]
  congr 2

private lemma deltaZero_addZero {m n : SimplexCategory} (a : m ⟶ n) :
    SimplexCategory.δ (0 : Fin (m.len + 2)) ≫ addZero a =
      a ≫ SimplexCategory.δ (0 : Fin (n.len + 2)) := by
  apply SimplexCategory.Hom.ext
  ext i : 2
  rfl

private lemma deltaZero_prependZero {m n : SimplexCategory} (a : m ⟶ n) :
    SimplexCategory.δ (0 : Fin (m.len + 2)) ≫ prependZero a = a := by
  apply SimplexCategory.Hom.ext
  ext i : 2
  rfl

private lemma fatStdCone_skip {n k : SimplexCategory}
    (x : (fat (SSet.stdSimplex.{u}.obj k)).obj (op n)) :
    (fat (SSet.stdSimplex.{u}.obj k)).map
      (SimplexCategory.δ (0 : Fin (n.len + 2))).op (fatStdCone x) = x := by
  change (fatStdCone x).restrict (SimplexCategory.δ _) = x
  rw [(fatStdCone x).restrict_eq _ x.projection
    (SimplexCategory.δ (0 : Fin (x.base.len + 2))) (deltaZero_addZero x.projection).symm]
  dsimp only [fatStdCone]
  rw [SSet.stdSimplex.map_objEquiv_symm, Quiver.Hom.unop_op, deltaZero_prependZero, Equiv.symm_apply_apply]

private def fatStdVertex (k : SimplexCategory) : (fat (SSet.stdSimplex.{u}.obj k)) _⦋0⦌ :=
  fatGenerator _ (SSet.stdSimplex.objEquiv.symm ((⦋0⦌).const k 0))

private lemma fatStdCone_first {n k : SimplexCategory}
    (x : (fat (SSet.stdSimplex.{u}.obj k)).obj (op n)) :
    (fat (SSet.stdSimplex.{u}.obj k)).map
      ((⦋0⦌).const ⦋n.len + 1⦌ 0).op (fatStdCone x) = fatStdVertex k := by
  let i := (⦋0⦌).const ⦋x.base.len + 1⦌ 0
  have : Mono i := (SimplexCategory.mono_iff_injective (f := i)).mpr (fun a b _ ↦ (Fin.eq_zero a).trans (Fin.eq_zero b).symm)
  change (fatStdCone x).restrict _ = _
  rw [(fatStdCone x).restrict_eq _ (𝟙 ⦋0⦌) i (by
    apply SimplexCategory.Hom.ext
    ext j : 2
    exact (Fin.eq_zero j).symm ▸ rfl)]
  dsimp only [fatStdVertex, fatGenerator, fatStdCone]
  rw [SSet.stdSimplex.map_objEquiv_symm]
  rfl

private theorem fatStd_contractible (k : SimplexCategory) :
    ContractibleSpace (realization.obj (fat (SSet.stdSimplex.{u}.obj k))) :=
  contractible_of_cone _ (fun x ↦ fatStdCone x) (fatStdVertex k)
    fatStdCone_naturality fatStdCone_skip fatStdCone_first

private instance fatMap_mono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Mono (fatMap f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  rintro ⟨a, p, e, x⟩ ⟨b, q, e', y⟩ h
  change FatSimplex.mk a p e (f.app (op a) x) =
    FatSimplex.mk b q e' (f.app (op b) y) at h
  cases (congrArg FatSimplex.base h)
  have hp : p = q := eq_of_heq (FatSimplex.mk.inj h).2.1
  subst q
  have hx : f.app (op a) x = f.app (op a) y :=
    eq_of_heq (FatSimplex.mk.inj h).2.2
  exact congrArg (FatSimplex.mk a p e) ((mono_iff_injective _).mp inferInstance hx)

private def fatEvaluationCocone {J : Type*} [Category J] {F : J ⥤ SSet.{u}}
    {m n : SimplexCategory} (p : n ⟶ m) [Epi p]
    (s : Cocone (F ⋙ fatFunctor ⋙ (evaluation _ _).obj (op n))) :
    Cocone (F ⋙ (evaluation _ _).obj (op m)) where
  pt := s.pt
  ι :=
    { app j := ↾fun x ↦ s.ι.app j ⟨m, p, inferInstance, x⟩
      naturality i j f := by
        ext x
        exact ConcreteCategory.congr_hom (s.w f) ⟨m, p, inferInstance, x⟩ }

private def fatEvaluationIsColimit {J : Type*} [Category J] [HasColimitsOfShape J (Type u)]
    {F : J ⥤ SSet.{u}}
    {c : Cocone F} (hc : IsColimit c) (n : SimplexCategoryᵒᵖ) :
    IsColimit (((evaluation _ _).obj n).mapCocone (fatFunctor.mapCocone c)) where
  desc s := ↾fun x ↦
    (isColimitOfPreserves ((evaluation _ _).obj (op x.base)) hc).desc
      (fatEvaluationCocone x.projection s) x.label
  fac s j := by
    ext x
    exact ConcreteCategory.congr_hom
      ((isColimitOfPreserves ((evaluation _ _).obj (op x.base)) hc).fac
        (fatEvaluationCocone x.projection s) j) x.label
  uniq s g h := by
    ext x
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op x.base)
    have := x.epi_projection
    have hh := (isColimitOfPreserves ev hc).uniq (fatEvaluationCocone x.projection s)
      (↾fun y ↦ g ⟨x.base, x.projection, inferInstance, y⟩) (fun j ↦ by
        ext y
        exact ConcreteCategory.congr_hom (h j) ⟨x.base, x.projection, inferInstance, y⟩)
    exact ConcreteCategory.congr_hom hh x.label

private instance {J : Type*} [Category J] [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J fatFunctor.{u} where
  preservesColimit :=
    ⟨fun hc ↦ ⟨evaluationJointlyReflectsColimits _ (fatEvaluationIsColimit hc)⟩⟩

open private weak_comp weak_iso weak_map_empty dimension_skeleton_eq_top bottomSkeleton_eq
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private abbrev FatWeak (X : SSet.{u}) :=
  IsWeakEquivalence (realization.map (fatComparison.app X)).hom

private theorem fatWeak_iso {X Y : SSet.{u}} (e : X ≅ Y) (h : FatWeak X) :
    FatWeak Y := by
  have he := fatComparison.naturality e.inv
  have hh : fatComparison.app Y = (fatFunctor.mapIso e).inv ≫ fatComparison.app X ≫ e.hom := by
    change _ = fatFunctor.map e.inv ≫ fatComparison.app X ≫ e.hom
    rw [← Category.assoc, he]
    simp
  rw [show FatWeak Y = IsWeakEquivalence (realization.map (fatComparison.app Y)).hom from rfl, hh]
  exact weak_comp (weak_iso (fatFunctor.mapIso e).symm) (weak_comp h (weak_iso e))

private theorem fatWeak_pushout {A B C P : SSet.{u}} {a : A ⟶ B} {b : A ⟶ C}
    {i : B ⟶ P} {j : C ⟶ P} [Mono a] (Q : IsPushout a b i j)
    (hA : FatWeak A) (hB : FatWeak B) (hC : FatWeak C) : FatWeak P := by
  have : Mono (fatFunctor.map a) := fatMap_mono a
  exact realizationWeakEquivalenceOfPushout (Q.map fatFunctor) Q _ _ _ _
    (fatComparison.naturality a) (fatComparison.naturality b) (fatComparison.naturality i)
    (fatComparison.naturality j) hA hB hC

private theorem fatWeak_sigma {J : Type u} (X : J → SSet.{u}) (h : ∀ j, FatWeak (X j)) :
    FatWeak (∐ X) := by
  let e := PreservesCoproduct.iso fatFunctor X
  have he : e.inv ≫ fatComparison.app (∐ X) = Limits.Sigma.map (fun j ↦ fatComparison.app (X j)) := by
    apply Sigma.hom_ext
    intro j
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison_assoc, fatComparison.naturality (Sigma.ι X j)]
    simp
  change IsWeakEquivalence (realization.map (fatComparison.app (∐ X))).hom
  rw [show fatComparison.app (∐ X) = e.hom ≫ Limits.Sigma.map (fun j ↦ fatComparison.app (X j)) by
    rw [← he, Iso.hom_inv_id_assoc]]
  exact weak_comp (weak_iso e) (realizationWeakEquivalenceOfCoproduct _ h)

open private homotopyEquivalence_isWeakEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

private def homotopyEquivOfContractible {X Y : TopCat.{u}} [ContractibleSpace X]
    [ContractibleSpace Y] (f : X ⟶ Y) : ContinuousMap.HomotopyEquiv X Y := by
  let p := (id_nullhomotopic X).choose
  have hp := (id_nullhomotopic X).choose_spec
  let q := (id_nullhomotopic Y).choose
  have hq := (id_nullhomotopic Y).choose_spec
  refine ⟨f.hom, ContinuousMap.const _ p, ?_, ?_⟩
  · exact hp.symm
  · have h : ContinuousMap.Homotopic (ContinuousMap.const Y (f p)) (ContinuousMap.const Y q) :=
      ⟨{ toContinuousMap := ((Classical.choice (PathConnectedSpace.joined (f p) q)).toContinuousMap).comp
            ContinuousMap.fst
         map_zero_left := fun _ ↦ Path.source _
         map_one_left := fun _ ↦ Path.target _ }⟩
    exact h.trans hq.symm

private theorem fatWeak_standard (n : ℕ) : FatWeak (Δ[n] : SSet.{u}) := by
  have h₁ : ContractibleSpace (realization.obj (fatFunctor.obj (Δ[n] : SSet.{u}))) :=
    fatStd_contractible ⦋n⦌
  have h₂ : ContractibleSpace (realization.obj ((𝟭 SSet).obj (Δ[n] : SSet.{u}))) :=
    (SimplexCategory.toTopHomeo ⦋n⦌).contractibleSpace_iff.mpr (topologicalSimplex_contractible ⦋n⦌)
  exact homotopyEquivalence_isWeakEquivalence
    (homotopyEquivOfContractible (realization.map (fatComparison.app (Δ[n] : SSet.{u}))))

open SSet.relativeCellComplexOfMono in
private theorem fatWeak_skeleton (n : ℕ) (X : SSet.{u}) : FatWeak (X.skeleton n : SSet.{u}) := by
  induction n generalizing X with
  | zero =>
    rw [SSet.skeleton_zero]
    exact weak_map_empty (fatComparison.app _) (fun _ ↦ ⟨fun x ↦ x.label.property⟩)
      (fun _ ↦ ⟨fun x ↦ x.property⟩)
  | succ n ih =>
    let k := (⊥ : X.Subcomplex).ι
    have hh : FatWeak (SSet.skeletonOfMono k (n + 1) : SSet.{u}) := by
      refine fatWeak_pushout (isPushout k n).flip ?_ ?_ ?_
      · apply fatWeak_sigma
        intro c
        have e : IsIso (((∂Δ[n] : SSet.{u}).skeleton n).ι) :=
          (Subfunctor.eq_top_iff_isIso _).mp (dimension_skeleton_eq_top _ n)
        exact fatWeak_iso (asIso (((∂Δ[n] : SSet.{u}).skeleton n).ι)) (ih _)
      · exact fatWeak_sigma _ (fun _ ↦ fatWeak_standard n)
      · rw [bottomSkeleton_eq]
        exact ih _
    rwa [bottomSkeleton_eq] at hh

private theorem fatWeak_all (X : SSet.{u}) : FatWeak X := by
  let A (n : ℕ) := SSet.Subcomplex.range (fatMap (X.skeleton n).ι)
  let e (n : ℕ) : fat (X.skeleton n : SSet.{u}) ≅ (A n : SSet.{u}) :=
    asIso (SSet.Subcomplex.toRange (fatMap (X.skeleton n).ι))
  have he (n : ℕ) : (e n).hom ≫ (A n).ι = fatFunctor.map (X.skeleton n).ι := rfl
  refine realizationWeakEquivalenceOfStages (fatComparison.app X) A (X.skeleton ·)
    ?_ X.skeleton.monotone ?_ (fun n y ↦ ⟨n + 1, X.mem_skeleton y⟩)
    (fun n ↦ (e n).inv ≫ fatComparison.app (X.skeleton n : SSet.{u})) ?_ ?_
  · intro n m h
    change SSet.Subcomplex.range (fatFunctor.map (X.skeleton n).ι) ≤
      SSet.Subcomplex.range (fatFunctor.map (X.skeleton m).ι)
    rw [← SSet.Subcomplex.homOfLE_ι (X.skeleton.monotone h), Functor.map_comp]
    exact Subfunctor.range_comp_le _ _
  · intro n x
    rcases x with ⟨⟨k⟩, p, hp, x⟩
    refine ⟨k + 1, ?_⟩
    exact ⟨⟨⦋k⦌, p, hp, ⟨x, X.mem_skeleton x⟩⟩, rfl⟩
  · intro n
    apply (cancel_epi (e n).hom).mp
    rw [← Category.assoc, he]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact fatComparison.naturality (X.skeleton n).ι
  · exact fun n ↦ weak_comp (weak_iso (e n).symm) (fatWeak_skeleton n X)

end Fat

open KTheoryFoundations.Topology P202.Cellular P202Specs.RelativeParametrizations
open private everyRealizationPoint topologicalSimplex_contractible
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

private def faceHom {m n : ℕ} (a : Fin (m + 1) ↪o Fin (n + 1)) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom a.toOrderHom

private instance faceHom_mono {m n : ℕ} (a : Fin (m + 1) ↪o Fin (n + 1)) :
    Mono (faceHom a) :=
  SimplexCategory.mono_iff_injective.mpr a.injective

/-- Retain every simplex of the simplicial set, using only the injective operators. -/
private def faceComplex (X : SSet.{u}) : DeltaComplex.{u} where
  Simplex n := X _⦋n⦌
  face a x := X.map (faceHom a).op x
  face_id n x := by change X.map (𝟙 (op ⦋n⦌)) x = x; rw [X.map_id]; rfl
  face_comp a b x := ConcreteCategory.congr_hom (X.map_comp (faceHom b).op (faceHom a).op).symm x

private def labelChart (X : SSet.{u}) {n : SimplexCategory} (x : X.obj (op n)) :
    SimplexCategory.toTop.{u}.obj n ⟶ TopCat.of (faceComplex X).Realization :=
  TopCat.ofHom ⟨fun t ↦ (faceComplex X).simplexChart n.len x t.down,
    (deltaParametrization (faceComplex X) n.len x).continuous.comp continuous_uliftDown⟩

private lemma labelChart_mono {X : SSet.{u}} {m n : SimplexCategory} (i : m ⟶ n)
    [Mono i] (x : X.obj (op n)) :
    SimplexCategory.toTop.map i ≫ labelChart X x = labelChart X (X.map i.op x) := by
  cases m with | mk m =>
  cases n with | mk n =>
  let a : Fin (m + 1) ↪o Fin (n + 1) :=
    OrderEmbedding.ofStrictMono i.toOrderHom
      (i.toOrderHom.monotone.strictMono_of_injective (SimplexCategory.mono_iff_injective.mp inferInstance))
  ext t : 1
  change (faceComplex X).simplexChart n x (StdSimplex.map i.toOrderHom t.down) =
    (faceComplex X).simplexChart m (X.map i.op x) t.down
  have ha : faceHom a = i := by
    apply SimplexCategory.Hom.ext
    ext j : 2
    rfl
  have hh := (P202.Topology.deltaFaceCompatibility (faceComplex X) a x t.down).symm
  change (faceComplex X).simplexChart n x (StdSimplex.map a t.down) =
    (faceComplex X).simplexChart m (X.map (faceHom a).op x) t.down at hh
  rw [ha] at hh
  exact hh

private def fatChartCocone (X : SSet.{u}) : Cocone (simplexDiagram (fat X)) where
  pt := TopCat.of (faceComplex X).Realization
  ι :=
    { app j := SimplexCategory.toTop.map j.unop.val.projection ≫ labelChart X j.unop.val.label
      naturality j k f := by
        let a := f.unop.hom.unop
        let x := k.unop.val
        have h : x.restrict a = j.unop.val := f.unop.map_val
        change SimplexCategory.toTop.map a ≫
          (SimplexCategory.toTop.map x.projection ≫ labelChart X x.label) =
          SimplexCategory.toTop.map j.unop.val.projection ≫ labelChart X j.unop.val.label
        rw [← h, ← Category.assoc, ← Functor.map_comp]
        change _ = SimplexCategory.toTop.map (factorThruImage (a ≫ x.projection)) ≫
          labelChart X (X.map (image.ι (a ≫ x.projection)).op x.label)
        rw [← labelChart_mono, ← Category.assoc, ← Functor.map_comp, image.fac] }

private def fatToFaces (X : SSet.{u}) : realization.obj (fat X) ⟶ TopCat.of (faceComplex X).Realization :=
  (realizationCoconeIsColimit _).desc (fatChartCocone X)

private lemma fatToFaces_chart (X : SSet.{u}) {n : SimplexCategory} (s : (fat X).obj (op n)) :
    simplexMap s ≫ fatToFaces X = SimplexCategory.toTop.map s.projection ≫ labelChart X s.label :=
  (realizationCoconeIsColimit _).fac (fatChartCocone X) (op ((fat X).elementsMk (op n) s))

private def facesToFatUnquotiented (X : SSet.{u}) (s : (faceComplex X).SimplexSum) :
    realization.obj (fat X) :=
  simplexMap (fatGenerator X s.2.1) (ULift.up s.2.2)

private lemma facesToFatUnquotiented_sound (X : SSet.{u}) (s t : (faceComplex X).SimplexSum)
    (h : (faceComplex X).faceSetoid.r s t) :
    facesToFatUnquotiented X s = facesToFatUnquotiented X t := by
  induction h with
  | rel s t h =>
    cases h with
    | face a x p =>
      change simplexMap (fatGenerator X (X.map (faceHom a).op x)) (ULift.up p) =
        simplexMap (fatGenerator X x) (SimplexCategory.toTop.map (faceHom a) (ULift.up p))
      rw [chart_map_apply, fatGenerator_map_mono]
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

private def facesToFat (X : SSet.{u}) : TopCat.of (faceComplex X).Realization ⟶ realization.obj (fat X) :=
  TopCat.ofHom ⟨Quotient.lift (facesToFatUnquotiented X) (facesToFatUnquotiented_sound X), by
    apply continuous_quot_lift
    apply continuous_sigma_iff.mpr
    intro n
    apply continuous_sigma_iff.mpr
    intro x
    exact (simplexMap (fatGenerator X x)).hom.continuous.comp continuous_uliftUp⟩

private lemma facesToFat_chart (X : SSet.{u}) {n : SimplexCategory}
    (x : X.obj (op n)) (p : SimplexCategory.toTop.{u}.obj n) :
    facesToFat X (labelChart X x p) = simplexMap (fatGenerator X x) p := by
  cases n
  rfl

private def fatFacesIso (X : SSet.{u}) :
    realization.obj (fat X) ≅ TopCat.of (faceComplex X).Realization where
  hom := fatToFaces X
  inv := facesToFat X
  hom_inv_id := by
    ext y : 1
    obtain ⟨n, s, p, rfl⟩ := everyRealizationPoint y
    have h := ConcreteCategory.congr_hom (fatToFaces_chart X s) p
    change fatToFaces X (simplexMap s p) =
      labelChart X s.label (SimplexCategory.toTop.map s.projection p) at h
    change facesToFat X (fatToFaces X (simplexMap s p)) = simplexMap s p
    have := s.epi_projection
    rw [h, facesToFat_chart, chart_map_apply, fatGenerator_map_epi]
  inv_hom_id := by
    ext y : 1
    obtain ⟨⟨n, x, p⟩, rfl⟩ := Quotient.exists_rep y
    change fatToFaces X (facesToFat X (labelChart X x (ULift.up p))) = labelChart X x (ULift.up p)
    rw [facesToFat_chart]
    have h := fatToFaces_chart X (fatGenerator X x)
    change simplexMap (fatGenerator X x) ≫ fatToFaces X =
      SimplexCategory.toTop.map (𝟙 ⦋n⦌) ≫ labelChart X x at h
    rw [SimplexCategory.toTop.map_id, Category.id_comp] at h
    exact ConcreteCategory.congr_hom h (ULift.up p)

private theorem fat_contractible (X : SSet.{u}) [hX : ContractibleSpace (realization.obj X)] :
    ContractibleSpace (realization.obj (fatFunctor.obj X)) := by
  have hw := fatWeak_all X
  obtain ⟨r, hr, hl⟩ := realizationWhitehead (realization.map (fatComparison.app X)).hom hw
  exact (show ContinuousMap.HomotopyEquiv (realization.obj (fatFunctor.obj X)) (realization.obj X)
    from ⟨(realization.map (fatComparison.app X)).hom, r, hr, hl⟩).contractibleSpace

private theorem faceComplex_contractible (X : SSet.{u}) [ContractibleSpace (realization.obj X)] :
    ContractibleSpace (faceComplex X).Realization := by
  have h := fat_contractible X
  exact (TopCat.homeoOfIso (fatFacesIso X)).symm.contractibleSpace

open HomologicalComplex
open P202Specs.SingularChains (chainFunctor chainMap)

private abbrev Coefficient := ModuleCat.{u} ℤ

section Chains

variable (R : Type) [CommRing R]

private def coefficientCoproductIso (M : ModuleCat.{u} R) (J : Type u) :
    (∐ fun _ : J ↦ M) ≅ ModuleCat.of R (J →₀ M) where
  hom := Sigma.desc (fun i ↦ ModuleCat.ofHom (Finsupp.lsingle i : M →ₗ[R] _))
  inv := ModuleCat.ofHom (Finsupp.lsum R (fun i ↦ (Sigma.ι (fun _ : J ↦ M) i).hom))
  hom_inv_id := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change Finsupp.lsum R (fun j ↦ (Sigma.ι (fun _ : J ↦ M) j).hom) (Finsupp.single i m) =
      (Sigma.ι (fun _ : J ↦ M) i).hom m
    exact Finsupp.lsum_single (S := R) _ _ _
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro i m
    change (Sigma.desc (fun j ↦ ModuleCat.ofHom (Finsupp.lsingle j))).hom
      (Finsupp.lsum R (fun j ↦ (Sigma.ι (fun _ : J ↦ M) j).hom) (Finsupp.single i m)) = _
    rw [Finsupp.lsum_single (S := R)]
    change (Sigma.ι (fun _ : J ↦ M) i ≫
      Sigma.desc (fun j ↦ ModuleCat.ofHom (Finsupp.lsingle j))).hom m = _
    rw [Sigma.ι_comp_desc]
    rfl

@[reassoc]
private lemma coefficientCoproductIso_ι (M : ModuleCat.{u} R) {J : Type u} (i : J) :
    Sigma.ι (fun _ : J ↦ M) i ≫ (coefficientCoproductIso R M J).hom =
      ModuleCat.ofHom (Finsupp.lsingle i : M →ₗ[R] _) := Sigma.ι_comp_desc _ _

open private differential from
  MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.SimplicialRelativeParametrizations

/-- In each degree the two complexes have exactly the same simplex generators. -/
private def faceChainIso (X : SSet.{u}) (M : ModuleCat.{u} R) :
    X.chainComplex M ≅ deltaComplex R M (faceComplex X) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ coefficientCoproductIso R M (X _⦋n⦌)) (by
    intro i n h
    change n + 1 = i at h
    subst i
    apply X.chainComplex_hom_ext
    intro x
    change Sigma.ι _ x ≫ (coefficientCoproductIso R M _).hom ≫
      (deltaComplex R M (faceComplex X)).d (n + 1) n =
      X.ιChainComplex x ≫ (X.chainComplex M).d (n + 1) n ≫ (coefficientCoproductIso R M _).hom
    rw [coefficientCoproductIso_ι_assoc, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
    rw [show (deltaComplex R M (faceComplex X)).d (n + 1) n = differential R M (faceComplex X) n
      by simp only [deltaComplex, ChainComplex.of_d]]
    simp only [differential, Preadditive.comp_sum, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp]
    congr 1
    ext i : 1
    congr 1
    change ModuleCat.ofHom (Finsupp.lsingle x) ≫
      ModuleCat.ofHom (Finsupp.lmapDomain M R (deltaFace (faceComplex X) i)) =
      Sigma.ι (fun _ : X _⦋n⦌ ↦ M) (X.δ i x) ≫ (coefficientCoproductIso R M _).hom
    rw [coefficientCoproductIso_ι]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact Finsupp.mapDomain_single)

private def faceComplexMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    DeltaMap (faceComplex X) (faceComplex Y) where
  simplex n := f.app (op ⦋n⦌)
  face a x := NatTrans.naturality_apply f (faceHom a).op x

private lemma faceChainIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y)
    (M : ModuleCat.{u} R)
    (T : deltaComplex R M (faceComplex X) ⟶ deltaComplex R M (faceComplex Y))
    (hT : ∀ n, (T.f n).hom = deltaPushforward R M (faceComplexMap f) n) :
    SSet.chainComplexMap f M ≫ (faceChainIso R Y M).hom = (faceChainIso R X M).hom ≫ T := by
  ext n : 1
  apply X.chainComplex_hom_ext
  intro x
  change X.ιChainComplex x ≫ (SSet.chainComplexMap f M).f n ≫
      (coefficientCoproductIso R M _).hom =
    Sigma.ι (fun _ : X _⦋n⦌ ↦ M) x ≫ (coefficientCoproductIso R M _).hom ≫ T.f n
  rw [SSet.ι_chainComplexMap_f_assoc, coefficientCoproductIso_ι_assoc]
  change Sigma.ι (fun _ : Y _⦋n⦌ ↦ M) (f.app _ x) ≫ (coefficientCoproductIso R M _).hom = _
  rw [coefficientCoproductIso_ι]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change Finsupp.single (f.app _ x) m = (T.f n).hom (Finsupp.single x m)
  rw [hT]
  exact (Finsupp.mapDomain_single).symm

end Chains

private theorem singular_quasiIso_of_contractible {X Y : TopCat.{u}}
    [ContractibleSpace X] [ContractibleSpace Y] (f : X ⟶ Y) (M : Coefficient.{u}) :
    QuasiIso (chainMap ℤ M f) := by
  let e := homotopyEquivOfContractible f
  let g : Y ⟶ X := TopCat.ofHom e.invFun
  have hl : Nonempty (TopCat.Homotopy (f ≫ g) (𝟙 X)) := by
    change (e.invFun.comp f.hom).Homotopic (ContinuousMap.id X)
    exact e.left_inv
  have hr : Nonempty (TopCat.Homotopy (g ≫ f) (𝟙 Y)) := by
    change (f.hom.comp e.invFun).Homotopic (ContinuousMap.id Y)
    exact e.right_inv
  let F := chainFunctor ℤ M
  let E : HomotopyEquiv (F.obj X) (F.obj Y) :=
    { hom := F.map f
      inv := F.map g
      homotopyHomInvId := by
        rw [← F.map_comp, ← F.map_id]
        exact (P202.PrismHomotopy.chainPrism ℤ M hl.some).symm
      homotopyInvHomId := by
        rw [← F.map_comp, ← F.map_id]
        exact (P202.PrismHomotopy.chainPrism ℤ M hr.some).symm }
  exact E.quasiIso_hom

private theorem simplicialChains_quasiIso_of_contractible {X Y : SSet.{u}}
    [ContractibleSpace (realization.obj X)] [ContractibleSpace (realization.obj Y)]
    (f : X ⟶ Y) (M : Coefficient.{u}) : QuasiIso (SSet.chainComplexMap f M) := by
  let B := DeltaSubcomplex.empty (faceComplex X)
  let H := DeltaSubcomplex.empty (faceComplex Y)
  obtain ⟨FX, hFX, _⟩ := P202.SimplicialComparison.deltaComparison ℤ M (faceComplex X) B
  obtain ⟨FY, hFY, _⟩ := P202.SimplicialComparison.deltaComparison ℤ M (faceComplex Y) H
  obtain ⟨g, _, T, Trel, grel, hT, _, _, hh⟩ :=
    P202.SimplicialComparison.deltaNaturality ℤ M B H (faceComplexMap f)
      (fun _ _ h ↦ h.elim)
  have hX : ContractibleSpace (TopCat.of (faceComplex X).Realization) := faceComplex_contractible X
  have hY : ContractibleSpace (TopCat.of (faceComplex Y).Realization) := faceComplex_contractible Y
  have hg := singular_quasiIso_of_contractible g M
  have hFX' : QuasiIso FX.absolute := by
    rw [quasiIso_iff]
    exact fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (hFX n)
  have hFY' : QuasiIso FY.absolute := by
    rw [quasiIso_iff]
    exact fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (hFY n)
  have hT' : QuasiIso T := by
    rw [quasiIso_iff]
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    have h := (hh FX FY n).1
    have hg' := (quasiIsoAt_iff_isIso_homologyMap (chainMap ℤ M g) n).mp
      (inferInstance : QuasiIsoAt (chainMap ℤ M g) n)
    have : IsIso (homologyMap T n ≫ homologyMap FY.absolute n) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right (homologyMap T n) (homologyMap FY.absolute n)
  apply (quasiIso_iff_comp_right _ (faceChainIso ℤ Y M).hom).mp
  rw [faceChainIso_naturality ℤ f M T hT]
  infer_instance

private def simplexVertexChains (X : SSet.{u}) (x : X _⦋0⦌) (M : Coefficient.{u}) :
    (ChainComplex.single₀ _).obj M ⟶ X.chainComplex M :=
  (ChainComplex.fromSingle₀Equiv _ _).symm (X.ιChainComplex x)

private lemma simplexVertexChains_naturality {X Y : SSet.{u}} (f : X ⟶ Y)
    (x : X _⦋0⦌) (M : Coefficient.{u}) :
    simplexVertexChains X x M ≫ SSet.chainComplexMap f M =
      simplexVertexChains Y (f.app _ x) M := by
  apply (ChainComplex.fromSingle₀Equiv _ M).injective
  change (simplexVertexChains X x M).f 0 ≫ (SSet.chainComplexMap f M).f 0 =
    (simplexVertexChains Y (f.app (op ⦋0⦌) x) M).f 0
  simp [simplexVertexChains]

private theorem stdZeroVertex_quasiIso (x : (Δ[0] : SSet.{u}) _⦋0⦌) (M : Coefficient.{u}) :
    QuasiIso (simplexVertexChains (Δ[0] : SSet.{u}) x M) := by
  let A := SSet.Augmented.stdSimplex.{u}.obj ⦋0⦌
  let G : Type u ⥤ Coefficient.{u} := sigmaConst.obj M
  let e := (SSet.Augmented.StandardSimplex.extraDegeneracy.{u} ⦋0⦌).map G
  let H := e.homotopyEquiv
  have : Nonempty A.right := ⟨terminal.from (PUnit.{u+1}) PUnit.unit⟩
  have : Subsingleton A.right := ⟨fun a b ↦
    ConcreteCategory.congr_hom
      (terminalIsTerminal.hom_ext (↾fun _ : PUnit.{u+1} ↦ a) (↾fun _ ↦ b)) PUnit.unit⟩
  let uniquePoint := Classical.choice (nonempty_unique A.right)
  let c := coproductUniqueIso (fun _ : A.right ↦ M)
  let i := (ChainComplex.single₀ Coefficient.{u}).map c.inv
  have h : simplexVertexChains (Δ[0] : SSet.{u}) x M = i ≫ H.inv := by
    apply (ChainComplex.fromSingle₀Equiv _ M).injective
    change (simplexVertexChains (Δ[0] : SSet.{u}) x M).f 0 = i.f 0 ≫ H.inv.f 0
    rw [simplexVertexChains, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    change _ = c.inv ≫
      ((ChainComplex.fromSingle₀Equiv ((Δ[0] : SSet.{u}).chainComplex M) (G.obj A.right)).symm e.s').f 0
    rw [ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    change _ = c.inv ≫ G.map (↾fun _ ↦ SSet.stdSimplex.objMk (OrderHom.const _ 0))
    rw [coproductUniqueIso_inv]
    change (Δ[0] : SSet.{u}).ιChainComplex x =
      Sigma.ι (fun _ : A.right ↦ M) (default : A.right) ≫
        G.map (↾fun _ : A.right ↦ (SSet.stdSimplex.objMk (OrderHom.const _ 0) :
          (Δ[0] : SSet.{u}) _⦋0⦌))
    rw [sigmaConst_obj_map, Sigma.ι_comp_map']
    congr 1
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    ext k : 2
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  rw [h]
  have hi : IsIso i := inferInstanceAs (IsIso ((ChainComplex.single₀ Coefficient.{u}).map c.inv))
  exact quasiIso_comp i H.inv

/-- The degree-zero summand at any chosen object computes the chains of a
contractible classifying space up to quasi-isomorphism. -/
theorem vertexChains_quasiIso : NerveVertexHomologySpec.vertexChains_quasiIso.{u} := by
  intro D _ h d M
  have h₁ : ContractibleSpace (realization.obj (nerve D)) := h
  have h₂ : ContractibleSpace (realization.obj (Δ[0] : SSet.{u})) :=
    (SimplexCategory.toTopHomeo ⦋0⦌).contractibleSpace_iff.mpr (topologicalSimplex_contractible ⦋0⦌)
  let p : nerve D ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from _
  have hp := simplicialChains_quasiIso_of_contractible p M
  let g := simplexVertexChains (nerve D) (ComposableArrows.mk₀ d) M
  change QuasiIso g
  apply (quasiIso_iff_comp_right g (SSet.chainComplexMap p M)).mp
  rw [show g ≫ SSet.chainComplexMap p M = _ from simplexVertexChains_naturality p _ M]
  exact stdZeroVertex_quasiIso _ M

end KTheoryFoundations.NerveVertexHomology
