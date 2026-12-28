import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FiniteModels
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.ModelAdjunction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.WideContract
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanPullbacks
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RealizationHomotopy
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

open CategoryTheory Limits SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HomotopicalAlgebra Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.Models
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08.Models.FiniteProof
universe u
set_option backward.isDefEq.respectTransparency false
variable {X Y Z K : SSet.{u}} {C : Diagram.{u}} {q : C ⟶ stdSimplex}
open KanProof
lemma preHom (K : SSet.{u}) {f g : X ⟶ Y} (h : SimpliciallyHomotopic f g) :
    SimpliciallyHomotopic ((pre f).app K) ((pre g).app K) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k
  | rel f g h =>
    obtain ⟨H⟩ := h
    let D := (ihom Y).obj K
    let m : X ⊗ (D ⊗ Δ[1]) ⟶ Y ⊗ D :=
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H.h) (snd _ _ ≫ fst _ _)
    refine .rel _ _ ⟨makeHom (curry (m ≫ (ihom.ev Y).app K)) ?_ ?_⟩
    · apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,uncurry_pre]
      conv_rhs => rw [← H.h₀]
      rfl
    · apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,uncurry_pre]
      conv_rhs => rw [← H.h₁]
      rfl

lemma preEquiv (K : SSet.{u}) {f : X ⟶ Y} (h : SimplicialHomotopyEquivalence f) :
    SimplicialHomotopyEquivalence ((pre f).app K) := by
  obtain ⟨g,a,b⟩ := h
  refine ⟨(pre g).app K, ?_, ?_⟩
  · simpa only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app] using preHom K b
  · simpa only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app] using preHom K a

lemma sandwich {f g : X ⟶ Y} (h : SimpliciallyHomotopic f g)
    (a : Z ⟶ X) (b : Y ⟶ K) : SimpliciallyHomotopic (a ≫ f ≫ b) (a ≫ g ≫ b) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k
  | rel f g h =>
    obtain ⟨H⟩ := h
    refine .rel _ _ ⟨makeHom (a ▷ Δ[1] ≫ H.h ≫ b) ?_ ?_⟩
    · conv_rhs => rw [← H.h₀]
      rfl
    · conv_rhs => rw [← H.h₁]
      rfl

def Contracts (X : SSet.{u}) : Prop :=
  ∃ x : X _⦋0⦌, SimpliciallyHomotopic (𝟙 X) (SSet.const x)

lemma uniqueEnd (h : Contracts X) (e : X ≅ Y) (f : Y ⟶ Y) :
    SimpliciallyHomotopic f (𝟙 Y) := by
  obtain ⟨x,h⟩ := h
  have r (g : Y ⟶ Y) : SimpliciallyHomotopic g (SSet.const (X := Y) x ≫ e.hom) := by
    simpa only [Category.id_comp,Category.assoc,e.inv_hom_id,Category.comp_id,
      SSet.const_comp,SSet.comp_const] using sandwich h (g ≫ e.inv) e.hom
  exact .trans _ _ _ (r f) (.symm _ _ (r _))

def shrink (n : ℕ) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app d := ↾fun z => stdSimplex.objMk {
    toFun := fun i => if (stdSimplex.objEquiv z.2).toOrderHom i = 0 then (stdSimplex.objEquiv z.1).toOrderHom i else ⊤
    monotone' := by
      intro i j h
      dsimp only
      split_ifs with a b b
      · exact (stdSimplex.objEquiv z.1).toOrderHom.monotone h
      · exact le_top
      · exact (a (le_bot_iff.mp (((stdSimplex.objEquiv z.2).toOrderHom.monotone h).trans_eq b))).elim
      · exact le_rfl }
  naturality _ _ _ := rfl

lemma simplexContracts (n : ℕ) : Contracts (Δ[n] : SSet.{u}) := by
  refine ⟨stdSimplex.objMk (OrderHom.const _ ⊤), .rel _ _ ⟨makeHom (shrink n) ?_ ?_⟩⟩
  · ext d x; apply stdSimplex.objEquiv.injective; ext i; rfl
  · rfl

abbrev cmp (q : C ⟶ stdSimplex) (K X : SSet.{u}) :=
  (pre ((Models.projection q).app X)).app K

lemma square (q : C ⟶ stdSimplex) (K : SSet.{u}) (i : X ⟶ Y) :
    (pre i).app K ≫ cmp q K X = cmp q K Y ≫ (pre ((Models.L C).map i)).app K := by
  have e := NatTrans.congr_app (congrArg (fun f => pre f)
    ((Models.projection q).naturality i)) K
  simp only [pre_map,NatTrans.comp_app,Functor.id_map] at e
  exact e.symm

lemma attach (hc : Comparison q) [KanComplex K] {P : SSet.{u}}
    {f : Z ⟶ X} {g : Z ⟶ Y} [Mono g] {l : X ⟶ P} {r : Y ⟶ P}
    (h : IsPushout f g l r)
    (a : SimplicialHomotopyEquivalence (cmp q K X))
    (v : SimplicialHomotopyEquivalence (cmp q K Y))
    (w : SimplicialHomotopyEquivalence (cmp q K Z)) :
    SimplicialHomotopyEquivalence (cmp q K P) := by
  have : (Models.L C).PreservesMonomorphisms := hc.2.2.2.1
  have : (Models.L C).IsLeftAdjoint := ⟨_, hc.2.1⟩
  have pb {A B D E : SSet.{u}} {i : A ⟶ B} {j : A ⟶ D} {s : B ⟶ E} {t : D ⟶ E}
      (po : IsPushout i j s t) :
      IsPullback ((pre s).app K) ((pre t).app K) ((pre i).app K) ((pre j).app K) :=
    po.op.flip.map (internalHom.flip.obj K)
  exact JointFoundations.FND08.kanPullbackEquivalence (pb h) (pb (h.map (Models.L C)))
    (JointFoundations.FND08.kanRestriction g K)
    (JointFoundations.FND08.kanRestriction _ K)
    _ _ _ _ (square q K f) (square q K g) (square q K l).symm (square q K r).symm a v w

open SSet.modelCategoryQuillen
lemma pointKan : KanComplex (Δ[0] : SSet.{u}) :=
  (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).mpr inferInstance

lemma isoEquiv (f : X ⟶ Y) [IsIso f] : SimplicialHomotopyEquivalence f :=
  ⟨inv f, by rw [IsIso.hom_inv_id]; exact .refl _, by rw [IsIso.inv_hom_id]; exact .refl _⟩

lemma compEquiv {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SimplicialHomotopyEquivalence f) (hg : SimplicialHomotopyEquivalence g) :
    SimplicialHomotopyEquivalence (f ≫ g) := by
  obtain ⟨i,a,b⟩ := hf
  obtain ⟨j,c,d⟩ := hg
  refine ⟨j ≫ i, ?_, ?_⟩
  · rw [Category.assoc]
    exact .trans _ _ _ (by simpa only [Category.assoc,Category.id_comp] using sandwich c f i) a
  · rw [Category.assoc]
    exact .trans _ _ _ (by simpa only [Category.assoc,Category.id_comp] using sandwich b j g) d

lemma transfer (e : X ≅ Y) (h : SimplicialHomotopyEquivalence (cmp q K X)) :
    SimplicialHomotopyEquivalence (cmp q K Y) := by
  have a := compEquiv (compEquiv (preEquiv K (isoEquiv e.hom)) h)
    (preEquiv K (isoEquiv ((Models.L C).map e.inv)))
  rw [square,Category.assoc,← NatTrans.comp_app,← pre_map,← Functor.map_comp,
    e.inv_hom_id,CategoryTheory.Functor.map_id,pre_id,NatTrans.id_app,Category.comp_id] at a
  exact a

lemma simplex (hc : Comparison q) (h : ∀ n, Contracts (C.obj n)) (K : SSet.{u}) (n : ℕ) :
    SimplicialHomotopyEquivalence (cmp q K Δ[n]) := by
  have : IsIso (Models.unit C) := hc.2.2.1
  let e := asIso ((Models.unit C).app ⦋n⦌)
  apply preEquiv
  refine ⟨SSet.const (e.hom.app _ (h ⦋n⦌).choose), uniqueEnd (h _) e _, ?_⟩
  exact uniqueEnd (simplexContracts n) (Iso.refl _) _

lemma finite (hc : Comparison q) (h : ∀ n, Contracts (C.obj n)) (K : SSet.{u})
    [KanComplex K] (d : ℕ) (T : SSet.{u}) [T.Finite] [T.HasDimensionLT d] :
    SimplicialHomotopyEquivalence (cmp q K T) := by
  induction d using Nat.strong_induction_on generalizing T with
  | h d ih =>
    let i := (⊥ : T.Subcomplex).ι
    obtain ⟨D,top,stages⟩ := JointFoundations.FND08.finiteBoundaryStages i
    have stage (n : ℕ) (hn : n ≤ D) :
        SimplicialHomotopyEquivalence (cmp q K (skeletonOfMono i n)) := by
      induction n with
      | zero =>
        have eq : skeletonOfMono i 0 = ⊥ := (skeletonOfMono_zero i).trans (Subfunctor.range_ι _)
        rw [eq]
        have : (Models.L C).IsLeftAdjoint := ⟨_,hc.2.1⟩
        have a : IsInitial (⊥ : T.Subcomplex).toSSet := Subcomplex.isInitialBot
        have b := IsInitial.isInitialObj (Models.L C) _ a
        apply preEquiv
        refine ⟨a.to _, ?_, ?_⟩
        · rw [b.hom_ext ((Models.projection q).app _ ≫ a.to _) (𝟙 _)]; exact .refl _
        · rw [a.hom_ext (a.to _ ≫ (Models.projection q).app (⊥ : T.Subcomplex).toSSet) (𝟙 _)]; exact .refl _
      | succ n prev =>
        have steps := stages n hn
        have start := prev (Nat.le_of_succ_le hn)
        clear prev
        generalize skeletonOfMono i (n+1) = B at steps ⊢
        induction steps with
        | refl => exact start
        | tail _ step last =>
          obtain ⟨c,_,_,f,g,_,po⟩ := step
          have lt := T.dim_lt_of_nonDegenerate ⟨c.simplex,c.nonDegenerate⟩ d
          exact attach hc po last (simplex hc h K n) (ih n lt _)
    have done := stage D le_rfl
    rw [top] at done
    exact transfer (Subcomplex.topIso T) done

lemma fiberKan {A B P : SSet.{u}} [KanComplex K] {i : A ⟶ B} [Mono i]
    {l : P ⟶ Δ[0]} {r : P ⟶ (ihom B).obj K} {s : Δ[0] ⟶ (ihom A).obj K}
    (h : IsPullback l r s ((pre i).app K)) : KanComplex P := by
  apply (isFibrant_iff_of_isTerminal l stdSimplex.isTerminalObj₀).mpr
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact J.rlp.of_isPullback h.flip ((SSet.modelCategoryQuillen.fibration_iff _).mp inferInstance)

lemma finish [KanComplex X] [KanComplex Y] {f : X ⟶ Y} (h : SimplicialHomotopyEquivalence f) :
    MappingEquivalence f :=
  ⟨inferInstance,inferInstance,h,JointFoundations.FND08.homotopyEquivalenceWeak f h⟩

lemma result (hc : Comparison q) (h : ∀ n, Contracts (C.obj n)) : FiniteComparison q := by
  intro T K _ _
  have allFinite (X : SSet.{u}) [X.Finite] : SimplicialHomotopyEquivalence (cmp q K X) := by
    obtain ⟨d,hd⟩ := X.hasDimensionLT_of_finite
    exact finite hc h K d X
  refine ⟨finish (allFinite T), ?_⟩
  intro A _ i _ k P P' l r l' r' pb pb'
  have : (Models.L C).PreservesMonomorphisms := hc.2.2.2.1
  have : KanComplex (Δ[0] : SSet.{u}) := pointKan
  have : KanComplex P := fiberKan pb
  have : KanComplex P' := fiberKan pb'
  have c : constantPoint A k ≫ cmp q K A = constantPoint ((Models.L C).obj A) k := by
    unfold constantPoint cmp
    rw [curry_pre_app,SSet.comp_const]
  have w : l ≫ constantPoint ((Models.L C).obj A) k =
      (r ≫ cmp q K T) ≫ (pre ((Models.L C).map i)).app K := by
    rw [← c,← Category.assoc,pb.w,Category.assoc,square,Category.assoc]
  let p := pb'.lift l (r ≫ cmp q K T) w
  have left : p ≫ l' = l := pb'.lift_fst _ _ _
  have right : p ≫ r' = r ≫ cmp q K T := pb'.lift_snd _ _ _
  refine ⟨p,left,right,finish ?_⟩
  exact JointFoundations.FND08.kanPullbackEquivalence pb pb'
    (JointFoundations.FND08.kanRestriction i K) (JointFoundations.FND08.kanRestriction _ K)
    (𝟙 _) _ _ p (by rw [Category.id_comp]; exact c) (square q K i)
    (by rw [Category.comp_id]; exact left) right (isoEquiv _) (allFinite T) (allFinite A)

end JointFoundations.FND08.Models.FiniteProof

namespace JointFoundations.FND08.Models
open FiniteProof
universe u
theorem finiteModels : Specs.JointFoundations.FND08.Models.finiteModels.{u} := by
  refine ⟨result modelAdjunction.1 ?_, result modelAdjunction.2 ?_⟩
  · intro n
    obtain ⟨H,a,b,_⟩ := JointFoundations.FND08.PQ.Contraction.{u} n
    exact ⟨_, .rel _ _ ⟨KanProof.makeHom H a b⟩⟩
  · intro n
    exact (JointFoundations.FND08.Wide.Contraction n).2
end JointFoundations.FND08.Models
