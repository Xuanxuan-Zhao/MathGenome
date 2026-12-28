import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanTestLaws
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Rows

open CategoryTheory Limits SSet MonoidalCategory
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
universe u
abbrev subdivision := Specs.JointFoundations.FND08.subdivision.{u}
abbrev lastRow := Specs.JointFoundations.FND08.lastRow.{u}

namespace RowProof
open Specs.JointFoundations.FND08.Rows
variable (r : ℕ) [NeZero r] (m : ℕ)

abbrev E := (subdivision.{u} r).obj Δ[m]
abbrev I (a : SimplexCategory) := Fin ((ord r a).len+1)

def cut (k : ℕ) {n : SimplexCategoryᵒᵖ} (x : (E.{u} r m).obj n)
    (t : Δ[1].obj n) : I r n.unop →o Fin (m+1) where
  toFun p :=
    let z := (index r n.unop).symm p
    if k < z.1.val + (stdSimplex.asOrderHom t z.2).val then
      stdSimplex.asOrderHom x p else 0
  monotone' := by
    intro p q hp
    have hx := (stdSimplex.asOrderHom x).monotone hp
    obtain ⟨⟨h,i⟩,rfl⟩ := (index r n.unop).surjective p
    obtain ⟨⟨l,j⟩,rfl⟩ := (index r n.unop).surjective q
    simp only [Equiv.symm_apply_apply]
    have ht : h.val + (stdSimplex.asOrderHom t i).val ≤
        l.val + (stdSimplex.asOrderHom t j).val := by
      rcases (index_le r _ _ _ _ _).mp hp with e|⟨rfl,e⟩
      · have b : (stdSimplex.asOrderHom t i).val < 2 := (stdSimplex.asOrderHom t i).isLt
        omega
      · exact Nat.add_le_add_left ((stdSimplex.asOrderHom t).monotone e) _
    split_ifs <;> try exact hx
    all_goals try exact Fin.zero_le _
    all_goals omega

lemma cut_apply (k : ℕ) {n : SimplexCategoryᵒᵖ} (x : (E.{u} r m).obj n)
    (t : Δ[1].obj n) (h : Fin r) (i : Fin (n.unop.len+1)) :
    cut r m k x t (index r n.unop (h,i)) =
    if k < h.val + (stdSimplex.asOrderHom t i).val then
      stdSimplex.asOrderHom x (index r n.unop (h,i)) else 0 := by
  let p := index r n.unop (h,i)
  change (if k < ((index r n.unop).symm p).1.val + (stdSimplex.asOrderHom t ((index r n.unop).symm p).2).val then stdSimplex.asOrderHom x p else 0) = _
  simp only [p, Equiv.symm_apply_apply]

def slide (k : ℕ) : E.{u} r m ⊗ Δ[1] ⟶ E r m where
  app n := ↾fun z => stdSimplex.objMk (cut r m k z.1 z.2)
  naturality a b f := by
    ext z
    apply stdSimplex.ext
    intro p
    obtain ⟨⟨h,i⟩,rfl⟩ := (index r b.unop).surjective p
    change cut r m k ((E r m).map f z.1) (Δ[1].map f z.2) _ =
      cut r m k z.1 z.2 ((repeatMap r f.unop).toOrderHom (index r b.unop (h,i)))
    rw [repeat_apply, cut_apply, cut_apply]
    change (if k < h.val + (stdSimplex.asOrderHom z.2 (f.unop.toOrderHom i)).val then
      stdSimplex.asOrderHom z.1 ((repeatMap r f.unop).toOrderHom (index r b.unop (h,i))) else 0) = _
    rw [repeat_apply]

def stage (k : ℕ) : E.{u} r m ⟶ E r m := ι₁ ≫ slide r m k

lemma stage_apply (k : ℕ) {n : SimplexCategoryᵒᵖ} (x : (E.{u} r m).obj n)
    (h : Fin r) (i : Fin (n.unop.len+1)) :
    stdSimplex.asOrderHom ((stage r m k).app n x) (index r n.unop (h,i)) =
      if k < h.val + 1 then stdSimplex.asOrderHom x (index r n.unop (h,i)) else 0 :=
  cut_apply r m k x ((ι₁.app n x).2) h i

lemma stages (k : ℕ) : SimpliciallyHomotopic (stage.{u} r m k) (𝟙 _) := by
  induction k with
  | zero =>
    suffices stage.{u} r m 0 = 𝟙 _ by rw [this]; exact .refl _
    ext n x
    apply stdSimplex.ext
    intro p
    obtain ⟨⟨h,i⟩,rfl⟩ := (index r n.unop).surjective p
    exact (stage_apply r m 0 x h i).trans (ite_eq_left (Nat.succ_pos _))
  | succ k ih =>
    refine .trans _ _ _ (.rel _ _ ⟨KanProof.makeHom (slide r m k) ?_ rfl⟩) ih
    ext n x
    apply stdSimplex.ext
    intro p
    obtain ⟨⟨h,i⟩,rfl⟩ := (index r n.unop).surjective p
    refine (cut_apply r m k x (ι₀.app n x).2 h i).trans
      (Eq.trans ?_ (stage_apply r m (k+1) x h i).symm)
    change (if k < h.val + 0 then _ else _) = _
    simp

def back : Δ[m] ⟶ E.{u} r m :=
  SSet.const (stdSimplex.const m 0 _)

def ordinary : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[m] where
  app n := ↾fun z => stdSimplex.objMk {
    toFun := fun i => if (stdSimplex.asOrderHom z.2 i).val = 0 then 0 else stdSimplex.asOrderHom z.1 i
    monotone' := by
      intro i j h
      have ht := (stdSimplex.asOrderHom z.2).monotone h
      dsimp only
      split_ifs
      · exact le_rfl
      · exact Fin.zero_le _
      · omega
      · exact (stdSimplex.asOrderHom z.1).monotone h
  }
  naturality _ _ _ := rfl

lemma simplex : KanTest ((lastRow.{u} r).app Δ[m]) := by
  apply kanTestOfHomotopyEquivalence
  refine ⟨back r m, ?_, .rel _ _ ⟨KanProof.makeHom (ordinary m) ?_ ?_⟩⟩
  · suffices (lastRow.{u} r).app Δ[m] ≫ back r m = stage r m r by
      rw [this]
      exact stages r m r
    ext n x
    apply stdSimplex.ext
    intro p
    obtain ⟨⟨h,i⟩,rfl⟩ := (index r n.unop).surjective p
    exact ((stage_apply r m r x h i).trans (ite_eq_right (by omega))).symm
  · ext n x
    apply stdSimplex.ext
    intro p
    rfl
  · ext n x
    apply stdSimplex.ext
    intro p
    rfl

lemma attach {A B : SSet.{u}} (f : (∂Δ[m] : SSet) ⟶ A) (l : A ⟶ B) (g : Δ[m] ⟶ B)
    (po : IsPushout f ∂Δ[m].ι l g)
    (ha : KanTest ((lastRow r).app A))
    (hb : KanTest ((lastRow r).app (∂Δ[m] : SSet.{u}))) :
    KanTest ((lastRow r).app B) := by
  have : PreservesColimitsOfSize.{0,0} (subdivision.{u} r) := by
    unfold subdivision Specs.JointFoundations.FND08.subdivision
    infer_instance
  have : Mono ((subdivision.{u} r).map ∂Δ[m].ι) := by
    apply (NatTrans.mono_iff_mono_app _).2
    intro n
    exact (NatTrans.mono_iff_mono_app (∂Δ[m].ι : _ ⟶ (Δ[m] : SSet.{u}))).1 inferInstance ((ordinalFunctor r).op.obj n)
  exact kanTestPushout (po.map (subdivision r)) po _ _ _ _
    ((lastRow r).naturality f) ((lastRow r).naturality ∂Δ[m].ι)
    ((lastRow r).naturality l) ((lastRow r).naturality g) ha (simplex r m) hb

private lemma homOfEq {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) : SimpliciallyHomotopic f g := by
  subst g
  exact .refl _

lemma empty (X : SSet.{u}) : KanTest ((lastRow r).app (⊥ : X.Subcomplex).toSSet) := by
  apply kanTestOfHomotopyEquivalence
  refine ⟨Subcomplex.isInitialBot.to _, ?_, ?_⟩
  · apply homOfEq
    ext n x
    exact False.elim x.property
  · apply homOfEq
    exact Subcomplex.isInitialBot.hom_ext _ _

lemma fromTop (X : SSet.{u}) (h : KanTest ((lastRow r).app (⊤ : X.Subcomplex).toSSet)) :
    KanTest ((lastRow r).app X) := by
  let e := Subcomplex.topIso X
  have h₁ := kanTestOfHomotopyEquivalence _ (TestProof.iso e)
  have h₂ := kanTestOfHomotopyEquivalence _ (TestProof.iso ((subdivision r).mapIso e))
  apply (kanTestTwoOfThree ((subdivision r).map e.hom) ((lastRow r).app X)).2.1 h₂
  rw [(lastRow r).naturality e.hom]
  exact (kanTestTwoOfThree _ _).1 h h₁

lemma bounded (D : ℕ) (X : SSet.{u}) [X.Finite] [X.HasDimensionLT D] :
    KanTest ((lastRow r).app X) := by
  induction D using Nat.strong_induction_on generalizing X with
  | h D ih =>
    let i := (⊥ : X.Subcomplex).ι
    obtain ⟨N,hN,steps⟩ := finiteBoundaryStages i
    apply fromTop
    rw [← hN]
    suffices ∀ n ≤ N, KanTest ((lastRow r).app (skeletonOfMono i n).toSSet) from
      this N le_rfl
    intro n hn
    induction n with
    | zero =>
      have bot : Subcomplex.range i = ⊥ := by
        apply le_bot_iff.mp
        intro n x hx
        obtain ⟨z,_⟩ := hx
        exact False.elim z.property
      rw [skeletonOfMono_zero,bot]
      exact empty r X
    | succ n prior =>
      have start := prior (by omega)
      have chain := steps n hn
      clear prior hn
      generalize skeletonOfMono i (n+1) = B at chain ⊢
      induction chain with
      | refl => exact start
      | tail _ step prev =>
        obtain ⟨c,_,h,f,g,_,po⟩ := step
        have lt := X.dim_lt_of_nonDegenerate ⟨c.simplex,c.nonDegenerate⟩ D
        exact attach r n f _ g po prev (ih n lt _)

end RowProof

theorem lastRowKanTest : Specs.JointFoundations.FND08.lastRowKanTestType.{u} := by
  intro r _ X _
  obtain ⟨D,hD⟩ := X.hasDimensionLT_of_finite
  exact RowProof.bounded r D X

end JointFoundations.FND08
