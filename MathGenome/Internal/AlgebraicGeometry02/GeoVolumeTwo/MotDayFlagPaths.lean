import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayFlagPaths
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayActiveHorn
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayRimTransport

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe v

namespace GeoVolumeTwo.MotDay.Restriction.PanelStages
open Mot Mot.Day Mot.SmallCategories Active FlagAction SSet RimTransport Opposite
open Boundary (last)
open MotYonedaFree.Transport
variable {m n l : SimplexCategory} {a i j : Index n}

/-- The interval toggles the first cut while preserving all later cuts. -/
def prefixFlags (p : a ≤ i) (h : i < j) :
    Core.flags.{v} i j ⊗ Δ[1] ⟶ Core.flags a j where
  app m := ↾fun z => ⟨⟨fun t => {a} ∪ {k | k ∈ z.1.down.val t ∧
      (k ≠ i ∨ stdSimplex.asOrderHom z.2 t = 1)}, by
    have hs := z.1.down.property
    constructor
    · rintro t u e k (hk|⟨hk,w⟩)
      · exact Or.inl hk
      exact Or.inr ⟨hs.1 e hk,w.imp_right (fun b => by
        have ht := (stdSimplex.asOrderHom z.2).monotone e
        rw [b] at ht
        exact le_antisymm (Fin.le_last _) ht)⟩
    · intro t
      refine ⟨Or.inl rfl,Or.inr ⟨(hs.2 t).2.1,Or.inl h.ne'⟩,?_⟩
      rintro k (hk|⟨hk,_⟩)
      · have e : k = a := hk
        exact e.symm ▸ ⟨le_rfl,p.trans h.le⟩
      have b := (hs.2 t).2.2 hk
      exact ⟨p.trans b.1,b.2⟩⟩⟩
  naturality := by intros; rfl

lemma prefix_reindex (p : a ≤ i) (h : i < j) (α : n ⟶ l)
    (hj : α.toOrderHom i < α.toOrderHom j)
    (iso : ∀ k, i ≤ k → k ≤ j → α.toOrderHom k = α.toOrderHom i → k = i) :
    prefixFlags.{v} p h ≫ FlagAction.reindex α a j =
      (FlagAction.reindex α i j ▷ Δ[1]) ≫ prefixFlags (α.toOrderHom.monotone p) hj := by
  ext m z
  apply ULift.ext
  apply Subtype.ext
  funext t
  ext b
  change b ∈ α.toOrderHom '' ({a} ∪ {k | k ∈ z.1.down.val t ∧
    (k ≠ i ∨ stdSimplex.asOrderHom z.2 t = 1)}) ↔
    b ∈ ({α.toOrderHom a} ∪ {k | k ∈ α.toOrderHom '' z.1.down.val t ∧
      (k ≠ α.toOrderHom i ∨ stdSimplex.asOrderHom z.2 t = 1)})
  rw [Set.image_union,Set.image_singleton]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨k,⟨hk,w⟩,rfl⟩
    have e := (z.1.down.property.2 t).2.2 hk
    exact ⟨⟨k,hk,rfl⟩,w.imp_left fun ne g => ne (iso k e.1 e.2 g)⟩
  · rintro ⟨⟨k,hk,rfl⟩,w⟩
    exact ⟨k,⟨hk,w.imp_left fun ne g => ne (congrArg _ g)⟩,rfl⟩

lemma evActions (X : Simplex.{v} n) (s : (Core.flags.{v} a j).obj (op m))
    (y : (X.ob a).val.obj (op m)) :
    (ev (actions X a j)).app _ (y,s) = run (X.act a j m _ s.down.property) y := by
  rw [← ev_run]
  exact congrArg (fun d => run d y) (Core.family_encode _)

def firstAction (X : Simplex.{v} n) (p : a ≤ i) :=
  unname ((actions X a i).app _ (⟨⟨_,pairOK p _⟩⟩ : Vertex (Core.flags a i))).val

lemma firstAction_app (X : Simplex.{v} n) (p : a ≤ i) (y : (X.ob a).val.obj (op m)) :
    (firstAction X p).app _ y = run (X.act a i m _ (pairOK p m)) y := by
  exact (sample (m := m) (actions X a i) (⟨⟨_,pairOK p _⟩⟩ : Vertex (Core.flags a i)) y).trans (evActions X _ _)

def readComparison (X : Simplex.{v} n) (p : a ≤ i) (h : i < j) :
    Comparison (Active.pull (X.ob j).val (firstAction X p)) (Core.flags i j) where
  b := ι₀ ≫ prefixFlags p h ≫ actions X a j
  d := actions X i j
  K := prefixFlags p h ≫ actions X a j
  startEq := rfl
  endEq := by
    apply ev_ext
    intro m z y
    rw [ev_pull,ev_pre]
    change (ev (prefixFlags p h ≫ actions X a j)).app _ (y,ι₁.app _ z) = _
    rw [ev_pre]
    refine (evActions X ((prefixFlags p h).app _ (ι₁.app _ z)) y).trans ?_
    rw [firstAction_app,evActions]
    apply X.comp
    intro t
    change {a} ∪ {k | k ∈ z.down.val t ∧ (k ≠ i ∨ (1 : Fin 2) = 1)} =
      {a,i} ∪ z.down.val t
    have := (z.down.property.2 t).1
    ext k
    simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_insert_iff,Set.mem_ofPred_eq]
    grind

/-- The comparison path commutes with restriction also when some
later indices are repeated. -/
lemma readComparison_restrict (X : Simplex.{v} l) (p : a ≤ i) (h : i < j) (α : n ⟶ l)
    (hj : α.toOrderHom i < α.toOrderHom j)
    (iso : ∀ k, i ≤ k → k ≤ j → α.toOrderHom k = α.toOrderHom i → k = i) :
    (readComparison (X.restrict α) p h).K =
      (FlagAction.reindex α i j ▷ Δ[1]) ≫
        (readComparison X (α.toOrderHom.monotone p) hj).K := by
  change prefixFlags p h ≫ FlagAction.reindex α a j ≫ actions X _ _ = _
  erw [← Category.assoc,prefix_reindex p h α hj iso,Category.assoc]

lemma prefix_split (hi : i.val = 1) (hl : i < last n) :
    prefixFlags.{v} (Fin.zero_le i) hl ≫ Active.split hl = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  have ne : i ≠ 0 := by intro h; subst i; simp at hi
  apply Prod.ext
  · apply ULift.ext
    apply Subtype.ext
    funext t
    ext k
    change k ∈ insert i (({0} ∪ {b | b ∈ z.1.down.val t ∧
      (b ≠ i ∨ stdSimplex.asOrderHom z.2 t = 1)}) ∩ Set.Ici i) ↔ k ∈ z.1.down.val t
    have g := z.1.down.property.2 t
    have no : ¬ i ≤ 0 := fun e => ne (le_antisymm e (Fin.zero_le _))
    simp only [Set.mem_insert_iff,Set.mem_inter_iff,Set.mem_union,Set.mem_singleton_iff,
      Set.mem_ofPred_eq,Set.mem_Ici]
    constructor
    · rintro (rfl|⟨e|⟨e,_⟩,b⟩)
      · exact g.1
      · exact (no (e ▸ b)).elim
      · exact e
    · intro e
      exact or_iff_not_imp_left.mpr (fun k => ⟨Or.inr ⟨e,.inl k⟩,(g.2.2 e).1⟩)
  · apply stdSimplex.ext
    intro t
    classical
    change (@ite (Fin 2) (i ∈ ({0} ∪ {b | b ∈ z.1.down.val t ∧
      (b ≠ i ∨ stdSimplex.asOrderHom z.2 t = 1)} : Set (Index n))) (Classical.propDecidable _) 1 0) =
        stdSimplex.asOrderHom z.2 t
    simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred_eq, ne,
      (z.1.down.property.2 t).1,ne_eq,not_true_eq_false,false_or,true_and]
    generalize stdSimplex.asOrderHom z.2 t = b
    fin_cases b <;> simp

theorem flagPaths : Expected.flagPaths.{v} := by
  refine ⟨fun _ _ _ _ => prefixFlags, fun _ _ => FlagAction.reindex,
    fun _ _ => Active.split, fun _ => actions, fun _ X _ _ => firstAction X,
    fun _ X _ _ _ => readComparison X, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
  · intros; exact ⟨rfl,rfl⟩
  · intro n X i j m s w
    exact FlagAction.recover X s w
  · intro n X a i p m y
    exact ⟨pairOK p m, firstAction_app X p y⟩
  · intros; exact ⟨rfl,rfl,rfl⟩
  · intro n l α a i j p h hj iso
    exact ⟨prefix_reindex p h α hj iso, fun X => readComparison_restrict X p h α hj iso⟩
  · intro n i h hi
    exact prefix_split hi h

end GeoVolumeTwo.MotDay.Restriction.PanelStages
