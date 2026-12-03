import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.StrictMonoidalBarComparison
import Mathlib.CategoryTheory.Whiskering
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite Simplicial
open CategoryTheory.Functor.LaxMonoidal
open KTheoryFoundations.ReducedBarSpec
open KTheoryFoundations.StrictMonoidalBarComparisonSpec

universe u

namespace KTheoryFoundations.StrictMonoidalBarComparison

section Intervals

variable {U : Type u} [SmallCategory U] [MonoidalCategory U]
variable {n m : SimplexCategory}

private abbrev atEdge (i : Fin n.len) : (Fin n.len → U) ⥤ U :=
  Pi.eval (fun _ : Fin n.len ↦ U) i

private abbrev edge {i j : Fin (n.len + 1)} (h : i ≤ j) : ⦋1⦌ ⟶ n :=
  SimplexCategory.mkOfLe i j h

private abbrev interval {i j : Fin (n.len + 1)} (h : i ≤ j) : (Fin n.len → U) ⥤ U :=
  StrictMonoidalBarComparisonSpec.interval U h

private theorem edge_comp {i j : Fin (m.len + 1)} (h : i ≤ j) (a : m ⟶ n) :
    edge h ≫ a = edge (a.toOrderHom.monotone h) :=
  SimplexCategory.Hom.ext_one_left _ _

private theorem interval_restrict (L : BlockBarLaws U) (a : m ⟶ n)
    {i j : Fin (m.len + 1)} (h : i ≤ j) :
    blockOperator U a ⋙ interval h = interval (a.toOrderHom.monotone h) := by
  change blockOperator U a ⋙ (blockOperator U (edge h) ⋙ atEdge 0) =
    blockOperator U (edge (a.toOrderHom.monotone h)) ⋙ atEdge 0
  rw [← Functor.assoc, ← L.comp, edge_comp]

private def slice (p d : ℕ) (bound : ∀ j : Fin d, p + j.val < n.len) :
    (Fin n.len → U) ⥤ (Fin d → U) :=
  Functor.pi' fun j ↦ atEdge ⟨p + j.val, bound j⟩

private theorem slice_block_congr (p d d' : ℕ) (h : d = d')
    (bound : ∀ j : Fin d, p + j.val < n.len)
    (bound' : ∀ j : Fin d', p + j.val < n.len) :
    slice (U := U) p d bound ⋙ StrictMonoidalBarComparisonSpec.block U d =
      slice p d' bound' ⋙ StrictMonoidalBarComparisonSpec.block U d' := by
  subst d'
  rfl

private theorem interval_def {i j : Fin (n.len + 1)} (h : i ≤ j) :
    interval (U := U) h =
      slice i.val (j.val - i.val) (by
        intro k
        have := j.isLt
        have := k.isLt
        omega) ⋙
      StrictMonoidalBarComparisonSpec.block U (j.val - i.val) := rfl

private theorem interval_diag (i : Fin (n.len + 1)) :
    interval (U := U) (le_refl i) = (Functor.const _).obj (𝟙_ U) := by
  rw [interval_def]
  rw [slice_block_congr _ _ 0 (Nat.sub_self _) _ (fun j ↦ j.elim0)]
  rfl

private theorem interval_edge (L : BlockBarLaws U) (i : Fin n.len) :
    interval (U := U) (Fin.castSucc_le_succ i) = atEdge i := by
  have hid := L.id ⦋1⦌
  have he := congrArg (fun K : (Fin 1 → U) ⥤ (Fin 1 → U) ↦ K ⋙ atEdge 0) hid
  have hc := congrArg (fun K ↦
    Functor.pi' (fun _ : Fin 1 ↦ atEdge (U := U) i) ⋙ K) he
  refine Eq.trans ?_ hc
  rw [interval_def]
  rw [slice_block_congr _ _ 1 (by simp) _ (by intro j; have := j.isLt; have := i.isLt; simp only [Fin.val_castSucc]; omega)]
  rfl

private def binaryIso :
    interval (U := U) (n := ⦋2⦌) (show (0 : Fin 3) ≤ 2 by decide) ≅
      (atEdge (U := U) (n := ⦋2⦌) 0).prod' (atEdge 1) ⋙ tensor U :=
  NatIso.ofComponents (fun x ↦ whiskerLeftIso (x 0) (ρ_ (x 1))) (by
    intro x y f
    change (f 0 ⊗ₘ (f 1 ⊗ₘ 𝟙 (𝟙_ U))) ≫
      (y 0 ◁ (ρ_ (y 1)).hom) = (x 0 ◁ (ρ_ (x 1)).hom) ≫ (f 0 ⊗ₘ f 1)
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [tensorHom_id, Category.comp_id, Category.id_comp,
      rightUnitor_naturality])

variable [Monoid U] (T : IsStrictTensor U) (L : BlockBarLaws U)

private theorem binaryIso_eqToHom (x : Fin 2 → U) :
    binaryIso.hom.app x = eqToHom (by
      change x 0 ⊗ (x 1 ⊗ 𝟙_ U) = x 0 ⊗ x 1
      rw [T.tensor_obj (x 1), T.unit_obj, mul_one]) := by
  change (x 0 ◁ (ρ_ (x 1)).hom) = _
  rw [T.rightUnitor, whiskerLeft_eqToHom]
  rfl

private def joinIso {i j k : Fin (n.len + 1)} (a : i ≤ j) (b : j ≤ k) :
    (interval (U := U) a).prod' (interval b) ⋙ tensor U ≅ interval (a.trans b) := by
  let d := SimplexCategory.mkOfLeComp i j k a b
  let B := blockOperator U d
  have ha : B ⋙ atEdge 0 = interval a := by
    rw [← interval_edge L (0 : Fin 2), interval_restrict L]
    rfl
  have hb : B ⋙ atEdge 1 = interval b := by
    rw [← interval_edge L (1 : Fin 2), interval_restrict L]
    rfl
  have hab : B ⋙ interval (show (0 : Fin 3) ≤ 2 by decide) = interval (a.trans b) :=
    interval_restrict L d _
  exact eqToIso (by rw [← ha, ← hb]; rfl) ≪≫
    Functor.isoWhiskerLeft B binaryIso.symm ≪≫ eqToIso hab

private theorem three_transports {A : Type u} [SmallCategory A] {a b c d : A}
    (h₁ : a = b) (h₂ : b = c) (h₃ : c = d) :
    ∃ h, eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ = eqToHom h :=
  ⟨h₁.trans (h₂.trans h₃), by simp⟩

set_option backward.isDefEq.respectTransparency false in
include T in
private theorem join_eqToHom {i j k : Fin (n.len + 1)} (a : i ≤ j) (b : j ≤ k)
    (x : Fin n.len → U) :
    ∃ h, (joinIso L a b).hom.app x = eqToHom h := by
  unfold joinIso
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app, Functor.whiskerLeft_app, Iso.symm_hom]
  have hInv : ∃ h, binaryIso.inv.app ((blockOperator U
      (SimplexCategory.mkOfLeComp i j k a b)).obj x) = eqToHom h := by
    let y := (blockOperator U (SimplexCategory.mkOfLeComp i j k a b)).obj x
    have hh := binaryIso_eqToHom T y
    have h : ((interval (U := U) (n := ⦋2⦌) (show (0 : Fin 3) ≤ 2 by decide)).obj y) =
        ((atEdge (U := U) (n := ⦋2⦌) 0).prod' (atEdge 1) ⋙ tensor U).obj y := by
      change y 0 ⊗ (y 1 ⊗ 𝟙_ U) = y 0 ⊗ y 1
      rw [T.tensor_obj (y 1), T.unit_obj, mul_one]
    refine ⟨h.symm, (cancel_mono (binaryIso.hom.app y)).1 ?_⟩
    rw [Iso.inv_hom_id_app, hh, eqToHom_trans, eqToHom_refl]
  obtain ⟨h, hh⟩ := hInv
  rw [hh]
  exact three_transports _ h _

private def strictObject (x : Fin n.len → U) : MonoidalString U n where
  obj h := (interval h).obj x
  diag i := congrArg (fun k : (Fin n.len → U) ⥤ U ↦ k.obj x) (interval_diag i)
  join a b := (joinIso L a b).hom.app x
  join_iso a b := inferInstance
  unit_left {i j} a := by
    obtain ⟨h, hh⟩ := join_eqToHom T L (le_refl i) a x
    rw [hh, T.leftUnitor, eqToHom_whiskerRight, eqToHom_trans]
  unit_right {i j} a := by
    obtain ⟨h, hh⟩ := join_eqToHom T L a (le_refl j) x
    rw [hh, T.rightUnitor, whiskerLeft_eqToHom, eqToHom_trans]
  assoc a b c := by
    obtain ⟨_, h₁⟩ := join_eqToHom T L a b x
    obtain ⟨_, h₂⟩ := join_eqToHom T L (a.trans b) c x
    obtain ⟨_, h₃⟩ := join_eqToHom T L b c x
    obtain ⟨_, h₄⟩ := join_eqToHom T L a (b.trans c) x
    rw [h₁, h₂, h₃, h₄, T.associator, eqToHom_whiskerRight, whiskerLeft_eqToHom]
    simp only [eqToHom_trans]

private def strictRow : (Fin n.len → U) ⥤ MonoidalString U n where
  obj := strictObject T L
  map {x y} f :=
    { app := fun h ↦ (interval h).map f
      diag_comm := fun i ↦ by
        change eqToHom ((Functor.congr_obj (interval_diag (U := U) i) x).symm) ≫
          (interval (le_refl i)).map f =
            eqToHom ((Functor.congr_obj (interval_diag (U := U) i) y).symm)
        have hn := (eqToIso (interval_diag (U := U) i)).inv.naturality f
        rw [show ((Functor.const (Fin n.len → U)).obj (𝟙_ U)).map f = 𝟙 _ from rfl,
          Category.id_comp] at hn
        simpa only [eqToIso.inv, eqToHom_app] using hn.symm
      join_comm := fun a b ↦ (joinIso L a b).hom.naturality f }
  map_id x := by
    apply MonoidalString.hom_ext
    intro i j h
    exact (interval h).map_id x
  map_comp f g := by
    apply MonoidalString.hom_ext
    intro i j h
    exact (interval h).map_comp f g

private theorem string_ext {A : Type u} [SmallCategory A] [MonoidalCategory A]
    {X Y : MonoidalString A n}
    (hobj : ∀ {i j : Fin (n.len + 1)} (p : i ≤ j), X.obj p = Y.obj p)
    (hjoin : ∀ {i j k : Fin (n.len + 1)} (p : i ≤ j) (q : j ≤ k),
      X.join p q ≍ Y.join p q) : X = Y := by
  have ho : @X.obj = @Y.obj := by funext i j p; exact hobj p
  apply MonoidalString.ext_data ho
  cases X
  cases Y
  dsimp at ho
  cases ho
  apply heq_of_eq
  funext i j k p q
  exact eq_of_heq (hjoin p q)

private theorem hom_app_hext {A : Type u} [SmallCategory A] [MonoidalCategory A]
    {X Y X' Y' : MonoidalString A n} (hx : X = X') (hy : Y = Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : ∀ {i j : Fin (n.len + 1)} (p : i ≤ j),
      MonoidalString.Hom.app f p ≍ MonoidalString.Hom.app g p) : f ≍ g := by
  subst X'
  subst Y'
  exact heq_of_eq (MonoidalString.hom_ext fun p ↦ eq_of_heq (h p))

private theorem pure_transports_heq {A : Type u} [SmallCategory A]
    {x y z w : A} (hx : x = z) (a : x = y) (b : z = w) :
    eqToHom a ≍ eqToHom b := by
  subst y
  subst z
  subst w
  rfl

private theorem strictRow_restrict (a : m ⟶ n) :
    blockOperator U a ⋙ strictRow (n := m) T L =
      strictRow (n := n) T L ⋙ MonoidalString.restrict a := by
  have h (x : Fin n.len → U) :
      (strictRow T L).obj ((blockOperator U a).obj x) =
        (MonoidalString.restrict a).obj ((strictRow T L).obj x) := by
    apply string_ext
    · intro i j p
      exact Functor.congr_obj (interval_restrict L a p) x
    · intro i j k p q
      obtain ⟨d, hd⟩ := join_eqToHom T L p q ((blockOperator U a).obj x)
      obtain ⟨e, he⟩ := join_eqToHom T L (a.toOrderHom.monotone p) (a.toOrderHom.monotone q) x
      exact (heq_of_eq hd).trans ((pure_transports_heq
        (congrArg₂ (fun b c : U ↦ b ⊗ c) (Functor.congr_obj (interval_restrict L a p) x)
          (Functor.congr_obj (interval_restrict L a q) x)) d e).trans (heq_of_eq he.symm))
  apply Functor.hext h
  intro x y f
  apply hom_app_hext (h x) (h y)
  intro i j p
  exact Functor.hcongr_hom (interval_restrict L a p) f

end Intervals

section Evaluation

variable {U C : Type u} [SmallCategory U] [SmallCategory C]
  [MonoidalCategory U] [MonoidalCategory C] {m n : SimplexCategory}

/-- Chosen representatives for the values of a monoidal functor, with a
unit-compatible identification with its original values. -/
private structure Evaluation (P : U ⥤ C) [P.Monoidal] where
  obj : U → C
  iso (x : U) : obj x ≅ P.obj x
  unit_obj : obj (𝟙_ U) = 𝟙_ C
  unit_hom : eqToHom unit_obj.symm ≫ (iso (𝟙_ U)).hom = ε P

variable {P : U ⥤ C} [P.Monoidal] (E : Evaluation P)

private theorem Evaluation.diag {x : U} (h : x = 𝟙_ U) : E.obj x = 𝟙_ C :=
  (congrArg E.obj h).trans E.unit_obj

@[reassoc] private theorem Evaluation.iso_unit {x : U} (h : x = 𝟙_ U) :
    eqToHom (E.diag h).symm ≫ (E.iso x).hom = ε P ≫ P.map (eqToHom h.symm) := by
  subst x
  simpa only [eqToHom_refl, P.map_id, Category.comp_id] using E.unit_hom

private def conjugatedArrow {X Y : Type u} [SmallCategory X] [SmallCategory Y]
    [MonoidalCategory X] [MonoidalCategory Y]
    {J : X ⥤ Y} [J.Monoidal] (B : Evaluation J) {x y : X} (f : x ⟶ y) :
    B.obj x ⟶ B.obj y :=
  (B.iso x).hom ≫ J.map f ≫ (B.iso y).inv

private def conjugatedJoin {X Y : Type u} [SmallCategory X] [SmallCategory Y]
    [MonoidalCategory X] [MonoidalCategory Y]
    {J : X ⥤ Y} [J.Monoidal] (B : Evaluation J) {x y z : X} (f : x ⊗ y ⟶ z) :
    B.obj x ⊗ B.obj y ⟶ B.obj z :=
  ((B.iso x).hom ⊗ₘ (B.iso y).hom) ≫ μ J x y ≫ J.map f ≫ (B.iso z).inv

private def evaluatedJoin (X : MonoidalString U n) {i j k : Fin (n.len + 1)} (a : i ≤ j) (b : j ≤ k) :
    E.obj (X.obj a) ⊗ E.obj (X.obj b) ⟶
      E.obj (X.obj (a.trans b)) :=
  conjugatedJoin E (X.join a b)

/-- The image of an interval diagram under a strong monoidal functor. -/
private def evaluatedObject (X : MonoidalString U n) : MonoidalString C n where
  obj a := E.obj (X.obj a)
  diag i := E.diag (X.diag i)
  join := evaluatedJoin E X
  join_iso a b := by
    unfold evaluatedJoin conjugatedJoin
    have := X.join_iso a b
    infer_instance
  unit_left {i j} a := by
    apply (cancel_mono (E.iso (X.obj a)).hom).mp
    simp only [evaluatedJoin, conjugatedJoin, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      whiskerRight_comp_tensorHom_assoc]
    rw [E.iso_unit (X.diag i), ← tensorHom_comp_whiskerRight_assoc, tensorHom_def'_assoc,
      μ_natural_left_assoc, ← P.map_comp, X.unit_left, ← left_unitality,
      leftUnitor_naturality]
  unit_right {i j} a := by
    apply (cancel_mono (E.iso (X.obj a)).hom).mp
    simp only [evaluatedJoin, conjugatedJoin, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      whiskerLeft_comp_tensorHom_assoc]
    rw [E.iso_unit (X.diag j), ← tensorHom_comp_whiskerLeft_assoc, tensorHom_def_assoc,
      μ_natural_right_assoc, ← P.map_comp, X.unit_right, ← right_unitality,
      rightUnitor_naturality]
  assoc a b c := by
    apply (cancel_mono (E.iso (X.obj (a.trans (b.trans c)))).hom).mp
    simp only [evaluatedJoin, conjugatedJoin, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
    simp only [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      comp_whiskerRight_assoc, whiskerLeft_comp_assoc, μ_natural_left_assoc,
      μ_natural_right_assoc]
    rw [← P.map_comp, X.assoc a b c]
    simp only [P.map_comp, Functor.LaxMonoidal.associativity_assoc,
      associator_naturality_assoc]

set_option backward.isDefEq.respectTransparency false in
private def evaluatedHom {X Y : MonoidalString U n} (f : X ⟶ Y) :
    evaluatedObject E X ⟶ evaluatedObject E Y where
  app a := conjugatedArrow E (MonoidalString.Hom.app f a)
  diag_comm i := by
    dsimp only [conjugatedArrow]
    apply (cancel_mono (E.iso (Y.obj (le_refl i))).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [E.iso_unit_assoc (X.diag i), E.iso_unit (Y.diag i),
      ← P.map_comp, MonoidalString.Hom.diag_comm f]
  join_comm a b := by
    apply (cancel_mono (E.iso (Y.obj (a.trans b))).hom).mp
    simp only [evaluatedObject, evaluatedJoin, conjugatedJoin, conjugatedArrow, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc]
    simp only [← tensorHom_comp_tensorHom_assoc, μ_natural_assoc]
    rw [← P.map_comp, ← P.map_comp, MonoidalString.Hom.join_comm f a b]

set_option backward.isDefEq.respectTransparency false in
private def evaluatedCategory : MonoidalString U n ⥤ MonoidalString C n where
  obj := evaluatedObject E
  map := evaluatedHom E
  map_id X := by
    apply MonoidalString.hom_ext
    intro i j h
    change (E.iso _).hom ≫ P.map (𝟙 _) ≫ (E.iso _).inv = 𝟙 _
    simp
  map_comp f g := by
    apply MonoidalString.hom_ext
    intro i j h
    change (E.iso _).hom ≫ P.map (MonoidalString.Hom.app f h ≫ MonoidalString.Hom.app g h) ≫
      (E.iso _).inv = (evaluatedHom E f).app h ≫ (evaluatedHom E g).app h
    simp only [evaluatedHom, conjugatedArrow, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem evaluatedCategory_restrict (a : m ⟶ n) :
    MonoidalString.restrict a ⋙ evaluatedCategory E =
      evaluatedCategory E ⋙ MonoidalString.restrict a := rfl

open private normalizedIso_unit from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar in
private def normalizedEvaluation : Evaluation P where
  obj := MonoidalString.normalizedObject P
  iso := MonoidalString.normalizedIso P
  unit_obj := ite_eq_left rfl
  unit_hom := by
    simpa only [eqToHom_refl, P.map_id, Category.comp_id] using
      (normalizedIso_unit P (a := 𝟙_ U) rfl)

variable [Monoid U] (T : IsStrictTensor U) (L : BlockBarLaws U)

private def evaluatedRow : (Fin n.len → U) ⥤ MonoidalString C n :=
  strictRow T L ⋙ evaluatedCategory E

private def evaluatedComparison : blockBar U L ⟶ monoidalBarCategories C where
  app n := (evaluatedRow (n := n.unop) E T L).toCatHom
  naturality a b f := congrArg Functor.toCatHom (by
    change blockOperator U f.unop ⋙ (strictRow T L ⋙ evaluatedCategory E) =
      (strictRow T L ⋙ evaluatedCategory E) ⋙ MonoidalString.restrict f.unop
    rw [← Functor.assoc, strictRow_restrict, Functor.assoc, evaluatedCategory_restrict]
    rfl)

set_option backward.isDefEq.respectTransparency false in
private def intervalEvaluation {i j : Fin (n.len + 1)} (h : i ≤ j) :
    evaluatedRow E T L ⋙ intervalEval C h ≅ interval h ⋙ P :=
  NatIso.ofComponents (fun x ↦ E.iso ((interval h).obj x)) (by
    intro x y f
    change (((E.iso ((interval h).obj x)).hom ≫ P.map ((interval h).map f) ≫ (E.iso ((interval h).obj y)).inv) ≫ _) = _
    simp [Category.assoc])

set_option backward.isDefEq.respectTransparency false in
private theorem evaluatedRow_respects :
    RespectsBlockEvaluation P (fun x ↦ ⟨E.obj x, E.iso x⟩) (evaluatedRow (n := n) E T L) := by
  refine ⟨fun h ↦ intervalEvaluation E T L h,
    fun i x ↦ ((strictObject T L x).diag i).symm, ?_, ?_, ?_, ?_⟩
  · intro i j k h h' x
    exact (join_eqToHom T L h h' x).choose
  · intro i j h x
    refine ⟨rfl, ?_⟩
    change (E.iso ((interval h).obj x)).hom = eqToHom rfl ≫ (E.iso ((interval h).obj x)).hom
    simp
  · intro i x
    exact E.iso_unit ((strictObject T L x).diag i)
  · intro i j k h h' x
    let d := (join_eqToHom T L h h' x).choose
    have hd : (strictObject T L x).join h h' = eqToHom d :=
      (join_eqToHom T L h h' x).choose_spec
    change evaluatedJoin E (strictObject T L x) h h' ≫
      (E.iso ((interval (h.trans h')).obj x)).hom =
      ((E.iso ((interval h).obj x)).hom ⊗ₘ (E.iso ((interval h').obj x)).hom) ≫
        μ P _ _ ≫ P.map (eqToHom d)
    unfold evaluatedJoin conjugatedJoin
    change (((E.iso ((interval h).obj x)).hom ⊗ₘ (E.iso ((interval h').obj x)).hom) ≫
        μ P _ _ ≫ P.map ((strictObject T L x).join h h') ≫
        (E.iso ((interval (h.trans h')).obj x)).inv) ≫ _ = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hd]

private def evaluatedRow_edges (n : ℕ) :
    evaluatedRow (n := ⦋n⦌) E T L ⋙ MonoidalString.eval n ≅
      Functor.pi (fun _ : Fin n ↦ P) :=
  NatIso.pi' fun i ↦
    intervalEvaluation E T L (Fin.castSucc_le_succ i) ≪≫
      eqToIso (congrArg (fun k ↦ k ⋙ P) (interval_edge L i))

variable {D : Type u} [SmallCategory D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

open private normalizedIso_unit from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar in
private def composedEvaluation : Evaluation (P ⋙ F) where
  obj x := MonoidalString.normalizedObject F (E.obj x)
  iso x := MonoidalString.normalizedIso F (E.obj x) ≪≫ F.mapIso (E.iso x)
  unit_obj := ite_eq_left E.unit_obj
  unit_hom := by
    have h := normalizedIso_unit F E.unit_obj
    change eqToHom (ite_eq_left E.unit_obj).symm ≫
        (MonoidalString.normalizedIso F (E.obj (𝟙_ U))).hom ≫
        F.map (E.iso (𝟙_ U)).hom = ε F ≫ F.map (ε P)
    rw [← Category.assoc, h, Category.assoc, ← F.map_comp, E.unit_hom]

set_option backward.isDefEq.respectTransparency false in
omit [Monoid U] in
private theorem evaluatedCategory_comp :
    evaluatedCategory (n := n) (composedEvaluation E F) =
      evaluatedCategory E ⋙ MonoidalString.mapCategory F := by
  have ho (X : MonoidalString U n) :
      (evaluatedCategory (composedEvaluation E F)).obj X =
        (evaluatedCategory E ⋙ MonoidalString.mapCategory F).obj X := by
    change evaluatedObject (composedEvaluation E F) X =
      MonoidalString.mapObject F (evaluatedObject E X)
    apply string_ext
    · intro i j p
      rfl
    · intro i j k a b
      apply heq_of_eq
      change evaluatedJoin (composedEvaluation E F) X a b =
        MonoidalString.normalizedJoin F (evaluatedObject E X) a b
      simp only [evaluatedJoin, conjugatedJoin, composedEvaluation, MonoidalString.normalizedJoin, evaluatedObject,
        Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, comp_μ,
        Functor.comp_map, Functor.comp_obj, Category.assoc, F.map_comp]
      rw [← tensorHom_comp_tensorHom_assoc, μ_natural_assoc]
  apply Functor.hext ho
  intro X Y f
  apply hom_app_hext (ho X) (ho Y)
  intro i j a
  apply heq_of_eq
  simp only [Functor.comp_map, evaluatedCategory, evaluatedHom, conjugatedArrow,
        MonoidalString.mapCategory, MonoidalString.mapHom, evaluatedObject, composedEvaluation,
        Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc, F.map_comp]

end Evaluation

section Comparison

variable {U V D : Type u} [SmallCategory U] [SmallCategory V] [SmallCategory D]
  [MonoidalCategory U] [MonoidalCategory V] [MonoidalCategory D]
  {G : U ⥤ V} [G.Monoidal] {Q : V ⥤ D} [Q.Monoidal] {H : U ⥤ D} [H.Monoidal]
  (e : G ⋙ Q ≅ H) [NatTrans.IsMonoidal e.hom] (A : Evaluation H)
  (inj : Function.Injective G.obj)

/-- Extend the choices on the image of a strict functor along its injective
object map. The second component records the comparison with the given functor. -/
private def extendEvaluationPair (v : V) : Σ d : D, d ≅ Q.obj v := by
  classical
  exact if h : ∃ u, G.obj u = v then
    ⟨A.obj h.choose, A.iso h.choose ≪≫ e.symm.app h.choose ≪≫ Q.mapIso (eqToIso h.choose_spec)⟩
  else ⟨(normalizedEvaluation (P := Q)).obj v, (normalizedEvaluation (P := Q)).iso v⟩

omit [G.Monoidal] [NatTrans.IsMonoidal e.hom] in
include inj in
private theorem extendEvaluationPair_image (x : U) :
    extendEvaluationPair e A (G.obj x) = ⟨A.obj x, A.iso x ≪≫ e.symm.app x⟩ := by
  classical
  have h : ∃ y, G.obj y = G.obj x := ⟨x, rfl⟩
  unfold extendEvaluationPair
  rw [dite_eq_left h]
  suffices ∀ (y : U) (p : G.obj y = G.obj x),
      (⟨A.obj y, A.iso y ≪≫ e.symm.app y ≪≫ Q.mapIso (eqToIso p)⟩ :
        Σ d : D, d ≅ Q.obj (G.obj x)) = ⟨A.obj x, A.iso x ≪≫ e.symm.app x⟩ from
    this h.choose h.choose_spec
  intro y p
  have eq : y = x := inj p
  subst y
  simp

omit [MonoidalCategory D] in
private theorem sigma_iso_hom {d : D} (a b : Σ x : D, x ≅ d) (h : a = b) :
    a.2.hom = eqToHom (congrArg Sigma.fst h) ≫ b.2.hom := by
  subst b
  simp

omit [G.Monoidal] [NatTrans.IsMonoidal e.hom] in
private theorem evaluationPair_transport (v w : V) (h : v = w) :
    (extendEvaluationPair e A v).2.hom ≫ Q.map (eqToHom h) =
      eqToHom (congrArg (fun y ↦ (extendEvaluationPair e A y).1) h) ≫
        (extendEvaluationPair e A w).2.hom := by
  subst w
  simp

set_option backward.isDefEq.respectTransparency false in
private def extendEvaluation (TG : IsStrictTensorMap G) : Evaluation Q where
  obj v := (extendEvaluationPair e A v).1
  iso v := (extendEvaluationPair e A v).2
  unit_obj :=
    (congrArg (fun v ↦ (extendEvaluationPair e A v).1) TG.unit_obj).trans
      ((congrArg Sigma.fst (extendEvaluationPair_image e A inj (𝟙_ U))).trans A.unit_obj)
  unit_hom := by
    apply (cancel_mono (Q.map (eqToHom TG.unit_obj))).mp
    rw [Category.assoc, evaluationPair_transport, ← Category.assoc, eqToHom_trans]
    rw [sigma_iso_hom _ _ (extendEvaluationPair_image e A inj (𝟙_ U)),
      ← Category.assoc, eqToHom_trans]
    change eqToHom A.unit_obj.symm ≫ ((A.iso (𝟙_ U)).hom ≫ e.inv.app (𝟙_ U)) =
      ε Q ≫ Q.map (eqToHom TG.unit_obj)
    rw [← Category.assoc, A.unit_hom, NatTrans.IsMonoidal.unit (τ := e.inv), comp_ε, TG.unit_hom]

variable (TG : IsStrictTensorMap G)

private theorem extendEvaluation_obj (x : U) :
    (extendEvaluation e A inj TG).obj (G.obj x) = A.obj x :=
  congrArg Sigma.fst (extendEvaluationPair_image e A inj x)

private theorem extendEvaluation_hom (x : U) :
    ((extendEvaluation e A inj TG).iso (G.obj x)).hom =
      eqToHom (extendEvaluation_obj e A inj TG x) ≫ (A.iso x).hom ≫ e.inv.app x :=
  sigma_iso_hom _ _ (extendEvaluationPair_image e A inj x)

private theorem extendEvaluation_inv (x : U) :
    ((extendEvaluation e A inj TG).iso (G.obj x)).inv =
      e.hom.app x ≫ (A.iso x).inv ≫ eqToHom (extendEvaluation_obj e A inj TG x).symm := by
  apply (cancel_epi ((extendEvaluation e A inj TG).iso (G.obj x)).hom).mp
  rw [Iso.hom_inv_id, extendEvaluation_hom]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_assoc,
    eqToHom_trans, eqToHom_refl]


set_option backward.isDefEq.respectTransparency false in
private theorem extendedArrow {x y : U} (f : x ⟶ y) :
    conjugatedArrow (extendEvaluation e A inj TG) (G.map f) ≍ conjugatedArrow A f := by
  apply (conj_eqToHom_iff_heq _ _ (extendEvaluation_obj e A inj TG x)
    (extendEvaluation_obj e A inj TG y)).1
  simp only [conjugatedArrow, extendEvaluation_hom, extendEvaluation_inv, Category.assoc]
  erw [← e.inv.naturality_assoc f]
  simp only [Iso.inv_hom_id_app_assoc]

private theorem tensor_transports {x y x' y' : D} (h : x = x') (h' : y = y') :
    eqToHom h ⊗ₘ eqToHom h' = eqToHom (congrArg₂ (fun a b : D ↦ a ⊗ b) h h') := by
  subst x'
  subst y'
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem extendedJoin {x y z : U} (f : x ⊗ y ⟶ z) :
    conjugatedJoin (extendEvaluation e A inj TG)
      (eqToHom (TG.tensor_obj x y) ≫ G.map f) ≍ conjugatedJoin A f := by
  apply (conj_eqToHom_iff_heq _ _ (congrArg₂ (fun a b : D ↦ a ⊗ b)
    (extendEvaluation_obj e A inj TG x) (extendEvaluation_obj e A inj TG y))
    (extendEvaluation_obj e A inj TG z)).1
  simp only [conjugatedJoin, extendEvaluation_hom, extendEvaluation_inv, Category.assoc,
    Q.map_comp, ← tensorHom_comp_tensorHom_assoc, tensor_transports]
  have hμ : μ Q (G.obj x) (G.obj y) ≫ Q.map (eqToHom (TG.tensor_obj x y)) =
      μ (G ⋙ Q) x y := by rw [comp_μ, TG.tensor_hom]
  rw [reassoc_of% hμ, ← NatTrans.IsMonoidal.tensor_assoc (τ := e.inv)]
  erw [← e.inv.naturality_assoc f]
  simp only [Iso.inv_hom_id_app_assoc]

private theorem conjugatedArrow_congr {x y x' y' : V} (B : Evaluation Q)
    (hx : x = x') (hy : y = y') {a : x ⟶ y} {b : x' ⟶ y'} (f : a ≍ b) :
    conjugatedArrow B a ≍ conjugatedArrow B b := by
  subst x'
  subst y'
  cases eq_of_heq f
  rfl

private theorem conjugatedJoin_congr {x y z x' y' z' : V} (B : Evaluation Q)
    (hx : x = x') (hy : y = y') (hz : z = z') {a : x ⊗ y ⟶ z} {b : x' ⊗ y' ⟶ z'}
    (f : a ≍ b) : conjugatedJoin B a ≍ conjugatedJoin B b := by
  subst x'
  subst y'
  subst z'
  cases eq_of_heq f
  rfl


variable [Monoid U] [Monoid V]
  (TU : IsStrictTensor U) (TV : IsStrictTensor V) (L : BlockBarLaws U) (K : BlockBarLaws V)
  (g : blockBar U L ⟶ blockBar V K)
  (hg : ∀ n : SimplexCategory, g.app (op n) =
    (Functor.pi (fun _ : Fin n.len ↦ G)).toCatHom)

set_option backward.isDefEq.respectTransparency false in
omit [G.Monoidal] [Monoid U] [Monoid V] in
include g hg in
private theorem interval_map {n : SimplexCategory} {i j : Fin (n.len + 1)} (a : i ≤ j) :
    Functor.pi (fun _ : Fin n.len ↦ G) ⋙ interval a = interval a ⋙ G := by
  have he := g.naturality (edge a).op
  rw [hg, hg] at he
  exact congrArg (fun k : Cat.of (Fin n.len → U) ⟶ Cat.of (Fin 1 → V) ↦
    k.toFunctor ⋙ atEdge (n := ⦋1⦌) 0) he.symm

set_option backward.isDefEq.respectTransparency false in
include g hg in
private theorem evaluatedRow_map (n : SimplexCategory) :
    Functor.pi (fun _ : Fin n.len ↦ G) ⋙ evaluatedRow (extendEvaluation e A inj TG) TV K =
      evaluatedRow A TU L := by
  let J := Functor.pi (fun _ : Fin n.len ↦ G)
  let B := extendEvaluation e A inj TG
  have hi {i j : Fin (n.len + 1)} (a : i ≤ j) :
      J ⋙ interval a = interval a ⋙ G := interval_map L K g hg a
  have ho (x : Fin n.len → U) {i j : Fin (n.len + 1)} (a : i ≤ j) :
      (interval a).obj (J.obj x) = G.obj ((interval a).obj x) := Functor.congr_obj (hi a) x
  have hs (x : Fin n.len → U) :
      (evaluatedRow B TV K).obj (J.obj x) = (evaluatedRow A TU L).obj x := by
    apply string_ext
    · intro i j a
      exact (congrArg B.obj (ho x a)).trans (extendEvaluation_obj e A inj TG _)
    · intro i j k a b
      let p := (strictObject TU L x).join a b
      let q := (strictObject TV K (J.obj x)).join a b
      let r := eqToHom (TG.tensor_obj ((interval a).obj x) ((interval b).obj x)) ≫ G.map p
      have hr : q ≍ r := by
        obtain ⟨_, hp⟩ := join_eqToHom TU L a b x
        obtain ⟨_, hq⟩ := join_eqToHom TV K a b (J.obj x)
        change (joinIso K a b).hom.app (J.obj x) ≍
          (eqToHom _ ≫ G.map ((joinIso L a b).hom.app x))
        rw [hp, hq, eqToHom_map, eqToHom_trans]
        exact pure_transports_heq (congrArg₂ (fun x y : V ↦ x ⊗ y) (ho x a) (ho x b)) _ _
      exact (conjugatedJoin_congr B (ho x a) (ho x b) (ho x (a.trans b)) hr).trans
        (extendedJoin e A inj TG p)
  apply Functor.hext hs
  intro x y f
  apply hom_app_hext (hs x) (hs y)
  intro i j a
  have hf : (interval a).map (J.map f) ≍ G.map ((interval a).map f) :=
    Functor.hcongr_hom (hi a) f
  exact (conjugatedArrow_congr B (ho x a) (ho y a) hf).trans
    (extendedArrow e A inj TG ((interval a).map f))

end Comparison

set_option backward.isDefEq.respectTransparency false in
theorem strictBarToCoherent : StrictMonoidalBarComparisonSpec.strictBarToCoherent := by
  intro U V C D _ _ _ _ _ _ _ _ _ _ TU TV L K G _ P _ Q _ F _ e _ TG inj g hg
  let A := normalizedEvaluation (P := P)
  let B := extendEvaluation e (composedEvaluation A F) inj TG
  refine ⟨evaluatedComparison A TU L, evaluatedComparison B TV K,
    fun n ↦ ⟨evaluatedRow_edges A TU L n⟩, fun n ↦ ⟨evaluatedRow_edges B TV K n⟩,
    ⟨_, fun _ ↦ evaluatedRow_respects A TU L⟩,
    ⟨_, fun _ ↦ evaluatedRow_respects B TV K⟩, ?_⟩
  apply NatTrans.ext
  funext n
  change g.app n ≫ (evaluatedRow B TV K).toCatHom =
    (evaluatedRow A TU L).toCatHom ≫ (MonoidalString.mapCategory F).toCatHom
  have he := hg n.unop
  change g.app n = _ at he
  rw [he]
  apply congrArg Functor.toCatHom
  change Functor.pi (fun _ : Fin n.unop.len ↦ G) ⋙
    evaluatedRow (extendEvaluation e (composedEvaluation A F) inj TG) TV K =
    evaluatedRow A TU L ⋙ MonoidalString.mapCategory F
  rw [evaluatedRow_map e (composedEvaluation A F) inj TG TU TV L K g hg]
  change strictRow TU L ⋙ evaluatedCategory (composedEvaluation A F) =
    (strictRow TU L ⋙ evaluatedCategory A) ⋙ MonoidalString.mapCategory F
  rw [evaluatedCategory_comp]
  rfl

end KTheoryFoundations.StrictMonoidalBarComparison
