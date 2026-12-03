import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.FlagFirstTail
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.IsoCat

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology unitInterval

universe u

namespace KTheoryFoundations.Waldhausen

set_option backward.isDefEq.respectTransparency false

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

open RelativeCofibrationSpec (IsRelativeStructure)

variable {C : Type u} [SmallCategory C]

abbrev firstFlagFunctor := @FlagFirstTailSpec.firstFlagFunctor
abbrev tailFlagFunctor := @FlagFirstTailSpec.tailFlagFunctor
abbrev firstFlagMap := @FlagFirstTailSpec.firstFlagMap
abbrev tailFlagMap := @FlagFirstTailSpec.tailFlagMap
abbrev evalOneMap := @FlagFirstTailSpec.evalOneMap

section FirstBlock

local notation "Relative" => _root_.Specs.KTheoryFoundations.Waldhausen.isRelativeCofibration

private theorem relative_of_top_isIso (W : WaldhausenStructure C)
    {A B A' B' : C} {i : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'} {i' : A' ⟶ B'}
    (sq : CommSq i a b i') [IsIso i] (h : W.cofibrations i') : Relative W sq := by
  have hp : IsPushout i a (inv i ≫ a) (𝟙 A') :=
    IsPushout.of_horiz_isIso ⟨by simp⟩
  refine ⟨A', inv i ≫ a, 𝟙 A', hp, ?_⟩
  have e : hp.desc b i' sq.w = i' := by simpa only [Category.id_comp] using hp.inr_desc b i' sq.w
  rwa [e]

private theorem relative_of_left_isIso (W : WaldhausenStructure C)
    {A B A' B' : C} {i : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'} {i' : A' ⟶ B'}
    (sq : CommSq i a b i') [IsIso a] (h : W.cofibrations b) : Relative W sq := by
  have hp : IsPushout i a (𝟙 B) (inv a ≫ i) :=
    IsPushout.of_vert_isIso ⟨by simp⟩
  refine ⟨B, 𝟙 B, inv a ≫ i, hp, ?_⟩
  have e : hp.desc b i' sq.w = b := by simpa only [Category.id_comp] using hp.inl_desc b i' sq.w
  rwa [e]

private abbrev firstBlockIndex (n : ℕ) : Fin (n + 2) →o Fin (n + 2) where
  toFun j := ⟨min j.val 1, lt_of_le_of_lt (Nat.min_le_left ..) j.isLt⟩
  monotone' := fun i j h => by
    change min i.val 1 ≤ min j.val 1
    exact min_le_min_right _ (show i.val ≤ j.val from h)

private abbrev firstBlockOp (n : ℕ) : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom (firstBlockIndex n)

private theorem firstBlockIndex_le {n : ℕ} (i : Fin (n + 2)) :
    firstBlockIndex n i ≤ i := by
  change min i.val 1 ≤ i.val
  exact Nat.min_le_left _ _

/-- Restrict both interval endpoints to the first two vertices of the flag. -/
private abbrev firstBlock (W : WaldhausenStructure C) (n : ℕ) : S W (n + 1) ⥤ S W (n + 1) :=
  restrict W (firstBlockOp n)

private def firstBlockToFlag (W : WaldhausenStructure C) (n : ℕ) :
    firstBlock W n ⟶ 𝟭 (S W (n + 1)) where
  app B := ⟨{ app := fun p => B.obj.map
                (homOfLE ⟨firstBlockIndex_le p.val.1, firstBlockIndex_le p.val.2⟩)
              naturality := by
                intro p q f
                change B.obj.map _ ≫ B.obj.map _ = B.obj.map _ ≫ B.obj.map _
                rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
                exact congrArg B.obj.map (Subsingleton.elim _ _) }⟩
  naturality A B f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    exact (f.hom.naturality
      (homOfLE ⟨firstBlockIndex_le p.val.1, firstBlockIndex_le p.val.2⟩)).symm

private theorem firstBlockToFlag_row (W : WaldhausenStructure C) (n : ℕ)
    (B : S W (n + 1)) (j : Fin (n + 2)) :
    W.cofibrations (((firstBlockToFlag W n).app B).hom.app (row j)) := by
  change W.cofibrations (B.obj.map (across (Fin.zero_le _) (firstBlockIndex_le j)))
  exact B.property.2.1 0 (firstBlockIndex n j) j (Fin.zero_le _) (firstBlockIndex_le j)

private theorem firstBlockToFlag_cofibration (W : WaldhausenStructure C) (n : ℕ)
    (B : S W (n + 1)) :
    relativeCofibrations W (n + 1) ((firstBlockToFlag W n).app B) := by
  refine ⟨firstBlockToFlag_row W n B, ?_⟩
  intro i j hij
  let sq := RelativeCofibrationSpec.horizontalSquare ((firstBlockToFlag W n).app B)
    (Fin.zero_le i) hij.le
  change Relative W sq
  by_cases hi : i = 0
  · subst i
    have ha : IsIso (((firstBlockToFlag W n).app B).hom.app (row 0)) :=
      (diagonalIsZero ((firstBlock W n).obj B) 0).isIso (diagonalIsZero B 0) _
    exact @relative_of_left_isIso _ _ W _ _ _ _ _ _ _ _ sq ha
      (firstBlockToFlag_row W n B j)
  · have hpos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (fun hz => hi (Fin.ext hz))
    have hclamp : firstBlockIndex n i = firstBlockIndex n j := by
      apply Fin.ext
      change min i.val 1 = min j.val 1
      exact (Nat.min_eq_right hpos).trans (Nat.min_eq_right (hpos.trans hij.le)).symm
    have hrow : (arMap (firstBlockOp n)) (row i) = (arMap (firstBlockOp n)) (row j) :=
      by apply Subtype.ext; exact Prod.ext rfl hclamp
    have hf : IsIso (((firstBlock W n).obj B).obj.map
        (across (Fin.zero_le i) hij.le)) := by
      change IsIso (B.obj.map ((arMap (firstBlockOp n)).toFunctor.map
        (across (Fin.zero_le i) hij.le)))
      have eq : (arMap (firstBlockOp n)).toFunctor.map (across (Fin.zero_le i) hij.le) =
          eqToHom hrow := Subsingleton.elim _ _
      rw [eq]
      infer_instance
    exact @relative_of_top_isIso _ _ W _ _ _ _ _ _ _ _ sq hf
      (B.property.2.1 0 i j (Fin.zero_le i) hij.le)

/-- A pushout changes the presentation of a relative latching map. -/
private theorem relative_of_pushout_source (W : WaldhausenStructure C)
    {A B X Y D E : C}
    {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {l : X ⟶ Y}
    {d : X ⟶ D} {e : Y ⟶ E} {j : D ⟶ E}
    (top : IsPushout i a b l) (sq : CommSq l d e j)
    (h : Relative W (⟨by rw [Category.assoc, reassoc_of% top.w, sq.w]⟩ : CommSq i (a ≫ d) (b ≫ e) j)) : Relative W sq := by
  obtain ⟨P, u, v, hp, hv⟩ := h
  let hv' := hp.desc (b ≫ e) j (by rw [Category.assoc, reassoc_of% top.w, sq.w])
  let c := top.desc u (d ≫ v) (by rw [hp.w, Category.assoc])
  have hq : IsPushout l d c v := hp.of_top' top
  have ec : hq.desc e j sq.w = hv' := by
    apply hq.hom_ext
    · rw [hq.inl_desc]
      apply top.hom_ext
      · rw [← Category.assoc, top.inl_desc, hp.inl_desc]
      · rw [← Category.assoc, top.inr_desc, Category.assoc, hp.inr_desc, sq.w]
    · rw [hq.inr_desc, hp.inr_desc]
  exact ⟨P, c, v, hq, ec.symm ▸ hv⟩

private theorem clampedHorizontal_isIso (W : WaldhausenStructure C) {n : ℕ}
    (A : S W (n + 1)) {i j : Fin (n + 2)} (hi : i ≠ 0) (hij : i ≤ j) :
    IsIso (((firstBlock W n).obj A).obj.map (across (Fin.zero_le i) hij)) := by
  have hpos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (fun hz => hi (Fin.ext hz))
  have hclamp : firstBlockIndex n i = firstBlockIndex n j := by
    apply Fin.ext
    change min i.val 1 = min j.val 1
    exact (Nat.min_eq_right hpos).trans (Nat.min_eq_right (hpos.trans hij)).symm
  have hrow : (arMap (firstBlockOp n)) (row i) = (arMap (firstBlockOp n)) (row j) :=
    by apply Subtype.ext; exact Prod.ext rfl hclamp
  change IsIso (A.obj.map ((arMap (firstBlockOp n)).toFunctor.map
    (across (Fin.zero_le i) hij)))
  rw [show (arMap (firstBlockOp n)).toFunctor.map (across (Fin.zero_le i) hij) =
    eqToHom hrow from Subsingleton.elim _ _]
  infer_instance

open private exists_pushout from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations

private theorem relative_congr_sides (W : WaldhausenStructure C)
    {A B X Y : C} {i : A ⟶ B} {j : X ⟶ Y} {a a' : A ⟶ X} {b b' : B ⟶ Y}
    {s : CommSq i a b j} {t : CommSq i a' b' j}
    (ha : a = a') (hb : b = b') (h : Relative W t) : Relative W s := by
  subst a'
  subst b'
  exact h

/-- For a relative map (A	o B), the first-block comparison is a relative square
in the Waldhausen category of flags. -/
private theorem firstBlockToFlag_relative (W : WaldhausenStructure C) (n : ℕ)
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {A B : S W (n + 1)} (f : A ⟶ B) (hf : U.cofibrations f) :
    Relative U (⟨((firstBlockToFlag W n).naturality f).symm⟩ : CommSq
      ((firstBlockToFlag W n).app A) ((firstBlock W n).map f) f
      ((firstBlockToFlag W n).app B)) := by
  let iA := (firstBlockToFlag W n).app A
  let iB := (firstBlockToFlag W n).app B
  let lf := (firstBlock W n).map f
  have hn : iA ≫ f = lf ≫ iB := ((firstBlockToFlag W n).naturality f).symm
  have hi : relativeCofibrations W (n + 1) iA := firstBlockToFlag_cofibration W n A
  obtain ⟨P, j, k, hp⟩ := exists_pushout (hU.2.1.symm ▸ hi : U.cofibrations iA) lf
  let d := hp.desc f iB hn
  have hdj : j ≫ d = f := hp.inl_desc f iB hn
  have hdk : k ≫ d = iB := hp.inr_desc f iB hn
  have hpt := sPushout_isPointwise W (n + 1) hi hp
  have hbase : relativeCofibrations W (n + 1) f := by
    change RelativeCofibrationSpec.cofibrations W (n + 1) f
    rw [← hU.2.1]
    exact hf
  refine ⟨P, j, k, hp, ?_⟩
  change U.cofibrations d
  rw [hU.2.1]
  have rowCof (t : Fin (n + 2)) : W.cofibrations (d.hom.app (row t)) := by
    let r := firstBlockIndex n t
    let sq := RelativeCofibrationSpec.horizontalSquare f (Fin.zero_le r) (firstBlockIndex_le t)
    have hr := (relativeOnSubquotients W (n + 1) hbase).2 0 r t
      (Fin.zero_le r) (firstBlockIndex_le t)
    have hq := hpt (row t)
    have hcof := (isRelativeCofibration_iff W sq hq).mp hr
    have eq : hq.desc (f.hom.app (row t)) (iB.hom.app (row t)) sq.w =
        d.hom.app (row t) := by
      apply hq.hom_ext
      · rw [hq.inl_desc]
        exact (congrArg (fun g : A ⟶ B => g.hom.app (row t)) hdj).symm
      · rw [hq.inr_desc]
        exact (congrArg (fun g : (firstBlock W n).obj B ⟶ B => g.hom.app (row t)) hdk).symm
    change W.cofibrations (hq.desc (f.hom.app (row t)) (iB.hom.app (row t)) sq.w) at hcof
    exact eq ▸ hcof
  refine ⟨rowCof, ?_⟩
  intro x y hxy
  let s := RelativeCofibrationSpec.horizontalSquare d (Fin.zero_le x) hxy.le
  by_cases hx : x = 0
  · subst x
    have hzero : IsIso (d.hom.app (row 0)) :=
      (diagonalIsZero P 0).isIso (diagonalIsZero B 0) _
    exact @relative_of_left_isIso _ _ W _ _ _ _ _ _ _ _ s hzero (rowCof y)
  let a := across (Fin.zero_le x) hxy.le
  have := clampedHorizontal_isIso W A hx hxy.le
  have := clampedHorizontal_isIso W B hx hxy.le
  have hL : IsPushout (((firstBlock W n).obj A).obj.map a) (lf.hom.app (row x))
      (lf.hom.app (row y)) (((firstBlock W n).obj B).obj.map a) :=
    IsPushout.of_horiz_isIso (RelativeCofibrationSpec.horizontalSquare lf (Fin.zero_le x) hxy.le)
  have ht := hL.paste_horiz (hpt (row y))
  have e₁ : ((firstBlock W n).obj A).obj.map a ≫ iA.hom.app (row y) =
      iA.hom.app (row x) ≫ A.obj.map a := iA.hom.naturality a
  have e₂ : ((firstBlock W n).obj B).obj.map a ≫ k.hom.app (row y) =
      k.hom.app (row x) ≫ P.obj.map a := k.hom.naturality a
  have H : IsPushout (A.obj.map a) (j.hom.app (row x)) (j.hom.app (row y)) (P.obj.map a) := by
    apply IsPushout.of_left (t := hpt (row x))
    · rw [← e₁, ← e₂]
      exact ht
    · exact j.hom.naturality a
  apply relative_of_pushout_source W H s
  have ej (t : Fin (n + 2)) : j.hom.app (row t) ≫ d.hom.app (row t) = f.hom.app (row t) :=
    congrArg (fun g : A ⟶ B => g.hom.app (row t)) hdj
  exact relative_congr_sides W (ej x) (ej y) (hbase.2 x y hxy)

private theorem relative_flip (W : WaldhausenStructure C)
    {A B X Y : C} {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {j : X ⟶ Y}
    (s : CommSq i a b j) (h : Relative W s) : Relative W s.flip := by
  obtain ⟨P, u, v, hp, hd⟩ := h
  refine ⟨P, v, u, hp.flip, ?_⟩
  have e : hp.flip.desc j b s.flip.w = hp.desc b j s.w := by
    apply hp.hom_ext
    · rw [hp.inl_desc]
      exact hp.flip.inr_desc j b s.flip.w
    · rw [hp.inr_desc]
      exact hp.flip.inl_desc j b s.flip.w
  rwa [e]

private theorem firstBlock_exact (W : WaldhausenStructure C) (n : ℕ)
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U) :
    Exact U U (firstBlock W n) :=
  restrictS_exact W (firstBlockOp n) U U hU hU

private theorem firstBlock_zero (W : WaldhausenStructure C) (n : ℕ)
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U) :
    (firstBlock W n).obj U.zero = U.zero := by
  rw [hU.1]
  rfl

private def firstBlockOuterArrow (W : WaldhausenStructure C) {n m : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (A : S U m) :
    (mapSStrict U U (firstBlock W n) (firstBlock_exact W n U hU)
      (firstBlock_zero W n U hU) m).obj A ⟶ A :=
  ⟨Functor.whiskerLeft A.obj (firstBlockToFlag W n)⟩

/-- The leg of the contraction span is a relative cofibration also in the
outer flag category. This permits the use of pointwise Waldhausen pushouts. -/
private theorem firstBlockOuterArrow_cofibration (W : WaldhausenStructure C) {n m : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (A : S U m) :
    relativeCofibrations U m (firstBlockOuterArrow W U hU A) := by
  refine ⟨fun t => ?_, fun i j hij => ?_⟩
  · rw [hU.2.1]
    exact firstBlockToFlag_cofibration W n _
  · let f := A.obj.map (across (Fin.zero_le i) hij.le)
    have hf : U.cofibrations f := A.property.2.1 0 i j (Fin.zero_le i) hij.le
    exact relative_flip U _ (firstBlockToFlag_relative W n U hU f hf)

end FirstBlock

section PointwisePushouts

/-- A chosen pushout cone, with the object and both maps retained. -/
private structure SelectedPushout {A B X : C} (i : A ⟶ B) (f : A ⟶ X) where
  obj : C
  inl : B ⟶ obj
  inr : X ⟶ obj
  isPushout : IsPushout i f inl inr

private def selectedPushoutOfLeftIdentity {A B X : C} (e : A = B) (f : A ⟶ X) :
    SelectedPushout (eqToHom e) f := by
  subst B
  exact ⟨X, f, 𝟙 X, IsPushout.of_id_fst⟩

private def selectedPushoutOfRightIdentity {A B X : C} (i : A ⟶ B) (e : A = X) :
    SelectedPushout i (eqToHom e) := by
  subst X
  exact ⟨B, 𝟙 B, i, IsPushout.of_id_snd⟩

/-- Selection depends on the span. For identity legs the pushout uses the
existing endpoint, with its original map. -/
private def selectPushout (W : WaldhausenStructure C) {A B X : C}
    (i : A ⟶ B) (f : A ⟶ X) (hi : W.cofibrations i) : SelectedPushout i f := by
  classical
  by_cases h : ∃ e : A = X, f = eqToHom e
  · rw [h.choose_spec]
    exact selectedPushoutOfRightIdentity i h.choose
  by_cases h' : ∃ e : A = B, i = eqToHom e
  · rw [h'.choose_spec]
    exact selectedPushoutOfLeftIdentity h'.choose f
  letI := W.hasPushout i f hi
  exact ⟨pushout i f, pushout.inl _ _, pushout.inr _ _, IsPushout.of_hasPushout _ _⟩

private theorem selectPushout_id_right (W : WaldhausenStructure C)
    {A B : C} (i : A ⟶ B) (hi : W.cofibrations i) :
    selectPushout W i (𝟙 A) hi = selectedPushoutOfRightIdentity i rfl := by
  classical
  unfold selectPushout
  split
  · rfl
  · rename_i h
    exact (h ⟨rfl, rfl⟩).elim

private theorem selectPushout_id_left (W : WaldhausenStructure C)
    {A X : C} (f : A ⟶ X) (hi : W.cofibrations (𝟙 A)) :
    selectPushout W (𝟙 A) f hi = selectedPushoutOfLeftIdentity rfl f := by
  classical
  by_cases h : ∃ e : A = X, f = eqToHom e
  · obtain ⟨e, he⟩ := h
    subst X
    subst f
    exact selectPushout_id_right W (𝟙 A) hi
  · unfold selectPushout
    rw [dite_eq_right h]
    split
    · rfl
    · rename_i hn
      exact (hn ⟨rfl, rfl⟩).elim

private def selectedPushoutMap {A B X A' B' X' : C}
    {i : A ⟶ B} {f : A ⟶ X} {i' : A' ⟶ B'} {f' : A' ⟶ X'}
    (P : SelectedPushout i f) (Q : SelectedPushout i' f')
    (a : A ⟶ A') (b : B ⟶ B') (x : X ⟶ X')
    (hb : i ≫ b = a ≫ i') (hx : f ≫ x = a ≫ f') : P.obj ⟶ Q.obj :=
  P.isPushout.desc (b ≫ Q.inl) (x ≫ Q.inr) (by
    rw [reassoc_of% hb, reassoc_of% hx, Q.isPushout.w])

private theorem selectedPushoutMap_weak (W : WaldhausenStructure C)
    {A B X A' B' X' : C} {i : A ⟶ B} {f : A ⟶ X} {i' : A' ⟶ B'} {f' : A' ⟶ X'}
    (P : SelectedPushout i f) (Q : SelectedPushout i' f')
    (a : A ⟶ A') (b : B ⟶ B') (x : X ⟶ X')
    (hb : i ≫ b = a ≫ i') (hx : f ≫ x = a ≫ f')
    (hi : W.cofibrations i) (hi' : W.cofibrations i')
    (ha : W.weakEquivalences a) (hB : W.weakEquivalences b) (hX : W.weakEquivalences x) :
    W.weakEquivalences (selectedPushoutMap P Q a b x hb hx) :=
  W.gluing P.isPushout Q.isPushout a b x hb hx hi hi' ha hB hX

variable {D : Type*} [Category* D] {A B X : D ⥤ C}
variable (i : A ⟶ B) (f : A ⟶ X)
variable (P : ∀ p : D, SelectedPushout (i.app p) (f.app p))

/-- Assemble the entrywise pushouts into a diagram. The structure maps are
determined by the two coprojections. -/
private def diagramSelectedPushout : D ⥤ C where
  obj p := (P p).obj
  map {p q} e := selectedPushoutMap (P p) (P q) (A.map e) (B.map e) (X.map e)
    (i.naturality e).symm (f.naturality e).symm
  map_id p := by
    apply (P p).isPushout.hom_ext <;> simp [selectedPushoutMap]
  map_comp {p q r} e e' := by
    apply (P p).isPushout.hom_ext
    · simp [selectedPushoutMap, Category.assoc]
    · simp [selectedPushoutMap, Category.assoc]

private def diagramSelectedInl : B ⟶ diagramSelectedPushout i f P where
  app p := (P p).inl
  naturality p _ _ := ((P p).isPushout.inl_desc _ _ _).symm

private def diagramSelectedInr : X ⟶ diagramSelectedPushout i f P where
  app p := (P p).inr
  naturality p _ _ := ((P p).isPushout.inr_desc _ _ _).symm

private theorem diagramSelectedIsPushout :
    IsPushout i f (diagramSelectedInl i f P) (diagramSelectedInr i f P) :=
  IsPushout.of_forall_isPushout_app fun p => (P p).isPushout

private def diagramChosenPushout (W : WaldhausenStructure C)
    (hi : ∀ p, W.cofibrations (i.app p)) : D ⥤ C :=
  diagramSelectedPushout i f (fun p => selectPushout W _ _ (hi p))

private theorem diagramChosenPushout_of_right_id (W : WaldhausenStructure C)
    (hi : ∀ p, W.cofibrations (i.app p)) :
    diagramChosenPushout i (𝟙 A) W hi = B := by
  let P (p : D) := selectedPushoutOfRightIdentity (i.app p) rfl
  have h : (fun p => selectPushout W (i.app p) ((𝟙 A : A ⟶ A).app p) (hi p)) = P :=
    funext fun p => selectPushout_id_right W (i.app p) (hi p)
  change diagramSelectedPushout i (𝟙 A) _ = _
  rw [h]
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun p q g => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (Category.id_comp _).symm.trans
    (((P p).isPushout.inl_desc _ _ _).trans (Category.comp_id _))

private theorem diagramChosenPushout_of_left_id (W : WaldhausenStructure C)
    (hi : ∀ p, W.cofibrations ((𝟙 A : A ⟶ A).app p)) :
    diagramChosenPushout (𝟙 A) f W hi = X := by
  let P (p : D) := selectedPushoutOfLeftIdentity rfl (f.app p)
  have h : (fun p => selectPushout W ((𝟙 A : A ⟶ A).app p) (f.app p) (hi p)) = P :=
    funext fun p => selectPushout_id_left W (f.app p) (hi p)
  change diagramSelectedPushout (𝟙 A) f _ = _
  rw [h]
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun p q g => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (Category.id_comp _).symm.trans
    (((P p).isPushout.inr_desc _ _ _).trans (Category.comp_id _))

private theorem diagramChosenPushout_of_left_eq_id (W : WaldhausenStructure C)
    (hi : ∀ p, W.cofibrations (i.app p)) (h : A = B) (e : i = eqToHom h) :
    diagramChosenPushout i f W hi = X := by
  subst B
  subst i
  exact diagramChosenPushout_of_left_id f W hi

end PointwisePushouts

section DoubleFlags

open private cofibration_of_arrow_iso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations

private theorem isSObject_of_iso {D : Type u} [SmallCategory D]
    (W : WaldhausenStructure D) {m : ℕ} (A : S W m) (B : Ar m ⥤ D)
    (e : A.obj ≅ B) (h0 : ∀ i, B.obj (diagonal i) = W.zero) :
    IsSObject W B := by
  refine ⟨h0, ?_, ?_⟩
  · intro i j k h l
    exact cofibration_of_arrow_iso (V := W) (e.app _) (e.app _)
      (e.hom.naturality (across h l)) (A.property.2.1 i j k h l)
  · intro i j k h l
    exact (A.property.2.2 i j k h l).of_iso
      (e.app _) (e.app _) (e.app _) (e.app _)
      (e.hom.naturality (across h l)) (e.hom.naturality (down h le_rfl))
      (e.hom.naturality (down h l)) (e.hom.naturality (across le_rfl l))

private abbrev nestedFlagDiagram {W : WaldhausenStructure C} {n m : ℕ}
    (U : WaldhausenStructure (S W n)) :
    S U m ⥤ Ar m ⥤ Ar n ⥤ C :=
  ObjectProperty.ι (IsSObject U) ⋙ (Functor.whiskeringRight _ _ _).obj
    (ObjectProperty.ι (IsSObject W))

private abbrev flatFlagDiagram {W : WaldhausenStructure C} {n m : ℕ}
    (U : WaldhausenStructure (S W n)) :
    S U m ⥤ Ar m × Ar n ⥤ C :=
  nestedFlagDiagram U ⋙ Functor.uncurry

private theorem functor_eq_of_postcompose_eq {J₁ D E : Type*}
    [Category* J₁] [Category* D] [Category* E] (P : D ⥤ E) [P.Faithful]
    (hi : Function.Injective P.obj) {F G : J₁ ⥤ D} (h : F ⋙ P = G ⋙ P) :
    F = G := by
  refine CategoryTheory.Functor.ext (fun p => hi (CategoryTheory.Functor.congr_obj h p)) ?_
  intro p q g
  apply P.map_injective
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom h g

private theorem curry_uncurry_eq {J₁ J D : Type*} [Category* J₁] [Category* J] [Category* D]
    (F : J₁ ⥤ J ⥤ D) : Functor.curry.obj (Functor.uncurry.obj F) = F := by
  have e (p : J₁) : ((Functor.curry.obj (Functor.uncurry.obj F)).obj p) = F.obj p := by
    refine CategoryTheory.Functor.ext_of_iso ((Functor.currying.unitIso.app F).app p).symm
      (fun _ => rfl) (fun _ => rfl)
  refine CategoryTheory.Functor.ext_of_iso (Functor.currying.unitIso.app F).symm e ?_
  intro p
  ext q
  rw [eqToHom_app]
  rfl

private theorem flatFlag_obj_injective {W : WaldhausenStructure C} {n m : ℕ}
    (U : WaldhausenStructure (S W n)) : Function.Injective (flatFlagDiagram (m := m) U).obj := by
  intro A B h
  have e := congrArg Functor.curry.obj h
  change Functor.curry.obj (Functor.uncurry.obj ((nestedFlagDiagram U).obj A)) =
    Functor.curry.obj (Functor.uncurry.obj ((nestedFlagDiagram U).obj B)) at e
  rw [curry_uncurry_eq, curry_uncurry_eq] at e
  apply ObjectProperty.FullSubcategory.ext
  exact functor_eq_of_postcompose_eq (ObjectProperty.ι (IsSObject W))
    (fun _ _ h => ObjectProperty.FullSubcategory.ext h) e

/-- Pointwise selected models of a double flag can be recurred to the nested
S-construction. The isomorphism supplies the cofibrations and pushouts, while
the literal zero equalities come from the selected objects. -/
private def recoverDoubleFlag {W : WaldhausenStructure C} {n m : ℕ}
    (U : WaldhausenStructure (S W n)) (hU : IsRelativeStructure W n U)
    (A : S U m) (D : Ar m × Ar n ⥤ C) (e : (flatFlagDiagram U).obj A ≅ D)
    (hInner : ∀ p i, D.obj (p, diagonal i) = W.zero)
    (hOuter : ∀ i p, D.obj (diagonal i, p) = W.zero) :
    S U m := by
  let B := Functor.curry.obj D
  let η : (nestedFlagDiagram U).obj A ≅ B :=
    Functor.currying.unitIso.app _ ≪≫ Functor.curry.mapIso e
  let row (p : Ar m) : S W n :=
    ⟨B.obj p, isSObject_of_iso W (A.obj.obj p) (B.obj p) (η.app p) (hInner p)⟩
  let nest : Ar m ⥤ S W n :=
    { obj := row
      map g := ⟨B.map g⟩
      map_id p := by
        apply ObjectProperty.hom_ext
        exact B.map_id p
      map_comp f g := by
        apply ObjectProperty.hom_ext
        exact B.map_comp f g }
  let iso : A.obj ≅ nest := NatIso.ofComponents
    (fun p => ObjectProperty.isoMk _ (η.app p))
    (fun f => by
      apply ObjectProperty.hom_ext
      exact η.hom.naturality f)
  refine ⟨nest, isSObject_of_iso U A nest iso ?_⟩
  intro i
  rw [hU.1]
  apply ObjectProperty.FullSubcategory.ext
  refine CategoryTheory.Functor.ext (fun p => hOuter i p) (fun p q f => ?_)
  exact ((hOuter i p).symm ▸ W.zeroIsZero : IsZero (D.obj (diagonal i, p))).eq_of_src _ _

private def recoverDoubleFlagIso {W : WaldhausenStructure C} {n m : ℕ}
    (U : WaldhausenStructure (S W n)) (hU : IsRelativeStructure W n U)
    (A : S U m) (D : Ar m × Ar n ⥤ C) (e : (flatFlagDiagram U).obj A ≅ D)
    (hInner : ∀ p i, D.obj (p, diagonal i) = W.zero)
    (hOuter : ∀ i p, D.obj (diagonal i, p) = W.zero) :
    (flatFlagDiagram U).obj (recoverDoubleFlag U hU A D e hInner hOuter) ≅ D :=
  Functor.currying.counitIso.app D

private theorem flatFlagDiagram_pushout {W : WaldhausenStructure C} {n m : ℕ}
    (U : WaldhausenStructure (S W n)) (hU : IsRelativeStructure W n U)
    {A B X P : S U m} {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P}
    (hi : relativeCofibrations U m i) (hp : IsPushout i f j k) :
    IsPushout ((flatFlagDiagram U).map i) ((flatFlagDiagram U).map f)
      ((flatFlagDiagram U).map j) ((flatFlagDiagram U).map k) := by
  apply IsPushout.of_forall_isPushout_app
  rintro ⟨p, q⟩
  have hip : U.cofibrations (i.hom.app p) := (relativeOnSubquotients U m hi).1 p
  rw [hU.2.1] at hip
  exact sPushout_isPointwise W n hip (sPushout_isPointwise U m hi hp p) q

private def flatFlagFullyFaithful {W : WaldhausenStructure C} {n m : ℕ}
    (U : WaldhausenStructure (S W n)) :
    (flatFlagDiagram (m := m) U).FullyFaithful :=
  ((ObjectProperty.fullyFaithfulι (IsSObject U)).comp
    ((ObjectProperty.fullyFaithfulι (IsSObject W)).whiskeringRight (Ar m))).comp
    Functor.fullyFaithfulUncurry

/-- A choice of pointwise pushouts defines the actual pushout of double flags
whenever its two diagonals retain the chosen zero. -/
private def doubleFlagSelectedPushout {W : WaldhausenStructure C} {n m : ℕ}
    (U : WaldhausenStructure (S W n)) (hU : IsRelativeStructure W n U)
    {A B X : S U m} (i : A ⟶ B) (f : A ⟶ X)
    (hi : relativeCofibrations U m i)
    (P : ∀ p, SelectedPushout (((flatFlagDiagram U).map i).app p)
      (((flatFlagDiagram U).map f).app p))
    (hInner : ∀ p t, (P (p, diagonal t)).obj = W.zero)
    (hOuter : ∀ t p, (P (diagonal t, p)).obj = W.zero) :
    Σ Q : S U m, (flatFlagDiagram U).obj Q ≅
      diagramSelectedPushout ((flatFlagDiagram U).map i) ((flatFlagDiagram U).map f) P := by
  let V := sWaldhausen U m
  letI : HasPushout i f := V.hasPushout i f hi
  let D := diagramSelectedPushout ((flatFlagDiagram U).map i) ((flatFlagDiagram U).map f) P
  let h := flatFlagDiagram_pushout U hU hi (IsPushout.of_hasPushout i f)
  let e : (flatFlagDiagram U).obj (pushout i f) ≅ D :=
    h.isoIsPushout _ _ (diagramSelectedIsPushout _ _ P)
  exact ⟨recoverDoubleFlag U hU _ D e hInner hOuter,
    recoverDoubleFlagIso U hU _ D e hInner hOuter⟩

private structure DoubleFlagSpan {W : WaldhausenStructure C} {n : ℕ}
    (U : WaldhausenStructure (S W n)) (m : ℕ) where
  source : S U m
  left : S U m
  right : S U m
  i : source ⟶ left
  f : source ⟶ right
  cofibration : relativeCofibrations U m i

private def DoubleFlagSpan.entry (W : WaldhausenStructure C) {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpan U m) (p : Ar m × Ar n) :
    SelectedPushout (((flatFlagDiagram U).map s.i).app p) (((flatFlagDiagram U).map s.f).app p) :=
  selectPushout W _ _ (by
    have h := (relativeOnSubquotients U m s.cofibration).1 p.1
    rw [hU.2.1] at h
    exact (relativeOnSubquotients W n h).1 p.2)

private theorem selectPushout_zero (W : WaldhausenStructure C)
    {A B X : C} (i : A ⟶ B) (f : A ⟶ X) (hi : W.cofibrations i)
    (hA : A = W.zero) (hB : B = W.zero) (hX : X = W.zero) :
    (selectPushout W i f hi).obj = W.zero := by
  subst A
  subst B
  subst X
  have e : f = 𝟙 _ := W.zeroIsZero.eq_of_src _ _
  subst f
  rw [selectPushout_id_right]
  rfl

private def DoubleFlagSpan.colimitData (W : WaldhausenStructure C) {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpan U m) :
    Σ Q : S U m, (flatFlagDiagram U).obj Q ≅ diagramSelectedPushout
      ((flatFlagDiagram U).map s.i) ((flatFlagDiagram U).map s.f) (s.entry W hU) :=
  doubleFlagSelectedPushout U hU s.i s.f s.cofibration (s.entry W hU)
    (fun p t => selectPushout_zero W _ _ _
      ((s.source.obj.obj p).property.1 t) ((s.left.obj.obj p).property.1 t)
      ((s.right.obj.obj p).property.1 t))
    (fun t p => selectPushout_zero W _ _ _
      (congrArg (fun A : S W n => A.obj.obj p) ((s.source.property.1 t).trans hU.1))
      (congrArg (fun A : S W n => A.obj.obj p) ((s.left.property.1 t).trans hU.1))
      (congrArg (fun A : S W n => A.obj.obj p) ((s.right.property.1 t).trans hU.1)))

private theorem DoubleFlagSpan.flatColimit_eq {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U) (s : DoubleFlagSpan U m) :
    (flatFlagDiagram U).obj (s.colimitData W hU).1 =
      diagramSelectedPushout ((flatFlagDiagram U).map s.i) ((flatFlagDiagram U).map s.f)
        (s.entry W hU) :=
  CategoryTheory.Functor.ext_of_iso (s.colimitData W hU).2 (fun _ => rfl) (fun _ => rfl)

private structure DoubleFlagSpan.Map {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (s t : DoubleFlagSpan U m) where
  a : s.source ⟶ t.source
  b : s.left ⟶ t.left
  x : s.right ⟶ t.right
  left : s.i ≫ b = a ≫ t.i
  right : s.f ≫ x = a ≫ t.f

private def DoubleFlagSpan.Map.flatMap {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    {s t : DoubleFlagSpan U m} (μ : s.Map t) :
    diagramSelectedPushout ((flatFlagDiagram U).map s.i) ((flatFlagDiagram U).map s.f)
      (s.entry W hU) ⟶
    diagramSelectedPushout ((flatFlagDiagram U).map t.i) ((flatFlagDiagram U).map t.f)
      (t.entry W hU) where
  app p :=
    let F := flatFlagDiagram U
    selectedPushoutMap (s.entry W hU p) (t.entry W hU p) ((F.map μ.a).app p)
      ((F.map μ.b).app p) ((F.map μ.x).app p)
      (congrArg (fun f => (F.map f).app p) μ.left)
      (congrArg (fun f => (F.map f).app p) μ.right)
  naturality p q g := by
    apply (s.entry W hU p).isPushout.hom_ext
    · simp only [diagramSelectedPushout, selectedPushoutMap, IsPushout.inl_desc,
        IsPushout.inl_desc_assoc, Category.assoc]
      simpa only [Category.assoc] using congrArg (fun f => f ≫ (t.entry W hU q).inl)
        (((flatFlagDiagram U).map μ.b).naturality g)
    · simp only [diagramSelectedPushout, selectedPushoutMap, IsPushout.inr_desc,
        IsPushout.inr_desc_assoc, Category.assoc]
      simpa only [Category.assoc] using congrArg (fun f => f ≫ (t.entry W hU q).inr)
        (((flatFlagDiagram U).map μ.x).naturality g)

private def DoubleFlagSpan.Map.onPushout {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    {s t : DoubleFlagSpan U m} (μ : s.Map t) :
    (s.colimitData W hU).1 ⟶ (t.colimitData W hU).1 :=
  (flatFlagFullyFaithful U).preimage
    ((s.colimitData W hU).2.hom ≫ μ.flatMap hU ≫ (t.colimitData W hU).2.inv)

private theorem DoubleFlagSpan.Map.onPushout_entries {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    {s t : DoubleFlagSpan U m} (μ : s.Map t) (p : Ar m × Ar n) :
    ((flatFlagDiagram U).map (μ.onPushout hU)).app p = (μ.flatMap hU).app p := by
  rw [DoubleFlagSpan.Map.onPushout, Functor.FullyFaithful.map_preimage]
  change 𝟙 _ ≫ (μ.flatMap hU).app p ≫ 𝟙 _ = _
  simp

private theorem DoubleFlagSpan.Map.onPushout_weak {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    {s t : DoubleFlagSpan U m} (μ : s.Map t)
    (ha : isWeak U μ.a) (hb : isWeak U μ.b) (hx : isWeak U μ.x) :
    isWeak U (μ.onPushout hU) := by
  intro p
  rw [hU.2.2]
  intro q
  change W.weakEquivalences (((flatFlagDiagram U).map (μ.onPushout hU)).app (p,q))
  rw [μ.onPushout_entries hU]
  have hs := (relativeOnSubquotients U m s.cofibration).1 p
  have ht := (relativeOnSubquotients U m t.cofibration).1 p
  rw [hU.2.1] at hs ht
  have hpa := ha p
  have hpb := hb p
  have hpx := hx p
  rw [hU.2.2] at hpa hpb hpx
  exact selectedPushoutMap_weak W _ _ _ _ _
    (congrArg (fun g => ((flatFlagDiagram U).map g).app (p,q)) μ.left)
    (congrArg (fun g => ((flatFlagDiagram U).map g).app (p,q)) μ.right)
    ((relativeOnSubquotients W n hs).1 q) ((relativeOnSubquotients W n ht).1 q)
    (hpa q) (hpb q) (hpx q)

private def DoubleFlagSpan.Map.id {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (s : DoubleFlagSpan U m) : s.Map s :=
  ⟨𝟙 _, 𝟙 _, 𝟙 _, by simp, by simp⟩

private def DoubleFlagSpan.Map.comp {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} {s t v : DoubleFlagSpan U m}
    (μ : s.Map t) (ν : t.Map v) : s.Map v :=
  ⟨μ.a ≫ ν.a, μ.b ≫ ν.b, μ.x ≫ ν.x,
    by rw [reassoc_of% μ.left, ν.left, Category.assoc],
    by rw [reassoc_of% μ.right, ν.right, Category.assoc]⟩

private theorem DoubleFlagSpan.Map.onPushout_id {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpan U m) :
    (DoubleFlagSpan.Map.id s).onPushout hU = 𝟙 _ := by
  apply (flatFlagFullyFaithful U).map_injective
  rw [CategoryTheory.Functor.map_id]
  apply NatTrans.ext
  funext p
  rw [DoubleFlagSpan.Map.onPushout_entries]
  change (DoubleFlagSpan.Map.flatMap hU (DoubleFlagSpan.Map.id s)).app p = 𝟙 _
  apply (s.entry W hU p).isPushout.hom_ext
  · simp [DoubleFlagSpan.Map.flatMap, DoubleFlagSpan.Map.id, selectedPushoutMap,
      diagramSelectedPushout]
  · simp [DoubleFlagSpan.Map.flatMap, DoubleFlagSpan.Map.id, selectedPushoutMap,
      diagramSelectedPushout]

private theorem DoubleFlagSpan.Map.onPushout_comp {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    {s t v : DoubleFlagSpan U m} (μ : s.Map t) (ν : t.Map v) :
    (μ.comp ν).onPushout hU = μ.onPushout hU ≫ ν.onPushout hU := by
  apply (flatFlagFullyFaithful U).map_injective
  rw [Functor.map_comp]
  apply NatTrans.ext
  funext p
  rw [NatTrans.comp_app, DoubleFlagSpan.Map.onPushout_entries,
    DoubleFlagSpan.Map.onPushout_entries, DoubleFlagSpan.Map.onPushout_entries]
  apply (s.entry W hU p).isPushout.hom_ext
  · simp [DoubleFlagSpan.Map.flatMap, DoubleFlagSpan.Map.comp, selectedPushoutMap, Category.assoc]
  · simp [DoubleFlagSpan.Map.flatMap, DoubleFlagSpan.Map.comp, selectedPushoutMap, Category.assoc]

private def DoubleFlagSpan.restrict {W : WaldhausenStructure C} {n : ℕ}
    {U : WaldhausenStructure (S W n)} {l m : SimplexCategory}
    (s : DoubleFlagSpan U m.len) (a : l ⟶ m) : DoubleFlagSpan U l.len where
  source := (Waldhausen.restrict U a).obj s.source
  left := (Waldhausen.restrict U a).obj s.left
  right := (Waldhausen.restrict U a).obj s.right
  i := (Waldhausen.restrict U a).map s.i
  f := (Waldhausen.restrict U a).map s.f
  cofibration := (restrictS_exact U a (sWaldhausen U m.len) (sWaldhausen U l.len)
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩).2.1 _ s.cofibration

private def DoubleFlagSpan.Map.restrict {W : WaldhausenStructure C} {n : ℕ}
    {U : WaldhausenStructure (S W n)} {l m : SimplexCategory}
    {s t : DoubleFlagSpan U m.len} (μ : s.Map t) (a : l ⟶ m) :
    (s.restrict a).Map (t.restrict a) where
  a := (Waldhausen.restrict U a).map μ.a
  b := (Waldhausen.restrict U a).map μ.b
  x := (Waldhausen.restrict U a).map μ.x
  left := by
    let F := Waldhausen.restrict U a
    change F.map s.i ≫ F.map μ.b = F.map μ.a ≫ F.map t.i
    rw [← Functor.map_comp, ← Functor.map_comp, μ.left]
  right := by
    let F := Waldhausen.restrict U a
    change F.map s.f ≫ F.map μ.x = F.map μ.a ≫ F.map t.f
    rw [← Functor.map_comp, ← Functor.map_comp, μ.right]

private theorem DoubleFlagSpan.Map.onPushout_restrict {W : WaldhausenStructure C} {n : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    {l m : SimplexCategory} {s t : DoubleFlagSpan U m.len} (μ : s.Map t) (a : l ⟶ m) :
    (Waldhausen.restrict U a).map (μ.onPushout hU) = (μ.restrict a).onPushout hU := by
  apply (flatFlagFullyFaithful U).map_injective
  apply NatTrans.ext
  funext p
  change ((flatFlagDiagram U).map (μ.onPushout hU)).app (arMap a p.1,p.2) = _
  rw [DoubleFlagSpan.Map.onPushout_entries, DoubleFlagSpan.Map.onPushout_entries]
  rfl

private abbrev underlyingWeakFlags {D : Type u} [SmallCategory D]
    (U : WaldhausenStructure D) (m : ℕ) : wS U m ⥤ S U m :=
  wideSubcategoryInclusion _

private structure DoubleFlagSpanChain {W : WaldhausenStructure C} {n : ℕ}
    (U : WaldhausenStructure (S W n)) (m k : ℕ) where
  source : ComposableArrows (wS U m) k
  left : ComposableArrows (wS U m) k
  right : ComposableArrows (wS U m) k
  i : source ⋙ underlyingWeakFlags U m ⟶ left ⋙ underlyingWeakFlags U m
  f : source ⋙ underlyingWeakFlags U m ⟶ right ⋙ underlyingWeakFlags U m
  cofibration : ∀ j, relativeCofibrations U m (i.app j)

private def DoubleFlagSpanChain.atIndex {W : WaldhausenStructure C} {n m k : ℕ}
    {U : WaldhausenStructure (S W n)} (s : DoubleFlagSpanChain U m k)
    (j : Fin (k + 1)) : DoubleFlagSpan U m :=
  ⟨(s.source.obj j).obj, (s.left.obj j).obj, (s.right.obj j).obj,
    s.i.app j, s.f.app j, s.cofibration j⟩

private def DoubleFlagSpanChain.onMap {W : WaldhausenStructure C} {n m k : ℕ}
    {U : WaldhausenStructure (S W n)} (s : DoubleFlagSpanChain U m k)
    {j l : Fin (k + 1)} (g : j ⟶ l) : (s.atIndex j).Map (s.atIndex l) :=
  ⟨(s.source.map g).hom, (s.left.map g).hom, (s.right.map g).hom,
    (s.i.naturality g).symm, (s.f.naturality g).symm⟩

private def DoubleFlagSpanChain.pushout {W : WaldhausenStructure C} {n m k : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpanChain U m k) : ComposableArrows (wS U m) k where
  obj j := ⟨((s.atIndex j).colimitData W hU).1⟩
  map g := ⟨(s.onMap g).onPushout hU,
    (s.onMap g).onPushout_weak hU (s.source.map g).property
      (s.left.map g).property (s.right.map g).property⟩
  map_id j := by
    apply WideSubcategory.hom_ext
    have e : s.onMap (𝟙 j) = DoubleFlagSpan.Map.id (s.atIndex j) := by
      simp only [DoubleFlagSpanChain.onMap, DoubleFlagSpan.Map.id, CategoryTheory.Functor.map_id,
        WideSubcategory.id_def]
      rfl
    change (s.onMap (𝟙 j)).onPushout hU = 𝟙 _
    rw [e, DoubleFlagSpan.Map.onPushout_id]
  map_comp g h := by
    apply WideSubcategory.hom_ext
    have e : s.onMap (g ≫ h) = (s.onMap g).comp (s.onMap h) := by
      simp only [DoubleFlagSpanChain.onMap, DoubleFlagSpan.Map.comp,
        CategoryTheory.Functor.map_comp, WideSubcategory.comp_def]
    change (s.onMap (g ≫ h)).onPushout hU = (s.onMap g).onPushout hU ≫ (s.onMap h).onPushout hU
    rw [e, DoubleFlagSpan.Map.onPushout_comp]

private def DoubleFlagSpanChain.restrict {W : WaldhausenStructure C} {n k : ℕ}
    {U : WaldhausenStructure (S W n)} {l m : SimplexCategory}
    (s : DoubleFlagSpanChain U m.len k) (a : l ⟶ m) : DoubleFlagSpanChain U l.len k where
  source := ((restrictWeak U a).mapComposableArrows k).obj s.source
  left := ((restrictWeak U a).mapComposableArrows k).obj s.left
  right := ((restrictWeak U a).mapComposableArrows k).obj s.right
  i := Functor.whiskerRight s.i (Waldhausen.restrict U a)
  f := Functor.whiskerRight s.f (Waldhausen.restrict U a)
  cofibration j := ((s.atIndex j).restrict a).cofibration

private theorem DoubleFlagSpanChain.pushout_restrict {W : WaldhausenStructure C} {n k : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    {l m : SimplexCategory} (s : DoubleFlagSpanChain U m.len k) (a : l ⟶ m) :
    ((restrictWeak U a).mapComposableArrows k).obj (s.pushout hU) =
      (s.restrict a).pushout hU := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun j j' g => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply WideSubcategory.hom_ext
  exact DoubleFlagSpan.Map.onPushout_restrict hU (s.onMap g) a

private theorem mapSStrict_preserves_relative {D E : Type u} [SmallCategory D] [SmallCategory E]
    (U : WaldhausenStructure D) (V : WaldhausenStructure E)
    (F : D ⥤ E) (hF : Exact U V F) (hz : F.obj U.zero = V.zero) {m : ℕ}
    {A B : S U m} {f : A ⟶ B} (hf : relativeCofibrations U m f) :
    relativeCofibrations V m ((mapSStrict U V F hF hz m).map f) := by
  refine ⟨fun t => hF.2.1 _ (hf.1 t), ?_⟩
  intro i j hij
  let sq := RelativeCofibrationSpec.horizontalSquare f (Fin.zero_le i) hij.le
  obtain ⟨P, v, w, h, hc⟩ := hf.2 i j hij
  let h' := hF.2.2.2 (A.property.2.1 0 i j (Fin.zero_le i) hij.le) h
  refine ⟨F.obj P, F.map v, F.map w, h', ?_⟩
  let t := RelativeCofibrationSpec.horizontalSquare
    ((mapSStrict U V F hF hz m).map f) (Fin.zero_le i) hij.le
  have hcof := hF.2.1 _ hc
  let d := h.desc (f.hom.app (row j)) (B.obj.map (across (Fin.zero_le i) hij.le)) sq.w
  have hd : h'.desc _ _ t.w = F.map d := by
    apply h'.hom_ext
    · rw [h'.inl_desc, ← CategoryTheory.Functor.map_comp]
      exact congrArg F.map (h.inl_desc _ _ _).symm
    · rw [h'.inr_desc, ← CategoryTheory.Functor.map_comp]
      exact congrArg F.map (h.inr_desc _ _ _).symm
  exact hd.symm ▸ hcof

private abbrev restrictInnerFlag (W : WaldhausenStructure C)
    {a b : SimplexCategory} (α : a ⟶ b) (U : WaldhausenStructure (S W a.len))
    (V : WaldhausenStructure (S W b.len)) (hU : IsRelativeStructure W a.len U)
    (hV : IsRelativeStructure W b.len V) (m : ℕ) : S V m ⥤ S U m :=
  mapSStrict V U (restrict W α)
    (restrictS_exact W α V U hV hU) (by rw [hV.1, hU.1]; rfl) m

private def DoubleFlagSpan.inl {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpan U m) : s.left ⟶ (s.colimitData W hU).1 :=
  (flatFlagFullyFaithful U).preimage
    (diagramSelectedInl ((flatFlagDiagram U).map s.i) ((flatFlagDiagram U).map s.f)
      (s.entry W hU) ≫ (s.colimitData W hU).2.inv)

private theorem DoubleFlagSpan.inl_entries {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpan U m) (p : Ar m × Ar n) :
    ((flatFlagDiagram U).map (s.inl hU)).app p = (s.entry W hU p).inl := by
  rw [DoubleFlagSpan.inl, Functor.FullyFaithful.map_preimage]
  change (s.entry W hU p).inl ≫ 𝟙 _ = _
  exact Category.comp_id _

private theorem DoubleFlagSpan.Map.onPushout_inl {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    {s t : DoubleFlagSpan U m} (μ : s.Map t) :
    s.inl hU ≫ μ.onPushout hU = μ.b ≫ t.inl hU := by
  apply (flatFlagFullyFaithful U).map_injective
  simp only [CategoryTheory.Functor.map_comp]
  apply NatTrans.ext
  funext p
  simp only [NatTrans.comp_app, DoubleFlagSpan.inl_entries, DoubleFlagSpan.Map.onPushout_entries]
  exact (s.entry W hU p).isPushout.inl_desc _ _ _

/-- If the right leg is an identity, the chosen colimit and left inclusion
are strictly the left endpoint and its identity. -/
private theorem DoubleFlagSpan.inl_eqToHom_of_right_id {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpan U m) (e : s.source = s.right) (hf : s.f = eqToHom e) :
    ∃ h : s.left = (s.colimitData W hU).1, s.inl hU = eqToHom h := by
  rcases s with ⟨A, B, X, i, f, hc⟩
  dsimp only at e hf
  subst X
  subst f
  let s : DoubleFlagSpan U m := ⟨A,B,A,i,𝟙 _,hc⟩
  have hf' : (flatFlagDiagram U).map s.f = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  have h : s.left = (s.colimitData W hU).1 := by
    apply flatFlag_obj_injective U
    rw [s.flatColimit_eq hU]
    let F := flatFlagDiagram (m := m) U
    have hi (p : Ar m × Ar n) : W.cofibrations ((F.map i).app p) := by
      have hp := (relativeOnSubquotients U m hc).1 p.1
      rw [hU.2.1] at hp
      exact (relativeOnSubquotients W n hp).1 p.2
    change F.obj B = diagramChosenPushout (F.map i) (F.map s.f) W hi
    rw [hf', diagramChosenPushout_of_right_id]
  refine ⟨h, ?_⟩
  change s.inl hU = _
  apply (flatFlagFullyFaithful U).map_injective
  rw [eqToHom_map]
  apply NatTrans.ext
  funext p
  rw [s.inl_entries, eqToHom_app]
  let P := s.entry W hU p
  change P.inl = _
  have eqf : ((flatFlagDiagram U).map s.f).app p = 𝟙 _ :=
    congrArg (fun t : (flatFlagDiagram U).obj A ⟶ _ => t.app p) hf'
  have hP : P = selectedPushoutOfRightIdentity (((flatFlagDiagram U).map i).app p) rfl := by
    change selectPushout W _ ((flatFlagDiagram U).map s.f |>.app p) _ = _
    apply selectPushout_id_right
  have equalLeg (Q : SelectedPushout (((flatFlagDiagram U).map i).app p) (𝟙 _))
      (h' : Q = selectedPushoutOfRightIdentity (((flatFlagDiagram U).map i).app p) rfl) :
      Q.inl = eqToHom (congrArg SelectedPushout.obj h'.symm) := by
    subst Q
    rfl
  exact equalLeg P hP

private theorem wideSubcategory_eqToHom {D : Type u} [SmallCategory D]
    (q : MorphismProperty D) [q.IsMultiplicative] {A B : WideSubcategory q}
    (e : A = B) : (eqToHom e).hom = eqToHom (congrArg WideSubcategory.obj e) := by
  subst B
  rfl

private theorem DoubleFlagSpanChain.pushout_of_right_id {W : WaldhausenStructure C} {n m k : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpanChain U m k) (e : s.source = s.right)
    (hf : s.f = eqToHom (congrArg (fun t => t ⋙ underlyingWeakFlags U m) e)) :
    s.pushout hU = s.left := by
  have leg (j : Fin (k + 1)) :
      ∃ h : (s.atIndex j).left = ((s.atIndex j).colimitData W hU).1,
        (s.atIndex j).inl hU = eqToHom h := by
    apply (s.atIndex j).inl_eqToHom_of_right_id hU
      (congrArg (fun t : ComposableArrows (wS U m) k => (t.obj j).obj) e)
    change s.f.app j = _
    rw [hf, eqToHom_app]
  let η : s.left ≅ s.pushout hU := NatIso.ofComponents
    (fun j => eqToIso (congrArg WideSubcategory.mk (leg j).choose))
    (fun {j l} g => by
      apply WideSubcategory.hom_ext
      change (s.left.map g).hom ≫ (eqToHom (congrArg WideSubcategory.mk (leg l).choose)).hom =
        (eqToHom (congrArg WideSubcategory.mk (leg j).choose)).hom ≫
          ((s.pushout hU).map g).hom
      rw [wideSubcategory_eqToHom, wideSubcategory_eqToHom]
      have e := (s.onMap g).onPushout_inl hU
      calc
        _ = (s.left.map g).hom ≫ (s.atIndex l).inl hU :=
          congrArg _ (leg l).choose_spec.symm
        _ = (s.atIndex j).inl hU ≫ (s.onMap g).onPushout hU := e.symm
        _ = _ := congrArg (fun f => f ≫ (s.onMap g).onPushout hU) (leg j).choose_spec)
  exact (CategoryTheory.Functor.ext_of_iso η
    (fun j => congrArg WideSubcategory.mk (leg j).choose) (by intro j; rfl)).symm

private def DoubleFlagSpan.restrictInner {W : WaldhausenStructure C}
    {a b : SimplexCategory} (α : a ⟶ b) (U : WaldhausenStructure (S W a.len))
    (V : WaldhausenStructure (S W b.len)) (hU : IsRelativeStructure W a.len U)
    (hV : IsRelativeStructure W b.len V) {m : ℕ} (s : DoubleFlagSpan V m) :
    DoubleFlagSpan U m where
  source := (restrictInnerFlag W α U V hU hV m).obj s.source
  left := (restrictInnerFlag W α U V hU hV m).obj s.left
  right := (restrictInnerFlag W α U V hU hV m).obj s.right
  i := (restrictInnerFlag W α U V hU hV m).map s.i
  f := (restrictInnerFlag W α U V hU hV m).map s.f
  cofibration := mapSStrict_preserves_relative V U _ _ _ s.cofibration

private def DoubleFlagSpan.Map.restrictInner {W : WaldhausenStructure C}
    {a b : SimplexCategory} (α : a ⟶ b) (U : WaldhausenStructure (S W a.len))
    (V : WaldhausenStructure (S W b.len)) (hU : IsRelativeStructure W a.len U)
    (hV : IsRelativeStructure W b.len V) {m : ℕ}
    {s t : DoubleFlagSpan V m} (μ : s.Map t) :
    (s.restrictInner α U V hU hV).Map (t.restrictInner α U V hU hV) where
  a := (restrictInnerFlag W α U V hU hV m).map μ.a
  b := (restrictInnerFlag W α U V hU hV m).map μ.b
  x := (restrictInnerFlag W α U V hU hV m).map μ.x
  left := by
    let F := restrictInnerFlag W α U V hU hV m
    change F.map s.i ≫ F.map μ.b = F.map μ.a ≫ F.map t.i
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, μ.left]
  right := by
    let F := restrictInnerFlag W α U V hU hV m
    change F.map s.f ≫ F.map μ.x = F.map μ.a ≫ F.map t.f
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, μ.right]

private theorem DoubleFlagSpan.Map.onPushout_restrictInner {W : WaldhausenStructure C}
    {a b : SimplexCategory} (α : a ⟶ b) (U : WaldhausenStructure (S W a.len))
    (V : WaldhausenStructure (S W b.len)) (hU : IsRelativeStructure W a.len U)
    (hV : IsRelativeStructure W b.len V) {m : ℕ}
    {s t : DoubleFlagSpan V m} (μ : s.Map t) :
    (restrictInnerFlag W α U V hU hV m).map (μ.onPushout hV) =
      (μ.restrictInner α U V hU hV).onPushout hU := by
  apply (flatFlagFullyFaithful U).map_injective
  apply NatTrans.ext
  funext p
  change ((flatFlagDiagram V).map (μ.onPushout hV)).app (p.1, arMap α p.2) = _
  rw [DoubleFlagSpan.Map.onPushout_entries, DoubleFlagSpan.Map.onPushout_entries]
  rfl

private def DoubleFlagSpan.inr {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpan U m) : s.right ⟶ (s.colimitData W hU).1 :=
  (flatFlagFullyFaithful U).preimage
    (diagramSelectedInr ((flatFlagDiagram U).map s.i) ((flatFlagDiagram U).map s.f)
      (s.entry W hU) ≫ (s.colimitData W hU).2.inv)

private theorem DoubleFlagSpan.inr_entries {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpan U m) (p : Ar m × Ar n) :
    ((flatFlagDiagram U).map (s.inr hU)).app p = (s.entry W hU p).inr := by
  rw [DoubleFlagSpan.inr, Functor.FullyFaithful.map_preimage]
  change (s.entry W hU p).inr ≫ 𝟙 _ = _
  exact Category.comp_id _

private theorem DoubleFlagSpan.Map.onPushout_inr {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    {s t : DoubleFlagSpan U m} (μ : s.Map t) :
    s.inr hU ≫ μ.onPushout hU = μ.x ≫ t.inr hU := by
  apply (flatFlagFullyFaithful U).map_injective
  simp only [CategoryTheory.Functor.map_comp]
  apply NatTrans.ext
  funext p
  simp only [NatTrans.comp_app, DoubleFlagSpan.inr_entries, DoubleFlagSpan.Map.onPushout_entries]
  exact (s.entry W hU p).isPushout.inr_desc _ _ _

/-- If the left leg is an identity, the chosen colimit and right inclusion
are strictly the right endpoint and its identity. -/
private theorem DoubleFlagSpan.inr_eqToHom_of_left_id {W : WaldhausenStructure C} {n m : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpan U m) (e : s.source = s.left) (hf : s.i = eqToHom e) :
    ∃ h : s.right = (s.colimitData W hU).1, s.inr hU = eqToHom h := by
  rcases s with ⟨A, B, X, i, f, hc⟩
  dsimp only at e hf
  subst B
  subst i
  let s : DoubleFlagSpan U m := ⟨A,A,X,𝟙 _,f,hc⟩
  have hf' : (flatFlagDiagram U).map s.i = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  have h : s.right = (s.colimitData W hU).1 := by
    apply flatFlag_obj_injective U
    rw [s.flatColimit_eq hU]
    let F := flatFlagDiagram (m := m) U
    have hi (p : Ar m × Ar n) : W.cofibrations ((F.map s.i).app p) := by
      have hp := (relativeOnSubquotients U m hc).1 p.1
      rw [hU.2.1] at hp
      exact (relativeOnSubquotients W n hp).1 p.2
    change F.obj X = diagramChosenPushout (F.map s.i) (F.map f) W hi
    exact (diagramChosenPushout_of_left_eq_id (F.map s.i) (F.map f) W hi rfl hf').symm
  refine ⟨h, ?_⟩
  change s.inr hU = _
  apply (flatFlagFullyFaithful U).map_injective
  rw [eqToHom_map]
  apply NatTrans.ext
  funext p
  rw [s.inr_entries, eqToHom_app]
  let P := s.entry W hU p
  change P.inr = _
  have hP : P = selectedPushoutOfLeftIdentity rfl (((flatFlagDiagram U).map f).app p) := by
    change selectPushout W ((flatFlagDiagram U).map s.i |>.app p) _ _ = _
    apply selectPushout_id_left
  have equalLeg (Q : SelectedPushout (𝟙 _) (((flatFlagDiagram U).map f).app p))
      (h' : Q = selectedPushoutOfLeftIdentity rfl (((flatFlagDiagram U).map f).app p)) :
      Q.inr = eqToHom (congrArg SelectedPushout.obj h'.symm) := by
    subst Q
    rfl
  exact equalLeg P hP

private theorem DoubleFlagSpanChain.pushout_of_left_id {W : WaldhausenStructure C} {n m k : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpanChain U m k) (e : s.source = s.left)
    (hf : s.i = eqToHom (congrArg (fun t => t ⋙ underlyingWeakFlags U m) e)) :
    s.pushout hU = s.right := by
  have leg (j : Fin (k + 1)) :
      ∃ h : (s.atIndex j).right = ((s.atIndex j).colimitData W hU).1,
        (s.atIndex j).inr hU = eqToHom h := by
    apply (s.atIndex j).inr_eqToHom_of_left_id hU
      (congrArg (fun t : ComposableArrows (wS U m) k => (t.obj j).obj) e)
    change s.i.app j = _
    rw [hf, eqToHom_app]
  let η : s.right ≅ s.pushout hU := NatIso.ofComponents
    (fun j => eqToIso (congrArg WideSubcategory.mk (leg j).choose))
    (fun {j l} g => by
      apply WideSubcategory.hom_ext
      change (s.right.map g).hom ≫ (eqToHom (congrArg WideSubcategory.mk (leg l).choose)).hom =
        (eqToHom (congrArg WideSubcategory.mk (leg j).choose)).hom ≫
          ((s.pushout hU).map g).hom
      rw [wideSubcategory_eqToHom, wideSubcategory_eqToHom]
      have e := (s.onMap g).onPushout_inr hU
      calc
        _ = (s.right.map g).hom ≫ (s.atIndex l).inr hU :=
          congrArg _ (leg l).choose_spec.symm
        _ = (s.atIndex j).inr hU ≫ (s.onMap g).onPushout hU := e.symm
        _ = _ := congrArg (fun f => f ≫ (s.onMap g).onPushout hU) (leg j).choose_spec)
  exact (CategoryTheory.Functor.ext_of_iso η
    (fun j => congrArg WideSubcategory.mk (leg j).choose) (by intro j; rfl)).symm

private abbrev restrictInnerWeakChain (W : WaldhausenStructure C)
    {a b : SimplexCategory} (α : a ⟶ b) (U : WaldhausenStructure (S W a.len))
    (V : WaldhausenStructure (S W b.len)) (hU : IsRelativeStructure W a.len U)
    (hV : IsRelativeStructure W b.len V) {m k : ℕ}
    (A : ComposableArrows (wS V m) k) : ComposableArrows (wS U m) k :=
  ((mapWeakSStrict V U (restrict W α) (restrictS_exact W α V U hV hU)
    (by rw [hV.1,hU.1]; rfl) m).mapComposableArrows k).obj A

private def DoubleFlagSpanChain.restrictInner {W : WaldhausenStructure C}
    {a b : SimplexCategory} (α : a ⟶ b) (U : WaldhausenStructure (S W a.len))
    (V : WaldhausenStructure (S W b.len)) (hU : IsRelativeStructure W a.len U)
    (hV : IsRelativeStructure W b.len V) {m k : ℕ} (s : DoubleFlagSpanChain V m k) :
    DoubleFlagSpanChain U m k where
  source := restrictInnerWeakChain W α U V hU hV s.source
  left := restrictInnerWeakChain W α U V hU hV s.left
  right := restrictInnerWeakChain W α U V hU hV s.right
  i := Functor.whiskerRight s.i (restrictInnerFlag W α U V hU hV m)
  f := Functor.whiskerRight s.f (restrictInnerFlag W α U V hU hV m)
  cofibration j := ((s.atIndex j).restrictInner α U V hU hV).cofibration

private theorem DoubleFlagSpanChain.pushout_restrictInner {W : WaldhausenStructure C}
    {a b : SimplexCategory} (α : a ⟶ b) (U : WaldhausenStructure (S W a.len))
    (V : WaldhausenStructure (S W b.len)) (hU : IsRelativeStructure W a.len U)
    (hV : IsRelativeStructure W b.len V) {m k : ℕ} (s : DoubleFlagSpanChain V m k) :
    restrictInnerWeakChain W α U V hU hV (s.pushout hV) =
      (s.restrictInner α U V hU hV).pushout hU := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun j l g => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply WideSubcategory.hom_ext
  exact DoubleFlagSpan.Map.onPushout_restrictInner α U V hU hV (s.onMap g)

end DoubleFlags

section BaseSimplexContraction

open Classical

/-- Moving a final segment of a simplex operator to the last vertex contracts
the standard simplex. -/
private def pushToLast {m n : SimplexCategory} (a : m ⟶ n) (b : m ⟶ ⦋1⦌) :
    m ⟶ n :=
  SimplexCategory.Hom.mk
    { toFun := fun i => if b.toOrderHom i = 0 then a.toOrderHom i else Fin.last n.len
      monotone' := by
        intro i j h
        by_cases hj : b.toOrderHom j = 0
        · have hi : b.toOrderHom i = 0 := Fin.le_zero_iff.mp
            (hj ▸ b.toOrderHom.monotone h)
          simp only [hi, hj, ite_true]
          exact a.toOrderHom.monotone h
        · simp [hj, Fin.le_last] }

private theorem pushToLast_le {m n : SimplexCategory} (a : m ⟶ n) (b : m ⟶ ⦋1⦌)
    (i : Fin (m.len + 1)) : a.toOrderHom i ≤ (pushToLast a b).toOrderHom i := by
  change _ ≤ if b.toOrderHom i = 0 then _ else _
  split
  · rfl
  · exact Fin.le_last _

private theorem pushToLast_natural {l m n : SimplexCategory} (f : l ⟶ m)
    (a : m ⟶ n) (b : m ⟶ ⦋1⦌) :
    pushToLast (f ≫ a) (f ≫ b) = f ≫ pushToLast a b := rfl

private theorem pushToLast_zero {m n : SimplexCategory} (a : m ⟶ n) :
    pushToLast a (m.const ⦋1⦌ 0) = a := by
  apply SimplexCategory.Hom.ext
  exact DFunLike.ext _ _ (fun _ => rfl)

private theorem pushToLast_one {m n : SimplexCategory} (a : m ⟶ n) :
    pushToLast a (m.const ⦋1⦌ 1) = m.const n (Fin.last n.len) := by
  apply SimplexCategory.Hom.ext
  exact DFunLike.ext _ _ (fun _ => rfl)

/-- Coordinatewise enlargement of a simplex operator gives a natural map
between restrictions of quotient diagrams. -/
private def restrictMapOfLe (W : WaldhausenStructure C) {m n : SimplexCategory}
    {a b : m ⟶ n} (h : ∀ i, a.toOrderHom i ≤ b.toOrderHom i) :
    restrict W a ⟶ restrict W b where
  app A := ⟨{ app := fun p => A.obj.map (homOfLE ⟨h p.val.1, h p.val.2⟩)
              naturality := by
                intro p q f
                change A.obj.map _ ≫ A.obj.map _ = A.obj.map _ ≫ A.obj.map _
                rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
                exact congrArg A.obj.map (Subsingleton.elim _ _) }⟩
  naturality A B f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    exact (f.hom.naturality (homOfLE ⟨h p.val.1, h p.val.2⟩)).symm

private abbrev skipFirstIndex (n : ℕ) : Fin (n + 2) →o Fin (n + 2) where
  toFun i := ⟨max 1 i.val, max_lt_iff.mpr ⟨by omega, i.isLt⟩⟩
  monotone' := fun i j h => by
    change max 1 i.val ≤ max 1 j.val
    exact max_le_max_left _ (show i.val ≤ j.val from h)

private abbrev skipFirstOp (n : ℕ) : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom (skipFirstIndex n)

private theorem skipFirstIndex_of_pos {n : ℕ} (i : Fin (n + 2)) (hi : i ≠ 0) :
    skipFirstIndex n i = i := by
  apply Fin.ext
  change max 1 i.val = i.val
  exact max_eq_right (Nat.one_le_iff_ne_zero.mpr (fun hz => hi (Fin.ext hz)))

private abbrev trimZeroSource (W : WaldhausenStructure C) (n : ℕ) :
    𝟭 (S W (n + 1)) ⟶ restrict W (skipFirstOp n) :=
  restrictMapOfLe W (a := 𝟙 ⦋n + 1⦌) (b := skipFirstOp n)
    (fun i => show i.val ≤ max 1 i.val from le_max_right _ _)

private theorem trimZeroSource_entryIso (W : WaldhausenStructure C) {n : ℕ}
    (A : S W (n + 1)) (hA : A.obj.obj (row 1) = W.zero) (p : Ar (n + 1)) :
    IsIso (((trimZeroSource W n).app A).hom.app p) := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  let p := interval i j hij
  let g : p ⟶ arMap (skipFirstOp n) p :=
    homOfLE ⟨by change i.val ≤ max 1 i.val; exact le_max_right _ _,
      by change j.val ≤ max 1 j.val; exact le_max_right _ _⟩
  change IsIso (A.obj.map g)
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst i
      subst j
      exact (diagonalIsZero A 0).isIso (diagonalIsZero A 1) _
    · have h1j : (1 : Fin (n + 2)) ≤ j := Nat.one_le_iff_ne_zero.mpr
          (fun hz => hj (Fin.ext hz))
      subst i
      let q := interval 1 j h1j
      have e : q = arMap (skipFirstOp n) p := by
        apply Subtype.ext
        exact Prod.ext rfl (skipFirstIndex_of_pos j hj).symm
      let v := down (show (0 : Fin (n + 2)) ≤ 1 from Fin.zero_le _) h1j
      have hv : IsIso (A.obj.map v) := by
        have a := A.property.2.2 0 1 j (Fin.zero_le _) h1j
        have hz : IsZero (A.obj.obj (row 1)) := hA.symm ▸ W.zeroIsZero
        have hg := hz.isIso (diagonalIsZero A 1)
          (A.obj.map (down (Fin.zero_le (1 : Fin (n + 2))) le_rfl))
        exact a.isIso_inl_of_isIso hg
      have eg : g = v ≫ eqToHom e := Subsingleton.elim _ _
      rw [eg, CategoryTheory.Functor.map_comp]
      have := hv
      infer_instance
  · have hj : j ≠ 0 := fun h => hi (Fin.le_zero_iff.mp (h ▸ hij))
    have e : p = arMap (skipFirstOp n) p := by
      apply Subtype.ext
      exact Prod.ext (skipFirstIndex_of_pos i hi).symm (skipFirstIndex_of_pos j hj).symm
    rw [show g = eqToHom e from Subsingleton.elim _ _]
    infer_instance

/-- A flag with literal zero first term is naturally isomorphic to its tail
with the initial vertex repeated. -/
private def trimZeroSourceIso (W : WaldhausenStructure C) {n : ℕ}
    (A : S W (n + 1)) (hA : A.obj.obj (row 1) = W.zero) :
    A ≅ (restrict W (skipFirstOp n)).obj A := by
  let η := ((trimZeroSource W n).app A).hom
  letI (p : Ar (n + 1)) : IsIso (η.app p) := trimZeroSource_entryIso W A hA p
  letI : IsIso η := NatIso.isIso_of_isIso_app η
  exact ObjectProperty.isoMk _ (asIso η)

private def transportedFlagDiagram (W : WaldhausenStructure C) {m : ℕ}
    (A : S W m) (objects : Ar m → C) (e : ∀ p, A.obj.obj p ≅ objects p) :
    Ar m ⥤ C where
  obj := objects
  map {p q} f := (e p).inv ≫ A.obj.map f ≫ (e q).hom
  map_id p := by simp
  map_comp f g := by simp

private def transportedFlagIso (W : WaldhausenStructure C) {m : ℕ}
    (A : S W m) (objects : Ar m → C) (e : ∀ p, A.obj.obj p ≅ objects p) :
    A.obj ≅ transportedFlagDiagram W A objects e :=
  NatIso.ofComponents e (by
    intro p q f
    change A.obj.map f ≫ (e q).hom = (e p).hom ≫ (e p).inv ≫ A.obj.map f ≫ (e q).hom
    simp)

private def transportedFlag (W : WaldhausenStructure C) {m : ℕ}
    (A : S W m) (objects : Ar m → C) (e : ∀ p, A.obj.obj p ≅ objects p)
    (h : ∀ i, objects (diagonal i) = W.zero) : S W m :=
  ⟨_, isSObject_of_iso W A _ (transportedFlagIso W A objects e) h⟩

private def transportWeakArrow (W : WaldhausenStructure C) {m : ℕ}
    {A B : wS W m} (f : A ⟶ B)
    (objectsA objectsB : Ar m → C)
    (eA : ∀ p, A.obj.obj.obj p ≅ objectsA p) (eB : ∀ p, B.obj.obj.obj p ≅ objectsB p)
    (hA : ∀ i, objectsA (diagonal i) = W.zero)
    (hB : ∀ i, objectsB (diagonal i) = W.zero) :
    (⟨transportedFlag W A.obj objectsA eA hA⟩ : wS W m) ⟶
      ⟨transportedFlag W B.obj objectsB eB hB⟩ where
  hom := ⟨(transportedFlagIso W A.obj objectsA eA).inv ≫ f.hom.hom ≫
    (transportedFlagIso W B.obj objectsB eB).hom⟩
  property p := W.weakEquivalences.comp_mem _ _
    (W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property (eA p).inv))
    (W.weakEquivalences.comp_mem _ _ (f.property p)
      (W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property (eB p).hom)))

private abbrev firstTwoVertices := FlagFirstTailSpec.firstVertices

private abbrev clampToOne (n : ℕ) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom
    ⟨fun i => ⟨min i.val 1, lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)⟩,
      fun i j h => by
        change min i.val 1 ≤ min j.val 1
        exact min_le_min_right _ (show i.val ≤ j.val from h)⟩

private theorem clampFirstTwo (n : ℕ) :
    clampToOne n ≫ firstTwoVertices n = firstBlockOp n := rfl

private theorem firstTwoClamp (n : ℕ) :
    firstTwoVertices n ≫ clampToOne n = 𝟙 _ := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  apply Fin.ext
  change min i.val 1 = i.val
  have hi : i.val < 2 := i.isLt
  exact Nat.min_eq_left (by omega)

private abbrev tailVertices := FlagFirstTailSpec.tailVertices

private abbrev repeatFirstVertex (n : ℕ) : ⦋n + 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨i.val - 1, by have := i.isLt; omega⟩,
    fun i j h => by
      change i.val - 1 ≤ j.val - 1
      exact Nat.sub_le_sub_right (show i.val ≤ j.val from h) _⟩

private theorem repeatFirst_tail (n : ℕ) :
    repeatFirstVertex n ≫ tailVertices n = skipFirstOp n := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  apply Fin.ext
  change i.val - 1 + 1 = max 1 i.val
  omega

private theorem tail_repeatFirst (n : ℕ) :
    tailVertices n ≫ repeatFirstVertex n = 𝟙 _ := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  apply Fin.ext
  change i.val + 1 - 1 = i.val
  omega

private theorem restrict_preserves_chosen_zero (W : WaldhausenStructure C)
    {a b : SimplexCategory} (f : a ⟶ b)
    (U : WaldhausenStructure (S W a.len)) (V : WaldhausenStructure (S W b.len))
    (hU : IsRelativeStructure W a.len U) (hV : IsRelativeStructure W b.len V) :
    (restrict W f).obj V.zero = U.zero := by
  rw [hU.1, hV.1]
  rfl

private abbrev restrictWeakChain {D : Type u} [SmallCategory D] (U : WaldhausenStructure D)
    {a b : SimplexCategory} (f : a ⟶ b) {k : ℕ}
    (x : ComposableArrows (wS U b.len) k) : ComposableArrows (wS U a.len) k :=
  ((restrictWeak U f).mapComposableArrows k).obj x

private abbrev firstBlockWeakChain (W : WaldhausenStructure C) {n m k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (x : ComposableArrows (wS U m) k) : ComposableArrows (wS U m) k :=
  ((mapWeakSStrict U U (firstBlock W n) (firstBlock_exact W n U hU)
    (firstBlock_zero W n U hU) m).mapComposableArrows k).obj x

private def firstBlockChainInclusion (W : WaldhausenStructure C) {n m k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (x : ComposableArrows (wS U m) k) :
    firstBlockWeakChain W U hU x ⋙ underlyingWeakFlags U m ⟶
      x ⋙ underlyingWeakFlags U m where
  app j := firstBlockOuterArrow W U hU (x.obj j).obj
  naturality j l f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    exact (firstBlockToFlag W n).naturality ((x.map f).hom.hom.app p)

private def restrictionChainMapOfLe {D : Type u} [SmallCategory D]
    (U : WaldhausenStructure D) {m d : SimplexCategory} {a b : m ⟶ d} {k : ℕ}
    (c : ComposableArrows (wS U d.len) k)
    (h : ∀ i, a.toOrderHom i ≤ b.toOrderHom i) :
    restrictWeakChain U a c ⋙ underlyingWeakFlags U m.len ⟶
      restrictWeakChain U b c ⋙ underlyingWeakFlags U m.len where
  app j := (restrictMapOfLe U h).app (c.obj j).obj
  naturality _ _ f := (restrictMapOfLe U h).naturality (c.map f).hom

/-- Replace the source string at a simplex by its image under the last-vertex
operator. The two legs are actual maps of the two layers of flags. -/
private def changeFirstBlockSpan (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {m d : SimplexCategory} (x : ComposableArrows (wS U m.len) k)
    (c : ComposableArrows (wS U d.len) k) (a : m ⟶ d) (b : m ⟶ ⦋1⦌)
    (e : firstBlockWeakChain W U hU x = restrictWeakChain U a c) :
    DoubleFlagSpanChain U m.len k where
  source := firstBlockWeakChain W U hU x
  left := x
  right := restrictWeakChain U (pushToLast a b) c
  i := firstBlockChainInclusion W U hU x
  f := eqToHom (congrArg (fun t => t ⋙ underlyingWeakFlags U m.len) e) ≫
    restrictionChainMapOfLe U c (pushToLast_le a b)
  cofibration j := firstBlockOuterArrow_cofibration W U hU (x.obj j).obj

private def changeFirstBlock (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {m d : SimplexCategory} (x : ComposableArrows (wS U m.len) k)
    (c : ComposableArrows (wS U d.len) k) (a : m ⟶ d) (b : m ⟶ ⦋1⦌)
    (e : firstBlockWeakChain W U hU x = restrictWeakChain U a c) :
    ComposableArrows (wS U m.len) k :=
  (changeFirstBlockSpan W U hU x c a b e).pushout hU

private theorem changeFirstBlockSpan_restrict (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {l m d : SimplexCategory} (x : ComposableArrows (wS U m.len) k)
    (c : ComposableArrows (wS U d.len) k) (a : m ⟶ d) (b : m ⟶ ⦋1⦌)
    (e : firstBlockWeakChain W U hU x = restrictWeakChain U a c)
    (g : l ⟶ m) (e' : firstBlockWeakChain W U hU (restrictWeakChain U g x) =
      restrictWeakChain U (g ≫ a) c) :
    (changeFirstBlockSpan W U hU x c a b e).restrict g =
      changeFirstBlockSpan W U hU (restrictWeakChain U g x) c (g ≫ a) (g ≫ b) e' := by
  have eqNat (v : ComposableArrows (wS U m.len) k) (h : v = restrictWeakChain U a c) :
      Functor.whiskerRight
        (eqToHom (congrArg (fun t => t ⋙ underlyingWeakFlags U m.len) h) ≫
          restrictionChainMapOfLe U c (pushToLast_le a b)) (restrict U g) =
      eqToHom (congrArg (fun t => t ⋙ underlyingWeakFlags U l.len)
        (congrArg (restrictWeakChain U g) h :
          restrictWeakChain U g v = restrictWeakChain U (g ≫ a) c)) ≫
        restrictionChainMapOfLe U c (pushToLast_le (g ≫ a) (g ≫ b)) := by
    subst v
    simp only [eqToHom_refl, Category.id_comp]
    rfl
  let z := changeFirstBlockSpan W U hU (restrictWeakChain U g x) c (g ≫ a) (g ≫ b) e'
  exact congrArg (fun f => { z with f := f }) (eqNat _ e)

private theorem changeFirstBlock_restrict (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {l m d : SimplexCategory} (x : ComposableArrows (wS U m.len) k)
    (c : ComposableArrows (wS U d.len) k) (a : m ⟶ d) (b : m ⟶ ⦋1⦌)
    (e : firstBlockWeakChain W U hU x = restrictWeakChain U a c)
    (g : l ⟶ m) (e' : firstBlockWeakChain W U hU (restrictWeakChain U g x) =
      restrictWeakChain U (g ≫ a) c) :
    restrictWeakChain U g (changeFirstBlock W U hU x c a b e) =
      changeFirstBlock W U hU (restrictWeakChain U g x) c (g ≫ a) (g ≫ b) e' :=
  (DoubleFlagSpanChain.pushout_restrict hU (changeFirstBlockSpan W U hU x c a b e) g).trans
    (congrArg (DoubleFlagSpanChain.pushout hU)
      (changeFirstBlockSpan_restrict W U hU x c a b e g e'))

private theorem restrictionChainMapOfLe_id {D : Type u} [SmallCategory D]
    (U : WaldhausenStructure D) {m d : SimplexCategory} (a : m ⟶ d) {k : ℕ}
    (c : ComposableArrows (wS U d.len) k)
    (h : ∀ i, a.toOrderHom i ≤ a.toOrderHom i) :
    restrictionChainMapOfLe U c h = 𝟙 (restrictWeakChain U a c ⋙ underlyingWeakFlags U m.len) := by
  apply NatTrans.ext
  funext j
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  let g : arMap a p ⟶ arMap a p := homOfLE ⟨h p.val.1, h p.val.2⟩
  change (c.obj j).obj.obj.map g = 𝟙 _
  rw [show g = 𝟙 _ from Subsingleton.elim _ _]
  exact CategoryTheory.Functor.map_id _ _

/-- At time zero the selected pushouts give precisely the original weak-equivalence string. -/
private theorem changeFirstBlock_zero (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {m d : SimplexCategory} (x : ComposableArrows (wS U m.len) k)
    (c : ComposableArrows (wS U d.len) k) (a : m ⟶ d)
    (e : firstBlockWeakChain W U hU x = restrictWeakChain U a c) :
    changeFirstBlock W U hU x c a (m.const ⦋1⦌ 0) e = x := by
  let s := changeFirstBlockSpan W U hU x c a (m.const ⦋1⦌ 0) e
  have hs : s.source = s.right := e.trans
    (congrArg (fun b => restrictWeakChain U b c) (pushToLast_zero a).symm)
  apply DoubleFlagSpanChain.pushout_of_right_id hU s hs
  have he : pushToLast a (m.const ⦋1⦌ 0) = a := pushToLast_zero a
  have e₀ : restrictionChainMapOfLe U c (pushToLast_le a (m.const ⦋1⦌ 0)) =
      eqToHom (congrArg (fun b => restrictWeakChain U b c ⋙ underlyingWeakFlags U m.len)
        he.symm) := by
    have e' (b : m ⟶ d) (hb : a = b)
        (h : ∀ i, a.toOrderHom i ≤ b.toOrderHom i) :
        restrictionChainMapOfLe U c h =
          eqToHom (congrArg (fun b => restrictWeakChain U b c ⋙ underlyingWeakFlags U m.len) hb) := by
      subst b
      exact restrictionChainMapOfLe_id U a c h
    exact e' _ (pushToLast_zero a).symm _
  change eqToHom _ ≫ restrictionChainMapOfLe U c (pushToLast_le a (m.const ⦋1⦌ 0)) = _
  rw [e₀, eqToHom_trans]

private theorem selectPushout_leftObject (W : WaldhausenStructure C) {A B X : C}
    (i : A ⟶ B) (f : A ⟶ X) (hi : W.cofibrations i) (e : A = B)
    (he : i = eqToHom e) : (selectPushout W i f hi).obj = X := by
  subst B
  subst i
  change (selectPushout W (𝟙 A) f hi).obj = X
  rw [selectPushout_id_left]
  rfl

private theorem firstBlockToFlag_first_entry (W : WaldhausenStructure C) (n : ℕ)
    (A : S W (n + 1)) :
    ((firstBlockToFlag W n).app A).hom.app (row 1) = 𝟙 (A.obj.obj (row 1)) := by
  change A.obj.map (𝟙 (row 1)) = 𝟙 _
  exact CategoryTheory.Functor.map_id _ _

/-- At the last vertex of the base simplex the first term is the chosen zero
at every interval of the outer flag and at every stage of the weak string. -/
private theorem changeFirstBlock_last_hasZeroSource (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {m d : SimplexCategory} (x : ComposableArrows (wS U m.len) k)
    (c : ComposableArrows (wS U d.len) k) (a : m ⟶ d)
    (e : firstBlockWeakChain W U hU x = restrictWeakChain U a c)
    (j : Fin (k + 1)) (p : Ar m.len) :
    (((changeFirstBlock W U hU x c a (m.const ⦋1⦌ 1) e).obj j).obj.obj.obj p).obj.obj
      (row 1) = W.zero := by
  let s := (changeFirstBlockSpan W U hU x c a (m.const ⦋1⦌ 1) e).atIndex j
  let P := (p, row (1 : Fin (n + 2)))
  let F := flatFlagDiagram (m := m.len) U
  change (s.entry W hU P).obj = _
  have h₁ : (s.entry W hU P).obj = (F.obj s.right).obj P := by
    change (selectPushout W ((F.map s.i).app P) ((F.map s.f).app P) _).obj = _
    exact selectPushout_leftObject W _ _ _ rfl
      (firstBlockToFlag_first_entry W n ((x.obj j).obj.obj.obj p))
  rw [h₁]
  let z := (((restrictWeakChain U (pushToLast a (m.const ⦋1⦌ 1)) c).obj j).obj.obj.obj p)
  change z.obj.obj (row 1) = _
  have hz : z = U.zero := by
    change (c.obj j).obj.obj.obj (arMap (pushToLast a (m.const ⦋1⦌ 1)) p) = _
    rw [pushToLast_one]
    exact (c.obj j).obj.property.1 (Fin.last d.len)
  rw [hz, hU.1]
  rfl

private theorem restrictMapOfLe_app_identity (W : WaldhausenStructure C) {a b : SimplexCategory}
    {f g : a ⟶ b} (h : ∀ i, f.toOrderHom i ≤ g.toOrderHom i) (e : f = g)
    (A : S W b.len) :
    (restrictMapOfLe W h).app A = eqToHom (congrArg (fun t => (restrict W t).obj A) e) := by
  subst g
  change (restrictMapOfLe W h).app A = 𝟙 _
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  let b' : arMap f p ⟶ arMap f p := homOfLE ⟨h p.val.1, h p.val.2⟩
  change A.obj.map b' = 𝟙 _
  rw [show b' = 𝟙 _ from Subsingleton.elim _ _]
  exact CategoryTheory.Functor.map_id _ _

private theorem firstBlockToFlag_restrict_id (W : WaldhausenStructure C) (n : ℕ)
    {a : SimplexCategory} (α : a ⟶ ⦋n + 1⦌)
    (e : α ≫ firstBlockOp n = α) (A : S W (n + 1)) :
    (restrict W α).map ((firstBlockToFlag W n).app A) =
      eqToHom (congrArg (fun t => (restrict W t).obj A) e) :=
  restrictMapOfLe_app_identity W
    (fun i => firstBlockIndex_le (α.toOrderHom i)) e A

private theorem firstBlockChain_projected_leg (W : WaldhausenStructure C) {n m k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {a : SimplexCategory} (α : a ⟶ ⦋n + 1⦌)
    (E : WaldhausenStructure (S W a.len)) (hE : IsRelativeStructure W a.len E)
    (e : α ≫ firstBlockOp n = α) (A : ComposableArrows (wS U m) k) :
    let A' := restrictInnerWeakChain W α E U hE hU A
    let L' := restrictInnerWeakChain W α E U hE hU (firstBlockWeakChain W U hU A)
    ∃ z : L' = A',
      Functor.whiskerRight (firstBlockChainInclusion W U hU A)
        (restrictInnerFlag W α E U hE hU m) =
        eqToHom (congrArg (fun t => t ⋙ underlyingWeakFlags E m) z) := by
  let A' := restrictInnerWeakChain W α E U hE hU A
  let L' := restrictInnerWeakChain W α E U hE hU (firstBlockWeakChain W U hU A)
  let z : L' = A' := congrArg (fun t => restrictInnerWeakChain W t E U hE hU A) e
  refine ⟨z, ?_⟩
  apply NatTrans.ext
  funext j
  rw [eqToHom_app]
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.eqToHom_hom]
  apply NatTrans.ext
  funext p
  rw [eqToHom_app]
  let B := (A.obj j).obj.obj.obj p
  have h := firstBlockToFlag_restrict_id W n α e B
  exact h

/-- In the first block, pushing out the contraction span retains its new
source strictly, including the morphisms of the weak string. -/
private theorem changeFirstBlock_firstProjection (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {m d a' : SimplexCategory} (α : a' ⟶ ⦋n + 1⦌) (E : WaldhausenStructure (S W a'.len))
    (hE : IsRelativeStructure W a'.len E) (he : α ≫ firstBlockOp n = α)
    (x : ComposableArrows (wS U m.len) k) (c : ComposableArrows (wS U d.len) k)
    (a : m ⟶ d) (b : m ⟶ ⦋1⦌) (e : firstBlockWeakChain W U hU x = restrictWeakChain U a c) :
    restrictInnerWeakChain W α E U hE hU (changeFirstBlock W U hU x c a b e) =
      restrictInnerWeakChain W α E U hE hU (restrictWeakChain U (pushToLast a b) c) := by
  let s := changeFirstBlockSpan W U hU x c a b e
  change restrictInnerWeakChain W α E U hE hU (s.pushout hU) = _
  rw [DoubleFlagSpanChain.pushout_restrictInner]
  obtain ⟨z, hz⟩ := firstBlockChain_projected_leg W U hU α E hE he x
  exact DoubleFlagSpanChain.pushout_of_left_id hE (s.restrictInner α E U hE hU) z hz

private theorem constantRestriction_zero (W : WaldhausenStructure C)
    {a b : SimplexCategory} (i : Fin (b.len + 1)) (A : S W b.len) :
    (restrict W (a.const b i)).obj A = zeroFlag W a.len := by
  apply ObjectProperty.FullSubcategory.ext
  refine CategoryTheory.Functor.ext (fun _ => A.property.1 i) (fun p q g => ?_)
  exact (diagonalIsZero A i).eq_of_src _ _

private theorem allZeroFlag (W : WaldhausenStructure C) {m : ℕ}
    (A : S W m) (h : ∀ p, A.obj.obj p = W.zero) : A = zeroFlag W m := by
  apply ObjectProperty.FullSubcategory.ext
  exact CategoryTheory.Functor.ext h
    (fun p q g => ((h p).symm ▸ W.zeroIsZero : IsZero (A.obj.obj p)).eq_of_src _ _)

private theorem zeroWeakChain (W : WaldhausenStructure C) {m k : ℕ}
    (A : ComposableArrows (wS W m) k) (h : ∀ j, (A.obj j).obj = zeroFlag W m) :
    A = (Functor.const _).obj (⟨zeroFlag W m⟩ : wS W m) := by
  refine CategoryTheory.Functor.ext (fun j => congrArg WideSubcategory.mk (h j)) ?_
  intro j l f
  apply WideSubcategory.hom_ext
  exact ((h j).symm ▸ zeroFlag_isZero W m : IsZero (A.obj j).obj).eq_of_src _ _

private theorem DoubleFlagSpanChain.pushout_of_zero_right_and_source
    {W : WaldhausenStructure C} {n m k : ℕ}
    {U : WaldhausenStructure (S W n)} (hU : IsRelativeStructure W n U)
    (s : DoubleFlagSpanChain U m k)
    (hs : ∀ j, (s.source.obj j).obj = zeroFlag U m)
    (hr : ∀ j, (s.right.obj j).obj = zeroFlag U m) :
    s.pushout hU = s.left := by
  have e : s.source = s.right := (zeroWeakChain U s.source hs).trans
    (zeroWeakChain U s.right hr).symm
  apply s.pushout_of_right_id hU e
  apply NatTrans.ext
  funext j
  exact ((hs j).symm ▸ zeroFlag_isZero U m : IsZero (s.source.obj j).obj).eq_of_src _ _

private theorem tailVertices_clampToOne (n : ℕ) :
    tailVertices n ≫ clampToOne n = ⦋n⦌.const ⦋1⦌ 1 := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  apply Fin.ext
  change min (i.val + 1) 1 = 1
  omega

private theorem tailVertices_firstBlock (n : ℕ) :
    tailVertices n ≫ firstBlockOp n = ⦋n⦌.const ⦋n + 1⦌ 1 := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  apply Fin.ext
  change min (i.val + 1) 1 = 1
  omega

/-- The tail of a pushed-out extension is the unchanged original tail. -/
private theorem changeFirstBlock_tailProjection (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (V : WaldhausenStructure (S W n)) (hV : IsRelativeStructure W n V)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {m d : SimplexCategory} (x : ComposableArrows (wS U m.len) k)
    (c : ComposableArrows (wS Q d.len) k) (a : m ⟶ d) (b : m ⟶ ⦋1⦌)
    (e : firstBlockWeakChain W U hU x =
      restrictWeakChain U a (restrictInnerWeakChain W (clampToOne n) U Q hU hQ c)) :
    restrictInnerWeakChain W (tailVertices n) V U hV hU
      (changeFirstBlock W U hU x (restrictInnerWeakChain W (clampToOne n) U Q hU hQ c) a b e) =
      restrictInnerWeakChain W (tailVertices n) V U hV hU x := by
  let s := changeFirstBlockSpan W U hU x (restrictInnerWeakChain W (clampToOne n) U Q hU hQ c) a b e
  change restrictInnerWeakChain W (tailVertices n) V U hV hU (s.pushout hU) = _
  rw [DoubleFlagSpanChain.pushout_restrictInner]
  apply DoubleFlagSpanChain.pushout_of_zero_right_and_source hV
  · intro j
    apply allZeroFlag
    intro p
    change (restrict W (tailVertices n ≫ firstBlockOp n)).obj ((x.obj j).obj.obj.obj p) = V.zero
    rw [tailVertices_firstBlock, hV.1]
    exact constantRestriction_zero W _ _
  · intro j
    apply allZeroFlag
    intro p
    change (restrict W (tailVertices n ≫ clampToOne n)).obj
      ((c.obj j).obj.obj.obj (arMap (pushToLast a b) p)) = V.zero
    rw [tailVertices_clampToOne, hV.1]
    exact constantRestriction_zero W _ _

private def trimZeroChoice (W : WaldhausenStructure C) {n : ℕ}
    (A : S W (n + 1)) (h : A.obj.obj (row 1) = W.zero) (t : Fin 2) :
    Σ B : S W (n + 1), A ≅ B :=
  if t = 0 then ⟨A, Iso.refl A⟩
    else ⟨(restrict W (skipFirstOp n)).obj A, trimZeroSourceIso W A h⟩

private theorem trimZeroChoice_zero (W : WaldhausenStructure C) {n : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (h : U.zero.obj.obj (row 1) = W.zero) (t : Fin 2) :
    (trimZeroChoice W U.zero h t).1 = U.zero := by
  by_cases ht : t = 0
  · simp [trimZeroChoice, ht]
  · rw [trimZeroChoice, ite_eq_right ht]
    exact restrict_preserves_chosen_zero W (skipFirstOp n) U U hU hU

private def trimZeroOuter (W : WaldhausenStructure C) {n : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {m : SimplexCategory} (A : S U m.len)
    (h : ∀ p, (A.obj.obj p).obj.obj (row 1) = W.zero) (θ : m ⟶ ⦋1⦌) :
    S U m.len :=
  transportedFlag U A (fun p => (trimZeroChoice W (A.obj.obj p) (h p) (θ.toOrderHom p.val.2)).1)
    (fun p => (trimZeroChoice W (A.obj.obj p) (h p) (θ.toOrderHom p.val.2)).2)
    (fun t => by
      generalize h (diagonal t) = hz
      revert hz
      rw [A.property.1 t]
      exact fun hz => trimZeroChoice_zero W U hU hz (θ.toOrderHom t))

private def trimZeroSourceChain (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {m : SimplexCategory} (A : ComposableArrows (wS U m.len) k)
    (h : ∀ j p, ((A.obj j).obj.obj.obj p).obj.obj (row 1) = W.zero)
    (θ : m ⟶ ⦋1⦌) : ComposableArrows (wS U m.len) k where
  obj j := ⟨trimZeroOuter W U hU (A.obj j).obj (h j) θ⟩
  map {j l} g := transportWeakArrow U (A.map g)
    (fun p => (trimZeroChoice W ((A.obj j).obj.obj.obj p) (h j p) (θ.toOrderHom p.val.2)).1)
    (fun p => (trimZeroChoice W ((A.obj l).obj.obj.obj p) (h l p) (θ.toOrderHom p.val.2)).1)
    (fun p => (trimZeroChoice W ((A.obj j).obj.obj.obj p) (h j p) (θ.toOrderHom p.val.2)).2)
    (fun p => (trimZeroChoice W ((A.obj l).obj.obj.obj p) (h l p) (θ.toOrderHom p.val.2)).2)
    (trimZeroOuter W U hU (A.obj j).obj (h j) θ).property.1
    (trimZeroOuter W U hU (A.obj l).obj (h l) θ).property.1
  map_id j := by
    apply WideSubcategory.hom_ext
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    change _ ≫ (A.map (𝟙 j)).hom.hom.app p ≫ _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
    simp [WideSubcategory.id_def]
  map_comp g g' := by
    apply WideSubcategory.hom_ext
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    change _ ≫ (A.map (g ≫ g')).hom.hom.app p ≫ _ = _
    rw [CategoryTheory.Functor.map_comp]
    simp [transportWeakArrow, transportedFlagIso, WideSubcategory.comp_def, Category.assoc]

private theorem trimZeroSourceChain_restrict (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {l m : SimplexCategory} (A : ComposableArrows (wS U m.len) k)
    (h : ∀ j p, ((A.obj j).obj.obj.obj p).obj.obj (row 1) = W.zero)
    (θ : m ⟶ ⦋1⦌) (f : l ⟶ m) :
    restrictWeakChain U f (trimZeroSourceChain W U hU A h θ) =
      trimZeroSourceChain W U hU (restrictWeakChain U f A) (fun j p => h j (arMap f p)) (f ≫ θ) := rfl

private theorem transportedFlag_eq_of_iso (W : WaldhausenStructure C) {m : ℕ}
    (A B : S W m) (e : A.obj ≅ B.obj) :
    transportedFlag W A B.obj.obj (fun p => e.app p) B.property.1 = B := by
  apply ObjectProperty.FullSubcategory.ext
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun p q g => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (e.app p).inv ≫ A.obj.map g ≫ (e.app q).hom = B.obj.map g
  have hn := e.hom.naturality g
  change A.obj.map g ≫ (e.app q).hom = (e.app p).hom ≫ B.obj.map g at hn
  rw [hn, Iso.inv_hom_id_assoc]

private theorem trimZeroSourceChain_zero (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {m : SimplexCategory} (A : ComposableArrows (wS U m.len) k)
    (h : ∀ j p, ((A.obj j).obj.obj.obj p).obj.obj (row 1) = W.zero) :
    trimZeroSourceChain W U hU A h (m.const ⦋1⦌ 0) = A := by
  have E (j : Fin (k + 1)) :
      trimZeroOuter W U hU (A.obj j).obj (h j) (m.const ⦋1⦌ 0) = (A.obj j).obj :=
    transportedFlag_eq_of_iso U (A.obj j).obj (A.obj j).obj (Iso.refl _)
  refine CategoryTheory.Functor.ext (fun j => congrArg WideSubcategory.mk (E j)) ?_
  intro j l f
  apply WideSubcategory.hom_ext
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  simp only [WideSubcategory.comp_def, wideSubcategory_eqToHom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom, NatTrans.comp_app,
    eqToHom_app]
  change 𝟙 _ ≫ (A.map f).hom.hom.app p ≫ 𝟙 _ = eqToHom _ ≫ (A.map f).hom.hom.app p ≫ eqToHom _
  rw [show eqToHom _ = 𝟙 ((A.obj j).obj.obj.obj p) from rfl,
      show eqToHom _ = 𝟙 ((A.obj l).obj.obj.obj p) from rfl]

private theorem trimZeroSourceChain_one (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {m : SimplexCategory} (A : ComposableArrows (wS U m.len) k)
    (h : ∀ j p, ((A.obj j).obj.obj.obj p).obj.obj (row 1) = W.zero) :
    trimZeroSourceChain W U hU A h (m.const ⦋1⦌ 1) =
      restrictInnerWeakChain W (skipFirstOp n) U U hU hU A := by
  let B := restrictInnerWeakChain W (skipFirstOp n) U U hU hU A
  let η (j : Fin (k + 1)) : (A.obj j).obj.obj ≅ (B.obj j).obj.obj :=
    NatIso.ofComponents
      (fun p => trimZeroSourceIso W ((A.obj j).obj.obj.obj p) (h j p))
      (fun f => (trimZeroSource W n).naturality ((A.obj j).obj.obj.map f))
  have E (j : Fin (k + 1)) :
      trimZeroOuter W U hU (A.obj j).obj (h j) (m.const ⦋1⦌ 1) = (B.obj j).obj :=
    transportedFlag_eq_of_iso U (A.obj j).obj (B.obj j).obj (η j)
  refine CategoryTheory.Functor.ext (fun j => congrArg WideSubcategory.mk (E j)) ?_
  intro j l f
  apply WideSubcategory.hom_ext
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  simp only [WideSubcategory.comp_def, wideSubcategory_eqToHom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom, NatTrans.comp_app,
    eqToHom_app]
  let e₁ := trimZeroSourceIso W ((A.obj j).obj.obj.obj p) (h j p)
  let e₂ := trimZeroSourceIso W ((A.obj l).obj.obj.obj p) (h l p)
  change e₁.inv ≫ (A.map f).hom.hom.app p ≫ e₂.hom =
    𝟙 _ ≫ (B.map f).hom.hom.app p ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  have h₀ : (A.map f).hom.hom.app p ≫ e₂.hom =
      e₁.hom ≫ (B.map f).hom.hom.app p :=
    (trimZeroSource W n).naturality ((A.map f).hom.hom.app p)
  rw [h₀, Iso.inv_hom_id_assoc]

end BaseSimplexContraction

section SimplicialContraction

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory
open TopologyModelSpec (realization)
open TopologyBisimplicialSpec (rows transpose)

/-- A pullback over a simplex, with the simplex operator as an explicit coordinate. -/
private def inverseImageOfSimplex {X B : SSet.{u}} (f : X ⟶ B)
    {d : SimplexCategory} (c : B.obj (op d)) : SSet.{u} where
  obj m := {z : X.obj m × (m.unop ⟶ d) // f.app m z.1 = B.map z.2.op c}
  map g := ↾fun z => ⟨(X.map g z.val.1, g.unop ≫ z.val.2), by
    change f.app _ (X.map g z.val.1) = B.map (g.unop ≫ z.val.2).op c
    have e : (g.unop ≫ z.val.2).op = z.val.2.op ≫ g := rfl
    rw [e, CategoryTheory.Functor.map_comp]
    exact (ConcreteCategory.congr_hom (f.naturality g) z.val.1).trans
      (congrArg (fun t => B.map g t) z.property)⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    exact Prod.ext (by simp) (Category.id_comp _)
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    exact Prod.ext (by simp) (by simp [Category.assoc])

private def inverseImageProjection {X B : SSet.{u}} (f : X ⟶ B)
    {d : SimplexCategory} (c : B.obj (op d)) : inverseImageOfSimplex f c ⟶ X where
  app _ := ↾fun z => z.val.1
  naturality _ _ _ := rfl

private def inverseImageOperator {X B : SSet.{u}} (f : X ⟶ B)
    {d : SimplexCategory} (c : B.obj (op d)) : inverseImageOfSimplex f c ⟶ SSet.stdSimplex.obj d where
  app _ := ↾fun z => SSet.stdSimplex.objEquiv.symm z.val.2
  naturality _ _ _ := rfl

private theorem inverseImageIsPullback {X B : SSet.{u}} (f : X ⟶ B)
    {d : SimplexCategory} (c : B.obj (op d)) :
    IsPullback (inverseImageProjection f c) (inverseImageOperator f c) f (SSet.yonedaEquiv.symm c) := by
  apply IsPullback.of_forall_isPullback_app
  intro m
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro z
    exact z.property.trans (congrArg (fun t => B.map t.op c)
      (SSet.stdSimplex.objEquiv.{u}.apply_symm_apply z.val.2).symm)
  · intro z w h
    exact Subtype.ext (Prod.ext h.1 (SSet.stdSimplex.objEquiv.symm.injective h.2))
  · intro x u hu
    let z : (inverseImageOfSimplex f c).obj m := ⟨(x, SSet.stdSimplex.objEquiv u), hu⟩
    exact ⟨z, rfl, SSet.stdSimplex.objEquiv.symm_apply_apply u⟩

private abbrev horizontalSlice {D : Type u} [SmallCategory D]
    (U : WaldhausenStructure D) (k : ℕ) : SSet.{u} :=
  (rows.obj (transpose.obj (doubleNerve U))).obj (op ⦋k⦌)

private abbrev restrictionSliceMap (W : WaldhausenStructure C) {a b : SimplexCategory}
    (α : a ⟶ b) (U : WaldhausenStructure (S W a.len)) (V : WaldhausenStructure (S W b.len))
    (hU : IsRelativeStructure W a.len U) (hV : IsRelativeStructure W b.len V) (k : ℕ) :
    horizontalSlice V k ⟶ horizontalSlice U k :=
  (rows.map (transpose.map (exactDoubleNerve V U (restrict W α)
    (restrictS_exact W α V U hV hU) (restrict_preserves_chosen_zero W α U V hU hV)))).app (op ⦋k⦌)

private theorem firstTwoVertices_firstBlock (n : ℕ) :
    firstTwoVertices n ≫ firstBlockOp n = firstTwoVertices n := by
  rw [← clampFirstTwo, ← Category.assoc, firstTwoClamp, Category.id_comp]

private abbrev firstTermPullback (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d)) : SSet.{u} :=
  inverseImageOfSimplex (restrictionSliceMap W (firstTwoVertices n) Q U hQ hU k) c

private theorem firstTermPadProperty (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {m d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d))
    (x : (firstTermPullback W U hU Q hQ c).obj (op m)) :
    firstBlockWeakChain W U hU x.val.1 =
      restrictWeakChain U x.val.2 (restrictInnerWeakChain W (clampToOne n) U Q hU hQ c) :=
  congrArg (restrictInnerWeakChain W (clampToOne n) U Q hU hQ) x.property

private def firstTermPullbackPushout (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {m d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d))
    (x : (firstTermPullback W U hU Q hQ c).obj (op m)) (b : m ⟶ ⦋1⦌) :
    (firstTermPullback W U hU Q hQ c).obj (op m) := by
  let pad := restrictInnerWeakChain W (clampToOne n) U Q hU hQ c
  let e := firstTermPadProperty W U hU Q hQ c x
  refine ⟨(changeFirstBlock W U hU x.val.1 pad x.val.2 b e, pushToLast x.val.2 b), ?_⟩
  let P := restrictInnerWeakChain W (firstTwoVertices n) Q U hQ hU (m := m.len) (k := k)
  change P (changeFirstBlock W U hU x.val.1 pad x.val.2 b e) =
    restrictWeakChain Q (pushToLast x.val.2 b) c
  refine (changeFirstBlock_firstProjection W U hU _ Q hQ
    (firstTwoVertices_firstBlock n) x.val.1 pad x.val.2 b e).trans ?_
  change restrictInnerWeakChain W (firstTwoVertices n ≫ clampToOne n) Q Q hQ hQ
    (restrictWeakChain Q (pushToLast x.val.2 b) c) = _
  rw [firstTwoClamp]
  rfl


set_option maxHeartbeats 600000 in
private theorem firstTermPullbackPushout_naturality (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {l m d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d))
    (x : (firstTermPullback W U hU Q hQ c).obj (op m))
    (b : m ⟶ ⦋1⦌) (g : l ⟶ m) :
    (firstTermPullback W U hU Q hQ c).map g.op
        (firstTermPullbackPushout W U hU Q hQ c x b) =
      firstTermPullbackPushout W U hU Q hQ c
        ((firstTermPullback W U hU Q hQ c).map g.op x) (g ≫ b) := by
  let pad : ComposableArrows (wS U d.len) k :=
    restrictInnerWeakChain W (clampToOne n) U Q hU hQ c
  let x' := (firstTermPullback W U hU Q hQ c).map g.op x
  have e := changeFirstBlock_restrict W U hU x.val.1 pad x.val.2 b
    (firstTermPadProperty W U hU Q hQ c x) g (firstTermPadProperty W U hU Q hQ c x')
  exact Subtype.ext (Prod.ext e (pushToLast_natural g x.val.2 b))

/-- The pushout contraction retains the simplex operator as its second coordinate. -/
private def firstTermPullbackCylinder (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d)) :
    firstTermPullback W U hU Q hQ c ⊗ Δ[1] ⟶ firstTermPullback W U hU Q hQ c where
  app _ := ↾fun z => firstTermPullbackPushout W U hU Q hQ c z.1 (SSet.stdSimplex.objEquiv z.2)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro z
    exact (firstTermPullbackPushout_naturality W U hU Q hQ c z.1
      (SSet.stdSimplex.objEquiv z.2) f.unop).symm

private theorem firstTermPullbackCylinder_zero (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d)) :
    SSet.ι₀ ≫ firstTermPullbackCylinder W U hU Q hQ c = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  apply Prod.ext
  · exact changeFirstBlock_zero W U hU _ _ _ _
  · exact pushToLast_zero z.val.2

private theorem intervalOne_cases (p : Ar 1) :
    p = diagonal 0 ∨ p = row 1 ∨ p = diagonal 1 := by
  rcases p with ⟨⟨i,j⟩, h⟩
  fin_cases i <;> fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · contradiction
  · exact Or.inr (Or.inr rfl)

private theorem firstRestriction_eq_zero (W : WaldhausenStructure C) {n : ℕ}
    (A : S W (n + 1)) (h : A.obj.obj (row 1) = W.zero) :
    (restrict W (firstTwoVertices n)).obj A = zeroFlag W 1 := by
  apply allZeroFlag
  intro p
  rcases intervalOne_cases p with hp | hp | hp
  · subst p
    exact A.property.1 0
  · subst p
    exact h
  · subst p
    exact A.property.1 1

private theorem zeroFirstChain (W : WaldhausenStructure C) {n m k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    (x : ComposableArrows (wS U m) k)
    (h : ∀ j p, ((x.obj j).obj.obj.obj p).obj.obj (row 1) = W.zero) :
    restrictInnerWeakChain W (firstTwoVertices n) Q U hQ hU x =
      (Functor.const _).obj (⟨zeroFlag Q m⟩ : wS Q m) := by
  apply zeroWeakChain
  intro j
  apply allZeroFlag
  intro p
  change (restrict W (firstTwoVertices n)).obj ((x.obj j).obj.obj.obj p) = Q.zero
  rw [hQ.1]
  exact firstRestriction_eq_zero W _ (h j p)

private theorem constantRestrictionChain_zero {D : Type u} [SmallCategory D]
    (Q : WaldhausenStructure D) {m d : SimplexCategory} {k : ℕ}
    (c : ComposableArrows (wS Q d.len) k) (i : Fin (d.len + 1)) :
    restrictWeakChain Q (m.const d i) c =
      (Functor.const _).obj (⟨zeroFlag Q m.len⟩ : wS Q m.len) := by
  apply zeroWeakChain
  intro j
  exact constantRestriction_zero Q i (c.obj j).obj

private theorem leftmostRepeat_zero (W : WaldhausenStructure C) {n : ℕ}
    (A : S W n) :
    ((restrict W (repeatFirstVertex n)).obj A).obj.obj (row 1) = W.zero :=
  A.property.1 0

private def firstTermTail (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    (T : WaldhausenStructure (S W n)) (hT : IsRelativeStructure W n T)
    {d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d)) :
    firstTermPullback W U hU Q hQ c ⟶ horizontalSlice T k :=
  inverseImageProjection _ c ≫ restrictionSliceMap W (tailVertices n) T U hT hU k

private def firstTermTailSection (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    (T : WaldhausenStructure (S W n)) (hT : IsRelativeStructure W n T)
    {d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d)) :
    horizontalSlice T k ⟶ firstTermPullback W U hU Q hQ c where
  app m := ↾fun z => ⟨(restrictInnerWeakChain W (repeatFirstVertex n) U T hU hT z,
    m.unop.const d (Fin.last d.len)), by
      exact (zeroFirstChain W U hU Q hQ
        (restrictInnerWeakChain W (repeatFirstVertex n) U T hU hT z)
        (fun j p => leftmostRepeat_zero W _)).trans
          (constantRestrictionChain_zero Q c (Fin.last d.len)).symm⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    rfl

private theorem firstTermTailSection_right (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    (T : WaldhausenStructure (S W n)) (hT : IsRelativeStructure W n T)
    {d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d)) :
    firstTermTailSection W U hU Q hQ T hT c ≫ firstTermTail W U hU Q hQ T hT c = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  change restrictInnerWeakChain W (tailVertices n ≫ repeatFirstVertex n) T T hT hT x = x
  rw [tail_repeatFirst]
  rfl

private theorem trimZeroChoice_source (W : WaldhausenStructure C) {n : ℕ}
    (A : S W (n + 1)) (h : A.obj.obj (row 1) = W.zero) (t : Fin 2) :
    (trimZeroChoice W A h t).1.obj.obj (row 1) = W.zero := by
  by_cases ht : t = 0
  · rw [trimZeroChoice, ite_eq_left ht]
    exact h
  · rw [trimZeroChoice, ite_eq_right ht]
    exact A.property.1 1

private abbrev lastOperator {m d : SimplexCategory} : m ⟶ d :=
  m.const d (Fin.last d.len)

private theorem firstTermLast_zeroSource (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {m d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d))
    (x : (firstTermPullback W U hU Q hQ c).obj (op m)) :
    ∀ j p, ((((firstTermPullbackPushout W U hU Q hQ c x
      (m.const ⦋1⦌ 1)).val.1.obj j).obj.obj.obj p).obj.obj (row 1)) = W.zero :=
  changeFirstBlock_last_hasZeroSource W U hU x.val.1
    (restrictInnerWeakChain W (clampToOne n) U Q hU hQ c) x.val.2
    (firstTermPadProperty W U hU Q hQ c x)

private def trimFirstTerm (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {m d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d))
    (x : (firstTermPullback W U hU Q hQ c).obj (op m)) (b : m ⟶ ⦋1⦌) :
    (firstTermPullback W U hU Q hQ c).obj (op m) := by
  let y := (firstTermPullbackPushout W U hU Q hQ c x (m.const ⦋1⦌ 1)).val.1
  let hy := firstTermLast_zeroSource W U hU Q hQ c x
  let z := trimZeroSourceChain W U hU y hy b
  refine ⟨(z, lastOperator), ?_⟩
  exact (zeroFirstChain W U hU Q hQ z (fun j p => trimZeroChoice_source W
    ((y.obj j).obj.obj.obj p) (hy j p) (b.toOrderHom p.val.2))).trans
      (constantRestrictionChain_zero Q c (Fin.last d.len)).symm

private theorem firstTermLast_naturality (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {l m d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d))
    (x : (firstTermPullback W U hU Q hQ c).obj (op m)) (g : l ⟶ m) :
    restrictWeakChain U g (firstTermPullbackPushout W U hU Q hQ c x
      (m.const ⦋1⦌ 1)).val.1 =
    (firstTermPullbackPushout W U hU Q hQ c
      ((firstTermPullback W U hU Q hQ c).map g.op x) (l.const ⦋1⦌ 1)).val.1 :=
  congrArg (fun z => z.val.1)
    (firstTermPullbackPushout_naturality W U hU Q hQ c x (m.const ⦋1⦌ 1) g)

private theorem trimZeroSourceChain_congr (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    {m : SimplexCategory} {x y : ComposableArrows (wS U m.len) k} (e : x = y)
    (hx : ∀ j p, ((x.obj j).obj.obj.obj p).obj.obj (row 1) = W.zero)
    (hy : ∀ j p, ((y.obj j).obj.obj.obj p).obj.obj (row 1) = W.zero)
    (b : m ⟶ ⦋1⦌) :
    trimZeroSourceChain W U hU x hx b = trimZeroSourceChain W U hU y hy b := by
  subst y
  rfl

set_option maxHeartbeats 600000 in
private theorem trimFirstTerm_naturality (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {l m d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d))
    (x : (firstTermPullback W U hU Q hQ c).obj (op m))
    (b : m ⟶ ⦋1⦌) (g : l ⟶ m) :
    (firstTermPullback W U hU Q hQ c).map g.op (trimFirstTerm W U hU Q hQ c x b) =
      trimFirstTerm W U hU Q hQ c ((firstTermPullback W U hU Q hQ c).map g.op x) (g ≫ b) := by
  let y : ComposableArrows (wS U m.len) k :=
    (firstTermPullbackPushout W U hU Q hQ c x (m.const ⦋1⦌ 1)).val.1
  let x' := (firstTermPullback W U hU Q hQ c).map g.op x
  let hy := firstTermLast_zeroSource W U hU Q hQ c x
  have e := (trimZeroSourceChain_restrict W U hU y hy b g).trans
    (trimZeroSourceChain_congr W U hU (firstTermLast_naturality W U hU Q hQ c x g)
      (fun j p => hy j (arMap g p)) (firstTermLast_zeroSource W U hU Q hQ c x') (g ≫ b))
  exact Subtype.ext (Prod.ext e rfl)

private def trimFirstTermCylinder (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d)) :
    firstTermPullback W U hU Q hQ c ⊗ Δ[1] ⟶ firstTermPullback W U hU Q hQ c where
  app _ := ↾fun z => trimFirstTerm W U hU Q hQ c z.1 (SSet.stdSimplex.objEquiv z.2)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro z
    exact (trimFirstTerm_naturality W U hU Q hQ c z.1 (SSet.stdSimplex.objEquiv z.2) f.unop).symm

private theorem trimFirstTermCylinder_zero (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d)) :
    SSet.ι₀ ≫ trimFirstTermCylinder W U hU Q hQ c =
      SSet.ι₁ ≫ firstTermPullbackCylinder W U hU Q hQ c := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  apply Prod.ext
  · exact trimZeroSourceChain_zero W U hU _ _
  · exact (pushToLast_one z.val.2).symm

private theorem repeatTail_chain (W : WaldhausenStructure C) {n m k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (T : WaldhausenStructure (S W n)) (hT : IsRelativeStructure W n T)
    (y : ComposableArrows (wS U m) k) :
    restrictInnerWeakChain W (skipFirstOp n) U U hU hU y =
      restrictInnerWeakChain W (repeatFirstVertex n) U T hU hT
        (restrictInnerWeakChain W (tailVertices n) T U hT hU y) :=
  congrArg (fun α : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ => restrictInnerWeakChain W α U U hU hU y)
    (repeatFirst_tail n).symm

private theorem firstTermPullbackPushout_tail (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    (T : WaldhausenStructure (S W n)) (hT : IsRelativeStructure W n T)
    {m d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d))
    (z : (firstTermPullback W U hU Q hQ c).obj (op m)) (b : m ⟶ ⦋1⦌) :
    restrictInnerWeakChain W (tailVertices n) T U hT hU
        (firstTermPullbackPushout W U hU Q hQ c z b).val.1 =
      restrictInnerWeakChain W (tailVertices n) T U hT hU z.val.1 :=
  changeFirstBlock_tailProjection W U hU T hT Q hQ z.val.1 c z.val.2 b
    (firstTermPadProperty W U hU Q hQ c z)

set_option maxHeartbeats 800000 in
private theorem trimFirstTerm_one_value (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    (T : WaldhausenStructure (S W n)) (hT : IsRelativeStructure W n T)
    {m d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d))
    (z : (firstTermPullback W U hU Q hQ c).obj (op m)) :
    (trimFirstTerm W U hU Q hQ c z (m.const ⦋1⦌ 1)).val.1 =
      restrictInnerWeakChain W (repeatFirstVertex n) U T hU hT
        (restrictInnerWeakChain W (tailVertices n) T U hT hU z.val.1) := by
  let y : ComposableArrows (wS U m.len) k :=
    (firstTermPullbackPushout W U hU Q hQ c z (m.const ⦋1⦌ 1)).val.1
  have htail := firstTermPullbackPushout_tail W U hU Q hQ T hT c z (m.const ⦋1⦌ 1)
  calc
    _ = restrictInnerWeakChain W (skipFirstOp n) U U hU hU y :=
      trimZeroSourceChain_one W U hU y (firstTermLast_zeroSource W U hU Q hQ c z)
    _ = restrictInnerWeakChain W (repeatFirstVertex n) U T hU hT
          (restrictInnerWeakChain W (tailVertices n) T U hT hU y) :=
      repeatTail_chain W U hU T hT y
    _ = _ := congrArg (fun v : ComposableArrows (wS T m.len) k =>
      restrictInnerWeakChain W (repeatFirstVertex n) U T hU hT v) htail

private theorem trimFirstTermCylinder_one (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    (T : WaldhausenStructure (S W n)) (hT : IsRelativeStructure W n T)
    {d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d)) :
    SSet.ι₁ ≫ trimFirstTermCylinder W U hU Q hQ c =
      firstTermTail W U hU Q hQ T hT c ≫ firstTermTailSection W U hU Q hQ T hT c := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  exact Subtype.ext (Prod.ext (trimFirstTerm_one_value W U hU Q hQ T hT c z) rfl)

open TopologyModelSpec (IsWeakEquivalence bisimplicialDiagonal bisimplicialRealization BisimplicialSet)
open KTheoryFoundations.Topology (simplicialCylinderHomotopy bisimplicialWeakEquivalence simplexwiseWeakEquivalence)

open private weakEquivalence_of_homotopyInverse weak_iso weak_comp weak_cancel_right weak_cancel_left
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private abbrev RealizesWeakly {X Y : SSet.{u}} (f : X ⟶ Y) :=
  IsWeakEquivalence (realization.map f).hom

private theorem weak_of_simplicial_retraction {X Y : SSet.{u}} (r : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ r = 𝟙 Y)
    (H : (realization.map (𝟙 X)).hom.Homotopic (realization.map (r ≫ s)).hom) :
    RealizesWeakly r := by
  apply weakEquivalence_of_homotopyInverse
  refine ⟨(realization.map s).hom, ?_, ?_⟩
  · rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp] at H
    exact H.symm
  · have e := congrArg realization.map hs
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at e
    rw [show (realization.map r).hom.comp (realization.map s).hom =
      ContinuousMap.id (realization.obj Y) from congrArg TopCat.Hom.hom e]

private theorem firstTermTail_weak (W : WaldhausenStructure C) {n k : ℕ}
    (U : WaldhausenStructure (S W (n + 1))) (hU : IsRelativeStructure W (n + 1) U)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    (T : WaldhausenStructure (S W n)) (hT : IsRelativeStructure W n T)
    {d : SimplexCategory} (c : (horizontalSlice Q k).obj (op d)) :
    RealizesWeakly (firstTermTail W U hU Q hQ T hT c) := by
  refine weak_of_simplicial_retraction _ _ (firstTermTailSection_right W U hU Q hQ T hT c) ?_
  exact (simplicialCylinderHomotopy (firstTermPullbackCylinder W U hU Q hQ c)
    (firstTermPullbackCylinder_zero W U hU Q hQ c) rfl).trans
    (simplicialCylinderHomotopy (trimFirstTermCylinder W U hU Q hQ c)
      (trimFirstTermCylinder_zero W U hU Q hQ c)
      (trimFirstTermCylinder_one W U hU Q hQ T hT c))

private def simplexProductContraction (T : SSet.{u}) (d : SimplexCategory) :
    (T ⊗ SSet.stdSimplex.obj d) ⊗ Δ[1] ⟶ T ⊗ SSet.stdSimplex.obj d where
  app _ := ↾fun z => (z.1.1, SSet.stdSimplex.objEquiv.symm
    (pushToLast (SSet.stdSimplex.objEquiv z.1.2) (SSet.stdSimplex.objEquiv z.2)))
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Prod.ext rfl
    exact congrArg SSet.stdSimplex.objEquiv.symm
      (pushToLast_natural f.unop (SSet.stdSimplex.objEquiv z.1.2) (SSet.stdSimplex.objEquiv z.2)).symm

private theorem simplexProductProjection_weak (T : SSet.{u}) (d : SimplexCategory) :
    RealizesWeakly (fst T (SSet.stdSimplex.obj d)) := by
  let v : (SSet.stdSimplex.obj d).obj (op ⦋0⦌) :=
    SSet.stdSimplex.objEquiv.symm lastOperator
  let s : T ⟶ T ⊗ SSet.stdSimplex.obj d := lift (𝟙 T) (SSet.const v)
  apply weak_of_simplicial_retraction _ s (by simp [s])
  apply simplicialCylinderHomotopy (simplexProductContraction T d)
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    exact Prod.ext rfl ((congrArg SSet.stdSimplex.objEquiv.symm
      (pushToLast_zero (SSet.stdSimplex.objEquiv z.2))).trans
        (SSet.stdSimplex.objEquiv.symm_apply_apply _))
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    exact Prod.ext rfl (congrArg SSet.stdSimplex.objEquiv.symm
      (pushToLast_one (SSet.stdSimplex.objEquiv z.2)))

private def inverseImageProductIso {B T : SSet.{u}} {d : SimplexCategory}
    (c : B.obj (op d)) :
    inverseImageOfSimplex (fst B T) c ≅ T ⊗ SSet.stdSimplex.obj d :=
  NatIso.ofComponents
    (fun m => Equiv.toIso
      { toFun := fun z => (z.val.1.2, SSet.stdSimplex.objEquiv.symm z.val.2)
        invFun := fun z => ⟨((B.map (SSet.stdSimplex.objEquiv z.2).op c, z.1),
          SSet.stdSimplex.objEquiv z.2), rfl⟩
        left_inv := fun z => Subtype.ext (Prod.ext
          (Prod.ext (by dsimp; rw [Equiv.apply_symm_apply]; exact z.property.symm) rfl)
          (SSet.stdSimplex.objEquiv.apply_symm_apply _))
        right_inv := fun z => Prod.ext rfl (SSet.stdSimplex.objEquiv.symm_apply_apply _) })
    (by
      intro m l g
      apply ConcreteCategory.hom_ext
      intro z
      rfl)

private theorem inverseImageProductTail_weak {B T : SSet.{u}} {d : SimplexCategory}
    (c : B.obj (op d)) :
    RealizesWeakly (inverseImageProjection (fst B T) c ≫ snd B T) := by
  let e : inverseImageOfSimplex (fst B T) c ≅ T ⊗ SSet.stdSimplex.obj d :=
    inverseImageProductIso c
  change RealizesWeakly (e.hom ≫ fst T (SSet.stdSimplex.obj d))
  exact weak_comp (weak_iso e) (simplexProductProjection_weak T d)

private def inverseImagePairing {X B T : SSet.{u}} (p : X ⟶ B) (q : X ⟶ T)
    {d : SimplexCategory} (c : B.obj (op d)) :
    inverseImageOfSimplex p c ⟶ inverseImageOfSimplex (fst B T) c where
  app m := ↾fun z => ⟨(((lift p q).app m z.val.1), z.val.2), z.property⟩
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    intro z
    have e := ConcreteCategory.congr_hom ((lift p q).naturality g) z.val.1
    exact Subtype.ext (Prod.ext e rfl)

private theorem weak_pairing_of_simplex_tails {X B T : SSet.{u}} (p : X ⟶ B) (q : X ⟶ T)
    (h : ∀ n : ℕ, ∀ c : B.obj (op ⦋n⦌), RealizesWeakly (inverseImageProjection p c ≫ q)) :
    RealizesWeakly (lift p q) := by
  let w : lift p q ≫ fst B T = p := lift_fst _ _
  apply simplexwiseWeakEquivalence (lift p q) w
  intro n simplex
  let c := SSet.yonedaEquiv simplex
  have ec : SSet.yonedaEquiv.symm c = simplex := SSet.yonedaEquiv.symm_apply_apply simplex
  have hc (c : B.obj (op ⦋n⦌)) :
      RealizesWeakly (TopologyBisimplicialSpec.simplexPullbackMap
        (lift p q) w (SSet.yonedaEquiv.symm c)) := by
    let e := (inverseImageIsPullback p c).isoPullback
    let e' := (inverseImageIsPullback (fst B T) c).isoPullback
    let f := TopologyBisimplicialSpec.simplexPullbackMap (lift p q) w (SSet.yonedaEquiv.symm c)
    have eq : e.hom ≫ f = inverseImagePairing p q c ≫ e'.hom := by
      apply pullback.hom_ext
      · simp only [Category.assoc, f, TopologyBisimplicialSpec.simplexPullbackMap,
          pullback.lift_fst, e, e', IsPullback.isoPullback_hom_fst,
          IsPullback.isoPullback_hom_fst_assoc]
        rfl
      · simp only [Category.assoc, f, TopologyBisimplicialSpec.simplexPullbackMap,
          pullback.lift_snd, e, e', IsPullback.isoPullback_hom_snd,
          Category.comp_id]
        rfl
    have hw : RealizesWeakly (inverseImagePairing p q c) :=
      weak_cancel_right (inverseImageProductTail_weak c)
        (show RealizesWeakly (inverseImageProjection p c ≫ q) from h n c)
    exact weak_cancel_left (weak_iso e) (eq.symm ▸ weak_comp hw (weak_iso e'))
  rw [← ec]
  exact hc c

private theorem diagonal_lift {X Y Z : BisimplicialSet.{u}} (p : X ⟶ Y) (q : X ⟶ Z) :
    bisimplicialDiagonal.map (lift p q) =
      lift (bisimplicialDiagonal.map p) (bisimplicialDiagonal.map q) := rfl

private theorem horizontalSlice_lift {X Y Z : BisimplicialSet.{u}}
    (p : X ⟶ Y) (q : X ⟶ Z) (k : SimplexCategoryᵒᵖ) :
    (rows.map (transpose.map (lift p q))).app k =
      lift ((rows.map (transpose.map p)).app k) ((rows.map (transpose.map q)).app k) := rfl

private theorem diagonalPairing_weak {X Y Z : BisimplicialSet.{u}}
    (p : X ⟶ Y) (q : X ⟶ Z)
    (h : ∀ k, RealizesWeakly
      (lift ((rows.map (transpose.map p)).app k) ((rows.map (transpose.map q)).app k))) :
    RealizesWeakly (lift (bisimplicialDiagonal.map p) (bisimplicialDiagonal.map q)) := by
  rw [← diagonal_lift]
  apply bisimplicialWeakEquivalence (lift p q)
  right
  intro k
  change RealizesWeakly ((rows.map (transpose.map (lift p q))).app k)
  rw [horizontalSlice_lift]
  exact h k

set_option maxHeartbeats 800000 in
theorem firstTailWeakEquivalence : FlagFirstTailSpec.FirstTailWeakEquivalence.{u} := by
  intro C inst W n U Q T hU hQ hT
  let hF : Exact U Q (firstFlagFunctor W n) := restrictS_exact W (firstTwoVertices n) U Q hU hQ
  let hG : Exact U T (tailFlagFunctor W n) := restrictS_exact W (tailVertices n) U T hU hT
  let F : doubleNerve U ⟶ doubleNerve Q := exactDoubleNerve U Q (firstFlagFunctor W n)
    hF (FlagFirstTailSpec.restriction_zero W (firstTwoVertices n) hU hQ)
  let G : doubleNerve U ⟶ doubleNerve T := exactDoubleNerve U T (tailFlagFunctor W n)
    hG (FlagFirstTailSpec.restriction_zero W (tailVertices n) hU hT)
  refine ⟨hF, hG, diagonalPairing_weak F G ?_⟩
  intro k
  let p : horizontalSlice U k.unop.len ⟶ horizontalSlice Q k.unop.len :=
    restrictionSliceMap W (firstTwoVertices n) Q U hQ hU k.unop.len
  let q : horizontalSlice U k.unop.len ⟶ horizontalSlice T k.unop.len :=
    restrictionSliceMap W (tailVertices n) T U hT hU k.unop.len
  have w : RealizesWeakly (lift p q) := weak_pairing_of_simplex_tails p q
    (fun d c => firstTermTail_weak W U hU Q hQ T hT c)
  exact w

end SimplicialContraction

section Evaluation

open TopologyModelSpec (bisimplicialDiagonal BisimplicialSet realization)
open private lengthOneFlag from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.SConstruction
open private weak_iso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private theorem evalOne_zeroEntry (W : WaldhausenStructure C) (A : S W 1)
    (p : Ar 1) (h : p ≠ row 1) : IsZero (A.obj.obj p) := by
  rcases intervalOne_cases p with e | e | e
  · subst p
    exact diagonalIsZero A 0
  · exact (h e).elim
  · subst p
    exact diagonalIsZero A 1

private theorem evalOne_obj_injective (W : WaldhausenStructure C) :
    Function.Injective (evalOne W).obj := by
  classical
  intro A B e
  apply ObjectProperty.FullSubcategory.ext
  have h (p : Ar 1) : A.obj.obj p = B.obj.obj p := by
    rcases intervalOne_cases p with hp | hp | hp
    · subst p
      exact (A.property.1 0).trans (B.property.1 0).symm
    · subst p
      exact e
    · subst p
      exact (A.property.1 1).trans (B.property.1 1).symm
  refine CategoryTheory.Functor.ext h ?_
  intro p q f
  by_cases hp : p = row 1
  · by_cases hq : q = row 1
    · subst p
      subst q
      rw [show f = 𝟙 _ from Subsingleton.elim _ _, A.obj.map_id, B.obj.map_id]
      simp
    · exact (evalOne_zeroEntry W A q hq).eq_of_tgt _ _
  · exact (evalOne_zeroEntry W A p hp).eq_of_src _ _

private theorem evalOne_obj_surjective (W : WaldhausenStructure C) :
    Function.Surjective (evalOne W).obj := by
  intro X
  let A := lengthOneFlag W X
  let Q := FlagQuotients.choose A
  let p : Ar 1 := row 1
  have hn : p.val.1 ≠ p.val.2 := by decide
  have hp : IsPushout (A.obj.map (homOfLE p.property)) (W.zeroIsZero.from_ _)
      (𝟙 X) (W.zeroIsZero.to_ X) := by
    change IsPushout (W.zeroIsZero.to_ X) (W.zeroIsZero.from_ W.zero)
      (𝟙 X) (W.zeroIsZero.to_ X)
    rw [show W.zeroIsZero.from_ W.zero = 𝟙 W.zero from W.zeroIsZero.eq_of_src _ _]
    exact IsPushout.of_id_snd
  exact ⟨(Q.replace p hn X (𝟙 X) hp).extend, Q.replace_entry p hn X _ hp⟩

private theorem evalOne_isIso (W : WaldhausenStructure C) : (evalOne W).IsIso :=
  ⟨(evalOneFullyFaithful W).faithful, (evalOneFullyFaithful W).full,
    evalOne_obj_injective W, evalOne_obj_surjective W⟩

private theorem evalOne_reflects_weakEquivalence (W : WaldhausenStructure C)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {A B : S W 1} (f : A ⟶ B) (h : W.weakEquivalences ((evalOne W).map f)) :
    Q.weakEquivalences f := by
  rw [hQ.2.2]
  intro p
  classical
  by_cases hp : p = row 1
  · exact hp.symm ▸ h
  · exact W.isomorphisms_le_weakEquivalences _
      ((evalOne_zeroEntry W A p hp).isIso (evalOne_zeroEntry W B p hp) _)

private theorem evalOne_reflects_cofibration (W : WaldhausenStructure C)
    (Q : WaldhausenStructure (S W 1)) (hQ : IsRelativeStructure W 1 Q)
    {A B : S W 1} (f : A ⟶ B) (h : W.cofibrations ((evalOne W).map f)) :
    Q.cofibrations f := by
  rw [hQ.2.1]
  have hz : IsIso (f.hom.app (row 0)) :=
    (diagonalIsZero A 0).isIso (diagonalIsZero B 0) _
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j
    · exact W.isomorphisms_le_cofibrations _ hz
    · exact h
  · intro i j hij
    have hlt : i.val < j.val := hij
    have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
    have hj : j = 1 := Fin.ext (by change j.val = 1; omega)
    subst i
    subst j
    let sq : CommSq _ (f.hom.app (row 0)) (f.hom.app (row 1)) _ :=
      RelativeCofibrationSpec.horizontalSquare f (Fin.zero_le 0) hij.le
    exact relative_of_left_isIso W sq (h := h) (a := f.hom.app (row 0))

private theorem exactDoubleNerve_of_eq_id (W : WaldhausenStructure C)
    {F : C ⥤ C} (hF : Exact W W F) (h0 : F.obj W.zero = W.zero) (e : F = 𝟭 C) :
    exactDoubleNerve W W F hF h0 = 𝟙 (doubleNerve W) := by
  subst F
  exact exactDoubleNerve_id W

theorem evalOneWeakEquivalence : FlagFirstTailSpec.EvalOneWeakEquivalence.{u} := by
  intro C inst W Q hQ
  let F := evalOne W
  let _ : F.IsIso := evalOne_isIso W
  let G := F.strictInv
  have hF : Exact Q W F := evalS_exact W 1 Q hQ (row 1)
  have hF0 : F.obj Q.zero = W.zero := FlagFirstTailSpec.evalOne_zero W hQ
  have hGF : G ⋙ F = 𝟭 C := F.asIsomorphism.counit_eq
  have hFG : F ⋙ G = 𝟭 (S W 1) := F.asIsomorphism.unit_eq.symm
  have hG0 : G.obj W.zero = Q.zero := F.bijective_obj.injective
    ((CategoryTheory.Functor.congr_obj hGF W.zero).trans hF0.symm)
  have hGFexact : Exact W W (G ⋙ F) := hGF.symm ▸ exactIdentity W
  have hG : Exact W Q G := by
    refine ⟨hG0.symm ▸ Q.zeroIsZero, ?_, ?_, ?_⟩
    · intro A B f hf
      exact evalOne_reflects_cofibration W Q hQ _ (hGFexact.2.1 f hf)
    · intro A B f hf
      exact evalOne_reflects_weakEquivalence W Q hQ _ (hGFexact.2.2.1 f hf)
    · intro A B X P i f j k hi hp
      exact IsPushout.of_map_of_faithful F (hGFexact.2.2.2 hi hp)
  let e : doubleNerve Q ≅ doubleNerve W :=
    { hom := exactDoubleNerve Q W F hF hF0
      inv := exactDoubleNerve W Q G hG hG0
      hom_inv_id := (exactDoubleNerve_comp hF hG hF0 hG0).symm.trans
        (exactDoubleNerve_of_eq_id Q _ _ hFG)
      inv_hom_id := (exactDoubleNerve_comp hG hF hG0 hF0).symm.trans
        (exactDoubleNerve_of_eq_id W _ _ hGF) }
  exact ⟨hF, weak_iso (bisimplicialDiagonal.mapIso e)⟩

end Evaluation

end KTheoryFoundations.Waldhausen
