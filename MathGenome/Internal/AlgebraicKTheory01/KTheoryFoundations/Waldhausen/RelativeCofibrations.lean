import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.RelativeCofibrations
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.SConstruction
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.Data.Fintype.Option

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace KTheoryFoundations.Waldhausen

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false


abbrev relativeCofibrations := @RelativeCofibrationSpec.cofibrations
abbrev evalS := @RelativeCofibrationSpec.eval
abbrev evalSArrow := @RelativeCofibrationSpec.evalArrow

variable {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} {n : ℕ}

private theorem cofibration_of_iso {A B : C} (f : A ⟶ B) [IsIso f] :
    W.cofibrations f :=
  W.isomorphisms_le_cofibrations _ (MorphismProperty.isomorphisms.infer_property _)

private theorem cofibration_from_isZero {A B : C} (hA : IsZero A) (f : A ⟶ B) :
    W.cofibrations f := by
  let e := hA.iso W.zeroIsZero
  rw [show f = e.hom ≫ W.zeroIsZero.to_ B from hA.eq_of_src _ _]
  exact W.cofibrations.comp_mem _ _ (cofibration_of_iso _) (W.cofibration_from_zero _ _)

private theorem exists_pushout {A B X : C} {f : A ⟶ B} (hf : W.cofibrations f)
    (g : A ⟶ X) : ∃ (P : C) (j : B ⟶ P) (k : X ⟶ P), IsPushout f g j k := by
  letI := W.hasPushout f g hf
  exact ⟨_, _, _, IsPushout.of_hasPushout f g⟩

private theorem relative_of_pushout {A B A' B' : C}
    {i : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'} {i' : A' ⟶ B'}
    (h : IsPushout i a b i') : IsRelativeCofibration W h.toCommSq := by
  refine ⟨_, _, _, h, ?_⟩
  rw [show h.desc b i' h.w = 𝟙 _ from h.hom_ext (by simp) (by simp)]
  exact W.cofibrations.id_mem _

private theorem relative_vert {A B A' B' A'' B'' : C}
    {i : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'} {i' : A' ⟶ B'}
    {a' : A' ⟶ A''} {b' : B' ⟶ B''} {i'' : A'' ⟶ B''}
    (h : CommSq i a b i') (h' : CommSq i' a' b' i'')
    (hi : W.cofibrations i) (hr : IsRelativeCofibration W h)
    (hr' : IsRelativeCofibration W h') :
    IsRelativeCofibration W (⟨by rw [reassoc_of% h.w, h'.w, Category.assoc]⟩ :
      CommSq i (a ≫ a') (b ≫ b') i'') := by
  obtain ⟨P, j, k, hp, hd⟩ := hr
  obtain ⟨Q, j', k', hq, hd'⟩ := hr'
  let d := hp.desc b i' h.w
  have hkd : k ≫ d = i' := hp.inr_desc _ _ _
  have hjd : j ≫ d = b := hp.inl_desc _ _ _
  obtain ⟨T, l, m, ht⟩ := exists_pushout (W.cofibration_of_isPushout hp hi) a'
  have hq' : IsPushout (k ≫ d) a' j' k' := hkd ▸ hq
  let e := ht.desc (d ≫ j') k' (by rw [← Category.assoc, hkd, hq.w])
  have hte : l ≫ e = d ≫ j' := ht.inl_desc _ _ _
  have hme : m ≫ e = k' := ht.inr_desc _ _ _
  have hqe : IsPushout d l j' e := by
    apply IsPushout.of_left (t := ht)
    · rw [hme]
      exact hq'
    · exact hte.symm
  refine ⟨T, j ≫ l, m, hp.paste_vert ht, ?_⟩
  let d' := hq.desc b' i'' h'.w
  have he : (hp.paste_vert ht).desc (b ≫ b') i'' (by rw [reassoc_of% h.w, h'.w, Category.assoc]) = e ≫ d' := by
    apply (hp.paste_vert ht).hom_ext
    · simp only [IsPushout.inl_desc, Category.assoc, reassoc_of% hte,
        reassoc_of% hjd, show j' ≫ d' = b' from hq.inl_desc _ _ _]
    · simp only [IsPushout.inr_desc, reassoc_of% hme, show k' ≫ d' = i'' from hq.inr_desc _ _ _]
  rw [he]
  exact W.cofibrations.comp_mem _ _ (W.cofibration_of_isPushout hqe hd) hd'

/-- Transport the relative condition through pushouts of both horizontal arrows. -/
private theorem relative_of_pushout_rows
    {A B A' B' X Y X' Y' : C}
    {i : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'} {i' : A' ⟶ B'}
    {s : X ⟶ Y} {x : X ⟶ X'} {y : Y ⟶ Y'} {s' : X' ⟶ Y'}
    {α : A ⟶ X} {β : B ⟶ Y} {α' : A' ⟶ X'} {β' : B' ⟶ Y'}
    (h : CommSq i a b i') (r : CommSq s x y s')
    (hA : IsPushout i α β s) (hB : IsPushout i' α' β' s')
    (ha : a ≫ α' = α ≫ x) (hb : b ≫ β' = β ≫ y)
    (hi : W.cofibrations i) (hr : IsRelativeCofibration W h) :
    IsRelativeCofibration W r := by
  obtain ⟨P, j, k, hp, hd⟩ := hr
  let d := hp.desc b i' h.w
  have hkd : k ≫ d = i' := hp.inr_desc _ _ _
  have hjd : j ≫ d = b := hp.inl_desc _ _ _
  obtain ⟨T, l, m, ht⟩ := exists_pushout (W.cofibration_of_isPushout hp hi) α'
  have hAj : i ≫ (j ≫ l) = α ≫ (x ≫ m) := by
    rw [← Category.assoc, hp.w, Category.assoc, ht.w, ← Category.assoc, ha, Category.assoc]
  let e := hA.desc (j ≫ l) (x ≫ m) hAj
  have hbe : β ≫ e = j ≫ l := hA.inl_desc _ _ _
  have hse : s ≫ e = x ≫ m := hA.inr_desc _ _ _
  have hT : IsPushout s x e m := by
    apply IsPushout.of_top (t := hA) _ hse
    rw [← ha, hbe]
    exact hp.paste_vert ht
  let g := ht.desc (d ≫ β') s' (by rw [← Category.assoc, hkd, hB.w])
  have hlg : l ≫ g = d ≫ β' := ht.inl_desc _ _ _
  have hmg : m ≫ g = s' := ht.inr_desc _ _ _
  have hPg : IsPushout d l β' g := by
    apply IsPushout.of_left (t := ht)
    · rw [hmg, hkd]
      exact hB
    · exact hlg.symm
  have heg : e ≫ g = y := by
    apply hA.hom_ext
    · rw [reassoc_of% hbe, hlg, reassoc_of% hjd, hb]
    · rw [reassoc_of% hse, hmg, r.w]
  refine ⟨T, e, m, hT, ?_⟩
  have eq : hT.desc y s' r.w = g := hT.hom_ext (by simp [heg]) (by simp [hmg])
  rw [eq]
  exact W.cofibration_of_isPushout hPg hd

private theorem row_quotient_pushout (A : S W n) {k i j : Fin (n + 1)}
    (h : k ≤ i) (l : i ≤ j) :
    IsPushout (A.obj.map (across (Fin.zero_le i) l))
      (projection A.obj (interval k i h))
      (projection A.obj (interval k j (h.trans l))) (A.obj.map (across h l)) := by
  have hi := entryPushout A (interval k i h)
  have hj := entryPushout A (interval k j (h.trans l))
  have e : A.obj.map (across (Fin.zero_le k) (h.trans l)) =
      A.obj.map (across (Fin.zero_le k) h) ≫ A.obj.map (across (Fin.zero_le i) l) :=
    A.obj.map_comp _ _
  change IsPushout (A.obj.map (across (Fin.zero_le k) (h.trans l))) _ _ _ at hj
  rw [e, show W.zeroIsZero.to_ (A.obj.obj (interval k j (h.trans l))) =
    W.zeroIsZero.to_ (A.obj.obj (interval k i h)) ≫ A.obj.map (across h l) from
    W.zeroIsZero.eq_of_src _ _] at hj
  exact hj.of_left (projection_naturality A.obj (across h l)) hi

private theorem relative_firstRow {A B : S W n} {f : A ⟶ B}
    (hf : relativeCofibrations W n f) (i j : Fin (n + 1)) (h : i ≤ j) :
    IsRelativeCofibration W (RelativeCofibrationSpec.horizontalSquare f (Fin.zero_le i) h) := by
  rcases h.eq_or_lt with rfl | h'
  · haveI : IsIso (A.obj.map (across (Fin.zero_le i) (le_rfl : i ≤ i))) :=
      inferInstanceAs (IsIso (A.obj.map (𝟙 (row i))))
    haveI : IsIso (B.obj.map (across (Fin.zero_le i) (le_rfl : i ≤ i))) :=
      inferInstanceAs (IsIso (B.obj.map (𝟙 (row i))))
    exact relative_of_pushout (IsPushout.of_horiz_isIso
      (RelativeCofibrationSpec.horizontalSquare f (Fin.zero_le i) le_rfl))
  · exact hf.2 i j h'

private theorem relative_shifted {A B : S W n} {f : A ⟶ B}
    (hf : relativeCofibrations W n f) {k i j : Fin (n + 1)} (h : k ≤ i) (l : i ≤ j) :
    IsRelativeCofibration W (RelativeCofibrationSpec.horizontalSquare f h l) :=
  relative_of_pushout_rows (RelativeCofibrationSpec.horizontalSquare f (Fin.zero_le i) l)
    (RelativeCofibrationSpec.horizontalSquare f h l) (row_quotient_pushout A h l) (row_quotient_pushout B h l)
    (f.hom.naturality _).symm (f.hom.naturality _).symm
    (A.property.2.1 0 i j (Fin.zero_le i) l) (relative_firstRow hf i j l)

theorem relativeOnSubquotients : RelativeCofibrationSpec.RelativeOnSubquotients := by
  intro C _ W n A B f hf
  refine ⟨?_, fun _ _ _ h l => relative_shifted hf h l⟩
  rintro ⟨⟨k, j⟩, h⟩
  obtain ⟨T, a, b, hT, hd⟩ := relative_shifted hf (le_rfl : k ≤ k) h
  haveI : IsIso (f.hom.app (diagonal k)) :=
    (diagonalIsZero A k).isIso (diagonalIsZero B k) _
  haveI : IsIso a := hT.isIso_inl_of_isIso inferInstance
  rw [← hT.inl_desc _ _ (RelativeCofibrationSpec.horizontalSquare f (le_rfl : k ≤ k) h).w]
  exact W.cofibrations.comp_mem _ _ (cofibration_of_iso _) hd

private theorem relative_isIso {A B : S W n} (f : A ⟶ B) [IsIso f] :
    relativeCofibrations W n f := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · change W.cofibrations ((evalS W (row j)).map f)
    exact cofibration_of_iso _
  · letI : IsIso (f.hom.app (row i)) := inferInstanceAs (IsIso ((evalS W (row i)).map f))
    letI : IsIso (f.hom.app (row j)) := inferInstanceAs (IsIso ((evalS W (row j)).map f))
    exact relative_of_pushout (IsPushout.of_vert_isIso (RelativeCofibrationSpec.horizontalSquare f (Fin.zero_le i) h.le))

private theorem relative_comp {A B D : S W n} {f : A ⟶ B} {g : B ⟶ D}
    (hf : relativeCofibrations W n f) (hg : relativeCofibrations W n g) :
    relativeCofibrations W n (f ≫ g) := by
  refine ⟨fun j => W.cofibrations.comp_mem _ _ (hf.1 j) (hg.1 j), fun i j h => ?_⟩
  exact relative_vert (RelativeCofibrationSpec.horizontalSquare f (Fin.zero_le i) h.le)
    (RelativeCofibrationSpec.horizontalSquare g (Fin.zero_le i) h.le) (A.property.2.1 0 i j (Fin.zero_le i) h.le)
    (hf.2 i j h) (hg.2 i j h)

private theorem relative_from_zeroFlag {A : S W n} (f : zeroFlag W n ⟶ A) :
    relativeCofibrations W n f := by
  refine ⟨fun j => W.cofibration_from_zero _ _, fun i j h => ?_⟩
  have hP : IsPushout ((zeroFlag W n).obj.map (across (Fin.zero_le i) h.le))
      (f.hom.app (row i)) (f.hom.app (row i)) (𝟙 _) := IsPushout.of_id_fst
  refine ⟨_, _, _, hP, ?_⟩
  have e : hP.desc _ _ (RelativeCofibrationSpec.horizontalSquare f (Fin.zero_le i) h.le).w =
      A.obj.map (across (Fin.zero_le i) h.le) := by
    have he := hP.inr_desc _ _ (RelativeCofibrationSpec.horizontalSquare f (Fin.zero_le i) h.le).w
    simpa only [Category.id_comp] using he
  rw [e]
  exact A.property.2.1 0 i j (Fin.zero_le i) h.le


/-- The latching map after a pointwise pushout is a cobase change of the
original latching map. -/
private theorem relative_cobase_change
    {A B X P A' B' X' P' : C}
    {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P}
    {i' : A' ⟶ B'} {f' : A' ⟶ X'} {j' : B' ⟶ P'} {k' : X' ⟶ P'}
    {a : A ⟶ A'} {b : B ⟶ B'} {x : X ⟶ X'} {p : P ⟶ P'}
    (h : IsPushout i f j k) (h' : IsPushout i' f' j' k')
    (hi : CommSq a i i' b) (hf : CommSq a f f' x)
    (hj : CommSq b j j' p) (hk : CommSq x k k' p)
    (hx : W.cofibrations x) (hr : IsRelativeCofibration W hi) :
    IsRelativeCofibration W hk := by
  obtain ⟨L, l, m, hL, hd⟩ := hr
  obtain ⟨T, u, v, hT⟩ := exists_pushout hx k
  let d := hL.desc i' b hi.w
  let e := hL.desc (f' ≫ u) (j ≫ v) (by
    rw [reassoc_of% hf.w, hT.w, ← reassoc_of% h.w])
  let c := hT.desc k' p hk.w
  have hld : l ≫ d = i' := hL.inl_desc _ _ _
  have hmd : m ≫ d = b := hL.inr_desc _ _ _
  have hle : l ≫ e = f' ≫ u := hL.inl_desc _ _ _
  have hme : m ≫ e = j ≫ v := hL.inr_desc _ _ _
  have huc : u ≫ c = k' := hT.inl_desc _ _ _
  have hvc : v ≫ c = p := hT.inr_desc _ _ _
  have hdc : d ≫ j' = e ≫ c := by
    apply hL.hom_ext
    · rw [reassoc_of% hld, reassoc_of% hle, huc, h'.w]
    · rw [reassoc_of% hmd, reassoc_of% hme, hvc, hj.w]
  refine ⟨T, u, v, hT, W.cofibration_of_isPushout (IsPushout.of_isColimit
    (PushoutCocone.IsColimit.mk hdc ?_ ?_ ?_ ?_)) hd⟩
  · intro s
    refine h'.desc s.inl (u ≫ s.inr) ?_
    rw [← reassoc_of% hld, s.condition, ← reassoc_of% hle]
  · intro s
    exact h'.inl_desc _ _ _
  · intro s
    apply hT.hom_ext
    · rw [reassoc_of% huc, h'.inr_desc]
    · rw [reassoc_of% hvc]
      apply h.hom_ext
      · rw [← reassoc_of% hj.w, h'.inl_desc, ← reassoc_of% hmd, s.condition, ← reassoc_of% hme]
      · rw [← reassoc_of% hk.w, h'.inr_desc, ← reassoc_of% hT.w]
  · intro s r hl hr
    apply h'.hom_ext
    · rw [hl, h'.inl_desc]
    · rw [← reassoc_of% huc, hr, h'.inr_desc]

section Pointwise

variable {J : Type*} [Category* J]

private structure PointwiseSquare {A B X P : J ⥤ C} (i : A ⟶ B) (f : A ⟶ X)
    (j : B ⟶ P) (k : X ⟶ P) : Prop where
  atObj (z : J) : IsPushout (i.app z) (f.app z) (j.app z) (k.app z)

/-- The two orders of taking pushouts in a square of spans agree. -/
private theorem pointwise_preserves_pushout {A B X P : J ⥤ C}
    {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P}
    (H : PointwiseSquare i f j k)
    {o l r t : J} {a : o ⟶ l} {b : o ⟶ r} {c : l ⟶ t} {d : r ⟶ t}
    (comm : a ≫ c = b ≫ d)
    (hA : IsPushout (A.map a) (A.map b) (A.map c) (A.map d))
    (hB : IsPushout (B.map a) (B.map b) (B.map c) (B.map d))
    (hX : IsPushout (X.map a) (X.map b) (X.map c) (X.map d)) :
    IsPushout (P.map a) (P.map b) (P.map c) (P.map d) := by
  have hp : P.map a ≫ P.map c = P.map b ≫ P.map d := by rw [← P.map_comp, comm, P.map_comp]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hp ?_ ?_ ?_ ?_)
  · intro s
    let bMap := hB.desc (j.app l ≫ s.inl) (j.app r ≫ s.inr) (by
      rw [j.naturality_assoc a, j.naturality_assoc b, s.condition])
    let xMap := hX.desc (k.app l ≫ s.inl) (k.app r ≫ s.inr) (by
      rw [k.naturality_assoc a, k.naturality_assoc b, s.condition])
    refine (H.atObj t).desc bMap xMap ?_
    apply hA.hom_ext
    · rw [i.naturality_assoc c, f.naturality_assoc c,
        show B.map c ≫ bMap = _ from hB.inl_desc _ _ _,
        show X.map c ≫ xMap = _ from hX.inl_desc _ _ _, ← (H.atObj l).w_assoc]
    · rw [i.naturality_assoc d, f.naturality_assoc d,
        show B.map d ≫ bMap = _ from hB.inr_desc _ _ _,
        show X.map d ≫ xMap = _ from hX.inr_desc _ _ _, ← (H.atObj r).w_assoc]
  · intro s
    apply (H.atObj l).hom_ext
    · rw [← j.naturality_assoc c, (H.atObj t).inl_desc, hB.inl_desc]
    · rw [← k.naturality_assoc c, (H.atObj t).inr_desc, hX.inl_desc]
  · intro s
    apply (H.atObj r).hom_ext
    · rw [← j.naturality_assoc d, (H.atObj t).inl_desc, hB.inr_desc]
    · rw [← k.naturality_assoc d, (H.atObj t).inr_desc, hX.inr_desc]
  · intro s m hl hr
    apply (H.atObj t).hom_ext
    · rw [(H.atObj t).inl_desc]
      apply hB.hom_ext
      · rw [hB.inl_desc, reassoc_of% (j.naturality c), hl]
      · rw [hB.inr_desc, reassoc_of% (j.naturality d), hr]
    · rw [(H.atObj t).inr_desc]
      apply hX.hom_ext
      · rw [hX.inl_desc, reassoc_of% (k.naturality c), hl]
      · rw [hX.inr_desc, reassoc_of% (k.naturality d), hr]

private structure PushoutEntries {A B X : J ⥤ C} (i : A ⟶ B) (f : A ⟶ X) where
  obj : J → C
  inl (p : J) : B.obj p ⟶ obj p
  inr (p : J) : X.obj p ⟶ obj p
  isPushout (p : J) : IsPushout (i.app p) (f.app p) (inl p) (inr p)

namespace PushoutEntries

variable {A B X : J ⥤ C} {i : A ⟶ B} {f : A ⟶ X}
variable (E : PushoutEntries i f)

private def map {p q : J} (g : p ⟶ q) : E.obj p ⟶ E.obj q :=
  (E.isPushout p).desc (B.map g ≫ E.inl q) (X.map g ≫ E.inr q) (by
    rw [← i.naturality_assoc, ← f.naturality_assoc, (E.isPushout q).w])

@[reassoc (attr := simp)]
private theorem inl_map {p q : J} (g : p ⟶ q) : E.inl p ≫ E.map g = B.map g ≫ E.inl q :=
  (E.isPushout p).inl_desc _ _ _

@[reassoc (attr := simp)]
private theorem inr_map {p q : J} (g : p ⟶ q) : E.inr p ≫ E.map g = X.map g ≫ E.inr q :=
  (E.isPushout p).inr_desc _ _ _

private def diagram : J ⥤ C where
  obj := E.obj
  map := E.map
  map_id p := (E.isPushout p).hom_ext (by simp) (by simp)
  map_comp {p q r} g h := (E.isPushout p).hom_ext (by simp) (by simp)

private def left : B ⟶ E.diagram where
  app := E.inl
  naturality _ _ g := (E.inl_map g).symm

private def right : X ⟶ E.diagram where
  app := E.inr
  naturality _ _ g := (E.inr_map g).symm

end PushoutEntries

end Pointwise


private theorem cofibration_bottom {A B A' B' : C}
    {i : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'} {i' : A' ⟶ B'}
    (h : CommSq i a b i') (hi : W.cofibrations i)
    (hr : IsRelativeCofibration W h) : W.cofibrations i' := by
  obtain ⟨P, j, k, hp, hc⟩ := hr
  rw [← hp.inr_desc b i' h.w]
  exact W.cofibrations.comp_mem _ _ (W.cofibration_of_isPushout hp hi) hc

private theorem pointwise_relative {A B X : S W n} {P : Ar n ⥤ C}
    {i : A ⟶ B} {f : A ⟶ X} {j : B.obj ⟶ P} {k : X.obj ⟶ P}
    (H : PointwiseSquare i.hom f.hom j k)
    (hi : relativeCofibrations W n i) {a b c : Fin (n + 1)} (h : a ≤ b) (l : b ≤ c) :
    IsRelativeCofibration W
      (⟨k.naturality (across h l)⟩ :
        CommSq (X.obj.map (across h l)) (k.app (interval a b h))
          (k.app (interval a c (h.trans l))) (P.map (across h l))) :=
  relative_cobase_change (H.atObj _) (H.atObj _)
    (RelativeCofibrationSpec.horizontalSquare i h l)
    ⟨f.hom.naturality (across h l)⟩ ⟨j.naturality (across h l)⟩
    ⟨k.naturality (across h l)⟩ (X.property.2.1 a b c h l) (relative_shifted hi h l)

private def sPushoutEntries {A B X : S W n} {i : A ⟶ B} (f : A ⟶ X)
    (hi : relativeCofibrations W n i) :
    {E : PushoutEntries i.hom f.hom // ∀ a, E.obj (diagonal a) = W.zero} := by
  classical
  have ex (p : Ar n) : ∃ (P : C) (j : B.obj.obj p ⟶ P) (k : X.obj.obj p ⟶ P),
      IsPushout (i.hom.app p) (f.hom.app p) j k ∧
        (p.val.1 = p.val.2 → P = W.zero) := by
    by_cases e : p.val.1 = p.val.2
    · obtain ⟨⟨a,b⟩, h⟩ := p
      change a = b at e
      subst b
      change ∃ (P : C) (j : B.obj.obj (diagonal a) ⟶ P) (k : X.obj.obj (diagonal a) ⟶ P),
        IsPushout (i.hom.app (diagonal a)) (f.hom.app (diagonal a)) j k ∧ (_ → P = W.zero)
      haveI : IsIso (i.hom.app (diagonal a)) :=
        (diagonalIsZero A a).isIso (diagonalIsZero B a) _
      haveI : IsIso (W.zeroIsZero.from_ (X.obj.obj (diagonal a))) :=
        (diagonalIsZero X a).isIso W.zeroIsZero _
      exact ⟨W.zero, W.zeroIsZero.from_ _, W.zeroIsZero.from_ _,
        IsPushout.of_horiz_isIso ⟨W.zeroIsZero.eq_of_tgt _ _⟩, fun _ => rfl⟩
    · obtain ⟨P, j, k, hp⟩ := exists_pushout ((relativeOnSubquotients W n hi).1 p) (f.hom.app p)
      exact ⟨P, j, k, hp, fun h => (e h).elim⟩
  exact ⟨{ obj := fun p => (ex p).choose
           inl := fun p => (ex p).choose_spec.choose
           inr := fun p => (ex p).choose_spec.choose_spec.choose
           isPushout := fun p => (ex p).choose_spec.choose_spec.choose_spec.1 },
      fun a => (ex (diagonal a)).choose_spec.choose_spec.choose_spec.2 rfl⟩

private theorem sHasPointwisePushout {A B X : S W n} {i : A ⟶ B} (f : A ⟶ X)
    (hi : relativeCofibrations W n i) :
    ∃ (P : S W n) (j : B ⟶ P) (k : X ⟶ P),
      IsPushout i f j k ∧ RelativeCofibrationSpec.PointwisePushout i f j k := by
  let E := (sPushoutEntries f hi).val
  have H : PointwiseSquare i.hom f.hom E.left E.right := ⟨E.isPushout⟩
  let P : S W n :=
    ⟨E.diagram, (sPushoutEntries f hi).property, fun a b c h l =>
      cofibration_bottom ⟨E.right.naturality (across h l)⟩ (X.property.2.1 a b c h l)
        (pointwise_relative H hi h l), fun a b c h l =>
      pointwise_preserves_pushout H (Subsingleton.elim _ _)
        (A.property.2.2 a b c h l) (B.property.2.2 a b c h l) (X.property.2.2 a b c h l)⟩
  let j : B ⟶ P := ⟨E.left⟩
  let k : X ⟶ P := ⟨E.right⟩
  refine ⟨P, j, k, ?_, E.isPushout⟩
  exact IsPushout.of_map_of_faithful (ObjectProperty.ι (IsSObject W))
    (IsPushout.of_forall_isPushout_app E.isPushout)

theorem sPushout_isPointwise : RelativeCofibrationSpec.PushoutIsPointwise := by
  intro C _ W n A B X P i f j k hi h
  obtain ⟨Q, l, m, hQ, hp⟩ := sHasPointwisePushout f hi
  let e := hQ.isoIsPushout _ _ h
  intro p
  exact (hp p).of_iso (.refl _) (.refl _) (.refl _) ((evalS W p).mapIso e)
    (by simp) (by simp)
    (by
      rw [Iso.refl_hom, Category.id_comp]
      exact congrArg (fun f => (evalS W p).map f) (hQ.inl_isoIsPushout_hom _ _ h))
    (by
      rw [Iso.refl_hom, Category.id_comp]
      exact congrArg (fun f => (evalS W p).map f) (hQ.inr_isoIsPushout_hom _ _ h))

private theorem relative_of_pointwise_pushout {A B X P : S W n}
    {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P}
    (hi : relativeCofibrations W n i) (h : RelativeCofibrationSpec.PointwisePushout i f j k) :
    relativeCofibrations W n k :=
  ⟨fun p => W.cofibration_of_isPushout (h (row p)) (hi.1 p),
    fun a _ l => pointwise_relative ⟨h⟩ hi (Fin.zero_le a) l.le⟩

/-- Waldhausen structure on quotient flags, with the relative latching condition. -/
def sWaldhausen (W : WaldhausenStructure C) (n : ℕ) : WaldhausenStructure (S W n) where
  zero := zeroFlag W n
  zeroIsZero := zeroFlag_isZero W n
  cofibrations := relativeCofibrations W n
  weakEquivalences := isWeak W
  cofibrations_comp := ⟨fun _ _ hf hg => relative_comp hf hg⟩
  weakEquivalences_comp := inferInstance
  isomorphisms_le_cofibrations := fun _ _ f hf => by
    haveI : IsIso f := hf
    exact relative_isIso f
  isomorphisms_le_weakEquivalences := fun _ _ f hf p => by
    haveI : IsIso f := hf
    exact W.isomorphisms_le_weakEquivalences ((evalS W p).map f)
      (MorphismProperty.isomorphisms.infer_property _)
  cofibration_from_zero _ f := relative_from_zeroFlag f
  hasPushout i f hi := by
    obtain ⟨P, j, k, h, _⟩ := sHasPointwisePushout f hi
    exact h.hasPushout
  cofibration_of_isPushout h hi :=
    relative_of_pointwise_pushout hi (sPushout_isPointwise W n hi h)
  gluing h h' a b x hb hx hi hi' wa wb wx := by
    intro p
    have h₁ := sPushout_isPointwise W n hi h p
    have h₂ := sPushout_isPointwise W n hi' h' p
    have eb := congrArg (fun f => (evalS W p).map f) hb
    have ex := congrArg (fun f => (evalS W p).map f) hx
    have he := W.gluing h₁ h₂ (a.hom.app p) (b.hom.app p) (x.hom.app p) eb ex
      ((relativeOnSubquotients W n hi).1 p) ((relativeOnSubquotients W n hi').1 p)
      (wa p) (wb p) (wx p)
    convert he using 1
    apply h₁.hom_ext
    · rw [h₁.inl_desc]
      exact congrArg (fun f => (evalS W p).map f) (h.inl_desc _ _ _)
    · rw [h₁.inr_desc]
      exact congrArg (fun f => (evalS W p).map f) (h.inr_desc _ _ _)

theorem relativeStructureExists : RelativeCofibrationSpec.RelativeStructureExists :=
  fun W n => ⟨sWaldhausen W n, rfl, rfl, rfl⟩

theorem evalS_exact : RelativeCofibrationSpec.EvalExact := by
  intro C _ W n V h p
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]
    exact W.zeroIsZero
  · intro A B f hf
    rw [h.2.1] at hf
    exact (relativeOnSubquotients W n hf).1 p
  · intro A B f hf
    rw [h.2.2] at hf
    exact hf p
  · intro A B X P i f j k hi hp
    rw [h.2.1] at hi
    exact sPushout_isPointwise W n hi hp p

theorem restrictS_exact : RelativeCofibrationSpec.RestrictExact := by
  intro C _ W m n α V U hV hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hV.1]
    exact zeroFlag_isZero W m.len
  · intro A B f hf
    rw [hV.2.1] at hf
    rw [hU.2.1]
    exact ⟨fun j => (relativeOnSubquotients W n.len hf).1 (arMap α (row j)),
      fun i j h => relative_shifted hf (α.toOrderHom.monotone (Fin.zero_le i))
        (α.toOrderHom.monotone h.le)⟩
  · intro A B f hf
    rw [hV.2.2] at hf
    rw [hU.2.2]
    exact fun p => hf (arMap α p)
  · intro A B X P i f j k hi hp
    rw [hV.2.1] at hi
    exact IsPushout.of_map_of_faithful (ObjectProperty.ι (IsSObject W))
      (IsPushout.of_forall_isPushout_app fun p => sPushout_isPointwise W n.len hi hp (arMap α p))


section Family

variable {I : Type*}

private theorem familyIsZero (W : WaldhausenStructure C) : IsZero (fun _ : I => W.zero) where
  unique_to A := ⟨⟨⟨fun t => W.zeroIsZero.to_ (A t)⟩, fun _ =>
    funext fun _ => W.zeroIsZero.eq_of_src _ _⟩⟩
  unique_from A := ⟨⟨⟨fun t => W.zeroIsZero.from_ (A t)⟩, fun _ =>
    funext fun _ => W.zeroIsZero.eq_of_tgt _ _⟩⟩

private theorem family_pushout {A B X P : I → C}
    {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P}
    (h : ∀ t, IsPushout (i t) (f t) (j t) (k t)) : IsPushout i f j k := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
    (funext fun t => (h t).w) ?_ ?_ ?_ ?_)
  · intro s t
    exact (h t).desc (s.inl t) (s.inr t) (congrFun s.condition t)
  · intro s
    exact funext fun t => (h t).inl_desc _ _ _
  · intro s
    exact funext fun t => (h t).inr_desc _ _ _
  · intro s m hl hr
    exact funext fun t => (h t).hom_ext
      ((congrFun hl t).trans ((h t).inl_desc _ _ _).symm)
      ((congrFun hr t).trans ((h t).inr_desc _ _ _).symm)

private theorem family_hasPointwisePushout {A B X : I → C}
    {i : A ⟶ B} (hi : ∀ t, W.cofibrations (i t)) (f : A ⟶ X) :
    ∃ (P : I → C) (j : B ⟶ P) (k : X ⟶ P), ∀ t,
      IsPushout (i t) (f t) (j t) (k t) := by
  choose P j k h using fun t => exists_pushout (hi t) (f t)
  exact ⟨P, j, k, h⟩

private theorem family_pushout_app {A B X P : I → C}
    {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P}
    (hi : ∀ t, W.cofibrations (i t)) (h : IsPushout i f j k) (t : I) :
    IsPushout (i t) (f t) (j t) (k t) := by
  obtain ⟨Q, l, m, hQ⟩ := family_hasPointwisePushout hi f
  let h' := family_pushout hQ
  let e := h'.isoIsPushout _ _ h
  exact (hQ t).of_iso (.refl _) (.refl _) (.refl _) ((Pi.eval (fun _ : I => C) t).mapIso e)
    (by simp) (by simp)
    (by
      rw [Iso.refl_hom, Category.id_comp]
      exact congrFun (h'.inl_isoIsPushout_hom _ _ h) t)
    (by
      rw [Iso.refl_hom, Category.id_comp]
      exact congrFun (h'.inr_isoIsPushout_hom _ _ h) t)

/-- Families with componentwise Waldhausen structure. -/
def familyWaldhausen (W : WaldhausenStructure C) (I : Type*) : WaldhausenStructure (I → C) where
  zero := fun _ => W.zero
  zeroIsZero := familyIsZero W
  cofibrations := fun _ _ f => ∀ t, W.cofibrations (f t)
  weakEquivalences := fun _ _ f => ∀ t, W.weakEquivalences (f t)
  cofibrations_comp := ⟨fun f g hf hg t => W.cofibrations.comp_mem (f t) (g t) (hf t) (hg t)⟩
  weakEquivalences_comp := ⟨fun f g hf hg t => W.weakEquivalences.comp_mem (f t) (g t) (hf t) (hg t)⟩
  isomorphisms_le_cofibrations _ _ f hf t := by
    haveI : IsIso f := hf
    exact cofibration_of_iso ((Pi.eval (fun _ : I => C) t).map f)
  isomorphisms_le_weakEquivalences _ _ f hf t := by
    haveI : IsIso f := hf
    exact W.isomorphisms_le_weakEquivalences ((Pi.eval (fun _ : I => C) t).map f)
      (MorphismProperty.isomorphisms.infer_property _)
  cofibration_from_zero _ f t := W.cofibration_from_zero _ (f t)
  hasPushout _ f hi := by
    obtain ⟨P, j, k, h⟩ := family_hasPointwisePushout hi f
    exact (family_pushout h).hasPushout
  cofibration_of_isPushout h hi t :=
    W.cofibration_of_isPushout (family_pushout_app hi h t) (hi t)
  gluing h h' a b x hb hx hi hi' wa wb wx t := by
    have h₁ := family_pushout_app hi h t
    have h₂ := family_pushout_app hi' h' t
    have he := W.gluing h₁ h₂ (a t) (b t) (x t) (congrFun hb t) (congrFun hx t)
      (hi t) (hi' t) (wa t) (wb t) (wx t)
    convert he using 1
    apply h₁.hom_ext
    · rw [h₁.inl_desc]
      exact congrFun (h.inl_desc _ _ _) t
    · rw [h₁.inr_desc]
      exact congrFun (h.inr_desc _ _ _) t

theorem familyStructureExists : RelativeCofibrationSpec.FamilyStructureExists :=
  fun W n => ⟨familyWaldhausen W (Fin n), rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

end Family


section NaturalSequences

open RelativeCofibrationSpec (source middle quotient inclusion RealizesSequence)

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact
local notation "ExactFun" => _root_.Specs.KTheoryFoundations.Waldhausen.exactFunctor
local notation "ExactSequence" => _root_.Specs.KTheoryFoundations.Waldhausen.isExactNaturalCofibrationSequence
local notation "qArrow" => RelativeCofibrationSpec.projection

variable {D : Type u'} [Category.{v'} D] {V : WaldhausenStructure D}

private theorem cofibration_of_arrow_iso {A B A' B' : D} {f : A ⟶ B} {g : A' ⟶ B'}
    (a : A ≅ A') (b : B ≅ B') (h : f ≫ b.hom = a.hom ≫ g) (hf : V.cofibrations f) :
    V.cofibrations g := by
  rw [show g = a.inv ≫ f ≫ b.hom by rw [h, Iso.inv_hom_id_assoc]]
  exact V.cofibrations.comp_mem _ _ (cofibration_of_iso _)
    (V.cofibrations.comp_mem _ _ hf (cofibration_of_iso _))

private theorem relative_of_iso {A B X P A' B' X' P' : D}
    {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ P} {j : X ⟶ P}
    {i' : A' ⟶ B'} {a' : A' ⟶ X'} {b' : B' ⟶ P'} {j' : X' ⟶ P'}
    (s : CommSq i a b j) (s' : CommSq i' a' b' j')
    (eA : A ≅ A') (eB : B ≅ B') (eX : X ≅ X') (eP : P ≅ P')
    (hi : i ≫ eB.hom = eA.hom ≫ i') (ha : a ≫ eX.hom = eA.hom ≫ a')
    (hb : b ≫ eP.hom = eB.hom ≫ b') (hj : j ≫ eP.hom = eX.hom ≫ j')
    (h : IsRelativeCofibration V s) : IsRelativeCofibration V s' := by
  obtain ⟨L, l, m, hp, hc⟩ := h
  have hl : l = eB.hom ≫ eB.inv ≫ l := by simp
  have hm : m = eX.hom ≫ eX.inv ≫ m := by simp
  have hp' : IsPushout i' a' (eB.inv ≫ l) (eX.inv ≫ m) :=
    hp.of_iso eA eB eX (.refl _) hi ha (by simp) (by simp)
  refine ⟨L, _, _, hp', ?_⟩
  have he : hp'.desc b' j' s'.w = hp.desc b j s.w ≫ eP.hom := by
    apply hp.hom_ext
    · calc
        l ≫ hp'.desc b' j' s'.w = eB.hom ≫ b' := by
          nth_rw 1 [hl]
          rw [Category.assoc, hp'.inl_desc]
        _ = _ := by rw [← hb, hp.inl_desc_assoc]
    · calc
        m ≫ hp'.desc b' j' s'.w = eX.hom ≫ j' := by
          nth_rw 1 [hm]
          rw [Category.assoc, hp'.inr_desc]
        _ = _ := by rw [← hj, hp.inr_desc_assoc]
  rw [he]
  exact V.cofibrations.comp_mem _ _ hc (cofibration_of_iso _)

private theorem relative_of_left_iso {A B X P : D}
    {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ P} {j : X ⟶ P}
    (s : CommSq i a b j) (ha : IsIso a) (hb : V.cofibrations b) :
    IsRelativeCofibration V s := by
  have hp : IsPushout i a (𝟙 B) (inv a ≫ i) :=
    IsPushout.of_vert_isIso ⟨by simp⟩
  refine ⟨B, _, _, hp, ?_⟩
  have h : hp.desc b j s.w = b := by simpa only [Category.id_comp] using hp.inl_desc b j s.w
  rw [h]
  exact hb

private theorem arTwo_cases (p : Ar 2) :
    (∃ k, p = diagonal k) ∨ p = row 1 ∨ p = row 2 ∨ p = interval 1 2 (by decide) := by
  obtain ⟨⟨i,j⟩,h⟩ := p
  fin_cases i <;> fin_cases j <;> first
    | exact Or.inl ⟨_, rfl⟩
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))
    | contradiction

theorem exact_of_realizesSequence
    (U : WaldhausenStructure (S V 2)) (hU : RelativeCofibrationSpec.IsRelativeStructure V 2 U)
    {F₁ F₂ F₃ : ExactFun W V} {i : F₁.val ⟶ F₂.val} {q : F₂.val ⟶ F₃.val}
    {H : C ⥤ S V 2} (hs : ExactSequence W V i q) (hH : RealizesSequence V i q H) :
    Exact W U H := by
  obtain ⟨e₁,e₂,e₃,ei,eq⟩ := hH
  have hzero : ∀ p, IsZero ((H.obj W.zero).obj.obj p) := by
    intro p
    rcases arTwo_cases p with ⟨k, rfl⟩ | rfl | rfl | rfl
    · exact diagonalIsZero _ _
    · exact F₁.property.1.of_iso (e₁.app _).symm
    · exact F₂.property.1.of_iso (e₂.app _).symm
    · exact F₃.property.1.of_iso (e₃.app _).symm
  refine ⟨IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι (IsSObject V)) _
    ((H.obj W.zero).obj.isZero hzero), ?_, ?_, ?_⟩
  · intro A B f hf
    rw [hU.2.1]
    have h₀ : IsZero ((H.obj A).obj.obj (row (0 : Fin 3))) := diagonalIsZero _ 0
    have h₁ : V.cofibrations ((H.map f).hom.app (row 1)) :=
      cofibration_of_arrow_iso (e₁.app A) (e₁.app B) (e₁.hom.naturality f) (F₁.property.2.1 f hf)
    have h₂ : V.cofibrations ((H.map f).hom.app (row 2)) :=
      cofibration_of_arrow_iso (e₂.app A) (e₂.app B) (e₂.hom.naturality f) (F₂.property.2.1 f hf)
    refine ⟨?_, ?_⟩
    · intro j
      fin_cases j
      · exact cofibration_from_isZero h₀ _
      · exact h₁
      · exact h₂
    · intro j k h
      fin_cases j <;> fin_cases k
      all_goals try (exfalso; exact (by decide : ¬ _ < _) h)
      · haveI : IsIso ((H.map f).hom.app (row (0 : Fin 3))) :=
          h₀.isIso (diagonalIsZero (H.obj B) 0) _
        exact relative_of_left_iso (RelativeCofibrationSpec.horizontalSquare (H.map f) (Fin.zero_le _) h.le) (h₀.isIso (diagonalIsZero (H.obj B) 0) _) h₁
      · haveI : IsIso ((H.map f).hom.app (row (0 : Fin 3))) :=
          h₀.isIso (diagonalIsZero (H.obj B) 0) _
        exact relative_of_left_iso (RelativeCofibrationSpec.horizontalSquare (H.map f) (Fin.zero_le _) h.le) (h₀.isIso (diagonalIsZero (H.obj B) 0) _) h₂
      · exact relative_of_iso ⟨(i.naturality f).symm⟩
          (RelativeCofibrationSpec.horizontalSquare (H.map f) (Fin.zero_le (1 : Fin 3)) h.le) (e₁.app A) (e₂.app A) (e₁.app B) (e₂.app B)
          (NatTrans.congr_app ei A) (e₁.hom.naturality f) (e₂.hom.naturality f)
          (NatTrans.congr_app ei B) (hs.2 f hf)
  · intro A B f hf
    rw [hU.2.2]
    intro p
    have transfer {F : C ⥤ D} (e : F ≅ H ⋙ evalS V p)
        (h : V.weakEquivalences (F.map f)) : V.weakEquivalences ((H.map f).hom.app p) := by
      have he : (H.map f).hom.app p = (e.app A).inv ≫ F.map f ≫ (e.app B).hom := by
        change (H ⋙ evalS V p).map f = (e.app A).inv ≫ F.map f ≫ e.hom.app B
        rw [e.hom.naturality f]
        exact (Iso.inv_hom_id_assoc (e.app A) _).symm
      rw [he]
      exact V.weakEquivalences.comp_mem _ _
        (V.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _))
        (V.weakEquivalences.comp_mem _ _ h
          (V.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)))
    rcases arTwo_cases p with ⟨k, rfl⟩ | rfl | rfl | rfl
    · haveI : IsIso ((H.map f).hom.app (diagonal k)) :=
        (diagonalIsZero _ _).isIso (diagonalIsZero _ _) _
      exact V.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)
    · exact transfer e₁ (F₁.property.2.2.1 f hf)
    · exact transfer e₂ (F₂.property.2.2.1 f hf)
    · exact transfer e₃ (F₃.property.2.2.1 f hf)
  · intro A B X P a b c d ha h
    apply IsPushout.of_map_of_faithful (ObjectProperty.ι (IsSObject V))
    apply IsPushout.of_forall_isPushout_app
    intro p
    have transfer {F : C ⥤ D} (e : F ≅ H ⋙ evalS V p)
        (h : IsPushout (F.map a) (F.map b) (F.map c) (F.map d)) :
        IsPushout ((H.map a).hom.app p) ((H.map b).hom.app p)
          ((H.map c).hom.app p) ((H.map d).hom.app p) :=
      h.of_iso (e.app _) (e.app _) (e.app _) (e.app _)
        (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)
    rcases arTwo_cases p with ⟨k, rfl⟩ | rfl | rfl | rfl
    · change IsPushout ((H.map a).hom.app (diagonal k)) ((H.map b).hom.app (diagonal k))
        ((H.map c).hom.app (diagonal k)) ((H.map d).hom.app (diagonal k))
      haveI : IsIso ((H.map a).hom.app (diagonal k)) :=
        (diagonalIsZero _ _).isIso (diagonalIsZero _ _) _
      haveI : IsIso ((H.map d).hom.app (diagonal k)) :=
        (diagonalIsZero _ _).isIso (diagonalIsZero _ _) _
      exact IsPushout.of_horiz_isIso ⟨(diagonalIsZero (H.obj P) k).eq_of_tgt _ _⟩
    · exact transfer e₁ (F₁.property.2.2.2 ha h)
    · exact transfer e₂ (F₂.property.2.2.2 ha h)
    · exact transfer e₃ (F₃.property.2.2.2 ha h)


open private lengthTwoFlag from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.SConstruction

private def sequenceRows {F₁ F₂ F₃ : C ⥤ D} (i : F₁ ⟶ F₂) (q : F₂ ⟶ F₃)
    (h : ∀ X, IsCofibrationSequence V (i.app X) (q.app X)) : C ⥤ Flag V 2 where
  obj X := lengthTwoFlag V (i.app X) (h X).1
  map f := ⟨ComposableArrows.homMk₂ (𝟙 V.zero) (F₁.map f) (F₂.map f)
    (V.zeroIsZero.eq_of_src _ _) (i.naturality f).symm⟩
  map_id X := by
    apply ObjectProperty.hom_ext
    apply ComposableArrows.hom_ext₂
    · rfl
    · exact F₁.map_id _
    · exact F₂.map_id _
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply ComposableArrows.hom_ext₂
    · exact (Category.id_comp _).symm
    · exact F₁.map_comp _ _
    · exact F₂.map_comp _ _

theorem sequence_realization {F₁ F₂ F₃ : C ⥤ D} (i : F₁ ⟶ F₂) (q : F₂ ⟶ F₃)
    (h : ∀ X, IsCofibrationSequence V (i.app X) (q.app X)) :
    ∃ H : C ⥤ S V 2, RealizesSequence V i q H := by
  let R := sequenceRows i q h
  let e := firstRowEquivalence V 2
  let H := R ⋙ e.inverse
  let η := Functor.isoWhiskerLeft R e.counitIso.symm
  let isoAt (j : Fin 3) (X : C) : (R.obj X).obj.obj j ≅ (H.obj X).obj.obj (row j) :=
    ((ObjectProperty.ι (IsFlag V)) ⋙ (evaluation _ _).obj j).mapIso (η.app X)
  let e₁ : F₁ ≅ H ⋙ source V := NatIso.ofComponents (isoAt 1)
    (fun f => congrArg (fun g => g.hom.app (1 : Fin 3)) (η.hom.naturality f))
  let e₂ : F₂ ≅ H ⋙ middle V := NatIso.ofComponents (isoAt 2)
    (fun f => congrArg (fun g => g.hom.app (2 : Fin 3)) (η.hom.naturality f))
  have hi (X : C) : i.app X ≫ (e₂.app X).hom =
      (e₁.app X).hom ≫ (inclusion V).app (H.obj X) :=
    (η.hom.app X).hom.naturality (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
  have hp (X : C) : IsPushout (i.app X) (V.zeroIsZero.from_ _)
      ((e₂.app X).hom ≫ (qArrow V).app (H.obj X)) (V.zeroIsZero.to_ _) := by
    exact (sTwo_cofibrationSequence (H.obj X)).2.of_iso'
      (e₁.app X) (e₂.app X) (.refl _) (.refl _) (hi X).symm
      (V.zeroIsZero.eq_of_tgt _ _) (Category.comp_id _).symm (V.zeroIsZero.eq_of_src _ _)
  let Q (X : C) := (h X).2.isoIsPushout _ _ (hp X)
  have hq (X : C) : q.app X ≫ (Q X).hom =
      (e₂.app X).hom ≫ (qArrow V).app (H.obj X) :=
    (h X).2.inl_isoIsPushout_hom _ _ (hp X)
  let e₃ : F₃ ≅ H ⋙ quotient V := NatIso.ofComponents Q (by
    intro A B f
    haveI : Epi (V.zeroIsZero.from_ (F₁.obj A)) := V.zeroIsZero.epi _
    haveI : Epi (q.app A) := (h A).2.epi_inl_of_epi inferInstance
    apply (cancel_epi (q.app A)).mp
    have e₂nat : F₂.map f ≫ (e₂.app B).hom =
        (e₂.app A).hom ≫ (H ⋙ middle V).map f := e₂.hom.naturality f
    have eqnat : (H ⋙ middle V).map f ≫ (qArrow V).app (H.obj B) =
        (qArrow V).app (H.obj A) ≫ (H ⋙ quotient V).map f := (qArrow V).naturality (H.map f)
    rw [reassoc_of% (q.naturality f).symm, hq, reassoc_of% (hq A),
      reassoc_of% e₂nat]
    exact congrArg ((e₂.app A).hom ≫ ·) eqnat)
  exact ⟨H, e₁, e₂, e₃, NatTrans.ext (funext hi), NatTrans.ext (funext hq)⟩

private theorem inverse_square {A B A' B' : D} {g : A ⟶ B} {g' : A' ⟶ B'}
    (eA : A ≅ A') (eB : B ≅ B') (h : g ≫ eB.hom = eA.hom ≫ g') :
    g' ≫ eB.inv = eA.inv ≫ g := by
  rw [← cancel_epi eA.hom, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

theorem realized_exactSequence (U : WaldhausenStructure (S V 2))
    (hU : RelativeCofibrationSpec.IsRelativeStructure V 2 U)
    {F₁ F₂ F₃ : ExactFun W V} {i : F₁.val ⟶ F₂.val} {q : F₂.val ⟶ F₃.val}
    {H : C ⥤ S V 2} (hH : RealizesSequence V i q H) (hE : Exact W U H) :
    ExactSequence W V i q := by
  obtain ⟨e₁,e₂,e₃,ei,eq⟩ := hH
  have hi X : i.app X ≫ (e₂.app X).hom = (e₁.app X).hom ≫ (inclusion V).app (H.obj X) :=
    NatTrans.congr_app ei X
  have hq X : q.app X ≫ (e₃.app X).hom = (e₂.app X).hom ≫ (qArrow V).app (H.obj X) :=
    NatTrans.congr_app eq X
  refine ⟨fun X => ?_, ?_⟩
  · have h := sTwo_cofibrationSequence (H.obj X)
    refine ⟨cofibration_of_arrow_iso (e₁.app X).symm (e₂.app X).symm ?_ h.1,
      h.2.of_iso' (e₁.app X) (e₂.app X) (.refl _) (e₃.app X) (hi X).symm
        (V.zeroIsZero.eq_of_tgt _ _) (hq X).symm (V.zeroIsZero.eq_of_src _ _)⟩
    exact inverse_square _ _ (hi X)
  · intro X Y f hf
    have hc := hE.2.1 f hf
    rw [hU.2.1] at hc
    exact relative_of_iso (RelativeCofibrationSpec.horizontalSquare (H.map f)
      (Fin.zero_le (1 : Fin 3)) (by decide : (1 : Fin 3) ≤ 2)) ⟨(i.naturality f).symm⟩ (e₁.app X).symm (e₂.app X).symm (e₁.app Y).symm (e₂.app Y).symm
      (inverse_square _ _ (hi X)) (inverse_square _ _ (e₁.hom.naturality f)) (inverse_square _ _ (e₂.hom.naturality f))
      (inverse_square _ _ (hi Y)) (hc.2 1 2 (by decide))

theorem exactSequence_iff : RelativeCofibrationSpec.ExactSequenceIff := by
  intro C _ D _ W V U hU F₁ F₂ F₃ i q
  constructor
  · intro hs
    obtain ⟨H,hH⟩ := sequence_realization i q hs.1
    exact ⟨H, hH, exact_of_realizesSequence U hU hs hH⟩
  · rintro ⟨H, hH, hE⟩
    exact realized_exactSequence U hU hH hE

theorem exactFunctor_sequence : RelativeCofibrationSpec.ExactFunctorSequence := by
  intro C _ D _ W V U hU H hH
  let F (p : Ar 2) : ExactFun W V :=
    ⟨H ⋙ evalS V p, by
      have hp := evalS_exact V 2 U hU p
      refine ⟨hp.1.of_iso ((evalS V p).mapIso (hH.1.iso U.zeroIsZero)), ?_, ?_, ?_⟩
      · intro A B f hf
        exact hp.2.1 _ (hH.2.1 f hf)
      · intro A B f hf
        exact hp.2.2.1 _ (hH.2.2.1 f hf)
      · intro A B X P i f j k hi h
        exact hp.2.2.2 (hH.2.1 _ hi) (hH.2.2.2 hi h)⟩
  let i : (F (row 1)).val ⟶ (F (row 2)).val := Functor.whiskerLeft H (inclusion V)
  let q : (F (row 2)).val ⟶ (F (interval 1 2 (by decide))).val :=
    Functor.whiskerLeft H (qArrow V)
  have hR : RealizesSequence V i q H := ⟨.refl _, .refl _, .refl _, by simp [i], by simp [q]⟩
  exact ⟨_, _, _, i, q, realized_exactSequence U hU hR hH, hR⟩

end NaturalSequences


section Coproducts

variable {I : Type}

private structure FamilyCoproduct (X : I → C) where
  pt : C
  ι (t : I) : X t ⟶ pt
  colimit : IsColimit (Cofan.mk pt ι)

namespace FamilyCoproduct

variable {X Y Z : I → C}

private def desc (P : FamilyCoproduct X) {T : C} (f : ∀ t, X t ⟶ T) : P.pt ⟶ T :=
  Cofan.IsColimit.desc P.colimit f

@[reassoc (attr := simp)]
private theorem ι_desc (P : FamilyCoproduct X) {T : C} (f : ∀ t, X t ⟶ T) (t : I) :
    P.ι t ≫ P.desc f = f t :=
  Cofan.IsColimit.fac P.colimit f t

private theorem hom_ext (P : FamilyCoproduct X) {T : C} {f g : P.pt ⟶ T}
    (h : ∀ t, P.ι t ≫ f = P.ι t ≫ g) : f = g :=
  P.colimit.hom_ext (fun ⟨t⟩ => h t)

private def map (P : FamilyCoproduct X) (Q : FamilyCoproduct Y) (f : X ⟶ Y) : P.pt ⟶ Q.pt :=
  P.desc (fun t => f t ≫ Q.ι t)

@[reassoc (attr := simp)]
private theorem ι_map (P : FamilyCoproduct X) (Q : FamilyCoproduct Y) (f : X ⟶ Y) (t : I) :
    P.ι t ≫ P.map Q f = f t ≫ Q.ι t :=
  P.ι_desc _ _

private theorem map_comp (P : FamilyCoproduct X) (Q : FamilyCoproduct Y) (R : FamilyCoproduct Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.map R (f ≫ g) = P.map Q f ≫ Q.map R g :=
  P.hom_ext (fun t => by simp [Pi.comp_apply])

private theorem map_id (P : FamilyCoproduct X) : P.map P (𝟙 X) = 𝟙 P.pt :=
  P.hom_ext (fun t => by simp)

private def ofIsZero (X : I → C) (h : ∀ t, IsZero (X t)) (P : C) (hP : IsZero P) :
    FamilyCoproduct X where
  pt := P
  ι := fun t => (h t).to_ _
  colimit := Cofan.IsColimit.mk _
    (fun s => hP.to_ s.pt) (fun _ t => (h t).eq_of_src _ _)
    (fun _ _ _ => hP.eq_of_src _ _)

private theorem isZero (P : FamilyCoproduct X) (h : ∀ t, IsZero (X t))
    (W : WaldhausenStructure C) : IsZero P.pt :=
  W.zeroIsZero.of_iso (P.colimit.coconePointUniqueUpToIso (ofIsZero X h W.zero W.zeroIsZero).colimit)

private def choose (W : WaldhausenStructure C) (X : I → C) [Finite I] : FamilyCoproduct X := by
  classical
  by_cases h : ∀ t, IsZero (X t)
  · exact ofIsZero X h W.zero W.zeroIsZero
  · letI (X : C) : Unique (W.zero ⟶ X) := (W.zeroIsZero.unique_to X).some
    haveI : HasInitial C := hasInitial_of_unique W.zero
    haveI : HasBinaryCoproducts C := by
      constructor
      intro F
      let A := F.obj ⟨WalkingPair.left⟩
      let B := F.obj ⟨WalkingPair.right⟩
      let a := W.zeroIsZero.to_ A
      let b := W.zeroIsZero.to_ B
      letI := W.hasPushout a b (W.cofibration_from_zero _ _)
      let c : Cocone F := ⟨pushout a b, Discrete.natTrans
        (fun ⟨j⟩ => WalkingPair.casesOn j (pushout.inl a b) (pushout.inr a b))⟩
      exact ⟨⟨⟨c, isBinaryCoproductOfIsInitialIsPushout F c W.zeroIsZero.isInitial a b
        (IsPushout.of_hasPushout a b).isColimit⟩⟩⟩
    haveI := hasFiniteCoproducts_of_has_binary_and_initial (C := C)
    exact ⟨_, Sigma.ι X, coproductIsCoproduct X⟩

private theorem choose_pt_of_isZero (W : WaldhausenStructure C) (X : I → C) [Finite I]
    (h : ∀ t, IsZero (X t)) : (FamilyCoproduct.choose W X).pt = W.zero := by
  simp [FamilyCoproduct.choose, h, ofIsZero]

/-- Taking coproducts commutes with pointwise pushout squares. -/
private theorem pushout {A B X P : I → C} {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P}
    (A' : FamilyCoproduct A) (B' : FamilyCoproduct B)
    (X' : FamilyCoproduct X) (P' : FamilyCoproduct P)
    (h : ∀ t, IsPushout (i t) (f t) (j t) (k t)) :
    IsPushout (A'.map B' i) (A'.map X' f) (B'.map P' j) (X'.map P' k) := by
  have w : A'.map B' i ≫ B'.map P' j = A'.map X' f ≫ X'.map P' k :=
    A'.hom_ext (fun t => by simp [(h t).w_assoc])
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w ?_ ?_ ?_ ?_)
  · intro s
    refine P'.desc (fun t => (h t).desc (B'.ι t ≫ s.inl) (X'.ι t ≫ s.inr) ?_)
    rw [← A'.ι_map_assoc B' i t, ← A'.ι_map_assoc X' f t, s.condition]
  · intro s
    apply B'.hom_ext
    intro t
    simp
  · intro s
    apply X'.hom_ext
    intro t
    simp
  · intro s m hm hn
    apply P'.hom_ext
    intro t
    rw [P'.ι_desc]
    apply (h t).hom_ext
    · rw [(h t).inl_desc, ← B'.ι_map_assoc, hm]
    · rw [(h t).inr_desc, ← X'.ι_map_assoc, hn]


private theorem reindex_inj {J : Type} (e : J ≃ I) (s : Cofan (fun t => X (e t)))
    {t t' : J} (h : t' = t) :
    eqToHom (congrArg (fun t => X (e t)) h.symm) ≫ s.inj t' = s.inj t := by
  subst t'
  simp

private def reindex {J : Type} (P : FamilyCoproduct X) (e : J ≃ I) :
    FamilyCoproduct (fun t => X (e t)) where
  pt := P.pt
  ι := fun t => P.ι (e t)
  colimit := Cofan.IsColimit.mk _
    (fun s => P.desc fun t => eqToHom (congrArg X (e.apply_symm_apply t).symm) ≫ s.inj (e.symm t))
    (by
      intro s t
      change P.ι (e t) ≫ P.desc _ = _
      rw [ι_desc]
      exact reindex_inj e s (e.symm_apply_apply t))
    (by
      intro s g hg
      apply P.hom_ext
      intro t
      obtain ⟨t,rfl⟩ := e.surjective t
      rw [ι_desc]
      exact (hg t).trans (reindex_inj e s (e.symm_apply_apply t)).symm)

private def tailBinary {X : Option I → C} (P : FamilyCoproduct X)
    (T : FamilyCoproduct (fun t : I => X (some t))) :
    IsColimit (BinaryCofan.mk (P.ι none) (T.desc (fun t => P.ι (some t)))) := by
  refine BinaryCofan.IsColimit.mk _ (fun l r => P.desc fun t =>
    match t with | none => l | some t => T.ι t ≫ r) ?_ ?_ ?_
  · intro _ l r
    exact P.ι_desc _ none
  · intro _ l r
    apply T.hom_ext
    intro t
    simp
  · intro _ l r g hl hr
    apply P.hom_ext
    intro t
    rw [P.ι_desc]
    cases t with
    | none => exact hl
    | some t =>
      change P.ι (some t) ≫ g = T.ι t ≫ r
      change T.desc (fun u => P.ι (some u)) ≫ g = r at hr
      rw [← hr, T.ι_desc_assoc]

private theorem binary_change_left {A B X U T : C}
    {l : A ⟶ U} {r : X ⟶ U} {l' : B ⟶ T} {r' : X ⟶ T}
    (hU : IsColimit (BinaryCofan.mk l r)) (hT : IsColimit (BinaryCofan.mk l' r'))
    (f : A ⟶ B) (g : U ⟶ T)
    (hl : l ≫ g = f ≫ l') (hr : r ≫ g = r') :
    IsPushout f l l' g := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hl.symm
    (fun s => BinaryCofan.IsColimit.desc hT s.inl (r ≫ s.inr)) ?_ ?_ ?_)
  · intro s
    exact BinaryCofan.IsColimit.inl_desc hT _ _
  · intro s
    apply BinaryCofan.IsColimit.hom_ext hU
    all_goals simp only [BinaryCofan.mk_inl, BinaryCofan.mk_inr]
    · rw [reassoc_of% hl, show l' ≫ BinaryCofan.IsColimit.desc hT s.inl (r ≫ s.inr) = s.inl from
        BinaryCofan.IsColimit.inl_desc hT _ _, s.condition]
    · rw [reassoc_of% hr]
      exact BinaryCofan.IsColimit.inr_desc hT _ _
  · intro s m hm hn
    apply BinaryCofan.IsColimit.hom_ext hT
    all_goals simp only [BinaryCofan.mk_inl, BinaryCofan.mk_inr]
    · exact hm.trans (BinaryCofan.IsColimit.inl_desc hT _ _).symm
    · calc
        r' ≫ m = r ≫ s.inr := by rw [← hr, Category.assoc, hn]
        _ = _ := (BinaryCofan.IsColimit.inr_desc hT _ _).symm

private theorem binary_cofibration {A B X Y U T : C}
    {l : A ⟶ U} {r : X ⟶ U} {l' : B ⟶ T} {r' : Y ⟶ T}
    (hU : IsColimit (BinaryCofan.mk l r)) (hT : IsColimit (BinaryCofan.mk l' r'))
    (f : A ⟶ B) (g : X ⟶ Y) (h : U ⟶ T)
    (hl : l ≫ h = f ≫ l') (hr : r ≫ h = g ≫ r')
    (hf : W.cofibrations f) (hg : W.cofibrations g) : W.cofibrations h := by
  obtain ⟨M, j, k, hM⟩ := exists_pushout
    (W.cofibration_from_zero B (W.zeroIsZero.to_ B)) (W.zeroIsZero.to_ X)
  let hc := isCoproductOfIsInitialIsPushout j k _ _ W.zeroIsZero.isInitial hM.isColimit
  let a := BinaryCofan.IsColimit.desc hU (f ≫ j) k
  let b := BinaryCofan.IsColimit.desc hc l' (g ≫ r')
  have al : l ≫ a = f ≫ j := BinaryCofan.IsColimit.inl_desc hU _ _
  have ar : r ≫ a = k := BinaryCofan.IsColimit.inr_desc hU _ _
  have bl : j ≫ b = l' := BinaryCofan.IsColimit.inl_desc hc _ _
  have br : k ≫ b = g ≫ r' := BinaryCofan.IsColimit.inr_desc hc _ _
  have ca := W.cofibration_of_isPushout (binary_change_left hU hc f a al ar) hf
  have cb := W.cofibration_of_isPushout
    (binary_change_left (BinaryCofan.isColimitFlip hc) (BinaryCofan.isColimitFlip hT) g b br bl) hg
  have he : h = a ≫ b := by
    apply BinaryCofan.IsColimit.hom_ext hU
    all_goals simp only [BinaryCofan.mk_inl, BinaryCofan.mk_inr]
    · rw [hl, reassoc_of% al, bl]
    · rw [hr, reassoc_of% ar, br]
  rw [he]
  exact W.cofibrations.comp_mem _ _ ca cb

private theorem binary_weakEquivalence {A B X Y U T : C}
    {l : A ⟶ U} {r : X ⟶ U} {l' : B ⟶ T} {r' : Y ⟶ T}
    (hU : IsColimit (BinaryCofan.mk l r)) (hT : IsColimit (BinaryCofan.mk l' r'))
    (f : A ⟶ B) (g : X ⟶ Y) (h : U ⟶ T)
    (hl : l ≫ h = f ≫ l') (hr : r ≫ h = g ≫ r')
    (hf : W.weakEquivalences f) (hg : W.weakEquivalences g) : W.weakEquivalences h := by
  let hp := IsPushout.of_is_coproduct' hU W.zeroIsZero.isInitial
  let hq := IsPushout.of_is_coproduct' hT W.zeroIsZero.isInitial
  have hw := W.gluing hp hq (𝟙 W.zero) f g (W.zeroIsZero.eq_of_src _ _)
    (W.zeroIsZero.eq_of_src _ _) (W.cofibration_from_zero _ _) (W.cofibration_from_zero _ _)
    (W.weakEquivalences.id_mem _) hf hg
  convert hw using 1
  exact hp.hom_ext (hl.trans (hp.inl_desc _ _ _).symm) (hr.trans (hp.inr_desc _ _ _).symm)

private theorem maps {I : Type} [Finite I] (W : WaldhausenStructure C)
    {X Y : I → C} (P : FamilyCoproduct X) (Q : FamilyCoproduct Y) (f : X ⟶ Y) :
    ((∀ t, W.cofibrations (f t)) → W.cofibrations (P.map Q f)) ∧
    ((∀ t, W.weakEquivalences (f t)) → W.weakEquivalences (P.map Q f)) := by
  revert X Y
  refine Finite.induction_empty_option
    (P := fun I => ∀ {X Y : I → C} (P : FamilyCoproduct X) (Q : FamilyCoproduct Y) (f : X ⟶ Y),
      ((∀ t, W.cofibrations (f t)) → W.cofibrations (P.map Q f)) ∧
      ((∀ t, W.weakEquivalences (f t)) → W.weakEquivalences (P.map Q f))) ?_ ?_ ?_ I
  · intro J K e h X Y P Q f
    have h' := h (P.reindex e) (Q.reindex e) (fun t => f (e t))
    have he : (P.reindex e).map (Q.reindex e) (fun t => f (e t)) = P.map Q f := by
      apply P.hom_ext
      intro t
      obtain ⟨t,rfl⟩ := e.surjective t
      exact ((P.reindex e).ι_map (Q.reindex e) (fun t => f (e t)) t).trans (P.ι_map Q f _).symm
    rw [he] at h'
    exact ⟨fun h => h'.1 (fun t => h (e t)), fun h => h'.2 (fun t => h (e t))⟩
  · intro X Y P Q f
    haveI : IsIso (P.map Q f) :=
      (P.isZero (fun t => t.elim) W).isIso (Q.isZero (fun t => t.elim) W) _
    exact ⟨fun _ => cofibration_of_iso _, fun _ =>
      W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _)⟩
  · intro J _ h X Y P Q f
    let PX := FamilyCoproduct.choose W (fun t : J => X (some t))
    let QY := FamilyCoproduct.choose W (fun t : J => Y (some t))
    let g : (fun t : J => X (some t)) ⟶ (fun t : J => Y (some t)) := fun t => f (some t)
    have hr : PX.desc (fun t => P.ι (some t)) ≫ P.map Q f =
        PX.map QY g ≫ QY.desc (fun t => Q.ι (some t)) := by
      apply PX.hom_ext
      intro t
      simp [g]
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · exact binary_cofibration (P.tailBinary PX) (Q.tailBinary QY)
        (f none) (PX.map QY g) (P.map Q f) (P.ι_map Q f none) hr
        (hf none) ((h PX QY g).1 (fun t => hf (some t)))
    · exact binary_weakEquivalence (P.tailBinary PX) (Q.tailBinary QY)
        (f none) (PX.map QY g) (P.map Q f) (P.ι_map Q f none) hr
        (hf none) ((h PX QY g).2 (fun t => hf (some t)))


private theorem relative [Finite I] (W : WaldhausenStructure C)
    {A B X P : I → C} {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P}
    (A' : FamilyCoproduct A) (B' : FamilyCoproduct B)
    (X' : FamilyCoproduct X) (P' : FamilyCoproduct P)
    (sq : CommSq (A'.map B' i) (A'.map X' f) (B'.map P' j) (X'.map P' k))
    (h : ∀ t, CommSq (i t) (f t) (j t) (k t))
    (hr : ∀ t, IsRelativeCofibration W (h t)) :
    IsRelativeCofibration W sq := by
  classical
  choose L l m hL hcof using hr
  let LC := FamilyCoproduct.choose W L
  let d : L ⟶ P := fun t => (hL t).desc (j t) (k t) (h t).w
  let H := pushout A' B' X' LC hL
  have el : l ≫ d = j := funext fun t => (hL t).inl_desc _ _ _
  have em : m ≫ d = k := funext fun t => (hL t).inr_desc _ _ _
  have e : H.desc _ _ sq.w = LC.map P' d := by
    apply H.hom_ext
    · rw [H.inl_desc, ← map_comp, el]
    · rw [H.inr_desc, ← map_comp, em]
  exact ⟨LC.pt, _, _, H, e ▸ (maps W LC P' d).1 hcof⟩

end FamilyCoproduct

end Coproducts

section SplitFlags

open RelativeCofibrationSpec (summands SplitFlagData pointwiseFamily IsRelativeStructure)

private def slot (W : WaldhausenStructure C) (X : C) : Bool → C
  | true => X
  | false => W.zero

private def slotMap (W : WaldhausenStructure C) {X Y : C} (f : X ⟶ Y) :
    (a b : Bool) → slot W X a ⟶ slot W Y b
  | true, true => f
  | false, b => W.zeroIsZero.to_ (slot W Y b)
  | true, false => W.zeroIsZero.from_ X

private theorem slotMap_id (b : Bool) (X : C) : slotMap W (𝟙 X) b b = 𝟙 _ := by
  cases b
  · exact W.zeroIsZero.eq_of_src _ _
  · rfl

private theorem slotMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (a b c : Bool)
    (h : a = true → c = true → b = true) :
    slotMap W f a b ≫ slotMap W g b c = slotMap W (f ≫ g) a c := by
  cases a <;> cases c
  · exact W.zeroIsZero.eq_of_src _ _
  · exact W.zeroIsZero.eq_of_src _ _
  · exact W.zeroIsZero.eq_of_tgt _ _
  · cases h rfl rfl
    rfl

private def active (p : Ar n) (t : Fin n) : Bool :=
  decide (p.val.1.val ≤ t.val ∧ t.val < p.val.2.val)

private theorem active_diag (k : Fin (n + 1)) (t : Fin n) :
    active (diagonal k) t = false := by
  simp only [active, decide_eq_false_iff_not]
  omega

private theorem active_between {p q r : Ar n} (f : p ⟶ q) (g : q ⟶ r) (t : Fin n)
    (hp : active p t = true) (hr : active r t = true) : active q t = true := by
  have hf := leOfHom f
  have hg := leOfHom g
  simp only [active, decide_eq_true_eq] at hp hr ⊢
  exact ⟨(show q.val.1.val ≤ r.val.1.val from hg.1).trans hr.1,
    lt_of_lt_of_le hp.2 (show p.val.2.val ≤ q.val.2.val from hf.2)⟩

private theorem active_across {i j k : Fin (n + 1)} (h : i ≤ j) (l : j ≤ k) (t : Fin n)
    (ht : active (interval i j h) t = true) :
    active (interval i k (h.trans l)) t = true := by
  simp only [active, decide_eq_true_eq] at ht ⊢
  exact ⟨ht.1, lt_of_lt_of_le ht.2 l⟩

private abbrev pad (W : WaldhausenStructure C) (X : Fin n → C) (p : Ar n) : Fin n → C :=
  fun t => slot W (X t) (active p t)

private def paddedArrow (W : WaldhausenStructure C) (X : Fin n → C) {p q : Ar n}
    (_ : p ⟶ q) : pad W X p ⟶ pad W X q :=
  fun t => slotMap W (𝟙 (X t)) (active p t) (active q t)

private def paddedMap (W : WaldhausenStructure C) {X Y : Fin n → C}
    (f : X ⟶ Y) (p : Ar n) : pad W X p ⟶ pad W Y p :=
  fun t => slotMap W (f t) (active p t) (active p t)

private theorem paddedArrow_cofibration (X : Fin n → C) {i j k : Fin (n + 1)}
    (h : i ≤ j) (l : j ≤ k) (t : Fin n) :
    W.cofibrations (paddedArrow W X (across h l) t) := by
  have aux (a b : Bool) (h : a = true → b = true) :
      W.cofibrations (slotMap W (𝟙 (X t)) a b) := by
    cases a
    · exact W.cofibration_from_zero _ _
    · cases h rfl
      exact W.cofibrations.id_mem _
  exact aux _ _ (active_across h l t)

private theorem slot_pushout (W : WaldhausenStructure C) (X : C) (a b c d : Bool)
    (hc : c = false) (h : (a = b ∧ d = false) ∨ (a = false ∧ b = d)) :
    IsPushout (slotMap W (𝟙 X) a b) (slotMap W (𝟙 X) a c)
      (slotMap W (𝟙 X) b d) (slotMap W (𝟙 X) c d) := by
  subst c
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [slotMap_id, slotMap_id]
    exact IsPushout.of_id_fst
  · rw [slotMap_id, slotMap_id]
    exact IsPushout.of_id_snd

private theorem padded_sPushout (W : WaldhausenStructure C) (X : Fin n → C)
    {i j k : Fin (n + 1)} (h : i ≤ j) (l : j ≤ k) (t : Fin n) :
    IsPushout (paddedArrow W X (across h l) t) (paddedArrow W X (down h le_rfl) t)
      (paddedArrow W X (down h l) t) (paddedArrow W X (across le_rfl l) t) := by
  apply slot_pushout (W := W) (X := X t) _ _ _ _ (active_diag j t)
  by_cases ha : t.val < j.val
  · exact Or.inl ⟨by simp [active, ha, show t.val < k.val from ha.trans_le l],
      by simp [active, show ¬ j.val ≤ t.val by omega]⟩
  · exact Or.inr ⟨by simp [active, ha],
      by simp [active, show j.val ≤ t.val by omega, show i.val ≤ t.val by omega]⟩

private def splitCoproduct (W : WaldhausenStructure C) (X : Fin n → C) (p : Ar n) :
    FamilyCoproduct (pad W X p) :=
  FamilyCoproduct.choose W (pad W X p)

private def splitDiagram (W : WaldhausenStructure C) (X : Fin n → C) : Ar n ⥤ C where
  obj p := (splitCoproduct W X p).pt
  map {p q} g := (splitCoproduct W X p).map (splitCoproduct W X q) (paddedArrow W X g)
  map_id p := by
    have h : paddedArrow W X (𝟙 p) = 𝟙 _ := funext fun t => slotMap_id _ _
    rw [h, FamilyCoproduct.map_id]
  map_comp {p q r} f g := by
    rw [← FamilyCoproduct.map_comp]
    congr 1
    funext t
    exact ((slotMap_comp (𝟙 (X t)) (𝟙 (X t)) _ _ _ (active_between f g t)).trans
      (by rw [Category.id_comp]; rfl)).symm

private def splitObj (W : WaldhausenStructure C) (X : Fin n → C) : S W n :=
  ⟨splitDiagram W X,
    fun k => FamilyCoproduct.choose_pt_of_isZero W _ (fun t => by
      change IsZero (slot W (X t) (active (diagonal k) t))
      rw [active_diag]
      exact W.zeroIsZero),
    fun i j k h l => (FamilyCoproduct.maps W _ _ _).1 (paddedArrow_cofibration X h l),
    fun i j k h l => FamilyCoproduct.pushout _ _ _ _ (padded_sPushout W X h l)⟩

private def splitMap (W : WaldhausenStructure C) {X Y : Fin n → C} (f : X ⟶ Y) :
    splitObj W X ⟶ splitObj W Y := by
  refine ⟨{ app := fun p => (splitCoproduct W X p).map (splitCoproduct W Y p) (paddedMap W f p)
            naturality := ?_ }⟩
  intro p q g
  change (splitCoproduct W X p).map (splitCoproduct W X q) (paddedArrow W X g) ≫
      (splitCoproduct W X q).map (splitCoproduct W Y q) (paddedMap W f q) =
    (splitCoproduct W X p).map (splitCoproduct W Y p) (paddedMap W f p) ≫
      (splitCoproduct W Y p).map (splitCoproduct W Y q) (paddedArrow W Y g)
  rw [← FamilyCoproduct.map_comp, ← FamilyCoproduct.map_comp]
  congr 1
  funext t
  exact ((slotMap_comp (𝟙 (X t)) (f t) _ _ _ (fun _ h => h)).trans
    (by rw [Category.id_comp])).trans
    (((slotMap_comp (f t) (𝟙 (Y t)) _ _ _ (fun h _ => h)).trans (by rw [Category.comp_id])).symm)

def splitFlag (W : WaldhausenStructure C) (n : ℕ) : (Fin n → C) ⥤ S W n where
  obj := splitObj W
  map := splitMap W
  map_id X := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    change _ = 𝟙 _
    have h : paddedMap W (𝟙 X) p = 𝟙 _ := funext fun t => slotMap_id _ _
    exact (congrArg ((splitCoproduct W X p).map (splitCoproduct W X p)) h).trans
      ((splitCoproduct W X p).map_id)
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    change (splitCoproduct W X p).map (splitCoproduct W Z p) (paddedMap W (f ≫ g) p) =
      (splitCoproduct W X p).map (splitCoproduct W Y p) (paddedMap W f p) ≫
      (splitCoproduct W Y p).map (splitCoproduct W Z p) (paddedMap W g p)
    rw [← FamilyCoproduct.map_comp]
    congr 1
    funext t
    exact (slotMap_comp (f t) (g t) _ _ _ (fun h _ => h)).symm


private theorem slot_false_false {X Y : C} (f : X ⟶ Y) :
    slotMap W f false false = 𝟙 W.zero := W.zeroIsZero.eq_of_src _ _

private theorem slot_cofibration {X Y : C} (f : X ⟶ Y) (h : W.cofibrations f) (b : Bool) :
    W.cofibrations (slotMap W f b b) := by
  cases b
  · rw [slot_false_false]
    exact W.cofibrations.id_mem _
  · exact h

private theorem slot_weakEquivalence {X Y : C} (f : X ⟶ Y) (h : W.weakEquivalences f)
    (b : Bool) : W.weakEquivalences (slotMap W f b b) := by
  cases b
  · rw [slot_false_false]
    exact W.weakEquivalences.id_mem _
  · exact h

private theorem slot_preserves_pushout (W : WaldhausenStructure C) {A B X P : C}
    {i : A ⟶ B} {f : A ⟶ X} {j : B ⟶ P} {k : X ⟶ P}
    (h : IsPushout i f j k) (b : Bool) :
    IsPushout (slotMap W i b b) (slotMap W f b b) (slotMap W j b b) (slotMap W k b b) := by
  cases b
  · simpa only [slot_false_false] using (IsPushout.of_id_fst (f := 𝟙 W.zero))
  · exact h

private theorem slot_relative {X Y : C} {f : X ⟶ Y} (hf : W.cofibrations f)
    (a b : Bool) (hab : a = true → b = true)
    (sq : CommSq (slotMap W (𝟙 X) a b) (slotMap W f a a) (slotMap W f b b)
      (slotMap W (𝟙 Y) a b)) : IsRelativeCofibration W sq := by
  cases a with
  | false =>
    have hi : IsIso (slotMap W f false false) := W.zeroIsZero.isIso W.zeroIsZero _
    exact relative_of_left_iso sq hi (slot_cofibration f hf b)
  | true =>
    cases hab rfl
    haveI : IsIso (slotMap W (𝟙 X) true true) := inferInstanceAs (IsIso (𝟙 X))
    haveI : IsIso (slotMap W (𝟙 Y) true true) := inferInstanceAs (IsIso (𝟙 Y))
    exact relative_of_pushout (IsPushout.of_horiz_isIso sq)

private theorem slot_naturality (W : WaldhausenStructure C) {X Y : C} (f : X ⟶ Y)
    (a b : Bool) :
    CommSq (slotMap W (𝟙 X) a b) (slotMap W f a a) (slotMap W f b b) (slotMap W (𝟙 Y) a b) :=
  ⟨((slotMap_comp (𝟙 X) f _ _ _ (fun _ h => h)).trans (by rw [Category.id_comp])).trans
    (((slotMap_comp f (𝟙 Y) _ _ _ (fun h _ => h)).trans (by rw [Category.comp_id])).symm)⟩

private theorem split_preserves_cofibration {X Y : Fin n → C} {f : X ⟶ Y}
    (hf : ∀ t, W.cofibrations (f t)) : relativeCofibrations W n ((splitFlag W n).map f) := by
  refine ⟨fun j => (FamilyCoproduct.maps W _ _ _).1 (fun t => slot_cofibration (f t) (hf t) _),
    ?_⟩
  intro i j l
  exact FamilyCoproduct.relative W _ _ _ _
    (RelativeCofibrationSpec.horizontalSquare ((splitFlag W n).map f) (Fin.zero_le i) l.le)
    (fun t => slot_naturality W (f t) _ _)
    (fun t => slot_relative (hf t) _ _ (active_across (Fin.zero_le i) l.le t)
      (slot_naturality W (f t) _ _))

theorem splitFlag_isExact
    (F : WaldhausenStructure (Fin n → C)) (S' : WaldhausenStructure (S W n))
    (hF : pointwiseFamily W n F) (hS : IsRelativeStructure W n S') :
    _root_.Specs.KTheoryFoundations.Waldhausen.isExact F S' (splitFlag W n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF.1]
    let P : S W n := (splitFlag W n).obj (fun _ => W.zero)
    apply IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι (IsSObject W)) P
    refine P.obj.isZero fun p => (splitCoproduct W _ p).isZero (fun t => ?_) W
    change IsZero (slot W W.zero (active p t))
    cases active p t <;> exact W.zeroIsZero
  · intro X Y f hf
    rw [hS.2.1]
    exact split_preserves_cofibration ((hF.2.1 _ _ _).mp hf)
  · intro X Y f hf
    rw [hS.2.2]
    intro p
    exact (FamilyCoproduct.maps W _ _ _).2 (fun t =>
      slot_weakEquivalence (f t) ((hF.2.2 _ _ _).mp hf t) _)
  · intro A B X P i f j k hi h
    apply IsPushout.of_map_of_faithful (ObjectProperty.ι (IsSObject W))
    apply IsPushout.of_forall_isPushout_app
    intro p
    exact FamilyCoproduct.pushout _ _ _ _ (fun t =>
      slot_preserves_pushout W (family_pushout_app ((hF.2.1 _ _ _).mp hi) h t) (active p t))

private def slotIn (W : WaldhausenStructure C) (X : C) (b : Bool) (h : b = true) :
    X ⟶ slot W X b :=
  eqToHom (by rw [h]; rfl)

private instance slotIn_isIso (W : WaldhausenStructure C) (X : C) (b : Bool) (h : b = true) :
    IsIso (slotIn W X b h) := inferInstanceAs (IsIso (eqToHom _))

private theorem slotIn_naturality {X Y : C} (f : X ⟶ Y) (b : Bool) (h : b = true) :
    slotIn W X b h ≫ slotMap W f b b = f ≫ slotIn W Y b h := by
  subst b
  simp [slotIn, slotMap]

private theorem slotIn_retains (X : C) (a b : Bool) (ha : a = true) (hb : b = true) :
    slotIn W X a ha ≫ slotMap W (𝟙 X) a b = slotIn W X b hb := by
  subst a b
  simp [slotIn, slotMap]

private theorem slotIn_kills (X : C) (a b : Bool) (ha : a = true) (hb : b = false) :
    slotIn W X a ha ≫ slotMap W (𝟙 X) a b =
      W.zeroIsZero.from_ X ≫ W.zeroIsZero.to_ (slot W X b) := by
  subst a b
  exact W.zeroIsZero.eq_of_tgt _ _

private def splitIn (W : WaldhausenStructure C) (X : Fin n → C) (p : Ar n) (t : summands p) :
    X t.val ⟶ ((splitFlag W n ⋙ evalS W p).obj X) :=
  slotIn W (X t.val) (active p t.val) (decide_eq_true t.property) ≫ (splitCoproduct W X p).ι t.val

private def splitColimit (W : WaldhausenStructure C) (X : Fin n → C) (p : Ar n) :
    IsColimit (Cofan.mk ((splitFlag W n ⋙ evalS W p).obj X) (splitIn W X p)) := by
  let P := splitCoproduct W X p
  let legs (s : Cofan (fun t : summands p => X t.val)) (t : Fin n) : pad W X p t ⟶ s.pt :=
    if ht : active p t = true then
      inv (slotIn W (X t) (active p t) ht) ≫ s.inj ⟨t, of_decide_eq_true ht⟩
    else eqToHom (show pad W X p t = W.zero by
      change slot W (X t) (active p t) = W.zero
      rw [Bool.eq_false_iff.mpr ht]; rfl) ≫ W.zeroIsZero.to_ _
  refine Cofan.IsColimit.mk _ (fun s => P.desc (legs s)) ?_ ?_
  · intro s t
    change splitIn W X p t ≫ P.desc (legs s) = s.inj t
    unfold splitIn
    rw [Category.assoc, P.ι_desc]
    simp [legs, show active p t.val = true from decide_eq_true t.property]
  · intro s g hg
    apply P.hom_ext
    intro t
    rw [P.ι_desc]
    by_cases ht : active p t = true
    · have he := hg ⟨t, of_decide_eq_true ht⟩
      change (slotIn W (X t) (active p t) ht ≫ P.ι t) ≫ g = _ at he
      rw [← cancel_epi (slotIn W (X t) (active p t) ht)]
      simpa only [legs, dite_eq_left ht, Iso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc, Category.assoc] using he
    · have hz : IsZero (pad W X p t) := by
        change IsZero (slot W (X t) (active p t))
        rw [Bool.eq_false_iff.mpr ht]
        exact W.zeroIsZero
      exact hz.eq_of_src _ _

def splitFlag_data (W : WaldhausenStructure C) (n : ℕ) :
    SplitFlagData W n (splitFlag W n) := by
  refine ⟨splitIn W, splitColimit W, ?_, ?_, ?_⟩
  · intro X Y f p t
    change (slotIn W (X t.val) (active p t.val) _ ≫ (splitCoproduct W X p).ι t.val) ≫
        (splitCoproduct W X p).map (splitCoproduct W Y p) (paddedMap W f p) =
      f t.val ≫ slotIn W (Y t.val) (active p t.val) _ ≫ (splitCoproduct W Y p).ι t.val
    rw [Category.assoc, FamilyCoproduct.ι_map, ← Category.assoc]
    have h := slotIn_naturality (W := W) (f t.val) (active p t.val) (decide_eq_true t.property)
    exact (congrArg (· ≫ (splitCoproduct W Y p).ι t.val) h).trans (Category.assoc _ _ _)
  · intro X p q f t ht
    have hq : active q t.val = true := decide_eq_true
      ⟨ht, lt_of_lt_of_le t.property.2 (leOfHom f).2⟩
    change (slotIn W (X t.val) (active p t.val) _ ≫ (splitCoproduct W X p).ι t.val) ≫
        (splitCoproduct W X p).map (splitCoproduct W X q) (paddedArrow W X f) =
      slotIn W (X t.val) (active q t.val) hq ≫ (splitCoproduct W X q).ι t.val
    rw [Category.assoc, FamilyCoproduct.ι_map, ← Category.assoc]
    exact congrArg (· ≫ (splitCoproduct W X q).ι t.val) (slotIn_retains _ _ _ _ hq)
  · intro X p q f t ht
    have hq : active q t.val = false := by simp [active, show ¬ q.val.1.val ≤ t.val.val by omega]
    change (slotIn W (X t.val) (active p t.val) _ ≫ (splitCoproduct W X p).ι t.val) ≫
        (splitCoproduct W X p).map (splitCoproduct W X q) (paddedArrow W X f) = _
    rw [Category.assoc, FamilyCoproduct.ι_map, ← Category.assoc]
    change (slotIn W (X t.val) (active p t.val) _ ≫ slotMap W (𝟙 _) _ _) ≫ _ = _
    rw [slotIn_kills _ _ _ _ hq, Category.assoc]
    congr 1
    exact W.zeroIsZero.eq_of_src _ _

theorem splitFlag_exact : RelativeCofibrationSpec.SplitFlagExact :=
  fun W n F S' hF hS => ⟨splitFlag W n, splitFlag_isExact F S' hF hS, ⟨splitFlag_data W n⟩⟩

end SplitFlags

end KTheoryFoundations.Waldhausen
