import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.VerticalExactSequence
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.RelativeCofibrations

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace KTheoryFoundations.Waldhausen.VerticalExactSequence

open SConstructionSpec (S IsSObject row across)
open RelativeCofibrationSpec (horizontalSquare)

set_option backward.isDefEq.respectTransparency false

abbrev mapTransformation := @VerticalExactSequenceSpec.mapTransformation

private theorem relative_flip {D : Type u} [SmallCategory D] {V : WaldhausenStructure D}
    {A B X Y : D} {f : A ⟶ B} {g : A ⟶ X} {b : B ⟶ Y} {x : X ⟶ Y}
    {sq : CommSq f g b x} (h : IsRelativeCofibration V sq) :
    IsRelativeCofibration V sq.flip := by
  obtain ⟨P, j, k, hp, hc⟩ := h
  refine ⟨P, k, j, hp.flip, ?_⟩
  have e : hp.flip.desc x b sq.flip.w = hp.desc b x sq.w := by
    apply hp.flip.hom_ext
    · rw [IsPushout.inl_desc, hp.inr_desc]
    · rw [IsPushout.inr_desc, hp.inl_desc]
  rw [e]
  exact hc

/-- The latching pushout of two pointwise comparisons is computed by first
forming the pushout of the original row entries. -/
private theorem relative_comparison
    {C D : Type u} [SmallCategory C] [SmallCategory D] {V : WaldhausenStructure D}
    {F G : C ⥤ D} (i : F ⟶ G)
    {A B A' B' L : C} {a : A ⟶ B} {u₀ : A ⟶ A'} {u₁ : B ⟶ B'}
    {b : A' ⟶ B'} {l : B ⟶ L} {r : A' ⟶ L} {d : L ⟶ B'}
    (hl : l ≫ d = u₁) (hr : r ≫ d = b)
    (hF : IsPushout (F.map a) (F.map u₀) (F.map l) (F.map r))
    (hG : IsPushout (G.map a) (G.map u₀) (G.map l) (G.map r))
    (hd : IsRelativeCofibration V (⟨(i.naturality d).symm⟩ :
      CommSq (i.app L) (F.map d) (G.map d) (i.app B')))
    {P Q : D} {j₀ : G.obj A ⟶ P} {k₀ : F.obj A' ⟶ P}
    {j₁ : G.obj B ⟶ Q} {k₁ : F.obj B' ⟶ Q}
    (hP : IsPushout (i.app A) (F.map u₀) j₀ k₀)
    (hQ : IsPushout (i.app B) (F.map u₁) j₁ k₁)
    {s : P ⟶ Q} {t : P ⟶ G.obj A'} {e : Q ⟶ G.obj B'}
    (hsj : j₀ ≫ s = G.map a ≫ j₁) (hsk : k₀ ≫ s = F.map b ≫ k₁)
    (htj : j₀ ≫ t = G.map u₀) (htk : k₀ ≫ t = i.app A')
    (hej : j₁ ≫ e = G.map u₁) (hek : k₁ ≫ e = i.app B')
    (sq : CommSq s t e (G.map b)) : IsRelativeCofibration V sq := by
  obtain ⟨T, j, k, hT, hc⟩ := hd
  have Fl : F.map l ≫ F.map d = F.map u₁ := (F.map_comp _ _).symm.trans (congrArg F.map hl)
  have Fr : F.map r ≫ F.map d = F.map b := (F.map_comp _ _).symm.trans (congrArg F.map hr)
  have Gl : G.map l ≫ G.map d = G.map u₁ := (G.map_comp _ _).symm.trans (congrArg G.map hl)
  have Gr : G.map r ≫ G.map d = G.map b := (G.map_comp _ _).symm.trans (congrArg G.map hr)
  let m : Q ⟶ T := hQ.desc (G.map l ≫ j) k (by
    rw [← Category.assoc, ← i.naturality l, Category.assoc, hT.w, ← Category.assoc, Fl])
  let n : G.obj A' ⟶ T := G.map r ≫ j
  have hjm : j₁ ≫ m = G.map l ≫ j := hQ.inl_desc _ _ _
  have hkm : k₁ ≫ m = k := hQ.inr_desc _ _ _
  have latch : IsPushout s t m n := by
    refine IsPushout.mk' ?_ ?_ ?_
    · apply hP.hom_ext
      · simp only [reassoc_of% hsj, reassoc_of% htj, hjm, n, reassoc_of% hG.w]
      · simp only [reassoc_of% hsk, reassoc_of% htk, hkm, n,
          ← reassoc_of% (i.naturality r)]
        rw [hT.w, reassoc_of% Fr]
    · intro X f g hm hn
      apply hT.hom_ext
      · apply hG.hom_ext
        · simpa only [reassoc_of% hjm] using congrArg (fun x => j₁ ≫ x) hm
        · simpa only [n, Category.assoc] using hn
      · simpa only [reassoc_of% hkm] using congrArg (fun x => k₁ ≫ x) hm
    · intro X x y hxy
      have hjxy : G.map a ≫ j₁ ≫ x = G.map u₀ ≫ y := by
        simpa only [reassoc_of% hsj, reassoc_of% htj] using congrArg (fun q => j₀ ≫ q) hxy
      have hkxy : F.map b ≫ k₁ ≫ x = i.app A' ≫ y := by
        simpa only [reassoc_of% hsk, reassoc_of% htk] using congrArg (fun q => k₀ ≫ q) hxy
      let z : G.obj L ⟶ X := hG.desc (j₁ ≫ x) y hjxy
      have hlz : G.map l ≫ z = j₁ ≫ x := hG.inl_desc _ _ _
      have hrz : G.map r ≫ z = y := hG.inr_desc _ _ _
      have hz : i.app L ≫ z = F.map d ≫ k₁ ≫ x := by
        apply hF.hom_ext
        · rw [reassoc_of% (i.naturality l), hlz, reassoc_of% Fl, reassoc_of% hQ.w]
        · rw [reassoc_of% (i.naturality r), hrz, reassoc_of% Fr, hkxy]
      let w := hT.desc z (k₁ ≫ x) hz
      refine ⟨w, hQ.hom_ext ?_ ?_, ?_⟩
      · rw [reassoc_of% hjm, hT.inl_desc, hlz]
      · rw [reassoc_of% hkm, hT.inr_desc]
      · dsimp only [n]
        rw [Category.assoc, hT.inl_desc, hrz]
  refine ⟨T, m, n, latch, ?_⟩
  let δ := hT.desc (G.map d) (i.app B') (i.naturality d).symm
  have hmδ : m ≫ δ = e := by
    apply hQ.hom_ext
    · rw [reassoc_of% hjm, hT.inl_desc, Gl, hej]
    · rw [reassoc_of% hkm, hT.inr_desc, hek]
  have hnδ : n ≫ δ = G.map b := by
    dsimp only [n]
    rw [Category.assoc, hT.inl_desc, Gr]
  have heq : latch.desc e (G.map b) sq.w = δ := by
    apply latch.hom_ext
    · rw [latch.inl_desc, hmδ]
    · rw [latch.inr_desc, hnδ]
  rw [heq]
  exact hc

/-- An exact natural cofibration sequence lifts to the relative Waldhausen
structures on the actual quotient-diagram stages. -/
theorem map_exactSequence : VerticalExactSequenceSpec.MapExactSequence := by
  intro C D _ _ W V n Wn Vn hWn hVn F G H i p hi hF hG hH eF eG eH
  let FS := SConstructionSpec.mapSStrict W V F.val F.property hF n
  let GS := SConstructionSpec.mapSStrict W V G.val G.property hG n
  let HS := SConstructionSpec.mapSStrict W V H.val H.property hH n
  let I : FS ⟶ GS := mapTransformation i hF hG n
  let J : GS ⟶ HS := mapTransformation p hG hH n
  have hI (A : S W n) : Vn.cofibrations (I.app A) := by
    rw [hVn.2.1]
    constructor
    · intro a
      exact (hi.1 (A.obj.obj (row a))).1
    · intro a b hab
      let g := A.obj.map (across (Fin.zero_le a) hab.le)
      exact relative_flip (sq := ⟨(i.naturality g).symm⟩)
        (hi.2 g (A.property.2.1 0 a b (Fin.zero_le a) hab.le))
  refine ⟨?_, ?_⟩
  · intro A
    change IsCofibrationSequence Vn (I.app A) (J.app A)
    refine ⟨hI A, ?_⟩
    apply IsPushout.of_map_of_faithful (ObjectProperty.ι (IsSObject V))
    apply IsPushout.of_forall_isPushout_app
    intro t
    have hz : Vn.zero.obj.obj t = V.zero :=
      congrArg (fun Z : S V n => Z.obj.obj t) hVn.1
    have hz' : IsZero (Vn.zero.obj.obj t) := hz.symm ▸ V.zeroIsZero
    exact (hi.1 (A.obj.obj t)).2.of_iso
      (Iso.refl _) (Iso.refl _) (V.zeroIsZero.iso hz') (Iso.refl _)
      (by simp; rfl) (hz'.eq_of_tgt _ _) (by simp; rfl) (V.zeroIsZero.eq_of_src _ _)
  · intro A B f hf
    let sq : CommSq (I.app A) (FS.map f) (GS.map f) (I.app B) :=
      ⟨(I.naturality f).symm⟩
    change IsRelativeCofibration Vn sq
    let _ := Vn.hasPushout (I.app A) (FS.map f) (hI A)
    let P := pushout (I.app A) (FS.map f)
    let j : GS.obj A ⟶ P := pushout.inl (I.app A) (FS.map f)
    let k : FS.obj B ⟶ P := pushout.inr (I.app A) (FS.map f)
    have hp : IsPushout (I.app A) (FS.map f) j k := IsPushout.of_hasPushout _ _
    let e := hp.desc (GS.map f) (I.app B) sq.w
    refine ⟨P, j, k, hp, ?_⟩
    change Vn.cofibrations e
    have hpw := sPushout_isPointwise V n (hVn.2.1 ▸ hI A) hp
    rw [hWn.2.1] at hf
    have hfEntries := (relativeOnSubquotients W n hf).1
    have hj (t : SConstructionSpec.Ar n) :
        j.hom.app t ≫ e.hom.app t = G.val.map (f.hom.app t) :=
      congrArg (fun g => (evalS V t).map g) (hp.inl_desc _ _ _)
    have hk (t : SConstructionSpec.Ar n) :
        k.hom.app t ≫ e.hom.app t = i.app (B.obj.obj t) :=
      congrArg (fun g => (evalS V t).map g) (hp.inr_desc _ _ _)
    rw [hVn.2.1]
    constructor
    · intro a
      let r := row a
      have hs := hi.2 (f.hom.app r) (hfEntries r)
      have hc := (isRelativeCofibration_iff V ⟨(i.naturality (f.hom.app r)).symm⟩ (hpw r)).mp hs
      have eq : (hpw r).desc (G.val.map (f.hom.app r)) (i.app (B.obj.obj r))
          (i.naturality (f.hom.app r)).symm = e.hom.app r :=
        (hpw r).hom_ext (by rw [IsPushout.inl_desc, hj]) (by rw [IsPushout.inr_desc, hk])
      exact eq ▸ hc
    · intro a b hab
      let w := across (Fin.zero_le a) hab.le
      obtain ⟨L, l, r, hL, hd⟩ := hf.2 a b hab
      let d := hL.desc (f.hom.app (row b)) (B.obj.map w) (f.hom.naturality w)
      have hl : l ≫ d = f.hom.app (row b) := hL.inl_desc _ _ _
      have hr : r ≫ d = B.obj.map w := hL.inr_desc _ _ _
      have ha := A.property.2.1 0 a b (Fin.zero_le a) hab.le
      exact relative_comparison i hl hr (F.property.2.2.2 ha hL) (G.property.2.2.2 ha hL)
        (hi.2 d hd) (hpw (row a)) (hpw (row b))
        (j.hom.naturality w).symm (k.hom.naturality w).symm
        (hj (row a)) (hk (row a)) (hj (row b)) (hk (row b))
        (horizontalSquare e (Fin.zero_le a) hab.le)

end KTheoryFoundations.Waldhausen.VerticalExactSequence
