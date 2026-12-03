import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.AdditivitySourceMark
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ExtensionCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenCategory
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Functor.Currying

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace KTheoryFoundations.AdditivitySourceMark

noncomputable section

open private conflation_of_pushout from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.GabrielQuillen

abbrev Marked := @SourceMarkData.Marked
abbrev Normalized := @SourceMarkData.Normalized

section Squares

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
  (A : ExactStructure C)

/-- Two kernel sequences with a common cokernel give a pullback on the left. -/
private theorem pullback_of_kernel_rows {U V X Y Z : C}
    {i : U ⟶ V} {j : X ⟶ Y} {p : V ⟶ Z} {q : Y ⟶ Z}
    {a : U ⟶ X} {b : V ⟶ Y} {wi : i ≫ p = 0} {wj : j ≫ q = 0}
    (hi : IsLimit (KernelFork.ofι i wi)) (hj : Mono j)
    (h₁ : i ≫ b = a ≫ j) (h₂ : b ≫ q = p) : IsPullback i a b j := by
  let := hj
  refine IsPullback.of_isLimit (c := PullbackCone.mk i a h₁) ?_
  let lift (s : PullbackCone b j) := KernelFork.IsLimit.lift' hi s.fst (by
    rw [← h₂, ← Category.assoc, s.condition, Category.assoc, wj, comp_zero])
  refine PullbackCone.IsLimit.mk _ (fun s => (lift s).1) ?_ ?_ ?_
  · intro s
    exact (lift s).2
  · intro s
    apply (cancel_mono j).1
    have hl : (lift s).1 ≫ i = s.fst := (lift s).2
    rw [Category.assoc, ← h₁, ← Category.assoc, hl, s.condition]
  · intro s m hm _
    let : Mono i := mono_of_isLimit_fork hi
    exact (cancel_mono i).1 (hm.trans (lift s).2.symm)

/-- Two cokernel sequences with a common kernel give a pushout on the right. -/
private theorem pushout_of_cokernel_rows {U V X Y K : C}
    {p : U ⟶ X} {q : V ⟶ Y} {i : U ⟶ V} {j : X ⟶ Y}
    {k : K ⟶ U} {w : k ≫ p = 0} {wq : (k ≫ i) ≫ q = 0} (hp : Epi p)
    (hq : IsColimit (CokernelCofork.ofπ q wq))
    (h : p ≫ j = i ≫ q) : IsPushout p i j q := by
  let := hp
  refine IsPushout.of_isColimit (c := PushoutCocone.mk j q h) ?_
  let desc (s : PushoutCocone p i) := CokernelCofork.IsColimit.desc' hq s.inr (by
    rw [Category.assoc, ← s.condition, ← Category.assoc, w, zero_comp])
  refine PushoutCocone.IsColimit.mk _ (fun s => (desc s).1) ?_ ?_ ?_
  · intro s
    apply (cancel_epi p).1
    have hd : q ≫ (desc s).1 = s.inr := (desc s).2
    rw [← Category.assoc, h, Category.assoc, hd, s.condition]
  · intro s
    exact (desc s).2
  · intro s m _ hm
    let : Epi q := epi_of_isColimit_cofork hq
    exact (cancel_epi q).1 (hm.trans (desc s).2.symm)

/-- Taking a pullback of a deflation transports its kernel. -/
private def kernel_pullback {P V X Y K : C}
    {i : P ⟶ V} {p : P ⟶ X} {q : V ⟶ Y} {j : X ⟶ Y} {k : K ⟶ V}
    {w : k ≫ q = 0} (hk : IsLimit (KernelFork.ofι k w)) (sq : IsPullback i p q j) :
    let l := sq.lift k 0 (by simp [w])
    IsLimit (KernelFork.ofι l (sq.lift_snd _ _ _)) := by
  let l := sq.lift k 0 (by simp [w])
  refine KernelFork.IsLimit.ofι l (sq.lift_snd _ _ _)
    (fun f hf => (KernelFork.IsLimit.lift' hk (f ≫ i)
      (by rw [Category.assoc, sq.w, ← Category.assoc, hf, zero_comp])).1) ?_ ?_
  · intro W f hf
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst]
      exact (KernelFork.IsLimit.lift' hk (f ≫ i) _).2
    · rw [Category.assoc, sq.lift_snd, comp_zero, hf]
  · intro W f hf m hm
    let : Mono k := mono_of_isLimit_fork hk
    apply (cancel_mono k).1
    calc
      m ≫ k = (m ≫ l) ≫ i := by rw [Category.assoc, sq.lift_fst]
      _ = f ≫ i := by rw [hm]
      _ = _ := (KernelFork.IsLimit.lift' hk (f ≫ i) _).2.symm

private theorem mixed_pullback_pushout {P V X Y : C}
    {i : P ⟶ V} {p : P ⟶ X} {q : V ⟶ Y} {j : X ⟶ Y}
    (hq : A.AdmissibleEpi q) (sq : IsPullback i p q j) :
    IsPushout i p q j := by
  obtain ⟨K, k, w, hk⟩ := hq
  have hp := A.admissibleEpi_of_isPullback (A.admissibleEpi_g hk) sq
  let l := sq.lift k 0 (by simp [w])
  have hl : l ≫ i = k := sq.lift_fst _ _ _
  have wq : (l ≫ i) ≫ q = 0 := by rw [hl, w]
  have hq' : IsColimit (CokernelCofork.ofπ q wq) := by
    revert wq
    rw [hl]
    intro
    exact A.gIsCokernel hk
  exact (pushout_of_cokernel_rows (w := sq.lift_snd k (0 : K ⟶ X) _)
    (A.epi_of_admissibleEpi hp) hq' sq.w.symm).flip

/-- Pushing a deflation across an inflation gives a bicartesian square. -/
private theorem mixed_pushout {U V X Y : C} {i : U ⟶ V} {p : U ⟶ X}
    {q : V ⟶ Y} {j : X ⟶ Y} (hi : A.AdmissibleMono i) (hp : A.AdmissibleEpi p)
    (sq : IsPushout i p q j) : IsPullback i p q j ∧ A.AdmissibleEpi q := by
  have hj := A.admissibleMono_of_isPushout hi sq
  obtain ⟨Z, r, w, hr⟩ := hi
  obtain ⟨r', w', hr', hq⟩ := conflation_of_pushout A hr sq hj
  refine ⟨pullback_of_kernel_rows (wj := w') (A.fIsKernel hr) (A.mono_of_admissibleMono hj) sq.w hq, ?_⟩
  obtain ⟨K, k, wk, hk⟩ := hp
  have wq : (k ≫ i) ≫ q = 0 := by rw [Category.assoc, sq.w, ← Category.assoc, wk, zero_comp]
  have hc : IsColimit (CokernelCofork.ofπ q wq) := by
    let : Epi q := sq.epi_inl_of_epi (A.epi_of_admissibleEpi (A.admissibleEpi_g hk))
    apply CokernelCofork.IsColimit.ofπ' q wq
    intro W t ht
    let d := CokernelCofork.IsColimit.desc' (A.gIsCokernel hk) (i ≫ t)
      (by simpa only [Category.assoc] using ht)
    refine ⟨sq.desc t d.1 (d.2.symm), sq.inl_desc _ _ _⟩
  exact A.admissibleEpi_g
    (A.conflation_of_isCokernel (S := ShortComplex.mk (k ≫ i) q wq)
      (A.admissibleMono_comp (A.admissibleMono_f hk) ⟨Z, r, w, hr⟩) hc)

end Squares

section Rows

open ExtensionCategoryData (Extensions source middle quotient termwise)
variable {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructure E}

private abbrev s (X : Extensions A) := X.obj.X₁
private abbrev m (X : Extensions A) := X.obj.X₂
private abbrev q (X : Extensions A) := X.obj.X₃
private abbrev f (X : Extensions A) := X.obj.f
private abbrev g (X : Extensions A) := X.obj.g
private abbrev sMap {X Y : Extensions A} (a : X ⟶ Y) := a.hom.τ₁
private abbrev mMap {X Y : Extensions A} (a : X ⟶ Y) := a.hom.τ₂
private abbrev qMap {X Y : Extensions A} (a : X ⟶ Y) := a.hom.τ₃

@[reassoc] private theorem commLeft {X Y : Extensions A} (a : X ⟶ Y) :
    f X ≫ mMap a = sMap a ≫ f Y := a.hom.comm₁₂.symm

@[reassoc] private theorem commRight {X Y : Extensions A} (a : X ⟶ Y) :
    mMap a ≫ g Y = g X ≫ qMap a := a.hom.comm₂₃

private theorem row_ext {X Y : Extensions A} {a b : X ⟶ Y}
    (h₁ : sMap a = sMap b) (h₂ : mMap a = mMap b) (h₃ : qMap a = qMap b) : a = b :=
  (ExtensionCategoryData.forget A).map_injective (ShortComplex.hom_ext _ _ h₁ h₂ h₃)

private def rowHom {X Y : Extensions A}
    (a : s X ⟶ s Y) (b : m X ⟶ m Y) (c : q X ⟶ q Y)
    (h₁ : f X ≫ b = a ≫ f Y) (h₂ : b ≫ g Y = g X ≫ c) : X ⟶ Y :=
  ObjectProperty.homMk (ShortComplex.homMk a b c h₁.symm h₂)

private theorem row_iso {X Y : Extensions A} (a : X ⟶ Y)
    (hs : IsIso (sMap a)) (hq : IsIso (qMap a)) : IsIso a := by
  let ab := (GabrielQuillen.abelian_additiveSheaves A).some
  let J := GabrielQuillen.yoneda A
  let φ := J.mapShortComplex.map a.hom
  let : IsIso φ.τ₁ := J.map_isIso (sMap a)
  let : IsIso φ.τ₃ := J.map_isIso (qMap a)
  have hm : IsIso φ.τ₂ := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ
    (GabrielQuillen.map_conflation A X.obj X.property)
    (GabrielQuillen.map_conflation A Y.obj Y.property)
  let : IsIso (J.map (mMap a)) := hm
  let : IsIso (mMap a) := isIso_of_reflects_iso _ J
  let : IsIso ((ExtensionCategoryData.forget A).map a) := ShortComplex.isIso_of_isIso a.hom
  exact isIso_of_reflects_iso a (ExtensionCategoryData.forget A)

private theorem push_row (X : Extensions A) {S : E} (a : s X ⟶ S) :
    ∃ (Y : Extensions A) (u : X ⟶ Y) (hs : s Y = S) (hq : q Y = q X),
      sMap u ≫ eqToHom hs = a ∧ qMap u = eqToHom hq.symm ∧
      IsPushout (f X) (sMap u) (mMap u) (f Y) := by
  obtain ⟨B, j, i, sq, hi⟩ := A.admissibleMono_pushout
    (A.admissibleMono_f X.property) a
  obtain ⟨p, w, h, hp⟩ := conflation_of_pushout A X.property sq hi
  let Y : Extensions A := ⟨ShortComplex.mk i p w, h⟩
  exact ⟨Y, rowHom a j (𝟙 _) sq.w (by simpa [Y] using hp), rfl, rfl,
    Category.comp_id _, rfl, sq⟩

private theorem row_left_pushout {X Y : Extensions A} (u : X ⟶ Y) (hq : IsIso (qMap u)) :
    IsPushout (f X) (sMap u) (mMap u) (f Y) := by
  obtain ⟨Z, j, hs, hq', hj, hjq, sq⟩ := push_row X (sMap u)
  let b := sq.desc (mMap u) (eqToHom hs ≫ f Y) (by rw [commLeft, ← Category.assoc, hj])
  have hb₁ : mMap j ≫ b = mMap u := sq.inl_desc _ _ _
  have hb₂ : f Z ≫ b = eqToHom hs ≫ f Y := sq.inr_desc _ _ _
  have hz : b ≫ g Y = g Z ≫ (eqToHom hq' ≫ qMap u) := by
    apply sq.hom_ext
    · rw [← Category.assoc, hb₁, commRight, ← Category.assoc, commRight]
      simp [hjq]
    · rw [← Category.assoc, hb₂, Category.assoc, Y.obj.zero, comp_zero,
        ← Category.assoc, Z.obj.zero, zero_comp]
  let k : Z ⟶ Y := rowHom (eqToHom hs) b (eqToHom hq' ≫ qMap u) hb₂ hz
  have hk : IsIso k := row_iso k (by change IsIso (eqToHom hs); infer_instance)
    (by change IsIso (eqToHom hq' ≫ qMap u); infer_instance)
  let : IsIso b := (middle A).map_isIso k
  exact sq.of_iso (Iso.refl _) (Iso.refl _) (eqToIso hs) (asIso b)
    (by simp) (by simpa using hj) (by simpa using hb₁) (by simpa using hb₂)

private theorem identity_zero_row (X : E) :
    A.IsConflation (ShortComplex.mk (𝟙 X) (0 : X ⟶ (0 : E)) (by simp)) := by
  apply A.split_isConflation
  exact ⟨{ r := 𝟙 X, s := 0, f_r := by simp, s_g := by subsingleton, id := by simp }⟩

private theorem zero_identity_row (X : E) :
    A.IsConflation (ShortComplex.mk (0 : (0 : E) ⟶ X) (𝟙 X) (by simp)) := by
  apply A.split_isConflation
  exact ⟨{ r := 0, s := 𝟙 X, f_r := by subsingleton, s_g := by simp, id := by simp }⟩

variable [HasFiniteBiproducts (Extensions A)] {T : ExactStructure (Extensions A)}
  (hT : ∀ S, T.IsConflation S ↔ termwise A S)

include hT

/-- A change of source by an inflation induces an inflation of extensions. -/
private theorem row_mono_of_source {X Y : Extensions A} (u : X ⟶ Y)
    (hu : A.AdmissibleMono (sMap u)) (hq : IsIso (qMap u)) :
    T.AdmissibleMono u := by
  have sq := row_left_pushout u hq
  obtain ⟨Z, p, w, hp⟩ := hu
  have hi := A.admissibleMono_of_isPushout (A.admissibleMono_f hp) sq.flip
  obtain ⟨p', w', hp', hcomm⟩ := conflation_of_pushout A hp sq.flip hi
  let Z' : Extensions A :=
    ⟨ShortComplex.mk (𝟙 Z) (0 : Z ⟶ (0 : E)) (by simp), identity_zero_row Z⟩
  let v : Y ⟶ Z' := rowHom p p' 0 (by change f Y ≫ p' = p ≫ 𝟙 Z; simpa using hcomm)
    (by change p' ≫ 0 = g Y ≫ 0; simp)
  have hz : u ≫ v = 0 := row_ext w w' (by change qMap u ≫ 0 = 0; simp)
  refine ⟨Z', v, hz, (hT _).2 ⟨hp, hp', ?_⟩⟩
  let S := ShortComplex.mk (qMap u) (0 : q Y ⟶ (0 : E)) (by simp)
  refine A.conflation_of_iso (S := ShortComplex.mk (𝟙 (q X)) (0 : q X ⟶ (0 : E)) (by simp))
    (T := S) ?_ (identity_zero_row (q X))
  exact ShortComplex.isoMk (Iso.refl _) (asIso (qMap u)) (Iso.refl _) (by simp [S]) (by simp [S])

/-- Pull back the quotient of a row along an inflation. -/
private theorem pull_row_mono (Y : Extensions A) {Q : E} (i : Q ⟶ q Y)
    (hi : A.AdmissibleMono i) :
    ∃ (D : Extensions A) (r : D ⟶ Y) (hs : s D = s Y) (hq : q D = Q),
      sMap r = eqToHom hs ∧ qMap r = eqToHom hq ≫ i ∧
      IsPullback (mMap r) (g D) (g Y) (qMap r) ∧ T.AdmissibleMono r := by
  obtain ⟨B, b, p, sq, hp⟩ := A.admissibleEpi_pullback
    (A.admissibleEpi_g Y.property) i
  let d := sq.lift (f Y) 0 (by simp [Y.obj.zero])
  have wd : d ≫ p = 0 := sq.lift_snd _ _ _
  have hd := A.conflation_of_isKernel (S := ShortComplex.mk d p wd) hp
    (kernel_pullback (A.fIsKernel Y.property) sq)
  let D : Extensions A := ⟨ShortComplex.mk d p wd, hd⟩
  let r : D ⟶ Y := rowHom (𝟙 _) b i (by change d ≫ b = 𝟙 _ ≫ f Y; rw [Category.id_comp]; exact sq.lift_fst _ _ _) sq.w
  obtain ⟨Z, c, wc, hc⟩ := hi
  have hbc : b ≫ (g Y ≫ c) = 0 := by
    rw [← Category.assoc, sq.w, Category.assoc, wc, comp_zero]
  have hker : IsLimit (KernelFork.ofι b hbc) := by
    let K : IsLimit (KernelFork.ofι i wc) := A.fIsKernel hc
    let lift {W : E} (t : W ⟶ m Y) (ht : t ≫ (g Y ≫ c) = 0) :=
      KernelFork.IsLimit.lift' K (t ≫ g Y) (by simpa only [Category.assoc] using ht)
    refine KernelFork.IsLimit.ofι b hbc
      (fun t ht => sq.lift t (lift t ht).1 (lift t ht).2.symm)
      (fun t ht => sq.lift_fst _ _ _) ?_
    intro W t ht k hk
    apply sq.hom_ext
    · exact hk.trans (sq.lift_fst t (lift t ht).1 (lift t ht).2.symm).symm
    · let : Mono i := A.mono_of_admissibleMono (A.admissibleMono_f hc)
      apply (cancel_mono i).1
      have hfac := sq.lift_snd t (lift t ht).1 (lift t ht).2.symm
      rw [Category.assoc, ← sq.w, ← Category.assoc, hk, hfac]
      exact (lift t ht).2.symm
  have hb := A.conflation_of_isKernel (S := ShortComplex.mk b (g Y ≫ c) hbc)
    (A.admissibleEpi_comp (A.admissibleEpi_g Y.property) (A.admissibleEpi_g hc)) hker
  let Z' : Extensions A :=
    ⟨ShortComplex.mk (0 : (0 : E) ⟶ Z) (𝟙 Z) (by simp), zero_identity_row Z⟩
  let v : Y ⟶ Z' := rowHom 0 (g Y ≫ c) c (by simp [Y.obj.zero_assoc]) (by change (g Y ≫ c) ≫ 𝟙 Z = g Y ≫ c; simp)
  have hz : r ≫ v = 0 := row_ext (by change 𝟙 _ ≫ 0 = 0; simp) hbc wc
  exact ⟨D, r, rfl, rfl, rfl, (Category.id_comp _).symm, sq,
    ⟨Z', v, hz, (hT _).2 ⟨identity_zero_row (s Y), hb, hc⟩⟩⟩

omit hT in
private theorem row_pushout {P X D B : Extensions A}
    {l : P ⟶ X} {j : P ⟶ D} {a : X ⟶ B} {b : D ⟶ B} (w : l ≫ a = j ≫ b)
    (S : IsPushout (sMap l) (sMap j) (sMap a) (sMap b))
    (M : IsPushout (mMap l) (mMap j) (mMap a) (mMap b))
    (Q : IsPushout (qMap l) (qMap j) (qMap a) (qMap b)) : IsPushout l j a b := by
  let desc (c : PushoutCocone l j) : B ⟶ c.pt := by
    have ws : sMap l ≫ sMap c.inl = sMap j ≫ sMap c.inr := congrArg sMap c.condition
    have wm : mMap l ≫ mMap c.inl = mMap j ≫ mMap c.inr := congrArg mMap c.condition
    have wq : qMap l ≫ qMap c.inl = qMap j ≫ qMap c.inr := congrArg qMap c.condition
    refine rowHom (S.desc _ _ ws) (M.desc _ _ wm) (Q.desc _ _ wq) ?_ ?_
    · apply S.hom_ext
      · rw [← Category.assoc, ← commLeft, Category.assoc, M.inl_desc,
          ← Category.assoc, S.inl_desc, commLeft]
      · rw [← Category.assoc, ← commLeft, Category.assoc, M.inr_desc,
          ← Category.assoc, S.inr_desc, commLeft]
    · apply M.hom_ext
      · rw [← Category.assoc, M.inl_desc, commRight, ← Category.assoc, commRight,
          Category.assoc, Q.inl_desc]
      · rw [← Category.assoc, M.inr_desc, commRight, ← Category.assoc, commRight,
          Category.assoc, Q.inr_desc]
  refine IsPushout.of_isColimit (c := PushoutCocone.mk a b w)
    (PushoutCocone.IsColimit.mk _ desc ?_ ?_ ?_)
  · intro c
    exact row_ext (S.inl_desc _ _ _) (M.inl_desc _ _ _) (Q.inl_desc _ _ _)
  · intro c
    exact row_ext (S.inr_desc _ _ _) (M.inr_desc _ _ _) (Q.inr_desc _ _ _)
  · intro c k hk₁ hk₂
    exact row_ext
      (S.hom_ext ((congrArg sMap hk₁).trans (S.inl_desc _ _ _).symm)
        ((congrArg sMap hk₂).trans (S.inr_desc _ _ _).symm))
      (M.hom_ext ((congrArg mMap hk₁).trans (M.inl_desc _ _ _).symm)
        ((congrArg mMap hk₂).trans (M.inr_desc _ _ _).symm))
      (Q.hom_ext ((congrArg qMap hk₁).trans (Q.inl_desc _ _ _).symm)
        ((congrArg qMap hk₂).trans (Q.inr_desc _ _ _).symm))

omit hT in
/-- A rectangle between changes of source is a pushout if its source square is. -/
private theorem row_pushout_of_source {P X D B : Extensions A}
    (l : P ⟶ X) (j : P ⟶ D) (a : X ⟶ B) (b₁ : s D ⟶ s B)
    (S : IsPushout (sMap l) (sMap j) (sMap a) b₁)
    (hj : IsIso (qMap j)) (ha : IsIso (qMap a)) :
    ∃ b : D ⟶ B, sMap b = b₁ ∧ qMap b = inv (qMap j) ≫ qMap l ≫ qMap a ∧
      IsPushout l j a b := by
  let Q := row_left_pushout j hj
  let R := row_left_pushout a ha
  let c := inv (qMap j) ≫ qMap l ≫ qMap a
  have hc : qMap j ≫ c = qMap l ≫ qMap a := by simp [c]
  have w : f P ≫ (mMap l ≫ mMap a) = sMap j ≫ (b₁ ≫ f B) := by
    rw [commLeft_assoc, commLeft, ← Category.assoc, S.w, Category.assoc]
  let b₂ := Q.desc (mMap l ≫ mMap a) (b₁ ≫ f B) w
  have hb₂p : mMap j ≫ b₂ = mMap l ≫ mMap a := Q.inl_desc _ _ _
  have hb₂s : f D ≫ b₂ = b₁ ≫ f B := Q.inr_desc _ _ _
  have hb₂q : b₂ ≫ g B = g D ≫ c := by
    apply Q.hom_ext
    · rw [← Category.assoc, hb₂p, Category.assoc, commRight a, commRight_assoc l,
        commRight_assoc j, hc]
    · rw [← Category.assoc, hb₂s, Category.assoc, B.obj.zero, comp_zero,
        ← Category.assoc, D.obj.zero, zero_comp]
  let b := rowHom b₁ b₂ c hb₂s hb₂q
  refine ⟨b, rfl, rfl, row_pushout (row_ext S.w hb₂p.symm hc.symm) S ?_ ?_⟩
  · have H := S.paste_horiz R
    rw [← commLeft l] at H
    rw [← hb₂s] at H
    exact H.of_left hb₂p.symm Q
  · exact IsPushout.of_vert_isIso ⟨hc.symm⟩

end Rows

section SpanCalculus

open QuillenCategory

variable {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructure E}

private def monoSpan {X Y : E} {i : X ⟶ Y} (hi : A.AdmissibleMono i) : Span A X Y :=
  ⟨X, 𝟙 _, i, A.admissibleEpi_id _, hi⟩

private theorem mark_pullback {X Y M : QuillenCategory A}
    (U : Span A X.obj M.obj) (P : Span A X.obj Y.obj)
    {t : M.obj ⟶ Y.obj} (ht : A.AdmissibleEpi t)
    (h : ofSpan P ≫ ofSpan (epiSpan ht) = ofSpan U) :
    ∃ k : U.apex ⟶ P.apex, k ≫ P.l = U.l ∧ IsPullback k U.r P.r t := by
  letI := A.hasPullback ht P.r
  let sq := (IsPullback.of_hasPullback t P.r).flip
  rw [comp_of_pullback P (epiSpan ht) sq] at h
  obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp h.symm
  have hr' : e.hom ≫ pullback.fst t P.r = U.r := by
    simpa [spanOfPullback, epiSpan] using hr
  refine ⟨e.hom ≫ pullback.snd t P.r,
    by simpa [spanOfPullback, Category.assoc] using hl, ?_⟩
  exact sq.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Category.comp_id _).symm (hr'.trans (Category.comp_id _).symm) (by simp) (by simp)

private theorem mark_factor {X Y M : QuillenCategory A}
    (U : Span A X.obj M.obj) (P : Span A X.obj Y.obj)
    {t : M.obj ⟶ Y.obj} (ht : A.AdmissibleEpi t)
    (h : ofSpan P ≫ ofSpan (epiSpan ht) = ofSpan U)
    {B : E} {a : X.obj ⟶ B} {b : M.obj ⟶ B}
    (sq : IsPushout U.r U.l b a) :
    ∃ d : Y.obj ⟶ B, t ≫ d = b ∧ IsPushout P.l P.r a d := by
  obtain ⟨k, hk, pb⟩ := mark_pullback U P ht h
  have po := mixed_pullback_pushout A ht pb.flip
  let d := po.desc b (P.l ≫ a) (by rw [← Category.assoc, hk, sq.w])
  have hd₁ : t ≫ d = b := po.inl_desc _ _ _
  have hd₂ : P.r ≫ d = P.l ≫ a := po.inr_desc _ _ _
  have whole : IsPushout (k ≫ P.l) U.r a (t ≫ d) := by
    rw [hk, hd₁]
    exact sq.flip
  exact ⟨d, hd₁, whole.of_left hd₂.symm po.flip⟩

private theorem epi_normalized {X Y M : QuillenCategory A}
    (P : Span A X.obj Y.obj) {b : M.obj ⟶ X.obj} {t : M.obj ⟶ Y.obj}
    (hb : A.AdmissibleEpi b) (ht : A.AdmissibleEpi t)
    (h : ofSpan P ≫ ofSpan (epiSpan ht) = ofSpan (epiSpan hb)) :
    ∃ e : P.apex ≅ Y.obj, e.hom = P.r ∧ t ≫ e.inv ≫ P.l = b := by
  obtain ⟨k, hk, pb⟩ := mark_pullback (epiSpan hb) P ht h
  have hm : Mono P.r := A.mono_of_admissibleMono P.wr
  have hkr : k ≫ P.r = t := by simpa [epiSpan] using pb.w
  have hr : IsIso P.r := by
    have : IsIso (epiSpan hb).r := by change IsIso (𝟙 M.obj); infer_instance
    exact (mixed_pullback_pushout A ht pb.flip).isIso_inr_of_isIso
  refine ⟨asIso P.r, rfl, ?_⟩
  have hk' : t ≫ inv P.r = k := (cancel_mono P.r).1 (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]; exact hkr.symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.l) hk').trans hk)

end SpanCalculus

section Reflection

open ExtensionCategoryData (Extensions source middle quotient termwise)
open QuillenCategory

variable {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructure E} [HasFiniteBiproducts (Extensions A)]
  {T : ExactStructure (Extensions A)}
  (hT : ∀ S, T.IsConflation S ↔ termwise A S)
  (hs : T.IsExactFunctor A (source A)) (hq : T.IsExactFunctor A (quotient A))

private theorem map_monoSpan {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    {B : ExactStructure C} {F : C ⥤ E} (hF : B.IsExactFunctor A F)
    {X Y : QuillenCategory B} {i : X.obj ⟶ Y.obj} (hi : B.AdmissibleMono i) :
    (map hF).map (ofSpan (monoSpan hi)) = ofSpan (monoSpan (hF.map_admissibleMono hi)) := by
  rw [map_ofSpan]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [mapSpan, monoSpan], by simp [mapSpan, monoSpan]⟩

private theorem monoSpan_isIso {X Y : QuillenCategory A} {i : X.obj ⟶ Y.obj}
    (hi : A.AdmissibleMono i) (hiso : IsIso i) : IsIso (ofSpan (monoSpan hi) : X ⟶ Y) := by
  have he : (ofSpan (monoSpan hi) : X ⟶ Y) = (ofIso (asIso i)).hom :=
    ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [monoSpan, isoSpan],
      by simp [monoSpan, isoSpan]⟩
  rw [he]
  infer_instance

/-- A representative of the composite with an inflation can be transported
to any isomorphic representative of that composite. -/
private theorem pullback_of_comp_monoSpan {X B Y : QuillenCategory T}
    {a : X.obj ⟶ B.obj} (ha : T.AdmissibleMono a)
    (P : Span T X.obj Y.obj) (D : Span T B.obj Y.obj)
    (h : ofSpan (monoSpan ha) ≫ ofSpan D = ofSpan P) :
    ∃ j : P.apex ⟶ D.apex, j ≫ D.r = P.r ∧ IsPullback P.l j a D.l := by
  letI := T.hasPullback D.wl a
  let sq := (IsPullback.of_hasPullback D.l a).flip
  rw [comp_of_pullback (monoSpan ha) D sq] at h
  obtain ⟨e, hl, hr⟩ := ofSpan_eq_iff.mp h.symm
  have hfst : e.hom ≫ pullback.snd D.l a = P.l := by
    simpa [spanOfPullback, monoSpan] using hl
  refine ⟨e.hom ≫ pullback.fst D.l a,
    by simpa [spanOfPullback, Category.assoc] using hr, ?_⟩
  exact sq.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (hfst.trans (Category.comp_id _).symm) (Category.comp_id _).symm (by simp) (by simp)

private theorem row_factor_at_pullback {Y P D : Extensions A} (r : D ⟶ Y) (k : P ⟶ Y)
    (sr : IsIso (sMap r)) {c : q P ⟶ q D} (hc : c ≫ qMap r = qMap k)
    (pb : IsPullback (mMap r) (g D) (g Y) (qMap r)) :
    ∃ j : P ⟶ D, j ≫ r = k ∧ qMap j = c := by
  let a := sMap k ≫ inv (sMap r)
  have ha : a ≫ sMap r = sMap k := by simp [a]
  let b := pb.lift (mMap k) (g P ≫ c) (by rw [commRight, Category.assoc, hc])
  have hb₁ : b ≫ mMap r = mMap k := pb.lift_fst _ _ _
  have hb₂ : b ≫ g D = g P ≫ c := pb.lift_snd _ _ _
  have hz : f P ≫ b = a ≫ f D := by
    apply pb.hom_ext
    · rw [Category.assoc, hb₁, commLeft, Category.assoc, commLeft, ← Category.assoc, ha]
    · rw [Category.assoc, hb₂, ← Category.assoc, P.obj.zero, zero_comp,
        Category.assoc, D.obj.zero, comp_zero]
  exact ⟨rowHom a b c hz hb₂, row_ext ha hb₁ hc, rfl⟩

private theorem row_iso_of_source_pushouts {P D W : Extensions A}
    (j : P ⟶ D) (k : P ⟶ W) (e : s D ≅ s W)
    (he : sMap j ≫ e.hom = sMap k) (hj : IsIso (qMap j)) (hk : IsIso (qMap k)) :
    ∃ u : D ≅ W, j ≫ u.hom = k ∧ sMap u.hom = e.hom := by
  let sq := row_left_pushout j hj
  let c := inv (qMap j) ≫ qMap k
  have hc : qMap j ≫ c = qMap k := by simp [c]
  let b := sq.desc (mMap k) (e.hom ≫ f W) (by rw [commLeft, ← Category.assoc, he])
  have hb₁ : mMap j ≫ b = mMap k := sq.inl_desc _ _ _
  have hb₂ : f D ≫ b = e.hom ≫ f W := sq.inr_desc _ _ _
  have hbc : b ≫ g W = g D ≫ c := by
    apply sq.hom_ext
    · rw [← Category.assoc, hb₁, commRight, commRight_assoc, hc]
    · rw [← Category.assoc, hb₂, Category.assoc, W.obj.zero, comp_zero,
        ← Category.assoc, D.obj.zero, zero_comp]
  let u := rowHom e.hom b c hb₂ hbc
  let : IsIso u := row_iso u e.isIso_hom (by change IsIso c; dsimp [c]; infer_instance)
  exact ⟨asIso u, row_ext he hb₁ hc, rfl⟩

private theorem normalized_of_factor {X Y M : QuillenCategory A}
    (R : Span A X.obj Y.obj) {t : M.obj ⟶ Y.obj} {b : M.obj ⟶ X.obj}
    (ht : A.AdmissibleEpi t) (hb : A.AdmissibleEpi b) (hr : IsIso R.r)
    (h : t ≫ inv R.r ≫ R.l = b) :
    ofSpan R ≫ ofSpan (epiSpan ht) = ofSpan (epiSpan hb) := by
  have pb : IsPullback (t ≫ inv R.r) (𝟙 M.obj) R.r t :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  rw [comp_of_pullback R (epiSpan ht) pb]
  exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simpa [spanOfPullback, epiSpan] using h.symm,
    by simp [spanOfPullback, epiSpan]⟩

include hT hs hq in
private theorem lift_source_mark {X B Y : QuillenCategory T}
    (U : Span A (s X.obj) (M : E)) (P : Span T X.obj Y.obj)
    {a : X.obj ⟶ B.obj} (ha : T.AdmissibleMono a) (haq : IsIso (qMap a))
    {b : M ⟶ s B.obj} (hb : A.AdmissibleEpi b)
    (sq : IsPushout U.r U.l b (sMap a))
    {t : M ⟶ s Y.obj} (ht : A.AdmissibleEpi t)
    (h : ofSpan (mapSpan hs P) ≫ ofSpan (epiSpan ht) = ofSpan U) :
    ∃! d : B ⟶ Y, ofSpan (monoSpan ha) ≫ d = ofSpan P ∧
      (map hs).map d ≫ ofSpan (epiSpan ht) = ofSpan (epiSpan hb) := by
  obtain ⟨d₁, hdt, sd⟩ := mark_factor U (mapSpan hs P) ht h sq
  obtain ⟨D, r, er₁, er₃, hr₁, hr₃, rp, hr⟩ :=
    pull_row_mono hT Y.obj (qMap P.r) (hq.map_admissibleMono P.wr)
  have ris : IsIso (sMap r) := by rw [hr₁]; infer_instance
  have hc : eqToHom er₃.symm ≫ qMap r = qMap P.r := by rw [hr₃]; simp
  obtain ⟨j, hjr, hj₃⟩ := row_factor_at_pullback r P.r ris hc rp
  have jis : IsIso (qMap j) := by rw [hj₃]; infer_instance
  have hj₁ : sMap j ≫ sMap r = sMap P.r := congrArg sMap hjr
  change s Y.obj ⟶ s B.obj at d₁
  change IsPushout (sMap P.l) (sMap P.r) (sMap a) d₁ at sd
  have sd' : IsPushout (sMap P.l) (sMap j) (sMap a) (sMap r ≫ d₁) :=
    sd.of_iso' (Iso.refl _) (Iso.refl _) (asIso (sMap r)) (Iso.refl _)
      (by simp) (by simpa using hj₁.symm) (by simp) (by simp)
  obtain ⟨e, he₁, _, po⟩ := row_pushout_of_source P.l j a (sMap r ≫ d₁) sd' jis haq
  have hjm : A.AdmissibleMono (sMap j) :=
    A.admissibleMono_of_iso (hs.map_admissibleMono P.wr) (Iso.refl _)
      (asIso (sMap r)).symm (by
        change 𝟙 _ ≫ sMap j = sMap P.r ≫ inv (sMap r)
        rw [Category.id_comp, ← hj₁, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  have hj := row_mono_of_source hT j hjm jis
  have ⟨pb, he⟩ := mixed_pushout T hj P.wl po.flip
  let R : Span T B.obj Y.obj := ⟨D, e, r, he, hr⟩
  have hcomp : ofSpan (monoSpan ha) ≫ ofSpan R = ofSpan P := by
    rw [comp_of_pullback (monoSpan ha) R pb.flip]
    exact ofSpan_eq_iff.mpr ⟨Iso.refl _, by simp [spanOfPullback, monoSpan],
      by simpa [spanOfPullback, R] using hjr.symm⟩
  have hmark : (map hs).map (ofSpan R) ≫ ofSpan (epiSpan ht) = ofSpan (epiSpan hb) := by
    rw [map_ofSpan]
    refine normalized_of_factor (mapSpan hs R) ht hb ris ?_
    change t ≫ inv (sMap r) ≫ sMap e = b
    rw [he₁, IsIso.inv_hom_id_assoc]
    exact hdt
  refine ⟨ofSpan R, ⟨hcomp, hmark⟩, ?_⟩
  intro z hz
  obtain ⟨W, rfl⟩ := exists_span z
  obtain ⟨k, hkr, wp⟩ := pullback_of_comp_monoSpan ha P W hz.1
  have wpq : IsPullback (qMap k) (qMap P.l) (qMap W.l) (qMap a) :=
    hq.map_admissible_pullback W.wl wp.flip
  have kis : IsIso (qMap k) := wpq.isIso_fst_of_isIso haq
  have hw := hz.2
  rw [map_ofSpan] at hw
  obtain ⟨w, hw₁, hw₂⟩ := epi_normalized (mapSpan hs W) hb ht hw
  change s W.apex ≅ s Y.obj at w
  change w.hom = sMap W.r at hw₁
  change t ≫ w.inv ≫ sMap W.l = b at hw₂
  have hwd : sMap W.l = w.hom ≫ d₁ := by
    have : Epi t := A.epi_of_admissibleEpi ht
    have h' : w.inv ≫ sMap W.l = d₁ := (cancel_epi t).1 (hw₂.trans hdt.symm)
    rw [← h', Iso.hom_inv_id_assoc]
  let i := asIso (sMap r) ≪≫ w.symm
  have hi : sMap j ≫ i.hom = sMap k := by
    apply (cancel_mono w.hom).1
    change (sMap j ≫ sMap r ≫ w.inv) ≫ w.hom = sMap k ≫ w.hom
    simp only [Category.assoc, w.inv_hom_id, Category.comp_id]
    rw [hj₁, hw₁]
    exact (congrArg sMap hkr).symm
  obtain ⟨u, hu, hu₁⟩ := row_iso_of_source_pushouts j k i hi jis kis
  have hur₁ : sMap u.hom ≫ sMap W.r = sMap r := by
    rw [hu₁, ← hw₁]
    change (sMap r ≫ w.inv) ≫ w.hom = sMap r
    simp [Category.assoc]
  have hul₁ : sMap u.hom ≫ sMap W.l = sMap e := by
    rw [hu₁, hwd, he₁]
    change (sMap r ≫ w.inv) ≫ w.hom ≫ d₁ = sMap r ≫ d₁
    simp [Category.assoc]
  have hur : u.hom ≫ W.r = r := by
    apply row_ext
    · exact hur₁
    · apply (row_left_pushout j jis).hom_ext
      · change mMap j ≫ (mMap u.hom ≫ mMap W.r) = mMap j ≫ mMap r
        rw [← Category.assoc, show mMap j ≫ mMap u.hom = mMap k from congrArg mMap hu]
        exact (congrArg mMap hkr).trans (congrArg mMap hjr).symm
      · change f D ≫ mMap u.hom ≫ mMap W.r = f D ≫ mMap r
        rw [commLeft_assoc, commLeft, commLeft, ← Category.assoc, hur₁]
    · apply (cancel_epi (qMap j)).1
      change qMap j ≫ (qMap u.hom ≫ qMap W.r) = qMap j ≫ qMap r
      rw [← Category.assoc, show qMap j ≫ qMap u.hom = qMap k from congrArg qMap hu]
      exact (congrArg qMap hkr).trans (congrArg qMap hjr).symm
  have hul : u.hom ≫ W.l = e := by
    apply row_ext
    · exact hul₁
    · apply (row_left_pushout j jis).hom_ext
      · change mMap j ≫ (mMap u.hom ≫ mMap W.l) = mMap j ≫ mMap e
        rw [← Category.assoc, show mMap j ≫ mMap u.hom = mMap k from congrArg mMap hu]
        exact (congrArg mMap wp.w.symm).trans (congrArg mMap po.w)
      · change f D ≫ mMap u.hom ≫ mMap W.l = f D ≫ mMap e
        rw [commLeft_assoc, commLeft, commLeft, ← Category.assoc, hul₁]
    · apply (cancel_epi (qMap j)).1
      change qMap j ≫ (qMap u.hom ≫ qMap W.l) = qMap j ≫ qMap e
      rw [← Category.assoc, show qMap j ≫ qMap u.hom = qMap k from congrArg qMap hu]
      exact (congrArg qMap wp.w.symm).trans (congrArg qMap po.w)
  refine ofSpan_eq_iff.mpr ⟨u.symm, ?_, ?_⟩
  · change u.inv ≫ e = W.l
    rw [← hul, Iso.inv_hom_id_assoc]
  · change u.inv ≫ r = W.r
    rw [← hur, Iso.inv_hom_id_assoc]

private theorem eq_induced {F : Extensions A ⥤ E} {hF : T.IsExactFunctor A F}
    {H : QuillenCategory T ⥤ QuillenCategory A} (h : Specs.C03.IsInduced hF H) :
    H = map hF := by
  refine Functor.hext h.1 ?_
  intro X Y f
  obtain ⟨P, rfl⟩ := exists_span f
  exact h.2 P

include hT in
private theorem source_universal_arrow {M N : E}
    (X : Marked (map hs) (map hq) M N) :
    HasInitial (StructuredArrow X (SourceMarkData.inclusion (map hs) (map hq) M N)) := by
  classical
  let I := SourceMarkData.inclusion (map hs) (map hq) M N
  obtain ⟨U, hU⟩ := exists_span X.hom.1
  obtain ⟨C, b, u, sq, hu⟩ := A.admissibleMono_pushout U.wr U.l
  have hb := (mixed_pushout A U.wr U.wl sq).2
  obtain ⟨B, a, hS, hQ, haS, haQ, _⟩ := push_row X.left.obj u
  have hau : u ≫ eqToHom hS.symm = sMap a := by
    have hc : (sMap a ≫ eqToHom hS) ≫ eqToHom hS.symm =
        u ≫ eqToHom hS.symm := congrArg (fun v : s X.left.obj ⟶ C => v ≫ eqToHom hS.symm) haS
    refine hc.symm.trans ?_
    simp
  have ha₁ : A.AdmissibleMono (sMap a) :=
    A.admissibleMono_of_iso hu (Iso.refl _) (eqToIso hS.symm) (by
      change 𝟙 _ ≫ sMap a = u ≫ eqToHom hS.symm
      exact (Category.id_comp _).trans hau.symm)
  have ha₃ : IsIso (qMap a) := by rw [haQ]; infer_instance
  have ha := row_mono_of_source hT a ha₁ ha₃
  let B' : QuillenCategory T := ⟨B⟩
  let η : X.left ⟶ B' := ofSpan (monoSpan ha)
  let b' : M ⟶ s B := b ≫ eqToHom hS.symm
  have hb' : A.AdmissibleEpi b' :=
    A.admissibleEpi_of_iso hb (Iso.refl _) (eqToIso hS.symm) (Category.id_comp _)
  have sq' : IsPushout U.r U.l b' (sMap a) :=
    sq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (eqToIso hS.symm)
      (by simp) (by simp) (by simp [b'])
      (by
        exact hau.trans (Category.id_comp _).symm)
  let u' : (map hs).obj B' ⟶ (⟨M⟩ : QuillenCategory A) := ofSpan (epiSpan hb')
  have hηs : (map hs).map η ≫ u' = X.hom.1 := by
    change (map hs).map (ofSpan (monoSpan ha) : X.left ⟶ B') ≫ ofSpan (epiSpan hb') = X.hom.1
    rw [map_monoSpan hs ha]
    erw [comp_of_pullback _ _ (mixed_pushout A U.wr U.wl sq').1.flip]
    refine Eq.trans ?_ hU
    refine ofSpan_eq_iff.mpr ⟨Iso.refl _, ?_, ?_⟩
    · change 𝟙 _ ≫ U.l = U.l ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    · simp [spanOfPullback, monoSpan, epiSpan]
  let : IsIso ((map hq).map η) := by
    change IsIso ((map hq).map (ofSpan (monoSpan ha) : X.left ⟶ B'))
    rw [map_monoSpan hq ha]
    exact monoSpan_isIso _ ha₃
  let v' : (map hq).obj B' ⟶ (⟨N⟩ : QuillenCategory A) := inv ((map hq).map η) ≫ X.hom.2
  let BX : Marked (map hs) (map hq) M N := CostructuredArrow.mk (Y := B') (u', v')
  let BX' : Normalized (map hs) (map hq) M N := ⟨BX, ⟨b', hb', rfl⟩⟩
  let η' : X ⟶ I.obj BX' := CostructuredArrow.homMk η (Prod.ext hηs (by
    change (map hq).map η ≫ (inv ((map hq).map η) ≫ X.hom.2) = X.hom.2
    simp))
  let Z : StructuredArrow X I := StructuredArrow.mk (Y := BX') η'
  have factor (Y : StructuredArrow X I) : ∃! z : Z ⟶ Y, True := by
    obtain ⟨t, ht, htY⟩ := Y.right.property
    change Y.right.obj.hom.1 =
      ofSpan (X := (map hs).obj Y.right.obj.left) (Y := ⟨M⟩) (epiSpan ht) at htY
    obtain ⟨P, hP⟩ := exists_span Y.hom.left
    have hy₁ : (map hs).map (ofSpan P) ≫ ofSpan (epiSpan ht) = ofSpan U := by
      erw [hP, ← htY, hU]
      exact congrArg Prod.fst (CostructuredArrow.w Y.hom)
    rw [map_ofSpan] at hy₁
    obtain ⟨d, hd, hunique⟩ := lift_source_mark hT hs hq U P ha ha₃ hb' sq' ht hy₁
    have hd₁ : η ≫ d = Y.hom.left := hd.1.trans hP
    have hd₂ : (map hq).map d ≫ Y.right.obj.hom.2 = v' := by
      apply (cancel_epi ((map hq).map η)).1
      erw [← Category.assoc, ← Functor.map_comp, hd₁]
      exact (congrArg Prod.snd (CostructuredArrow.w Y.hom)).trans (by simp [v'])
    let hd' : I.obj BX' ⟶ I.obj Y.right := CostructuredArrow.homMk d
      (Prod.ext (by
        change (map hs).map d ≫ Y.right.obj.hom.1 = u'
        erw [htY]
        exact hd.2) hd₂)
    let dz : BX' ⟶ Y.right := ObjectProperty.homMk hd'
    let F : Z ⟶ Y := StructuredArrow.homMk dz (by
      apply CostructuredArrow.hom_ext
      change η ≫ d = Y.hom.left
      exact hd₁)
    refine ⟨F, trivial, ?_⟩
    intro z _
    have hz₁ : η ≫ z.right.hom.left = Y.hom.left :=
      congrArg CostructuredArrow.Hom.left (StructuredArrow.w z)
    have hz₂ : (map hs).map z.right.hom.left ≫ Y.right.obj.hom.1 = u' :=
      congrArg Prod.fst (CostructuredArrow.w z.right.hom)
    apply StructuredArrow.hom_ext
    apply I.map_injective
    apply CostructuredArrow.hom_ext
    exact hunique _ ⟨hz₁.trans hP.symm, by erw [← htY]; exact hz₂⟩
  let unique (Y : StructuredArrow X I) : Unique (Z ⟶ Y) :=
    ⟨⟨(factor Y).choose⟩, fun z => (factor Y).choose_spec.2 z trivial⟩
  letI := unique
  exact (IsInitial.ofUnique Z).hasInitial

end Reflection

open QuillenCategory (map)

/-- The normalized source marks form a reflective full subcategory. -/
theorem source_reflection : Specs.C05SourceMark.SourceReflection := by
  intro E _ _ _ A _ T hT hs hq Qs Qq hQs hQq M N
  have eS := eq_induced hQs
  have eQ := eq_induced hQq
  subst Qs
  subst Qq
  let I := SourceMarkData.inclusion (map hs) (map hq) M N
  letI : ∀ X, HasInitial (StructuredArrow X I) := source_universal_arrow hT hs hq
  exact ⟨leftAdjointOfStructuredArrowInitials I, ⟨adjunctionOfStructuredArrowInitials I⟩⟩

section Nerve
open scoped Simplicial MonoidalCategory
open CategoryTheory.Functor SSet

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F G : C ⥤ D}

/-- A simplex in the cylinder specifies a simplex of the category and a monotone
choice of time at each vertex. Evaluate the natural transformation at those times. -/
private def nerve_cylinder (α : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve D where
  app n := TypeCat.ofHom fun z =>
    ((SSet.stdSimplex.objEquiv z.2).toOrderHom.toFunctor.prod' z.1) ⋙
      uncurry.obj (ComposableArrows.mk₁ α)
  naturality := by
    intro n m φ
    rfl

private def nerve_homotopy (α : F ⟶ G) : SSet.Homotopy (nerveMap F) (nerveMap G) where
  h := nerve_cylinder α
  h₀ := by
    apply NatTrans.ext
    funext n
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext z
    change (((stdSimplex.objEquiv ((ι₀.app _ z).2)).toOrderHom.toFunctor.prod' z) ⋙
      uncurry.obj (ComposableArrows.mk₁ α)) = z ⋙ F
    have H : (stdSimplex.objEquiv ((ι₀.app _ z).2)).toOrderHom.toFunctor =
        (Functor.const _).obj (0 : Fin 2) := by
      refine CategoryTheory.Functor.ext (fun k => ?_) (fun _ _ _ => Subsingleton.elim _ _)
      exact ι₀_app_snd_apply z k
    rw [H]
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y k
    change 𝟙 (F.obj (z.obj x)) ≫ F.map (z.map k) =
      eqToHom (Eq.refl _) ≫ F.map (z.map k) ≫ eqToHom (Eq.refl _)
    simp
  h₁ := by
    apply NatTrans.ext
    funext n
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext z
    change (((stdSimplex.objEquiv ((ι₁.app _ z).2)).toOrderHom.toFunctor.prod' z) ⋙
      uncurry.obj (ComposableArrows.mk₁ α)) = z ⋙ G
    have H : (stdSimplex.objEquiv ((ι₁.app _ z).2)).toOrderHom.toFunctor =
        (Functor.const _).obj (1 : Fin 2) := by
      refine CategoryTheory.Functor.ext (fun k => ?_) (fun _ _ _ => Subsingleton.elim _ _)
      exact ι₁_app_snd_apply z k
    rw [H]
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y k
    change 𝟙 (G.obj (z.obj x)) ≫ G.map (z.map k) =
      eqToHom (Eq.refl _) ≫ G.map (z.map k) ≫ eqToHom (Eq.refl _)
    simp
  rel := by
    apply NatTrans.ext
    funext n
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext z
    exact z.1.2.elim

end Nerve

/-- The unit and counit induce simplicial homotopies for the nerve retraction. -/
theorem source_nerve_equivalence : Specs.C05SourceMark.SourceNerveEquivalence := by
  intro E _ _ _ A _ T hT hs hq Qs Qq hQs hQq M N
  obtain ⟨L, ⟨adj⟩⟩ := source_reflection hT hQs hQq M N
  exact ⟨L, ⟨nerve_homotopy adj.unit⟩, ⟨nerve_homotopy adj.counit⟩⟩

end
end KTheoryFoundations.AdditivitySourceMark
