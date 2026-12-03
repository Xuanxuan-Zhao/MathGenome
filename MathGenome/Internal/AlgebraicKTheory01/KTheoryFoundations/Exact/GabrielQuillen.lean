import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ExactSiteSheaves
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.GabrielQuillen
import Mathlib.Algebra.Homology.ShortComplex.Pushout
import Mathlib.CategoryTheory.Limits.Yoneda

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite

universe u v

namespace KTheoryFoundations.GabrielQuillen

open ExactSite (AdditiveSheaves topology)
open Specs.SC01Sheaves (additiveSheafProperty)

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- The additive Yoneda embedding into the sheaves on the deflation site. -/
noncomputable abbrev yoneda (A : ExactStructure E) : E ⥤ AdditiveSheaves A :=
  Specs.SC01.yonedaValue A

theorem yoneda_additive (A : ExactStructure E) : (yoneda A).Additive := inferInstance

theorem abelian_additiveSheaves (A : ExactStructure E) : Nonempty (Abelian (AdditiveSheaves A)) :=
  ExactSite.abelian_additiveSheaves A

theorem isSheaf_iff_leftExact (A : ExactStructure E)
    (F : Eᵒᵖ ⥤ AddCommGrpCat.{max u v}) [F.Additive] :
    Presheaf.IsSheaf (topology A) F ↔ ExactSite.LeftExact A F :=
  ExactSite.isSheaf_iff_leftExact A F

theorem epi_iff_local_lifting (A : ExactStructure E)
    {F G : AdditiveSheaves A} (f : F ⟶ G) :
    Epi f ↔ ∀ (X : E) (s : G.obj.obj.obj (op X)),
      ∃ (Y : E) (p : Y ⟶ X), A.AdmissibleEpi p ∧
        ∃ t : F.obj.obj.obj (op Y), f.hom.hom.app (op Y) t = G.obj.obj.map p.op s :=
  ExactSite.epi_iff_local_lifting A f

private abbrev underlying (A : ExactStructure E) :
    AdditiveSheaves A ⥤ Eᵒᵖ ⥤ Type (max u v) :=
  (additiveSheafProperty A).ι ⋙ sheafToPresheaf (topology A) AddCommGrpCat ⋙
    (whiskeringRight _ _ _).obj (forget AddCommGrpCat)

/-- The composite with the underlying presheaf functor is ordinary universe-lifted Yoneda. -/
private theorem yoneda_comp_underlying (A : ExactStructure E) :
    yoneda A ⋙ underlying A = uliftYoneda.{u} := rfl

/-- The Yoneda embedding into additive sheaves is fully faithful. -/
noncomputable def fullyFaithfulYoneda (A : ExactStructure E) :
    (yoneda A).FullyFaithful :=
  FullyFaithful.ofCompFaithful (G := underlying A) <|
    yoneda_comp_underlying A ▸ ULiftYoneda.fullyFaithful E

theorem yoneda_fullyFaithful (A : ExactStructure E) :
    Nonempty (yoneda A).FullyFaithful :=
  ⟨fullyFaithfulYoneda A⟩

instance (A : ExactStructure E) : (yoneda A).Full := (fullyFaithfulYoneda A).full
instance (A : ExactStructure E) : (yoneda A).Faithful := (fullyFaithfulYoneda A).faithful

private instance (A : ExactStructure E) : PreservesLimitsOfShape WalkingParallelPair (yoneda A) := by
  have : PreservesLimitsOfShape WalkingParallelPair (yoneda A ⋙ underlying A) := by
    rw [yoneda_comp_underlying]
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves (yoneda A) (underlying A)

private theorem epi_map_deflation (A : ExactStructure E) {B C : E} {p : B ⟶ C}
    (hp : A.AdmissibleEpi p) : Epi ((yoneda A).map p) := by
  apply (epi_iff_local_lifting A _).mpr
  intro X s
  change ULift.{u} (X ⟶ C) at s
  obtain ⟨Y, q, r, sq, hr⟩ := A.admissibleEpi_pullback hp s.down
  refine ⟨Y, r, hr, ULift.up q, ?_⟩
  exact congrArg ULift.up sq.w

/-- Every conflation becomes a short exact sequence of additive sheaves. -/
theorem map_conflation (A : ExactStructure E) (S : ShortComplex E) (hS : A.IsConflation S) :
    (S.map (yoneda A)).ShortExact := by
  have hk : IsLimit (KernelFork.ofι (S.map (yoneda A)).f (S.map (yoneda A)).zero) :=
    KernelFork.mapIsLimit _ (A.fIsKernel hS) (yoneda A)
  exact ShortComplex.ShortExact.mk' ((S.map (yoneda A)).exact_of_f_is_kernel hk)
    (mono_of_isLimit_fork hk) (epi_map_deflation A (A.admissibleEpi_g hS))

/-- Evaluation at the identity for morphisms out of an additive representable. -/
private noncomputable def identitySection {A : ExactStructure E} {X : E} {F : AdditiveSheaves A}
    (f : (yoneda A).obj X ⟶ F) : F.obj.obj.obj (op X) :=
  f.hom.hom.app (op X) (ULift.up (𝟙 X))

private theorem section_injective (A : ExactStructure E) {X : E} {F : AdditiveSheaves A} :
    Function.Injective (identitySection (A := A) (X := X) (F := F)) := by
  intro f g h
  apply (underlying A).map_injective
  exact (uliftYonedaEquiv (X := X) (F := (underlying A).obj F)).injective h

set_option backward.isDefEq.respectTransparency false in
private noncomputable def ofSection {A : ExactStructure E} {X : E} {F : AdditiveSheaves A}
    (s : F.obj.obj.obj (op X)) : (yoneda A).obj X ⟶ F := by
  letI : F.obj.obj.Additive := F.property
  refine ObjectProperty.homMk (ObjectProperty.homMk {
    app := fun Y => AddCommGrpCat.ofHom {
      toFun := fun a => F.obj.obj.map a.down.op s
      map_zero' := by
        change F.obj.obj.map (0 : op X ⟶ Y) s = 0
        simp
      map_add' := fun a b => by
        change F.obj.obj.map (a.down + b.down).op s =
          F.obj.obj.map a.down.op s + F.obj.obj.map b.down.op s
        rw [op_add, F.obj.obj.map_add]
        rfl }
    naturality := ?_ })
  intro Y Z f
  ext a
  change F.obj.obj.map (f.unop ≫ a.down).op s =
    F.obj.obj.map f (F.obj.obj.map a.down.op s)
  rw [op_comp, F.obj.obj.map_comp, ConcreteCategory.comp_apply]
  rfl

private theorem section_ofSection {A : ExactStructure E} {X : E} {F : AdditiveSheaves A}
    (s : F.obj.obj.obj (op X)) : identitySection (ofSection s) = s := by
  change F.obj.obj.map (𝟙 X).op s = s
  simp

private theorem section_map_comp {A : ExactStructure E} {X Y : E} {F : AdditiveSheaves A}
    (p : Y ⟶ X) (f : (yoneda A).obj X ⟶ F) :
    identitySection ((yoneda A).map p ≫ f) = F.obj.obj.map p.op (identitySection f) := by
  exact (uliftYonedaEquiv_naturality
    (F := (underlying A).obj F) ((underlying A).map f) p.op).symm

/-- Maps out of a representable lift through a sheaf epimorphism after a deflation. -/
private theorem lift_over_deflation (A : ExactStructure E) {X : E} {F G : AdditiveSheaves A}
    (f : F ⟶ G) (hf : Epi f) (g : (yoneda A).obj X ⟶ G) :
    ∃ (P : E) (p : P ⟶ X), A.AdmissibleEpi p ∧
      ∃ a : (yoneda A).obj P ⟶ F, a ≫ f = (yoneda A).map p ≫ g := by
  obtain ⟨P, p, hp, s, hs⟩ := (epi_iff_local_lifting A f).mp hf X (identitySection g)
  refine ⟨P, p, hp, ofSection s, section_injective A ?_⟩
  rw [section_map_comp]
  change f.hom.hom.app (op P) (identitySection (ofSection s)) = G.obj.obj.map p.op (identitySection g)
  rw [section_ofSection]
  exact hs

/-- Pushing out the first leg of a conflation leaves its third term fixed. -/
private theorem conflation_of_pushout (A : ExactStructure E) {T : ShortComplex E}
    (hT : A.IsConflation T) {X Q : E} {d : T.X₁ ⟶ X} {j : T.X₂ ⟶ Q} {i : X ⟶ Q}
    (sq : IsPushout T.f d j i) (hi : A.AdmissibleMono i) :
    ∃ (p : Q ⟶ T.X₃) (w : i ≫ p = 0),
      A.IsConflation (ShortComplex.mk i p w) ∧ j ≫ p = T.g := by
  let p := sq.desc T.g 0 (by simp [T.zero])
  have w : i ≫ p = 0 := sq.inr_desc _ _ _
  have hj : j ≫ p = T.g := sq.inl_desc _ _ _
  refine ⟨p, w, A.conflation_of_isCokernel (S := ShortComplex.mk i p w) hi ?_, hj⟩
  refine Cofork.IsColimit.mk' _ (fun s => ?_)
  have hz : T.f ≫ (j ≫ s.π) = 0 := by
    rw [← Category.assoc, sq.w, Category.assoc]
    have hs : i ≫ s.π = 0 := by simpa only [zero_comp] using s.condition
    rw [hs, comp_zero]
  obtain ⟨m, hm⟩ := CokernelCofork.IsColimit.desc' (A.gIsCokernel hT) (j ≫ s.π) hz
  change T.g ≫ m = j ≫ s.π at hm
  have hms : p ≫ m = s.π := by
    apply sq.hom_ext
    · rw [← Category.assoc, hj, hm]
    · rw [← Category.assoc, w, zero_comp]
      simpa only [zero_comp] using s.condition.symm
  refine ⟨m, hms, ?_⟩
  intro k hk
  have : Epi T.g := A.epi_of_admissibleEpi (A.admissibleEpi_g hT)
  apply (cancel_epi T.g).mp
  change p ≫ k = s.π at hk
  rw [← hj, Category.assoc, Category.assoc, hk, hms]

/-- Compare the pushout of a short exact sequence to a short exact sequence with
the same endpoints. The comparison is an isomorphism by the short five lemma. -/
private noncomputable def pushComparison {D : Type*} [Category* D] [Abelian D]
    {R S : ShortComplex D} (hR : R.ShortExact) (hS : S.ShortExact)
    {X : D} (d : R.X₁ ⟶ X) (e₁ : X ≅ S.X₁) (e₃ : R.X₃ ≅ S.X₃)
    (a : R.X₂ ⟶ S.X₂) (hf : R.f ≫ a = d ≫ e₁.hom ≫ S.f)
    (hg : a ≫ S.g = R.g ≫ e₃.hom) : R.push d ≅ S := by
  let b := pushout.desc a (e₁.hom ≫ S.f) hf
  have h₁ : e₁.hom ≫ S.f = (R.push d).f ≫ b := by simp [b]
  have h₃ : b ≫ S.g = (R.push d).g ≫ e₃.hom := by
    apply pushout.hom_ext
    · simpa [b] using hg
    · simp [b, Category.assoc, S.zero]
  let φ : R.push d ⟶ S := ShortComplex.homMk e₁.hom b e₃.hom h₁ h₃
  have : IsIso b := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃'
    φ (hR.push d) hS e₁.isIso_hom e₃.isIso_hom
  exact ShortComplex.isoMk e₁ (asIso b) e₃ h₁ h₃

/-- Any short exact sequence with represented endpoints is isomorphic as a
sequence to the image of a conflation. -/
private theorem represented_extension (A : ExactStructure E)
    (S : ShortComplex (AdditiveSheaves A)) (hS : S.ShortExact) {X Z : E}
    (e₁ : (yoneda A).obj X ≅ S.X₁) (e₃ : (yoneda A).obj Z ≅ S.X₃) :
    ∃ T : ShortComplex E, A.IsConflation T ∧ Nonempty (T.map (yoneda A) ≅ S) := by
  let J := yoneda A
  obtain ⟨P, p, hp, a, ha⟩ := lift_over_deflation A S.g hS.epi_g e₃.hom
  obtain ⟨K, k, hk, hp⟩ := hp
  let R := ShortComplex.mk k p hk
  have ha' : (J.map k ≫ a) ≫ S.g = 0 := by
    rw [Category.assoc, ha, ← Category.assoc, ← J.map_comp, hk, J.map_zero, zero_comp]
  obtain ⟨b, hb⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (J.map k ≫ a) ha'
  change b ≫ S.f = J.map k ≫ a at hb
  let d : K ⟶ X := (fullyFaithfulYoneda A).preimage (b ≫ e₁.inv)
  have hd : J.map k ≫ a = J.map d ≫ e₁.hom ≫ S.f := by
    rw [← hb]
    simp [d, J, Category.assoc]
  obtain ⟨Q, j, i, sq, hi⟩ := A.admissibleMono_pushout (A.admissibleMono_f hp) d
  obtain ⟨q, hq, hT, hj⟩ := conflation_of_pushout A (T := R) hp sq hi
  let T := ShortComplex.mk i q hq
  let e : (R.map J).push (J.map d) ≅ T.map J :=
    pushComparison (map_conflation A R hp) (map_conflation A T hT)
      (J.map d) (Iso.refl _) (Iso.refl _) (J.map j)
      (by
        change J.map k ≫ J.map j = J.map d ≫ 𝟙 _ ≫ J.map i
        rw [Category.id_comp, ← J.map_comp, ← J.map_comp, sq.w])
      (by
        change J.map j ≫ J.map q = J.map p ≫ 𝟙 _
        rw [Category.comp_id, ← J.map_comp]
        exact congrArg J.map hj)
  let e' : (R.map J).push (J.map d) ≅ S :=
    pushComparison (map_conflation A R hp) hS (J.map d) e₁ e₃ a hd ha
  exact ⟨T, hT, ⟨e.symm ≪≫ e'⟩⟩

/-- The essential image of Yoneda is closed under extensions. -/
theorem extension_closed (A : ExactStructure E)
    (S : ShortComplex (AdditiveSheaves A)) (hS : S.ShortExact)
    (h₁ : (yoneda A).essImage S.X₁) (h₃ : (yoneda A).essImage S.X₃) :
    (yoneda A).essImage S.X₂ := by
  obtain ⟨T, _, ⟨e⟩⟩ := represented_extension A S hS h₁.getIso h₃.getIso
  exact ⟨T.X₂, ⟨ShortComplex.π₂.mapIso e⟩⟩

/-- A short exact sequence between represented objects comes from a conflation. -/
theorem reflects_conflations (A : ExactStructure E) (S : ShortComplex E)
    (hS : (S.map (yoneda A)).ShortExact) : A.IsConflation S := by
  let J := yoneda A
  let hJ := fullyFaithfulYoneda A
  obtain ⟨T, hT, ⟨e⟩⟩ :=
    represented_extension A (S.map J) hS (Iso.refl _) (Iso.refl _)
  let e₁ := hJ.preimageIso (ShortComplex.π₁.mapIso e)
  let e₂ := hJ.preimageIso (ShortComplex.π₂.mapIso e)
  let e₃ := hJ.preimageIso (ShortComplex.π₃.mapIso e)
  have h₁ : J.map e₁.hom = e.hom.τ₁ := hJ.map_preimage _
  have h₂ : J.map e₂.hom = e.hom.τ₂ := hJ.map_preimage _
  have h₃ : J.map e₃.hom = e.hom.τ₃ := hJ.map_preimage _
  apply A.conflation_of_iso (ShortComplex.isoMk e₁ e₂ e₃ ?_ ?_) hT
  · apply hJ.map_injective
    change J.map (e₁.hom ≫ S.f) = J.map (T.f ≫ e₂.hom)
    rw [J.map_comp, J.map_comp, h₁, h₂]
    exact e.hom.comm₁₂
  · apply hJ.map_injective
    change J.map (e₂.hom ≫ S.g) = J.map (T.g ≫ e₃.hom)
    rw [J.map_comp, J.map_comp, h₂, h₃]
    exact e.hom.comm₂₃

end KTheoryFoundations.GabrielQuillen
