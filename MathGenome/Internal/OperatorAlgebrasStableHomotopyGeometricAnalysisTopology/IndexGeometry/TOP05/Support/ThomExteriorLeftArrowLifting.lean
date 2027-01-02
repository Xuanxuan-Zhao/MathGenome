import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftArrowLifting
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy
open OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExcision.Specs StableConesSpec
open Localization.Construction
set_option linter.unusedSectionVars false
local notation "J₀" => Filtration.Index
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
namespace Transfer
set_option maxHeartbeats 800000
local notation "Sq" => CategoryTheory.Arrow
open Enriched
namespace Joint
open HomotopicalAlgebra
open CategoryTheory.Arrow (homMk homMk')
set_option backward.defeqAttrib.useBackward true

variable {A T : Sq Spec₀}

theorem Left_map (u : A ⟶ T) : Left.map (Q.map u) = L.map u.left := by
  have e := Functor.congr_hom (fac _ left_inv) u
  exact e.trans (by rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]; rfl)

theorem Right_map (u : A ⟶ T) : Right.map (Q.map u) = L.map u.right := by
  have e := Functor.congr_hom (fac _ right_inv) u
  exact e.trans (by rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]; rfl)

theorem Cone_map (u : A ⟶ T) : Cone.map (Q.map u) = cofib.map u := by
  have e := Functor.congr_hom (fac _ cone_inv) u
  exact e.trans (by rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id])

variable [p : Preadditive H]

/-- Normalize an extension by killing the section. Its second equation
then follows by testing on the section and on the right vertex. -/
theorem section_lift (a b : A ⟶ T) (s : T ⟶ A) (h : a.left = b.left)
    (e : s ≫ a = 𝟙 _) (e' : s ≫ b = 𝟙 _) (l : a.left ≫ s.left = 𝟙 _) :
    Fits (A := A) (T := T) (L.map a.right - L.map b.right) (cofib.map a - cofib.map b) := by
  let r := L.map a.right - L.map b.right
  have hr : L.map A.hom ≫ r = 0 := by
    unfold r
    rw [Preadditive.comp_sub,← L.map_comp,← L.map_comp,← a.w,← b.w,h,sub_self]
  obtain ⟨t,ht⟩ := (((Triangles.exactness p A.hom).1 _).1 r).mp hr
  change into A ≫ t = r at ht
  have er : s.right ≫ a.right = 𝟙 _ := congrArg (fun k => k.right) e
  have er' : s.right ≫ b.right = 𝟙 _ := congrArg (fun k => k.right) e'
  have sr : L.map s.right ≫ r = 0 := by
    unfold r
    rw [Preadditive.comp_sub,← L.map_comp,← L.map_comp,er,er',sub_self]
  let z := (show cofib.obj A ⟶ L.obj T.right from t) - cofib.map a ≫ cofib.map s ≫ t
  have hz : into A ≫ z = r := by
    unfold z
    rw [Preadditive.comp_sub,ht,← Category.assoc,into_map,Category.assoc,
      ← Category.assoc (into T),into_map,Category.assoc,ht,sr,comp_zero,sub_zero]
  refine ⟨z,hz,sub_eq_zero.mp ?_⟩
  let k := (show cofib.obj A ⟶ cofib.obj T from z ≫ into T) - (cofib.map a - cofib.map b)
  have ki : into A ≫ k = 0 := by
    unfold k
    rw [Preadditive.comp_sub,Preadditive.comp_sub,← Category.assoc,hz,into_map,into_map]
    unfold r
    rw [Preadditive.sub_comp,sub_self]
  have ks : cofib.map s ≫ k = 0 := by
    unfold k z
    simp only [Preadditive.comp_sub,Preadditive.sub_comp,← Category.assoc,← cofib.map_comp,
      e,e',cofib.map_id,Category.id_comp,sub_self]
  obtain ⟨v,hv⟩ := (((Triangles.exactness p A.hom).2.1 _).1 k).mp ki
  change exitMap A ≫ v = k at hv
  change k = 0
  have he : (a ≫ s).left = 𝟙 _ := l
  have eq : cofib.map (a ≫ s) ≫ k = k := by
    rw [← hv,← Category.assoc,map_exit,he,CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
  rw [← eq,cofib.map_comp,Category.assoc,ks,comp_zero]

theorem strict [HasBinaryProducts Spec₀] (a b : A ⟶ T) (h : a.left = b.left) :
    Fits (A := A) (T := T) (L.map a.right - L.map b.right) (cofib.map a - cofib.map b) := by
  let R := CategoryTheory.Arrow.mk (prod.lift T.hom T.hom)
  let u : R ⟶ T := homMk' (𝟙 _) prod.fst (by simp)
  let v : R ⟶ T := homMk' (𝟙 _) prod.snd (by simp)
  let s : T ⟶ R := homMk' (𝟙 _) (prod.lift (𝟙 _) (𝟙 _)) (by ext <;> simp)
  let q : A ⟶ R := homMk' a.left (prod.lift a.right b.right)
    (by apply prod.hom_ext
        · simp only [Category.assoc,prod.lift_fst]; exact a.w
        · simp only [Category.assoc,prod.lift_snd]; rw [h]; exact b.w)
  have qa : q ≫ u = a := by
    apply CategoryTheory.Arrow.hom_ext <;> simp [q,u]; exact Category.comp_id _
  have qb : q ≫ v = b := by
    apply CategoryTheory.Arrow.hom_ext <;> simp [q,v,h]; exact Category.comp_id _
  obtain ⟨t,ht,kt⟩ := section_lift u v s rfl
    (by apply CategoryTheory.Arrow.hom_ext <;> simp [s,u])
    (by apply CategoryTheory.Arrow.hom_ext <;> simp [s,v]) (Category.id_comp _)
  refine ⟨cofib.map q ≫ t,?_,?_⟩
  · rw [← Category.assoc,into_map,Category.assoc,ht,Preadditive.comp_sub,← L.map_comp,← L.map_comp]
    change L.map (q ≫ u).right - L.map (q ≫ v).right = _
    rw [qa,qb]
  · rw [Category.assoc,kt,Preadditive.comp_sub,← cofib.map_comp,← cofib.map_comp,qa,qb]

section Rectify
omit p
variable {C : Type*} [Category* C] [ModelCategory C]
variable {R S U V : Sq C}

def weakSq : MorphismProperty (Sq C) := fun _ _ f =>
  WeakEquivalence f.left ∧ WeakEquivalence f.right

theorem cof_source (R : Sq C) :
    ∃ (S : Sq C) (u : S ⟶ R), weakSq u ∧ IsCofibrant S.left ∧ Cofibration S.hom := by
  let a := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C)
    (initial.to R.left)
  let b := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C)
    (a.p ≫ R.hom)
  exact ⟨_,homMk' a.p b.p b.fac.symm,⟨by change WeakEquivalence a.p; infer_instance,
    by change WeakEquivalence b.p; infer_instance⟩,
    (isCofibrant_iff_of_isInitial a.i initialIsInitial).mpr (by infer_instance),
    show Cofibration b.i by infer_instance⟩

theorem fib_target (R : Sq C) :
    ∃ (S : Sq C) (u : R ⟶ S), weakSq u ∧ IsFibrant S.left ∧ IsFibrant S.right := by
  let a := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C)
    (terminal.from R.right)
  let b := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C)
    (R.hom ≫ a.i)
  have fa := (isFibrant_iff_of_isTerminal a.p terminalIsTerminal).mpr (by infer_instance)
  exact ⟨_,homMk' b.i a.i b.fac,⟨by change WeakEquivalence b.i; infer_instance,
    by change WeakEquivalence a.i; infer_instance⟩,isFibrant_of_fibration b.p,fa⟩

theorem across (w : R ⟶ S) (hw : weakSq w) (a : U ⟶ S) (b : R ⟶ V)
    [IsCofibrant U.left] [Cofibration U.hom] [IsFibrant V.left] [IsFibrant V.right] :
    ∃ (Z : Sq C) (j : R ⟶ Z) (q : Z ⟶ S) (l : U ⟶ Z) (r : Z ⟶ V),
      weakSq j ∧ j ≫ q = w ∧ l ≫ q = a ∧ j ≫ r = b := by
  obtain ⟨hl,hr⟩ := hw
  let x := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) w.left
  let g := pushout.desc w.right (x.p ≫ S.hom) (by rw [← Category.assoc,x.fac,w.w])
    (f := R.hom) (g := x.i)
  let y := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) g
  let m : x.Z ⟶ y.Z := pushout.inr R.hom x.i ≫ y.i
  let j : R ⟶ CategoryTheory.Arrow.mk m := homMk' x.i (pushout.inl R.hom x.i ≫ y.i)
    (by unfold m; rw [← Category.assoc,← pushout.condition,Category.assoc])
  have e : m ≫ y.p = x.p ≫ S.hom := by
    rw [show m = pushout.inr R.hom x.i ≫ y.i from rfl,Category.assoc,y.fac]
    exact pushout.inr_desc _ _ _
  let q : CategoryTheory.Arrow.mk m ⟶ S := homMk' x.p y.p e.symm
  have eq : (pushout.inl R.hom x.i : R.right ⟶ pushout R.hom x.i) ≫ y.i ≫ y.p = w.right := by
    rw [y.fac]; exact pushout.inl_desc _ _ _
  have eq' := (Category.assoc _ _ _).trans eq
  have wx : WeakEquivalence x.p := weakEquivalence_of_precomp_of_fac x.fac
  have wy : WeakEquivalence y.p := weakEquivalence_of_precomp_of_fac eq'
  have l₀ : CommSq (initial.to _) (initial.to _) x.p a.left := ⟨initialIsInitial.hom_ext _ _⟩
  have l₁ : CommSq (l₀.lift ≫ m) U.hom y.p a.right := ⟨by
    rw [Category.assoc,e,← Category.assoc,l₀.fac_right,a.w]⟩
  have r₀ : CommSq b.left x.i (terminal.from _) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let d := pushout.desc b.right (r₀.lift ≫ V.hom)
    (by rw [← Category.assoc,r₀.fac_left,b.w]) (f := R.hom) (g := x.i)
  have r₁ : CommSq d y.i (terminal.from _) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  refine ⟨_,j,q,homMk' l₀.lift l₁.lift l₁.fac_left.symm,
    homMk' r₀.lift r₁.lift (by unfold m; rw [Category.assoc,r₁.fac_left]; exact (pushout.inr_desc _ _ _).symm),
    ⟨by change WeakEquivalence x.i; infer_instance,
      by change WeakEquivalence ((pushout.inl R.hom x.i : R.right ⟶ pushout R.hom x.i) ≫ y.i); infer_instance⟩,
    CategoryTheory.Arrow.hom_ext _ _ x.fac eq',
    CategoryTheory.Arrow.hom_ext _ _ l₀.fac_right l₁.fac_right,?_⟩
  apply CategoryTheory.Arrow.hom_ext
  · exact r₀.fac_left
  · change (pushout.inl R.hom x.i ≫ y.i) ≫ r₁.lift = _
    rw [Category.assoc,r₁.fac_left]
    exact pushout.inl_desc _ _ _


def Represented (a : StructuredArrow ((weakSq (C := C)).Q.obj U) (weakSq (C := C)).Q) : Prop :=
  ∀ (V : Sq C) (_ : IsFibrant V.left) (_ : IsFibrant V.right) (b : a.right ⟶ V),
    ∃ l : U ⟶ V, (weakSq (C := C)).Q.map l = a.hom ≫ (weakSq (C := C)).Q.map b

theorem represent [IsCofibrant U.left] [Cofibration U.hom] [IsFibrant V.left]
    [IsFibrant V.right] (f : (weakSq (C := C)).Q.obj U ⟶ (weakSq (C := C)).Q.obj V) : ∃ l : U ⟶ V, (weakSq (C := C)).Q.map l = f := by
  have h : ∀ a : StructuredArrow ((weakSq (C := C)).Q.obj U) (weakSq (C := C)).Q, Represented a := by
    apply Localization.induction_structuredArrow (weakSq (C := C)).Q weakSq (Represented (U := U))
    · intro T _ _ b
      exact ⟨b,(Category.id_comp _).symm⟩
    · intro X Y u φ ih T h₁ h₂ b
      obtain ⟨l,hl⟩ := ih T h₁ h₂ (u ≫ b)
      exact ⟨l,by rw [hl,Functor.map_comp]; exact (Category.assoc _ _ _).symm⟩
    · intro X Y u hu φ ih T h₁ h₂ b
      obtain ⟨Y',v,hv,h₀,h₃⟩ := fib_target Y
      obtain ⟨a,ha⟩ := ih Y' h₀ h₃ v
      change (weakSq (C := C)).Q.map a = φ ≫ (weakSq (C := C)).Q.map v at ha
      have hwu : weakSq (u ≫ v) := by
        obtain ⟨_,_⟩ := hu
        obtain ⟨_,_⟩ := hv
        exact ⟨show WeakEquivalence (u.left ≫ v.left) by infer_instance,
          show WeakEquivalence (u.right ≫ v.right) by infer_instance⟩
      obtain ⟨Z,j,q,l,r,hj,eq,el,er⟩ := across (u ≫ v) hwu a b
      have := weakSq.Q_inverts _ hv
      have := weakSq.Q_inverts _ hj
      have := weakSq.Q_inverts _ hu
      let e := Localization.isoOfHom (weakSq (C := C)).Q weakSq u hu
      have he : φ ≫ e.inv ≫ (weakSq (C := C)).Q.map j = (weakSq (C := C)).Q.map l := by
        apply (cancel_mono (inv ((weakSq (C := C)).Q.map j) ≫ (weakSq (C := C)).Q.map u ≫ (weakSq (C := C)).Q.map v)).mp
        have k : inv ((weakSq (C := C)).Q.map j) ≫ (weakSq (C := C)).Q.map u ≫ (weakSq (C := C)).Q.map v = (weakSq (C := C)).Q.map q := by
          rw [← Functor.map_comp,← eq,Functor.map_comp,IsIso.inv_hom_id_assoc]
        rw [Category.assoc,Category.assoc,IsIso.hom_inv_id_assoc,
          show (weakSq (C := C)).Q.map u = e.hom from rfl,Iso.inv_hom_id_assoc,show e.hom = (weakSq (C := C)).Q.map u from rfl,k,← Functor.map_comp,el,ha]
      refine ⟨l ≫ r,?_⟩
      change (weakSq (C := C)).Q.map (l ≫ r) = (φ ≫ e.inv) ≫ (weakSq (C := C)).Q.map b
      rw [Functor.map_comp,← he,Category.assoc,Category.assoc,← Functor.map_comp,er,Category.assoc]
  obtain ⟨l,hl⟩ := h (StructuredArrow.mk f) V inferInstance inferInstance (𝟙 _)
  exact ⟨l,hl.trans (by simp)⟩

theorem adjust [IsCofibrant U.left] [Cofibration U.hom] [IsFibrant V.right]
    (a b : U ⟶ V) (h : RightHomotopyRel a.left b.left) :
    ∃ c : U ⟶ V, c.left = b.left ∧ weakSq.Q.map c = weakSq.Q.map a := by
  obtain ⟨P, _, ⟨k⟩⟩ := h.exists_very_good_pathObject
  obtain ⟨D, _⟩ := PathObject.exists_very_good V.right
  have sq : CommSq (V.hom ≫ D.ι) P.ι D.p
      (prod.lift (P.p₀ ≫ V.hom) (P.p₁ ≫ V.hom)) := { }
  have e₀ := sq.fac_right =≫ prod.fst
  have e₁ := sq.fac_right =≫ prod.snd
  simp only [Category.assoc, prod.lift_fst, D.p_fst] at e₀
  simp only [Category.assoc, prod.lift_snd, D.p_snd] at e₁
  have ext : CommSq (k.h ≫ sq.lift) U.hom D.p₀ a.right :=
    ⟨by rw [Category.assoc,e₀,← Category.assoc,k.h₀,a.w]⟩
  let Z := CategoryTheory.Arrow.mk sq.lift
  let i : V ⟶ Z := homMk' P.ι D.ι sq.fac_left
  let r : Z ⟶ V := homMk' P.p₀ D.p₀ e₀.symm
  let s : Z ⟶ V := homMk' P.p₁ D.p₁ e₁.symm
  let z : U ⟶ Z := homMk' k.h ext.lift ext.fac_left.symm
  have ir : i ≫ r = 𝟙 _ := by apply CategoryTheory.Arrow.hom_ext <;> simp [i,r]
  have is' : i ≫ s = 𝟙 _ := by apply CategoryTheory.Arrow.hom_ext <;> simp [i,s]
  have zr : z ≫ r = a := CategoryTheory.Arrow.hom_ext _ _ k.h₀ ext.fac_right
  have wi : weakSq i := ⟨show WeakEquivalence P.ι by infer_instance,
    show WeakEquivalence D.ι by infer_instance⟩
  have := weakSq.Q_inverts _ wi
  have es : weakSq.Q.map s = weakSq.Q.map r := by
    apply (cancel_epi (weakSq.Q.map i)).mp
    rw [← Functor.map_comp,← Functor.map_comp,is',ir]
  exact ⟨z ≫ s,k.h₁,by rw [Functor.map_comp,es,← Functor.map_comp,zr]⟩


theorem represent_pair (W : MorphismProperty (Sq C)) (hw : W = weakSq)
    {D : Type*} [Category* D] (K : C ⥤ D) [K.IsLocalization (weakEquivalences C)]
    (E : W.Localization ⥤ D)
    (he : ∀ {X Y : Sq C} (u v : X ⟶ Y), E.map (W.Q.map u) = E.map (W.Q.map v) →
      K.map u.left = K.map v.left)
    [IsCofibrant U.left] [Cofibration U.hom] [IsFibrant V.left] [IsFibrant V.right]
    (f g : W.Q.obj U ⟶ W.Q.obj V) (h : E.map f = E.map g) :
    ∃ a b : U ⟶ V, a.left = b.left ∧ W.Q.map a = f ∧ W.Q.map b = g := by
  subst W
  obtain ⟨a,rfl⟩ := represent f
  obtain ⟨b,rfl⟩ := represent g
  have h' := he a b h
  obtain ⟨c,hc,ec⟩ := adjust a b ((RightHomotopyRel.iff_map_eq K _ _).mpr h')
  exact ⟨c,b,hc,ec,rfl⟩

end Rectify

theorem fitted [ModelCategory Spec₀] [L.IsLocalization (weakEquivalences Spec₀)]
    (hw : pointwise = weakSq)
    [IsCofibrant A.left] [Cofibration A.hom] [IsFibrant T.left] [IsFibrant T.right]
    (f g : Q.obj A ⟶ Q.obj T) (h : Left.map f = Left.map g) :
    Fits (A := A) (T := T) (Right.map f - Right.map g) (Cone.map f - Cone.map g) := by
  obtain ⟨a,b,hab,ha,hb⟩ := represent_pair pointwise hw L Left
    (fun u v e => by rwa [Left_map,Left_map] at e) f g h
  rw [← ha,← hb,Right_map,Right_map,Cone_map,Cone_map]
  exact strict a b hab

theorem descend {U V : Sq Spec₀} (i : U ⟶ A) (j : T ⟶ V)
    (hi : pointwise i) (hj : pointwise j)
    (r : L.obj A.right ⟶ L.obj T.right) (s : cofib.obj A ⟶ cofib.obj T)
    (h : Fits (A := U) (T := V) (L.map i.right ≫ r ≫ L.map j.right)
      (cofib.map i ≫ s ≫ cofib.map j)) :
    Fits (A := A) (T := T) r s := by
  obtain ⟨t,ht,kt⟩ := h
  have ci := invert i hi.1 hi.2
  have cj := invert j hj.1 hj.2
  have ri : IsIso (L.map i.right) := Sequential.stableEquivalences.Q_inverts _ hi.2
  have rj : IsIso (L.map j.right) := Sequential.stableEquivalences.Q_inverts _ hj.2
  refine ⟨inv (cofib.map i) ≫ t ≫ inv (L.map j.right),?_,?_⟩
  · apply (cancel_epi (L.map i.right)).mp
    rw [← Category.assoc,← into_map,Category.assoc,IsIso.hom_inv_id_assoc,
      ← Category.assoc,ht,Category.assoc,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  · apply (cancel_mono (cofib.map j)).mp
    rw [Category.assoc,Category.assoc,Category.assoc,into_map,IsIso.inv_hom_id_assoc,
      kt,IsIso.inv_hom_id_assoc]

theorem localized_lift {A T : Sq Spec₀} (f g : Q.obj A ⟶ Q.obj T) (h : Left.map f = Left.map g) :
    ∃ t : cofib.obj A ⟶ L.obj T.right, into A ≫ t = Right.map f - Right.map g ∧
      t ≫ into T = Cone.map f - Cone.map g := by
  obtain ⟨_,_,_,_,_,_,_,_,M,hw,_,_,hl⟩ := StableModel.both.{0}.1
  let : ModelCategory Spec₀ := M
  have : L.IsLocalization (weakEquivalences Spec₀) := hl
  have eq : pointwise = weakSq := by
    funext X Y u
    apply propext
    change _ ↔ WeakEquivalence u.left ∧ WeakEquivalence u.right
    rw [weakEquivalence_iff,weakEquivalence_iff,hw]
    rfl
  obtain ⟨U,i,hi,_,_⟩ := cof_source A
  obtain ⟨V,j,hj,_,_⟩ := fib_target T
  have e := fitted eq (Q.map i ≫ f ≫ Q.map j) (Q.map i ≫ g ≫ Q.map j)
    (by simp only [Functor.map_comp,h])
  apply descend i j (eq.symm ▸ hi) (eq.symm ▸ hj)
  simp only [Functor.map_comp,Right_map,Cone_map,Preadditive.comp_sub,
    Preadditive.sub_comp] at e ⊢
  exact e

end Joint
end Transfer
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison
